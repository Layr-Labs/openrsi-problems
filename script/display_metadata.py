import re

from check_contract import MAX_EXACT_INTEGER, environment, fields, integer
import problem
from problem import CheckError, IDENTIFIER, ROOT, json_read


OFFSET_MINUS_SCORE = "offset_minus_score"
REQUIRED_FIELDS = ("id", "release", "native_value", "unit", "native_direction", "decimals", "display_rule")
UNIT = re.compile(r"[A-Za-z0-9 .,'()/+%\-]{1,32}")


def display_value(rule, score):
    if type(score) is not int:
        raise CheckError("Display rules require an integer score.")
    if rule["operation"] != OFFSET_MINUS_SCORE:
        raise CheckError("Unknown display rule operation.")
    native = rule["offset"] - score
    if native < 0:
        raise CheckError("The native value must be nonnegative.")
    return native


def validate_entry(entry, problems):
    try:
        fields(entry, REQUIRED_FIELDS, ("target_score",))
        for name in ("id", "release", "native_value"):
            if type(entry[name]) is not str or not IDENTIFIER.fullmatch(entry[name]):
                raise CheckError(f"Invalid display metadata {name}.")
        unit = entry["unit"]
        if type(unit) is not str or not unit.strip() or not UNIT.fullmatch(unit):
            raise CheckError("The display unit must be 1 to 32 plain characters.")
        integer(entry["decimals"], 0, 12, "decimals")

        rule = entry["display_rule"]
        fields(rule, ("operation", "offset"))
        if rule["operation"] != OFFSET_MINUS_SCORE:
            raise CheckError("Unknown display rule operation.")
        if entry["native_direction"] != "maximize":
            raise CheckError("The offset-minus-score display rule requires a maximized native value.")
        offset = integer(rule["offset"], 0, MAX_EXACT_INTEGER, "offset")
        if "target_score" in entry:
            integer(entry["target_score"], 0, offset, "target_score")

        problem_id, release = entry["id"], entry["release"]
        folder = problems / problem_id
        path = folder / "definition.json"
        if not path.is_file():
            raise CheckError(f"Unknown display metadata problem: {problem_id}")
        definition = json_read(path)
        if not isinstance(definition, dict) or (definition.get("id"), definition.get("release")) != (problem_id, release):
            raise CheckError(f"Unknown display metadata release: {problem_id}/{release}")
        score = environment(folder, problem)["score"]
        if score["kind"] != "integer":
            raise CheckError("The display rule requires an integer environment score.")
        if unit != score["unit"]:
            raise CheckError("The display unit must match the environment score unit.")
        return problem_id, release
    except CheckError:
        raise
    except (OSError, ValueError, RecursionError) as error:
        raise CheckError(str(error)) from error


def load_catalog(path, problems=ROOT / "problems"):
    try:
        catalog = json_read(path)
        fields(catalog, ("schema_version", "packages"))
        integer(catalog["schema_version"], 1, 1, "schema_version")
        if type(catalog["packages"]) is not list:
            raise CheckError("Display metadata packages must be an array.")
        entries = {}
        for entry in catalog["packages"]:
            key = validate_entry(entry, problems)
            if key in entries:
                raise CheckError(f"Duplicate display metadata release: {key}")
            entries[key] = entry
        return entries
    except CheckError:
        raise
    except (OSError, ValueError, RecursionError) as error:
        raise CheckError(str(error)) from error


def check_grade(entry, grade):
    if grade["status"] == "evaluated":
        metrics = grade.get("metrics")
        metric = metrics.get(entry["native_value"]) if type(metrics) is dict else None
        if type(metric) is not int or metric != display_value(entry["display_rule"], grade.get("score")):
            raise CheckError("Native grade metric disagrees with its display rule.")
