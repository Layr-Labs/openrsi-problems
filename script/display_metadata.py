from problem import CheckError, IDENTIFIER, json_read


OFFSET_MINUS_SCORE = "offset_minus_score"
OPERATIONS = {OFFSET_MINUS_SCORE: {"offset"}}
REQUIRED_FIELDS = {"id", "release", "native_value", "unit", "native_direction", "decimals", "display_rule"}


def display_value(rule, score):
    if type(score) is not int:
        raise CheckError("Display rules require an integer score.")
    if rule["operation"] == OFFSET_MINUS_SCORE:
        return rule["offset"] - score
    raise CheckError("Unknown display rule operation.")


def load_catalog(path):
    catalog = json_read(path)
    if (type(catalog) is not dict or catalog.keys() != {"schema_version", "packages"}
            or type(catalog["schema_version"]) is not int or catalog["schema_version"] != 1
            or type(catalog["packages"]) is not list):
        raise CheckError("Invalid display metadata catalog.")

    entries = {}
    for entry in catalog["packages"]:
        if (type(entry) is not dict or set(entry) - {"target_score"} != REQUIRED_FIELDS
                or any(type(entry[key]) is not str or not IDENTIFIER.fullmatch(entry[key])
                       for key in ("id", "release", "native_value"))
                or type(entry["unit"]) is not str or not entry["unit"].strip()
                or entry["native_direction"] not in ("minimize", "maximize")
                or type(entry["decimals"]) is not int or entry["decimals"] < 0):
            raise CheckError("Invalid display metadata entry.")

        rule = entry["display_rule"]
        operation = rule.get("operation") if type(rule) is dict else None
        if (type(operation) is not str or operation not in OPERATIONS
                or set(rule) != {"operation"} | OPERATIONS[operation]
                or any(type(rule[key]) is not int for key in OPERATIONS[operation])):
            raise CheckError("Invalid display rule.")

        if "target_score" in entry:
            target = entry["target_score"]
            if type(target) is not int or target < 0 or display_value(rule, target) < 0:
                raise CheckError("Invalid display target score.")

        key = (entry["id"], entry["release"])
        if key in entries:
            raise CheckError(f"Duplicate display metadata release: {key}")
        entries[key] = entry
    return entries


def check_grade(entry, grade):
    if grade["status"] == "evaluated":
        metrics = grade.get("metrics")
        metric = metrics.get(entry["native_value"]) if type(metrics) is dict else None
        if type(metric) is not int or metric != display_value(entry["display_rule"], grade["score"]):
            raise CheckError("Native grade metric disagrees with its display rule.")
