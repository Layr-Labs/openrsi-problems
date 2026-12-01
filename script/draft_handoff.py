"""Explicit file transport for agents whose session cannot contact the local manager."""
import uuid
import json
import re
from pathlib import Path


def save(author, folder, target, project_id=None, delivery=None, relocate_from=None):
    if project_id and not re.fullmatch(r"[a-f0-9-]{32,36}", project_id):
        raise ValueError("Use the project ID returned by the manager.")
    if relocate_from is not None and not project_id:
        raise ValueError("Relocation requires the existing project ID.")
    target = target.expanduser().absolute()
    if target.resolve().is_relative_to(folder.resolve()):
        raise ValueError("Keep the handoff file outside problem source so it does not change package hashes.")
    if target.is_symlink():
        raise ValueError("Handoff file must not be a symlink.")
    if target.exists():
        value = author.json_read(target)
        if (not isinstance(value, dict) or value.get("version") != 1
                or value.get("kind") != "openrsi-problem-handoff" or value.get("path") != str(folder.resolve())
                or not isinstance(value.get("deliveries"), list)):
            raise ValueError("Use a separate handoff file for each problem.")
        if project_id and value.get("project_id") not in (None, project_id):
            raise ValueError("Handoff belongs to another project.")
    else:
        value = {"version": 1, "kind": "openrsi-problem-handoff", "request_id": uuid.uuid4().hex,
                 "path": str(folder.resolve()), "deliveries": []}
    if project_id:
        value["project_id"] = project_id
    if relocate_from is not None:
        value["relocate_from"] = str(Path(relocate_from).expanduser().resolve())
    if delivery:
        delivery = str(Path(delivery).resolve())
        if delivery not in value["deliveries"]:
            if len(value["deliveries"]) >= 100:
                raise ValueError("Handoff has 100 deliveries; import it, then begin a new handoff for the same project.")
            value["deliveries"].append(delivery)
    if len(json.dumps(value, indent=2).encode()) > 65536:
        raise ValueError("Handoff exceeds 64 KiB; import it and start a new file for the same project.")
    author.write_json(target, value)
    return {"status": "ready_to_import", "handoff_file": str(target), "project_id": value.get("project_id"),
            "message": "Import this file in Problems → Local drafts. No manager connection was attempted."}
