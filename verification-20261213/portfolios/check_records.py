"""Compare the scoped records with the extracted file inventories, without running Lean."""
import argparse
import csv
import hashlib
import json
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def require(ok, name):
    if not ok:
        raise ValueError(f"Inventory mismatch at {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing all three extracted tar archives")
    root = parser.parse_args().directory.resolve()
    table = defaultdict(set)
    for group in ("sources", "audits", "products"):
        manifest = root / (group + ".sha256")
        rows = manifest.read_text(encoding="utf-8").splitlines()
        for line in rows:
            checksum, rel = line.split("  ", 1)
            file = root / rel
            require(root in file.resolve().parents and digest(file) == checksum, rel)
            table[group, rel.split("/")[0], file.name].add(checksum)
        print(group, len(rows), "matching entries")

    scopes = HERE / "by-scope"
    modules, products = set(), set()
    with (scopes / "INDEX.tsv").open(encoding="utf-8") as stream:
        records = list(csv.DictReader(stream, delimiter="\t"))
    for row in records:
        scope = scopes / row["scope"]
        package = row["original_record"].split("/")[0]
        receipt = scope / "Verification.json"
        require(digest(receipt) == row["record_sha256"] == digest(root / row["original_record"]), receipt)
        data = json.loads(receipt.read_bytes())
        require(data["status"] == "PASS_MATHEMATICAL_AUDIT", receipt)
        refs = data["source_sha256"]
        if isinstance(refs, str):
            refs = {data["module"]: refs}
        require(len(refs) == int(row["source_references"]), receipt)
        for module, checksum in refs.items():
            source = scope / (module.replace(".", "/") + ".lean")
            require(digest(source) == checksum and checksum in table["sources", package, source.name], source)
            modules.add(checksum)
        output = data["fresh_matching_products"]
        require(len(output) == int(row["product_references"]), receipt)
        for name, checksum in output.items():
            require(checksum in table["products", package, Path(name).name], name)
            products.add(checksum)
    require((len(records), len(modules), len(products)) == (126, 1321, 2642), "totals")
    print(len(records), "records,", len(modules), "distinct source hashes and", len(products), "distinct product hashes matched.")


if __name__ == "__main__":
    main()
