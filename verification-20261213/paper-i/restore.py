"""Restore four Paper I ZIPs from the shared November 23 object set."""
import argparse
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

DATA = Path(__file__).resolve().parent / "shell-replay"
EXPECTED = dict(line.split()[::-1] for line in (DATA / "originals.sha256").read_text().splitlines())
ASSEMBLY = "Paper_I_Shell_Assembly_Lean.zip"
STOP = "Paper_I_First_Stop_Lean.zip"
REVISION = "Regular_Preparation_Lean_Replay.zip"
PORTFOLIO = "Paper_I_Lean_Portfolio_20261123.zip"


def checked(name, data):
    if hashlib.sha256(data).hexdigest() != EXPECTED[name]:
        raise ValueError(f"Unexpected SHA-256 for {name}")
    return data


def portfolio(revision):
    times = json.loads((DATA / "portfolio-times.json").read_text())
    buffer = io.BytesIO()
    with ZipFile(io.BytesIO(revision)) as source, ZipFile(DATA / "portfolio-files.zip") as files:
        hashes = json.loads(files.read("replay/baseline/SHA256SUMS.json"))
        if len(times) != 579 or len(hashes) != 579:
            raise ValueError("Incomplete November 23 baseline")
        with ZipFile(buffer, "w", compression=ZIP_DEFLATED, compresslevel=4) as result:
            for name in sorted(files.namelist() + list(times)):
                if name in times:
                    key = name.removeprefix("replay/baseline/")
                    content = source.read("Regular_Preparation_Lean_Replay/baseline/" + key)
                    if hashlib.sha256(content).hexdigest() != hashes[key]:
                        raise ValueError(f"Unexpected object hash for {key}")
                    info = ZipInfo(name, tuple(times[name]))
                    info.create_system = 3
                    info.external_attr = 0o100644 << 16
                else:
                    info, content = files.getinfo(name), files.read(name)
                result.writestr(info, content, compress_type=ZIP_DEFLATED, compresslevel=4)
    return checked(PORTFOLIO, buffer.getvalue())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new output directory")
    parser.add_argument("--shell-only", action="store_true", help="restore just the three nested ZIPs")
    args = parser.parse_args()
    if args.destination.exists():
        parser.error("choose a new output directory")
    assembly = checked(ASSEMBLY, b"".join((DATA / f"part-{i:03d}").read_bytes() for i in range(70)))
    with ZipFile(io.BytesIO(assembly)) as archive:
        stop = checked(STOP, archive.read("Paper_I_Shell_Assembly/" + STOP))
    with ZipFile(io.BytesIO(stop)) as archive:
        revision = checked(REVISION, archive.read("Paper_I_First_Stop/" + REVISION))
    outputs = {ASSEMBLY: assembly, STOP: stop, REVISION: revision}
    if not args.shell_only:
        outputs[PORTFOLIO] = portfolio(revision)
    args.destination.mkdir(parents=True)
    for name, data in outputs.items():
        with (args.destination / name).open("xb") as out:
            out.write(data)
        print("SHA-256 OK", name)


if __name__ == "__main__":
    main()
