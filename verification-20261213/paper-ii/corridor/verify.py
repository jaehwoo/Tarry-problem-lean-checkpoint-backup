#!/usr/bin/env python3
"""Compile the new sources in an empty directory and check their axiom reports."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVE_SHA = '38986e227e918049298bb32b6090f6fccfcd3e9de1f47f10a3d48cc876fefe5c'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def output(cmd, env):
    return subprocess.check_output(cmd, cwd=ROOT, env=env, text=True).strip()


def restore_baseline(archive, target):
    digest = hashlib.sha256()
    with archive.open('rb') as src:
        for block in iter(lambda: src.read(1 << 20), b''):
            digest.update(block)
    if digest.hexdigest() != ARCHIVE_SHA:
        raise ValueError('The archive does not match the published SHA-256.')
    with zipfile.ZipFile(archive) as bundle:
        manifest = json.loads(bundle.read('baseline/SHA256SUMS.json'))
        for name, expected in manifest.items():
            rel = PurePosixPath(name)
            if rel.is_absolute() or '..' in rel.parts or rel.parts[0] != 'PaperILean' or rel.suffix != '.olean':
                raise ValueError(f'Unexpected project object path: {name}')
            data = bundle.read('baseline/' + name)
            if hashlib.sha256(data).hexdigest() != expected:
                raise ValueError(f'Unexpected object checksum: {name}')
            dest = target.joinpath(*rel.parts)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
    print(f'Project dependency: {archive.name}, SHA-256 {ARCHIVE_SHA}, {len(manifest)} object hashes verified')


def declaration_names(module):
    src = (ROOT / f'{module}.lean').read_text(encoding='utf-8')
    ns = re.search(r'^namespace (\S+)$', src, re.MULTILINE).group(1)
    names = re.findall(r'^(?:noncomputable )?(?:def|abbrev|theorem) ([\w.]+)', src, re.MULTILINE)
    return {f'{ns}.{n}' for n in names}


def check_axioms(log, expected):
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    if {name for name, _ in reports} != expected or len(reports) != len(expected):
        raise ValueError('Axiom reports do not cover every new declaration in this group.')
    for name, items in reports:
        used = {x.strip() for x in items.split(',') if x.strip()}
        if used - ALLOWED:
            raise ValueError(f'Unexpected axioms of {name}: {sorted(used - ALLOWED)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project-archive', type=Path, help='the published Paper_I_Collar_Lean_Replay.zip')
    args = parser.parse_args()
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SRC_PATH', None)
    lean = Path(output(['lake', 'env', 'lean', '--print-prefix'], env)) / 'bin' / 'lean'
    version = output([lean, '--version'], env)
    if 'version 4.19.0,' not in version or 'commit 6caaee842e94' not in version:
        raise ValueError(f'Unexpected Lean version: {version}')
    print(version)
    print(f'Host: {platform.system()} {platform.machine()}')
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))
    for pkg in manifest['packages']:
        path = ROOT / manifest['packagesDir'] / pkg['name']
        revision = output(['git', '-C', path, 'rev-parse', 'HEAD'], env)
        if revision != pkg['rev']:
            raise ValueError(f'Unexpected dependency revision of {pkg["name"]}: {revision}')
        print(f'{pkg["name"]}: {revision}')
    lake_path = output(['lake', 'env', sys.executable, '-c', 'import os; print(os.environ["LEAN_PATH"])'], env)
    root_build = (ROOT / '.lake/build/lib/lean').resolve()
    deps = [(ROOT / p).resolve() for p in lake_path.split(os.pathsep) if p]
    deps = [p for p in deps if p != root_build]
    groups = [(['Obstruction', 'Corridor'], 'AuditCore')]
    if args.project_archive:
        groups.append((['ProjectBridge', 'ProjectTests'], 'AuditProject'))
    with tempfile.TemporaryDirectory(prefix='paper-ii-corridor-') as tmp:
        build = Path(tmp)
        project = build / 'baseline'
        if args.project_archive:
            restore_baseline(args.project_archive, project)
        audited = 0
        for modules, audit in groups:
            search = [build] + ([project] if audit == 'AuditProject' else []) + deps
            env['LEAN_PATH'] = os.pathsep.join(map(str, search))
            expected = set().union(*(declaration_names(m) for m in modules))
            for module in [*modules, audit]:
                args_lean = ['-DwarningAsError=true']
                if module != audit:
                    args_lean += ['-o', str(build / f'{module}.olean')]
                args_lean += [f'{module}.lean']
                print('$ lean ' + ' '.join(args_lean).replace(str(build), '$BUILD'), flush=True)
                proc = subprocess.run([lean, *args_lean], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True, check=False)
                if proc.stdout:
                    print(proc.stdout, end='')
                print(f'Exit status {proc.returncode}', flush=True)
                proc.check_returncode()
                if module == audit:
                    check_axioms(proc.stdout, expected)
                    audited += len(expected)
        print(f'PASS. {audited} new declarations audited in fresh builds.')


if __name__ == '__main__':
    main()
