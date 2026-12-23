#!/usr/bin/env python3
# Copyright (c) 2026 SymLean Team. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Measure the kernel time, wall time and memory of the showcase rows of `#cas [sign]` and
`#cas [round]`, and with `--hex` of Cardano's identity through Hex.

Each case is a file with `import CAS` and one `#cas` command. The inputs of these rows are those of
tests: 1 to 4 in CAS/Examples/Constant/Sign.lean, 5, 6, 11, 12, 13, 15, 17, 19 and 20 in Zero.lean,
7 and 8 in Relations.lean, 9 and 10 in Round.lean. Rows 11 and 12 are one zero in both orders of its
terms, and rows 14 to 22 have large exponents. The command proves its theorem in the kernel, so the
time that the kernel spends checking declarations is that of the certificate's check. The case
`base`, a file with `import CAS` and a trivial theorem, is what every row includes.

Run it from the repository root after `lake build`:
    lake env python3 tests/constants/measure.py WORK OUT.tsv [--runs=N]
With `--hex`, after `lake -R -Khex=on build CASHex`, the cases are `hex`, a file with
`import CASHex.Annihilator` and a trivial theorem, and `cardano`, `∛(√5 + 2) - ∛(√5 - 2) = 1`,
which the annihilator provider proves (CASHex/Examples/Constant.lean); Lean then loads the shared
libraries of Hex that the setup file of CASHex/Annihilator.lean names, as Lake does for a module:
    lake -R -Khex=on env python3 tests/constants/measure.py WORK OUT.tsv --hex [--runs=N]

WORK is a scratch directory for the generated files. Each case is elaborated N times (default 3) by
`lean --profile` under /usr/bin/time -v, one process at a time. OUT.tsv gets one row per case: the
row of the showcase, the input, the answer of the `Output` line, the kernel time (the line
`type checking` of Lean's profile, in milliseconds) as the median, the smallest and the largest of
the runs, the medians of the wall time in seconds, which includes loading the library, and of the
largest resident set in MiB, the largest precision in bits that the report names (`-` for a zero
certificate, which names none), and the atoms, facts and cofactor terms of a zero certificate (`-`
for the others). A command that fails or gives another answer, or a profile without a
`type checking` line, stops the script. The `#` lines at the top of tests/constants/measure.tsv,
with the date, the commit and the machine, are written by hand. Only the standard library is used.
"""
import json
import os
import re
import statistics
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

THIRD = '(1/3 : ℝ)'
SIXTH = '(1/6 : ℝ)'
# row, the input of `#cas`, the expected text of its `Output` line.
ROWS = [
    (1, '[sign] (exp (pi * sqrt 163) - (640320^3 + 744))', 'negative'),
    (2, '[sign] (pi - log (640320^3 + 744) / sqrt 163)', 'negative'),
    (3, '[sign] (exp pi - pi - 20)', 'negative'),
    (4, '[sign] (exp pi - pi ^ E)', 'positive'),
    (5, '[sign] (sqrt (5 + 2 * sqrt 6) - (sqrt 2 + sqrt 3))', 'zero'),
    (6, f'[sign] ((2^{THIRD} - 1)^{THIRD} - ((1/9)^{THIRD} - (2/9)^{THIRD} + (4/9)^{THIRD}))',
     'zero'),
    (7, '[sign] (log (1 + sqrt 2) + log (sqrt 2 - 1))', 'zero'),
    (8, '[sign] (exp (sqrt 3) ^ 2 - exp (sqrt 12))', 'zero'),
    (9, '[round binary64] (exp (pi * sqrt 163))', '0x438D25C31625A017'),
    (10, '[round binary64] (exp (log (1 + 2^(-53))))', '0x3FF0000000000000'),
    (11, f'[sign] (4 ^ {SIXTH} - 2 ^ {THIRD})', 'zero'),
    (12, f'[sign] (2 ^ {THIRD} - 4 ^ {SIXTH})', 'zero'),
    (13, '[sign] (2 * (sqrt 6 + sqrt 10 + sqrt 14 + sqrt 15 + sqrt 21 + sqrt 35) + 17 - '
     '(sqrt 2 + sqrt 3 + sqrt 5 + sqrt 7) ^ 2)', 'zero'),
    (14, '[sign] (sqrt 2 ^ 120 - 2 ^ 60)', 'zero'),
    (15, '[sign] (sqrt 2 ^ 1000 - 2 ^ 500)', 'zero'),
    (16, '[sign] (sqrt 2 ^ 10000 - 2 ^ 5000)', 'zero'),
    (17, '[sign] ((2 ^ (1/10000 : ℝ)) ^ 10000 - 2)', 'zero'),
    (18, '[sign] (4 ^ (1/120 : ℝ) - 2 ^ (1/60 : ℝ))', 'zero'),
    (19, '[sign] (4 ^ (1/300 : ℝ) - 2 ^ (1/150 : ℝ))', 'zero'),
    (20, '[sign] (4 ^ (1/6000 : ℝ) - 8 ^ (1/9000 : ℝ))', 'zero'),
    (21, '[sign] ((1 + sqrt 2) ^ 120 - (3 + 2 * sqrt 2) ^ 60)', 'zero'),
    (22, '[sign] ((sqrt 2 + sqrt 3 + sqrt 5) ^ 22 - (sqrt 2 + sqrt 3 + sqrt 5) ^ 22)', 'zero'),
]
HEX_ROWS = [
    ('cardano', f'[sign] ((sqrt 5 + 2) ^ {THIRD} - (sqrt 5 - 2) ^ {THIRD} - 1)', 'zero'),
]
SETUP = os.path.join(ROOT, '.lake', 'build', 'ir', 'CASHex', 'Annihilator.setup.json')


def cases(hex_):
    """The base case, then the rows: the showcase rows, or with `hex_` Cardano's."""
    module, base, rows = ('CASHex.Annihilator', 'hex', HEX_ROWS) if hex_ else ('CAS', 'base', ROWS)
    header = f'import {module}\n\nset_option linter.hashCommand false\n\nopen Real\n\n'
    trivial = f'import {module}\n\ntheorem loaded : True :=\n  trivial\n'
    yield (base, f'import {module}', '', trivial)
    for row, command, answer in rows:
        yield (str(row), command, answer, f'{header}#cas {command}\n')


def libraries():
    """The flags that load the shared libraries of the setup file of CASHex/Annihilator.lean."""
    with open(SETUP, encoding='utf-8') as handle:
        setup = json.load(handle)
    return ([f'--plugin={p["path"]}' for p in setup.get('plugins', [])] +
            [f'--load-dynlib={d}' for d in setup.get('dynlibs', [])])


def milliseconds(text):
    """A duration of Lean's profile, such as `162ms` or `1.2s`, in milliseconds."""
    value, unit = re.fullmatch(r'([\d.e+-]+)(ms|s)', text).groups()
    return float(value) * (1000.0 if unit == 's' else 1.0)


def run(path, flags):
    """Elaborates `path` once with the extra flags `flags`; returns (status, output, kernel ms,
    wall s, resident MiB)."""
    done = subprocess.run(['/usr/bin/time', '-v', 'lean', '--profile', '-Dprofiler.threshold=20',
                           *flags, path], cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    out = done.stdout
    kernel = re.search(r'^\ttype checking (\S+)$', out, re.M)
    wall = re.search(r'Elapsed \(wall clock\) time.*: (?:(\d+):)?(\d+):([\d.]+)$', out, re.M)
    resident = re.search(r'Maximum resident set size \(kbytes\): (\d+)', out)
    if done.returncode == 0 and not kernel:
        raise SystemExit(f'{path}: the profile has no `type checking` line')
    hours, minutes, secs = wall.groups()
    return (done.returncode, out, milliseconds(kernel.group(1)) if kernel else float('nan'),
            int(hours or 0) * 3600 + int(minutes) * 60 + float(secs), int(resident.group(1)) / 1024)


def significant(x):
    """`x` to three significant digits, without an exponent: `2700` for 2702.4."""
    return f'{float(f"{x:.3g}"):g}'


def certificate(output):
    """The largest precision in bits of the report's enclosure and certificate lines, and the atoms,
    facts and cofactor terms of a zero certificate, each `-` when the report has none."""
    lines = [line for line in output.splitlines()
             if line.startswith(('Certified enclosure', 'Certificate:', 'Zero certificate:'))]
    bits = [int(b) for line in lines for b in re.findall(r'(\d+) bits', line)]
    sizes = ['-', '-', '-']
    for line in lines:
        found = re.match(r'(?:Zero c|C)ertificate: (\d+) atoms?, (\d+) facts?, .*, '
                         r'(\d+) cofactor terms?$', line)
        if found:
            sizes = list(found.groups())
    return [str(max(bits)) if bits else '-'] + sizes


def main():
    arguments = [a for a in sys.argv[1:] if not a.startswith('--')]
    if len(arguments) != 2:
        raise SystemExit(__doc__)
    work, out_path = arguments
    runs = 3
    for flag in sys.argv[1:]:
        if flag.startswith('--runs='):
            runs = int(flag.split('=')[1])
    hex_ = '--hex' in sys.argv[1:]
    flags = libraries() if hex_ else []
    os.makedirs(work, exist_ok=True)
    rows = []
    for row, command, answer, text in cases(hex_):
        path = os.path.join(work, f'row{row}.lean')
        with open(path, 'w', encoding='utf-8') as handle:
            handle.write(text)
        results = [run(path, flags) for _ in range(runs)]
        for status, output, _, _, _ in results:
            expected = re.search(rf'^Output \(.*\): {answer}$', output, re.M)
            if status != 0 or (answer and not expected):
                sys.stderr.write(output[-3000:])
                raise SystemExit(f'row {row}: `#cas {command}` did not answer {answer}')
        kernels = [r[2] for r in results]
        fields = [row, command, answer or 'proved', significant(statistics.median(kernels)),
                  significant(min(kernels)), significant(max(kernels)),
                  f'{statistics.median(r[3] for r in results):.1f}',
                  f'{statistics.median(r[4] for r in results):.0f}'] + certificate(results[0][1])
        rows.append(fields)
        print('\t'.join(fields), flush=True)
    with open(out_path, 'w', encoding='utf-8') as handle:
        handle.write(''.join('\t'.join(fields) + '\n' for fields in rows))


if __name__ == '__main__':
    main()
