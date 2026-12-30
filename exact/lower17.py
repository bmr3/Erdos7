"""Regenerate the lower-bound tests from the original compressed records."""
import argparse
from pathlib import Path
import re


def create(src):
    for letter in range(4):
        out = [
            'import Lower17', '',
            '/-! Rejecting the preceding integer, on the original coarse records. -/',
            'namespace OddCoverPacked', 'set_option maxRecDepth 20000',
            'set_option maxHeartbeats 18000000', 'set_option Elab.async false', '',
        ]
        for n in range(letter, 41, 4):
            g = re.search(rf'^def coarse{n} : List .*? := (\[.*?\])', src, re.M|re.S).group(1)
            out.extend([f'theorem lower{n} : lowerVerify {g} = true := by decide +kernel', ''])
        out += ['end OddCoverPacked', '']
        yield f'Lower{chr(65+letter)}17.lean', '\n'.join(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--dir", type=Path, default=Path(__file__).resolve().parent.parent / "Lean")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, text in create((args.dir / "SummaryData16.lean").read_text()):
        path = args.dir / name
        if args.check:
            if path.read_bytes() != text.encode():
                raise SystemExit("Mismatch in " + str(path))
        else:
            path.write_text(text)
    if args.check:
        print("PASS all 41 streams of predecessor tests in four Lean files")


if __name__ == "__main__":
    main()
