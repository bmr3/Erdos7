"""Independent count of row classes in DirectCount20.lean, not a check of the bills."""
import json
from pathlib import Path
import sys

SHAPES = ((0, 2, 0), (0, 2, 1), (1, 0, 0), (1, 0, 1), (1, 2, 1), (0, 0, 1))


def jobs(s, mark, lead, weights):
    branch, hole, col = SHAPES[s]
    active = [(i, c) for i in range(5) for c in range(4)
              if (i >= 2, c) != (branch, 0) and (i, c) != (hole, col)]
    if weights is None:
        weights = [1000] * len(active)
    if isinstance(weights[0], int):
        values = [(0, x, 0) for x in weights]
    else:
        values = list(zip(*weights, strict=True))
    table = dict(zip(active, values, strict=True))
    # The missing row is distinguished by the signature. It can only match itself.
    signatures = {(i >= 2, i == hole, i == mark % 140 // 28, i == lead // 28,
                   tuple(table.get((i, c)) for c in range(4))) for i in range(5)}
    return 28 * len(signatures)


def main(root):
    with (root / 'weights29.jsonl').open() as f:
        inputs = {(s, mark, lead): w for _, s, mark, lead, w, _ in map(json.loads, f)}
    middle, ordinary = [], []
    for s, mark, lead, expected, *_ in json.loads((root / 'summary16.json').read_text())[1]:
        if expected is None:
            middle.append(jobs(s, mark, lead, None))
        else:
            ordinary.append(jobs(s, mark, lead, inputs.pop((s, mark, lead))))
    blocks = [sum(ordinary[i:i + 380]) for i in range(0, len(ordinary), 380)]
    if inputs or (len(middle), len(ordinary), sum(middle)) != (209, 1900, 21000):
        raise ValueError('Unexpected direct records')
    if blocks != [50316, 49112, 50904, 51352, 52304]:
        raise ValueError(f'Unexpected ordinary counts {blocks}')
    print('middle', sum(middle), 'ordinary', sum(ordinary), 'direct', sum(middle) + sum(ordinary))


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent)
