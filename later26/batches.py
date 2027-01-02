"""Generate the untrusted bounds for the two classes of middle rows."""
from generate26 import data, head
from pathlib import Path
import sys

out = Path(sys.argv[1])
for shape, lead, label in [(1, 27, ''), (4, 19, 'Four')]:
    prices = [data(shape, lead, p) for p in range(140)]
    word = sum(t << (64*p) for p, (t, _) in enumerate(prices))
    text = head + f'def benchmark{label} : ℕ := {hex(word)}\n'
    text += f'def samples{label} : List (List Band) := [\n  '
    text += ',\n  '.join(row for _,row in prices) + ']\n'
    text += f'''def testBand{label} (p : ℕ) := paid {shape} {lead} p (OddCoverPacked.slot benchmark{label} p) ((samples{label}[p]?).getD [])
end OddCoverTail26
'''
    (out/f'Samples{label}26.lean').write_text(text)
    for i in range(7):
        text = head.replace('Bands26',f'Samples{label}26')
        text += f'theorem pass{label}{i} : ∀ i : Fin 20, testBand{label} ({20*i}+i.val) = true := by decide +kernel\n'
        (out/f'Band{label}{i}x26.lean').write_text(text+'end OddCoverTail26\n')
