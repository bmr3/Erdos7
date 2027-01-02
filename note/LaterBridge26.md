# Later invoices and rank premises

## What the integer bridge proves

`Billing26` proves a bijection from the actual `Profile15` to the 39
continuation indices. For every profile, knob, Boolean and hinge index,
`later_rate` proves equality of the rounded coefficient in `Knobs26` with
`rates16`. The lemma `invoice_eq` converts a sum indexed by those profiles,
using the order of addition and truncated subtraction of `Invoice16.billN`,
to `OddCoverLater25.withMark`. Its `Fits` hypothesis compares active cells
only through load 140. The proof covers both values of the optional mark.
In particular the high discount can be taken inside the high charge or
after the total, since it never exceeds that high charge.

`LaterWeights26` expands the low and high prices as sums over three knobs
and sixteen hinge indices, and proves the continuation formula with
`rates16`, multiplying each hinge by the weight before summing. The result
`expanded_fits` supplies the hypothesis of the invoice lemma for the exact
reserve inputs described by `SourceRates26`. Finally `LaterBills26` applies
the identity to `middle26`, `main26` and `secondary26`, including the
selected mark in the last family.

To reproduce, retain the output of the later checker in its own directory,
and run `bash checks/billing26.sh "$initial" "$totals" "$later"` after
`checks/integration26.sh "$initial"`. The script also compiles
the three secondary lookup modules, `Pairing26` and `ChargesAt26`.

## Which source pays each bill

The table of 1,900 ordinary reserve keys is strictly increasing. The keys
match the vector in order. `Pairing26.paired` therefore identifies the
reserve for every triple in the zip, independently of the third field.
`Pairing26.middle` uses `midEntry a.info.key` directly for all 209 inputs.
For the ten keys having a separate bound on tariff 134, its hypothesis
omits the corresponding component. For the other keys the full spatial
test remains.

`OddCoverBridge26.secondary_by_key` uses a specified terminal source, its
unique certificate and a column number. It recovers the vector using
`entryAt18`, identifies the first mark and resolves the second mark from
the arity, including the hidden case. `LeafKey26` includes the isolated
definition of `entryAt18`. A full-tree build must use the historical
definition only once.

## Relation to the earlier proof

The component inequalities in `Stage26.LaterTests` still have to be proved
on their domains, including the high charge at selected marks. The full
historical development must also align the original site, cell weights,
field encodings, vertex, scores, and tail with the isolated integer
definitions. The reserve key and order checks do not discharge these
pointwise equalities.

## Which rank theorem applies

`OddCoverClosure21.Later21.middle` requests `Corner.Remaining21`.
Its `Corner.bill` uses the boundary estimate and a high estimate.
`MiddleCornerProof21.bound` and `sufficient` pass from that stronger
estimate to lower bills. A bound on the exact invoice alone does not
reverse these theorems. The route through `rank_ten23` therefore still
needs the corner inequalities with their own boundary and high estimates
or a separate proof that those estimates fit the available slack.

For exact invoices there is another pre-existing route. Prove
`DirectCap18` for the specified middle and ordinary rows and
`ColumnCaps18` for the original secondary columns. Apply
`grouped_iff_columns18.mpr` for the secondary component and form
`Later18`. Then `OddCoverDirect20.later_iff.mpr` yields `Later20`.
For an actual proof `hi : Initial23`, the initial half of
`OddCoverClosure20.rank_ten20` is
`OddCoverClosure21.initial_sound (OddCoverClosure23.initial21 hi)`.
Both routes still require the source identities and geometric estimates
described above. This note does not assert either rank theorem without
its hypotheses.
