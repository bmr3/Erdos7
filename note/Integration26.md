# Restoring the historical initial jobs

The two inputs of `OddCoverBridge26.initial_jobs` are `InitialBills` for the
full common maximum and `SplitOrigins` for the original unmasked independent
bills. Its conclusions are the two actual job domains evaluated with the
continuation curve of `Curves18` and the infimum of `FinalSum21`.
The table used in this statement assigns the original spatial factor times
the continuation curve. Its value on inactive cells is irrelevant.

## Checked steps

* `Profile26` identifies all 39 profile slots via the original light and
  residual encodings. It proves tag injectivity and equality of the two
  ledgers at each of the 140 vertex positions. The bit masks used by the
  two implementations are compared after extracting each digit.
* `Normalizer26` constructs a symmetry for each individual evaluation of
  `OddCoverCols20.normalize`. It moves the row, column and block, preserves
  the masses and active cells, and fixes an already normalized point.
* `Select26` decodes a 26-bit record and proves membership in the original
  `selected20` stream. For 5,661 pairs of independent entries, the checker
  compares both branch masks with the proposed positions. The positions
  comprise 3,999 occurrences before duplication by branch. Each supplied
  witness is checked by kernel reduction against the original packed stream,
  including the normalized point, the address and the profile tag. The
  implication used is from a nonzero mask digit to selection.
* `Core26` takes the minimum over **all** points in the normalization
  fiber. For a nonselected target, no preimage can have a nonzero mask.
  Both independent branches therefore use their own original split bounds.
  This step does not assume a bound on an independent maximum on a selected
  point or equality of the allowances throughout an orbit.
* `Cuts26` compares the actual four slices of `Cache17` against the sums over
  12 by 9 layers. It proves independence of the dropped coordinates. A
  retained subset only lowers the maximum in an independent layer, and
  the integer ceiling preserves this inequality. `InitialJobs26` instantiates
  the subset with `kept` and `retain20`, and obtains the common plan directly
  from membership in `OddCoverBits20.jobs`.
* `PriceCheck26` rechecks the original `Price21` proof against the original
  book, offsets and rounding formulas. `initial_scaled` is in the
  namespace `OddCoverBridge26`. It accepts the equality of active cell
  functions in the form proved by `Curves18.scaled_eq`.

## Reproduction

With Lean 4.28.0 and the project's Mathlib on an absolute `LEAN_PATH`, first
build the initial modules using `checks/initial25.sh` and keep its output
directory. Then run `bash checks/integration26.sh "$initial"` on that same
directory. An optional second argument selects a separate empty output
directory. Generated definitions are extracted from the historical source
files. The independent route suggestions and the generated definitions are
covered by `certificates/Integration26.sha256`. The source of
`PriceCheck26` differs from `Price21` only in its import.

## Full historical build still required

The isolated build shares extracted source bodies with the historical tree.
It does not import `Closure23`. Do not combine independently compiled copies
of these definitions in one Lean environment.

The separate command
`bash checks/rank_native26.sh "$historical" "$initial" "$emptyNativeDirectory"`
stages a fresh build using the historical modules for every shared name.
It needs the compiled closure of `Closure23`, `PriceTag21` and `Price21`
in the first directory. Use the one-directory option of the integration
script to prepare the second directory. The native template attempts the
specialization to `weighted` via `scaled_eq`, the conversion from
`Separate` to `Columns` via `columns_iff`, and the application of
`rank_ten23` to a supplied `Later21`.

Only staging of the native sources has been tested. The native theorem
has not been checked against the complete historical build. Even after
that build, the native statement has explicit hypotheses `InitialBills`,
`SplitOrigins`, `Later21` and the cover. No unconditional rank bound is
claimed by this integration check.
