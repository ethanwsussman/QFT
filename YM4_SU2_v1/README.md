# Yang--Mills_4 with gauge group SU(2) [v1]

The main theorem is stated in [Challenge.lean](Challenge.lean). The [proof](Solution/WilsonSubsequence.lean) relies on [YangMills/](YangMills/), which contains the bulk of the work.


The project pins Lean 4.37.0 and Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.

## Build

Install Elan, then run the following from this directory. 

```sh
lake exe cache get
lake build YangMills Solution Challenge
lake env lean --stdin <<'LEAN'
import Solution.WilsonSubsequence
#print axioms YangMills.wilson_subsequence
LEAN
```

This repository also contains the necessary materials to run comparator.


## AI disclosure

See the README in the root.
