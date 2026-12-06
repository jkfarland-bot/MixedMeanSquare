module

public import MixedMeanSquare

public section

/-!
# Proved solution

Every statement of `MixedMeanSquare/Challenge.lean` is proved, with the same name and type, in the development
`MixedMeanSquare/` that this module imports: `Local.lean` (the local factor), `Euler.lean` (the Euler products),
`Shape.lean` (the bounds and the limit of the correlation factor), `Values.lean` (the constants), `Characters.lean`
(orthogonality over the odd characters), and, for the mean value `tendsto_mixedMean`: `Tail.lean` (the value at `s = 1`
as a limit of partial sums, with an explicit error), `Model.lean` (the finite model `D_k(Y)` and its limit `C_k`),
`Moments.lean` (second moments and the counting bound), `Finite.lean` (the twisted character and the exactness of the
finite model) and `Main.lean` (the error bound at each prime and the limit). The definitions are those of
`MixedMeanSquare/Defs.lean`, compared by Comparator with the copies in `MixedMeanSquare/Challenge.lean` through the
theorems listed in comparator.json whose statements use them.
-/
