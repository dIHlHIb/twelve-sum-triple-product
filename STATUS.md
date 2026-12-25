# Partial Lean proof

## What the construction guarantees

| Claim in version 1.1.0 | Lean coverage |
|---|---|
| §§1–3, the twelve specified gates on weak inputs give three representable words, both pairs strongly adjacent and total error at most 36u³\|xy\| | **PROVED in full** in the mathematical sum-and-residual model, for every p ≥ 8, by `Twelve.construction`. Includes zero and implies the requested 64 bound. |
| §2 loss budget | **PROVED in part**. `discarded` bounds the difference from the six exact products by 30.34u³M. `coefficient36` includes the three omitted products and changes the reference to the exact product. The paper's intermediate table and strict margins are not all individual conclusions. |
| §3 renormalization | **PROVED in part**. `high_pair` and the internal `lastThree` prove the adjacency and word conclusions for exact residuals, even allowing 0.1u\|A\|. Sum preservation follows by cancellation in each pair. The network's fast-sum order conditions and the worked tie family are outside these statements. |
| §4 printed quick sum, its grid test and counterexample to order | **NOT covered**. `Binary.fast_error` requires magnitude order. |
| §5–6 paired probes | **PROVED in part**. `controls` proves format, strong adjacency of inputs and outputs, and the 36 bound on the eight encoded pairs at p = 53. Identifying the constants with [paired.txt](paired.txt) requires an external conversion. |
| §1 and §§5–7 optimality, for binary64 and for one schedule across precisions | **NOT covered**. No enumeration of circuits, proof of size 12 or depth 7 as minima, validation of rejection records, alternative discarded-error criteria, search counts, controls for the searches, or hardware tests in Lean. |

## Reading the definitions

Use one power-of-two unit for each input triple, fine enough for its smallest component. All operations after product formation use the product of those units. Arbitrary integer coefficients allow every finite exponent gap. This interpretation is mathematical. `Binary.rn_scale` verifies refinement by powers of two.

* In [Binary.lean](lean/Binary.lean), `lg` is floor log base two on positive magnitudes. `rn` takes the grid step 2^max(0,lg(|z|)+1−p). Smaller integers are exact. The remainder from floor division chooses the nearest multiple, rounding up on a tie precisely when the lower quotient is odd, also for negative arguments. A word is a fixed point. Strong means rn(a+b)=a. Weak requires b=0 when a=0 and otherwise |b|2^p ≤ 2^lg(|a|).
* [Upper.lean](lean/Upper.lean) assumes four weak inequalities. It does not require the six input integers to be words. [Bounds.lean](lean/Bounds.lean) derives the cross-product caps used in `adjacent`. A `Bound p M k z b` means 100|z| ≤ b M u^k, where M is the magnitude of the leading product.
* [Twelve.lean](lean/Twelve.lean) passes exact products in order 00, 01, 10, 02, 20, 11. The first three give a rounded value and an exact difference. The last three supply rounded values only. `S` always means (rounded sum, exact residual). The seven rows compute (C,D),E,G then (B,F),J then (A,b),K,L then c, (v,w), (X,r), (Y,Z). The local names for b,c are l,z. The total is exact addition. Multiplication by 2^(3p) clears u³. Both comparisons with rn are on consecutive output pairs.
* Counting gates, symmetry, conversion of real dyadics to units, strong implying weak and implementation of exact product residuals are separate mathematical steps. Neither a machine FMA nor an implementation of every two-output gate is verified. The control inputs use units 2^−212, outputs 2^−424.

## Check

Run `sh check.sh` in this directory with Python 3 and Lean 4.19.0 on PATH, or set `LEAN` to the executable. The script builds from source in temporary storage and checks the printed axiom lists. Only core and Std are used. The proofs use at most propext, Classical.choice and Quot.sound. No native_decide or Lean.ofReduceBool is used. The eight Booleans printed during evaluation are diagnostics. The separate theorem uses kernel reduction.
