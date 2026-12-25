# Twelve sums for a triple-word product

**Can the commutative product in SC ’25, Figure 6, be made smaller and shallower?** Yes. With its three symmetric pairs fixed, **12 sum gates are necessary and sufficient. At size 12 the minimum depth is 7.** This beats the 13 and 8 conjectured by Zhang and Aiken. The 12-gate order itself is not new. It was printed by Kouya, and it is the network of Figure 6 without its last gate. New here are the all-input proof that this order is correct and the two lower bounds. Size counts gates after the products have been formed. Depth counts dependent gates.

The optimum holds at binary64 precision and for one schedule required to work for every binary precision `p ≥ 8`. The proof and the complete 12-gate schedule are in [the paper](paper.pdf), with [LaTeX source](paper.tex).

## Reproduce the result

From this directory, run

```sh
python3 -B check.py
```

Use Python 3.13 or later with ordinary binary64 floats, round-to-nearest with ties to even, and assertions enabled. Only the standard library is needed. There are no downloads, compilation steps, external solvers or precomputed rejection tables. A complete run takes a few seconds. It prints `PASS` after the following checks.

| Probe rows | Maximum size | Maximum depth | Distinct states expanded | Result in the relaxed search |
|---|---:|---:|---:|---|
| 1–3 | 11 | 11 | 916 | No solution |
| 1–8 | 12 | 6 | 8,885 | No solution |
| 1–8 | 12 | 7 | 184 | Solution found, positive control |

The last count depends on traversal order. The universal upper bound is proved in Sections 2–3. Passing a finite set of probes alone would not establish it.

* [arithmetic.py](arithmetic.py) checks rational bounds, exact dyadic rounding and the order of operations. It tests 220 cases at each of 8, 11, 24, 53 and 113 bits. Cases include zeros, opposite signs, cancellations, wide exponent gaps and ties that move the leading word. At 53 bits it compares intermediate results with hardware-format operations, including fused multiply-add, in the general and quick variants.
* [inputs.txt](inputs.txt) contains the first three probes. [depth.txt](depth.txt) adds five. Each row gives two actual triples in hexadecimal binary64. [check.py](check.py) verifies the product expansion and all six columns from the three pairings, including unused residuals.
* [lower.py](lower.py) enumerates all relevant states from the factors using scaled integers. It compares the scalar transitions with binary64 arithmetic. The proof depends on the search code and exact integer operations. The arithmetic tests help detect transcription errors.

## What the result covers

Write `u = 2^(-p)`. Take the rounded products with index sum at most two and the exact product residuals with index sum at most one. Pair the transposed cross products, their residuals and the transposed outer products before using any of those six wires elsewhere. Gates consume two live wires and return the rounded sum with or without the exact residual. Wires cannot be copied. The transposed pairs ensure commutativity.

The target is absolute error at most `64 u³ |xy|` with consecutive words separated by at least the half-ulp condition `|b| ≤ ulp(a)/2` for each adjacent pair `(a,b)`. The proof allows these weak inputs and gives the stronger `RN(a+b) = a` on both output pairs, with error at most `36 u³ |xy|`. The lower bounds allow twice the target error on strongly adjacent inputs. They hold even when each probe may separately select and order any three remaining wires. The wiring up to that selection is common to all probes.

## Prior work and credit

* [SC ’25, §4.2 and Fig. 6](https://doi.org/10.1145/3712285.3759876), by David K. Zhang and Alex Aiken, gives the conjecture, the product words and the symmetry layer. The first twelve gates of its Figure 6 are exactly our schedule. The thirteenth, a quick sum on the leading output pair, discards nothing, so an error bound for the twelve gates is already part of their machine-checked claim. We add a written proof for all inputs, show that the thirteenth gate is not needed for adjacent outputs, and prove the lower bounds.
* **Tomonori Kouya already printed the 12-gate order** in [Algorithm 12, v1](https://arxiv.org/pdf/2603.14926v1#page=7) and [v2](https://arxiv.org/pdf/2603.14926v2#page=7). The paper credits the branch-free approach to the SC work, counts scalar operations and reports SIMD application benchmarks. It does not give these lower bounds or an all-input proof of the shorter order. We count seven layers from its dependencies. No priority is claimed for the wiring.
* We use general TwoSum in layer five, as Figure 6 does. Section 4 shows that Kouya’s literal quick operations satisfy a known grid condition of [Yang, Lyu, He, Lu, Qi and Li, Lemma 3.1](https://arxiv.org/pdf/2404.05948#page=4), also in a [2026 note by Yang, Lemma 2.1](https://arxiv.org/pdf/2611.35409#page=2), despite a possible reversal of exponent order. The last high-pair sum in MultiFloats.jl v3.3.2, line 41 of `mfmul.jl`, leaves the three numerical outputs unchanged and can be omitted.
* [Kouya’s later FMA study](https://arxiv.org/abs/2607.11391) verifies a different operation with an additional input and an anchor-relative bound.

## Limits

The proof assumes unbounded exponents. On hardware every required operation, including all intermediate operations in the error-free transformations, must agree with that model. A normal leading product alone is insufficient. The checker includes a product whose exact residual lies below the binary64 subnormal range. Signed zeros are identified. Special values are excluded.

There is no claim of minimum depth with more gates, of a separate lower bound at every other fixed precision, of optimality with copying or other ways to enforce commutativity, or of measured speedup.

## Authorship and review

dIHlHIb is the sole author. AI was used heavily for the proofs, programs and writing. There were exactly two independent AI reviews, each of which re-derived the proofs. The first also revised the text. The second also corrected credits and references. There has been no human or journal review. Code and probe data are under MIT. Text is under CC BY 4.0. See [LICENSE](LICENSE).
