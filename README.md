# Twelve sums for a triple-word product

**Can extra sum gates shorten the product to six layers?** No. With
three prescribed first pairs and no copying, **the minimum depth is
seven, with no size limit**. The minimum size is twelve. One network
attains both minima.
These statements hold at binary64 precision and for a single schedule
required to work at every binary precision `p ≥ 8`.

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Changes](CHANGES.md)

## Prior work and the new result

[David K. Zhang and Alex Aiken, SC ’25, §4.2 and Fig. 6](https://theory.stanford.edu/~aiken/publications/papers/sc25.pdf#page=7)
give the nine product wires, impose the symmetry layer in their search,
and conjecture optimality of a 13-gate network of depth eight.
[Zhang’s dissertation, §§5.3 and 7.2](https://theory.stanford.edu/~aiken/publications/theses/zhang.pdf)
discusses the search and the need for lower bounds.

[Tomonori Kouya, Algorithm 12, v1](https://arxiv.org/pdf/2603.14926v1#page=7)
and [v2](https://arxiv.org/pdf/2603.14926v2#page=7) already give
the twelve-gate order. These are the dependencies of Figure 6 without
its last high-pair sum. We use general TwoSum in layer five as in
Figure 6. The last gate preserves the total, so the Figure 6 bound
of `64 u³ |xy|` on the magnitude of the sum of discarded terms also
holds for the first twelve gates. Our total error includes product formation.

Version 1.0.0 gave a written all-input proof, showed that both output pairs already
satisfy strong adjacency, proved minimum size and excluded depth six at
size twelve.

**Version 1.1.0 removes the size restriction.** In this model every circuit
of depth at most six fails on at least one of [eight pairs of binary64
triples](paired.txt), even with weak output adjacency and twice the
target error allowance. Both a rejection certificate and an independent
search establish the exclusion. Neither limits the number of sum gates.

## Model

Use binary nearest-even rounding RN with unbounded exponents and
`u = 2^(-p)`. Write `x = x0+x1+x2` and `y = y0+y1+y2` as real sums.
Take `pij = RN(xi yj)` for `i+j ≤ 2` and the exact residuals
`eij = xi yj − pij` for `i+j ≤ 1`. A gate consumes two wires, returning
the rounded sum alone or together with its exact residual. There is
no copying, free deletion or branching. Return three wires.

Each pair `(p01,p10)`, `(e01,e10)`, `(p02,p20)` must meet before either
member is used elsewhere. This ensures commutativity. Disjoint gates
on `p00,e00,p11` may run in the same layer. Size counts gates after
product formation. Depth counts gates on a longest dependency path.

The target is `|X+Y+Z − xy| ≤ 64 u³ |xy|`. Test both consecutive pairs
of a triple. Weak adjacency means `2|b| ≤ ulp(a)`, with `ulp(0) = 0`.
Strong adjacency means `RN(a+b) = a`. Either may be chosen independently
for inputs and outputs. The construction takes weak inputs to strong
outputs with coefficient 36. Both lower bounds use strong inputs
and allow weak outputs with coefficient 128.

## Reproduce in one command

Run from this directory with Python 3.13 or newer, the standard library,
assertions enabled and ordinary nearest-even binary64 floats.

```sh
python3 -B check.py
```

A successful run ends in `PASS`. No downloads, solver or compilation are
needed. The checks take seconds. The proof for all inputs is in §§2–4
of the paper. The finite searches establish lower bounds.

| Check | Size limit | Depth limit | Joint states | Feasible on the relaxation |
|---|---:|---:|---:|:---:|
| Original rows 1–3 | 11 | 11 | 916 | No |
| Original rows 1–8 | 12 | 6 | 8,885 | No |
| Original control | 12 | 7 | 184 | Yes |
| Paired rows 1–8 | None | 6 | 3,212 | No |
| Paired control | None | 7 | 2,812 | Yes |

The first three counts are expansions after pruning in [lower.py](lower.py).
The last two count distinct joint states visited at layer boundaries,
including rejections by individual rows, in [layers.py](layers.py).
Positive controls stop at the first success. Their counts depend on
traversal order.

* [arithmetic.py](arithmetic.py) checks constants and 220 cases at each
  of 8, 11, 24, 53 and 113 bits, including ties and cancellations.
  At 53 bits it compares exact traces to native operations and FMA.
* [inputs.txt](inputs.txt) and [depth.txt](depth.txt) hold the original
  three and five rows. [paired.txt](paired.txt) changes only `x2` on
  rows 5–7. Each line lists `x0 x1 x2 y0 y1 y2` in hexadecimal.
  [check.py](check.py) compares the new targets and paired wires
  across three implementations.
* [layers.py](layers.py) needs just [paired.txt](paired.txt).
  It keeps every residual, enumerates disjoint sets of gates and lets
  each row choose its own three outputs, including zero padding.
  Run `python3 -B layers.py` for this independent check alone.
* [certificate.py](certificate.py) uses rational arithmetic and checks
  every premise in increasing proof order. It can run separately with
  `python3 -B certificate.py`.

## Reading the certificate

[paired.json.gz](paired.json.gz) decompresses to JSON `[numbers, records]`.
The 481 numbers are decimal integer strings in units of `2^(-424)`.
Each record has the form `[rows, layers, free, locked, rule]`. Each
wire column contains one zero-based number index per active row.
Layers include the unfinished current layer. A waiting wire or a new
result is locked until the next layer.

Rule `-1` expands the first free occurrence, or checks the layer boundary
when fewer than two are free. Any other rule names a zero-based row
whose projection already fails. The verifier checks **86,616 records**
comprising 75,541 single-row expansions, 2,979 joint expansions and
8,096 projections. All eight initial residual choices reduce to two
proved roots. The paper explains why zero erasure, waiting and the
omitted redundant transitions preserve the exclusion.

## Limits

These are gate counts for the specified fixed pairings. Other ways of
enforcing commutativity, copying, different product expansions and new
gate types are outside the proof. There is no separate lower bound here
at each other fixed precision, or claim about running time on hardware.
The lower bounds rely on the checking programs and exact arithmetic.

Signed zeros are identified and special values excluded. Every operation
on hardware, including internal error-free transformations, must agree
with the unbounded model. A normal leading product can still have an
unrepresentable residual. The arithmetic tests include an example.

## Further credit and review

The grid condition for the printed quick sum is due to
[Yang et al., Lemma 3.1](https://arxiv.org/pdf/2404.05948#page=4)
and appears in [Yang, Lemma 2.1](https://arxiv.org/pdf/2611.35409#page=2).
Section 4 verifies it here. The last high-pair sum in
[MultiFloats.jl v3.3.2](https://github.com/dzhang314/MultiFloats.jl/blob/v3.3.2/src/mfmul.jl#L23-L42)
leaves the values unchanged in this model. [Kouya’s FMA work](https://arxiv.org/abs/2607.11391)
studies an operation with an additional input.

dIHlHIb is the sole author. The proofs, programs and text were produced
with heavy use of AI systems. An independent AI reviewer re-derived
the new depth proof. Independent AI reviews of version 1.0.0 re-derived
the earlier proofs. No human expert or journal has reviewed them.
Code and data are under MIT, text under CC BY 4.0. See [LICENSE](LICENSE).

## Partial Lean proof

For every binary precision p ≥ 8, Lean proves that the stated twelve
gates take weakly adjacent triples to three format words with both pairs
strongly adjacent and total error at most 36u³|xy|. Two-output sums
return exact residuals in this model. Lean also checks the construction
on the eight encoded paired inputs at p = 53.

Neither minimum is proved in Lean. The exclusions still rely on the
paper and checking programs. The proof does not verify the quick-sum
implementations or hardware behavior.

Run `sh check.sh` from this directory with Python 3 and Lean 4.19.0 on PATH
or set `LEAN` to its executable. See [STATUS.md](STATUS.md) for the
theorem statements, assumptions, limits and trust requirements.
