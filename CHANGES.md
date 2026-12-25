# Changes

## 1.1.0

* Prove that seven layers are necessary **at every allowed gate count**
  in the fixed-pair model at binary64 precision. This settles the
  minimum depth for one schedule covering every precision `p ≥ 8` as well.
  Version 1.0.0 excluded six layers only through size twelve.
* Add [eight probe pairs](paired.txt). Relative to the concatenation of
  [inputs.txt](inputs.txt) and [depth.txt](depth.txt), only the third
  field (`x2`) of rows 5, 6 and 7 changes. Both the residual pair and
  the outer pair now sum exactly on all rows. The checker recomputes
  the changed full products.
* Add a [compressed rejection certificate](paired.json.gz) and a
  [bottom-up verifier](certificate.py) for its 86,616 records. A second
  [whole-layer search](layers.py) uses only the factors, keeps surplus
  residuals and checks a depth-seven positive control.
* Retain the size proof, schedule, arithmetic checks, original probes
  and bounded searches. Extend `python3 -B check.py` to run both new
  checks and compare the calculations on the new probes.
* Revise the paper and README, document the certificate format and
  use Latin Modern fonts in the paper.

## 1.0.0

Established minimum size twelve, depth seven at that size and an
all-input correctness proof of the seven-layer order with the
specified first pairs.
