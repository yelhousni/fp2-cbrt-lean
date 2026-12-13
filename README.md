# fp2-cbrt in Lean 4

Lean 4 formalization of [*Fast cube roots in Fp² via the algebraic torus*](https://ia.cr/2026/392) (CANS 2026). The paper reduces cube-root extraction in a quadratic extension to a single exponentiation in the base-field and a Lucas ladder on the norm-one torus.

## What is proved?

Let `K` be a finite field of order `q`, and let `E = K[u]/(u² + c)` with `−c` nonsquare. The [output contract `RootSpec`](Fp2Cbrt/Reduction.lean) says that for every input `x`, returning `some z` implies `z³ = x`, and every cube has a successful return. Thus `none` means **no root exists**, not just that a candidate failed verification. Zero is included; the contract does not prescribe which root is returned.

| Paper result | Lean theorem and scope |
| --- | --- |
| **Algorithm 1** | [`algorithm1_spec`](Fp2Cbrt/PaperAlgorithm.lean) proves the executable algorithm correct for `q ≡ 4, 7 (mod 9)` and `q ≡ 10, 19 (mod 27)`. The base-field root is proved correct, not assumed. Only the latter two classes require a precomputed primitive ninth root; [its existence is proved](Fp2Cbrt/NinthRoot.lean). |
| **§6.2: the valuation-one case** | [`singleTraceCbrt_spec`](Fp2Cbrt/SingleTrace.lean) proves correction-free extraction when `q + 1 = 3μ` and `gcd(3, μ) = 1`. The algorithm uses the unique base-field root and recovers both coordinates from one Lucas trace. |
| **§6.3: higher torus valuation** | [`sylowCorrect_complete`](Fp2Cbrt/SylowLoop.lean) proves Algorithm 2's correction loop. [`sylowCbrt_spec`](Fp2Cbrt/HigherValuation.lean) proves the full-element extraction route for `q + 1 = 3^v μ`, `v ≥ 2`, `gcd(3, μ) = 1`, using a certified norm-one generator of order `3^v`. This does not certify recovery of a chosen element from its trace alone. |

These are functional-correctness theorems about the Lean algorithms. They do not establish equivalence to the [Go implementation](https://github.com/yelhousni/fp2-cbrt), constant-time behavior, operation counts, or benchmark timings.

## Reading the proof against the paper

Start with [`algorithm1` and `algorithm1_spec`](Fp2Cbrt/PaperAlgorithm.lean). Read the function body alongside Algorithm 1 to see which computation the theorem covers. Then follow the step of interest:

- **Norm root and auxiliary inverses:** [`PaperBase.lean`](Fp2Cbrt/PaperBase.lean) selects the paper’s four [exponent recipes](Fp2Cbrt/BaseField.lean). In the adjusted cases, [`verifyAndAdjust_complete`](Fp2Cbrt/Adjust.lean) proves that if `m₀⁹ = n³`, one of `m₀`, `m₀ζ`, or `m₀ζ²` cubes to `n`.
- **Torus powering and recovery:** [`lucasPair_trace` and `fastGamma_eq_pow`](Fp2Cbrt/Lucas.lean) connect the binary ladder and adjacent-coordinate recovery to direct exponentiation on the torus.
- **§6.2:** [`valuationOne_isCube_iff`](Fp2Cbrt/ValuationOne.lean) characterizes nonzero cubes via their torus projection. [`traceRecover_eq`](Fp2Cbrt/TraceRecovery.lean) proves the single-trace coordinate formula used on the non-axis branch.
- **§6.3:** [`SylowSetup.lean`](Fp2Cbrt/SylowSetup.lean) supplies generator existence and the initial error bound. [`SylowStep.lean`](Fp2Cbrt/SylowStep.lean) proves that the selected correction factor lowers the error order. [`torus_fixed_exponent_iff`](Fp2Cbrt/Obstruction.lean) explains why a fixed torus exponent alone cannot cover this case.

## Reproduce the checks

Install [Lean via elan](https://lean-lang.org/install/). From the repository root, Lake uses the pinned Lean and mathlib versions (`v4.36.0`):

```sh
lake exe cache get
lake build
```

Run the executable cross-checks separately:

```sh
lake env lean examples/Algorithm1.lean
lake env lean examples/Classes.lean
lake env lean examples/Sylow.lean
```

[`Algorithm1.lean`](examples/Algorithm1.lean) compares every input against exhaustive cubing for `q = 7, 13, 19, 37` and exercises both nontrivial adjustment factors. [`Classes.lean`](examples/Classes.lean) includes the §6.2 cases `q = 5, 11`. These examples check concrete executions; the theorems above are uniform over all fields satisfying their hypotheses.

[`Sylow.lean`](examples/Sylow.lean) checks every input for `q = 17, 53` at valuations two and three, including inputs that need two iterations of Algorithm 2.
