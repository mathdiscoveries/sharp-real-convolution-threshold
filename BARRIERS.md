# Formalization status

**All eight compared statements are proved.** The proved library has no
external hypotheses or proof placeholders. Its declarations use only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

| Compared name | Status | Proof |
|---|---|---|
| `real_impulse_limit` | Proved | `Main.lean`, with the identification of the threshold and the constant in `Constants.lean` |
| `strict_win_iff` | Proved | `Gain.lean` |
| `thresholds_finite` | Proved | `Finite.lean` |
| `sharp_thresholds` | Proved | `Main.lean`, with the numerical bounds in `Gap.lean`, `Symmetric.lean` and `Tau.lean` |
| `threshold_ratio` | Proved | `Main.lean`, from `ratio_of_limits` in `Squeeze.lean` |
| `gain_limits` | Proved | `Main.lean`, from the real estimates in `RealLower.lean` and `RealUpper.lean` and the ternary limit in `TernaryUpper.lean` |
| `density_reduction` | Proved | `Reduction.lean` |
| `bounded_density_maximum` | Proved | `Reduction.lean` |

## Outside the formal statements

* The source gives no global maximizer for unbounded multiplicities. It makes no
  claim about strict wins at every finite gap when the limiting count per gap is
  critical. The Lean statements make no such claims either.
* The rational calculations in `sources/verify.py` are separate from the Lean
  library. The numerical bounds and the supplementary finite optima have their
  own Lean proofs.
