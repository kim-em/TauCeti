/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import scripts.DocRoles

set_option doc.verso true

/-!
# Classification of Weierstrass formal group heights at every prime

Let $`W` be a Weierstrass curve over a field $`K` of characteristic $`p`, and let
$`\hat{E} = \operatorname{formalGroup}(W)` be its formal group law. Building on the elliptic height
stratification in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular`
and the multiplication-series order bounds in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Order`, this file classifies the height
of {forward_lean}`Ê` for every Weierstrass curve, smooth or singular:

* In prime characteristic $`p`, if $`W` is elliptic ($`\Delta \ne 0`), then {forward_lean}`Ê` has
  height $`1` or $`2`: height $`1` exactly when $`W` is ordinary (equivalently, the Hasse invariant
  $`\operatorname{coeff}(p - 1, \omega)` is nonzero), and height $`2` exactly when $`W` is
  supersingular (equivalently, the Hasse invariant vanishes).
* If $`W` is nodal ($`\Delta = 0` and $`c_4 \ne 0`), then in prime characteristic $`p`,
  {forward_lean}`Ê` has height $`1` and nonzero Hasse invariant.
* If $`W` is cuspidal ($`\Delta = 0` and $`c_4 = 0`), then {forward_lean}`Ê` has height $`\top`
  whenever $`(p : K) = 0`.
* At $`p = 0` (in characteristic zero), $`[0]_{\hat{E}} = 0`, so every Weierstrass curve has height
  $`\top`.

In any characteristic $`p` (prime or zero), {forward_lean}`Ê` has height $`1`, $`2`, or $`\top`, and
{forward_lean}`Ê` has height $`2` iff $`\Delta \ne 0 \land \operatorname{coeff}(p - 1, \omega) = 0`
(at $`p = 0`, neither side holds). In prime characteristic $`p`, {forward_lean}`Ê` has height at
most $`2` iff $`c_4 \ne 0 \lor \Delta \ne 0` (smooth or nodal), and infinite height iff
$`\Delta = 0 \land c_4 = 0`; more generally, for any $`p \ne 0` over any field $`K`,
$`\operatorname{height}(p, \hat{E}) = \top \iff (p : K) = 0 \land \Delta = 0 \land c_4 = 0`. For any
$`p \ne 0` over any field, a smooth or nodal curve has finite $`p`-height.

## Strategy

For an elliptic curve $`W`, the ordinary and supersingular strata are characterized by height $`1`
and $`2` in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular`, via
the inseparable degree of $`[p]` and the coefficient $`\operatorname{coeff}(p - 1, \omega)` of the
invariant differential.

For a nodal curve ($`\Delta = 0` and $`c_4 \ne 0`) in prime characteristic $`p`, the order bound
{name}`WeierstrassCurve.order_nsmulSeries_formalGroup_le_of_Δ_eq_zero_of_c₄_ne_zero` forces
$`\operatorname{ord}([p]_{\hat{E}}) \le p`, which together with
{name}`FormalGroup.exists_order_nsmulSeries_eq_pow` gives height $`1`. For a cuspidal curve
($`\Delta = 0` and $`c_4 = 0`) with $`(p : K) = 0`,
{name}`WeierstrassCurve.nsmulSeries_formalGroup_eq_zero_of_Δ_eq_zero_of_c₄_eq_zero` gives
$`[p]_{\hat{E}} = 0` and hence height $`\top`.

## Main results

* {forward}`WeierstrassCurve.height_formalGroup_ne_top_of_c₄_ne_zero_or_Δ_ne_zero`: for any
  $`p \ne 0` over any field, a smooth or nodal Weierstrass curve has finite formal-group height.
* {forward}`WeierstrassCurve.height_formalGroup_eq_one_of_Δ_eq_zero_of_c₄_ne_zero`: nodal cubics in
  prime characteristic $`p` have height $`1`.
* {forward}`WeierstrassCurve.height_formalGroup_eq_top_of_Δ_eq_zero_of_c₄_eq_zero` and
  {forward}`WeierstrassCurve.height_formalGroup_eq_top_iff`: whenever $`(p : K) = 0`, cuspidal
  cubics have height $`\top`, and for $`p \ne 0` over any field $`K`, infinite height characterizes
  $`(p : K) = 0 \land \Delta = 0 \land c_4 = 0`.
* {forward}`WeierstrassCurve.height_formalGroup_eq_one_iff_c₄_ne_zero_of_Δ_eq_zero` and
  {forward}`WeierstrassCurve.coeff_invariantDifferential_formalGroup_ne_zero_iff_c₄_ne_zero_of_Δ_eq_zero`:
  for a singular Weierstrass curve in prime characteristic $`p`, height $`1`, nonzero Hasse
  invariant, and $`c_4 \ne 0` coincide.
* {forward}`WeierstrassCurve.height_formalGroup_eq_two_iff` and
  {forward}`WeierstrassCurve.height_formalGroup_le_two_iff`: exact characterizations of height $`2`
  (in prime or zero characteristic) and height at most $`2` (in prime characteristic) for arbitrary
  Weierstrass curves over a field.
* {forward}`WeierstrassCurve.height_formalGroup_eq_one_or_eq_two_or_eq_top`: trichotomy
  $`(1, 2, \top)` in any characteristic $`p` (where at $`p = 0` every curve has height $`\top`).

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.1, IV.7 and V.3.1.
-/

public section

namespace WeierstrassCurve

section Singular

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

/-- Over any field and for any $`p \ne 0`, a smooth or nodal Weierstrass curve
($`c_4 \ne 0 \lor \Delta \ne 0`) has finite formal-group height. -/
theorem height_formalGroup_ne_top_of_c₄_ne_zero_or_Δ_ne_zero {p : ℕ} (hp : p ≠ 0)
    (h : W.c₄ ≠ 0 ∨ W.Δ ≠ 0) : (formalGroup W).height p ≠ ⊤ := by
  rw [ne_eq, FormalGroup.height_eq_top_iff]
  intro h0
  have hord := W.order_nsmulSeries_formalGroup_le_sq hp h
  simp [h0] at hord

/-- *A cuspidal Weierstrass curve has infinite formal-group height* whenever $`(p : K) = 0`: if
$`\Delta = 0`, $`c_4 = 0`, and $`(p : K) = 0`, then the formal group of {lean}`W` has height
$`\top`. -/
theorem height_formalGroup_eq_top_of_Δ_eq_zero_of_c₄_eq_zero {p : ℕ}
    (hΔ : W.Δ = 0) (hc₄ : W.c₄ = 0) (hp : (p : K) = 0) : (formalGroup W).height p = ⊤ :=
  ((formalGroup W).height_eq_top_iff).mpr
    (W.nsmulSeries_formalGroup_eq_zero_of_Δ_eq_zero_of_c₄_eq_zero hΔ hc₄ hp)

/-- *Characterization of infinite formal-group height.* Over any field {lean}`K` and for any
$`p \ne 0`, the formal group of a Weierstrass curve has height $`\top` if and only if $`(p : K) = 0`
and the curve is cuspidal ($`\Delta = 0 \land c_4 = 0`). -/
theorem height_formalGroup_eq_top_iff {p : ℕ} (hp : p ≠ 0) :
    (formalGroup W).height p = ⊤ ↔ (p : K) = 0 ∧ W.Δ = 0 ∧ W.c₄ = 0 := by
  refine ⟨fun htop ↦ ?_, fun ⟨hpK, hΔ, hc₄⟩ ↦
    W.height_formalGroup_eq_top_of_Δ_eq_zero_of_c₄_eq_zero hΔ hc₄ hpK⟩
  have h0 : (formalGroup W).nsmulSeries p = 0 := (formalGroup W).height_eq_top_iff.mp htop
  have hpK : (p : K) = 0 := by
    simpa [FormalGroup.coeff_one_nsmulSeries] using congrArg (PowerSeries.coeff 1) h0
  refine ⟨hpK, ?_⟩
  by_contra h
  rw [not_and_or, or_comm] at h
  exact W.height_formalGroup_ne_top_of_c₄_ne_zero_or_Δ_ne_zero hp h htop

variable {p : ℕ} [CharP K p]

/-- *A nodal Weierstrass curve has formal-group height $`1`.* Over a field of prime characteristic
{lean}`p`, if $`\Delta = 0` and $`c_4 \ne 0`, then the formal group of {lean}`W` has height $`1`. -/
theorem height_formalGroup_eq_one_of_Δ_eq_zero_of_c₄_ne_zero [hp : Fact p.Prime] (hΔ : W.Δ = 0)
    (hc₄ : W.c₄ ≠ 0) : (formalGroup W).height p = 1 := by
  have hle := W.order_nsmulSeries_formalGroup_le_of_Δ_eq_zero_of_c₄_ne_zero hp.out.ne_zero hΔ hc₄
  have h0 : (formalGroup W).nsmulSeries p ≠ 0 := fun h0 ↦ by simp [h0] at hle
  obtain ⟨h, hh0, hh⟩ :=
    (formalGroup W).exists_order_nsmulSeries_eq_pow hp.out (CharP.cast_eq_zero K p) h0
  rw [hh, Nat.cast_le] at hle
  have hh1 : h = 1 := le_antisymm
    ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp (by simpa using hle))
    (Nat.one_le_iff_ne_zero.mpr hh0)
  rw [← Nat.cast_one, FormalGroup.height_eq_natCast_iff, hh, hh1, pow_one]

/-- Over a field of prime characteristic {lean}`p`, a singular Weierstrass curve ($`\Delta = 0`) has
formal-group height $`1` exactly when $`c_4 \ne 0` (i.e., when the singularity is a node rather than
a cusp). -/
theorem height_formalGroup_eq_one_iff_c₄_ne_zero_of_Δ_eq_zero [Fact p.Prime] (hΔ : W.Δ = 0) :
    (formalGroup W).height p = 1 ↔ W.c₄ ≠ 0 := by
  refine ⟨fun h hc₄ ↦ ?_, W.height_formalGroup_eq_one_of_Δ_eq_zero_of_c₄_ne_zero hΔ⟩
  rw [W.height_formalGroup_eq_top_of_Δ_eq_zero_of_c₄_eq_zero hΔ hc₄ (CharP.cast_eq_zero K p)] at h
  exact ENat.top_ne_one h

/-- Over a field of prime characteristic {lean}`p`, the Hasse invariant of a singular Weierstrass
curve ($`\Delta = 0`) is nonzero exactly when $`c_4 \ne 0`. -/
theorem coeff_invariantDifferential_formalGroup_ne_zero_iff_c₄_ne_zero_of_Δ_eq_zero [Fact p.Prime]
    (hΔ : W.Δ = 0) :
    PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential ≠ 0 ↔ W.c₄ ≠ 0 := by
  rw [← W.height_formalGroup_eq_one_iff, W.height_formalGroup_eq_one_iff_c₄_ne_zero_of_Δ_eq_zero hΔ]

/-- *Smooth or nodal Weierstrass curves have formal-group height $`1` or $`2`.* Over a field of
prime characteristic {lean}`p`, whenever $`c_4 \ne 0 \lor \Delta \ne 0`, the formal group of
{lean}`W` has height $`1` or $`2`.
-/
theorem height_formalGroup_eq_one_or_eq_two_of_c₄_ne_zero_or_Δ_ne_zero [Fact p.Prime]
    (h : W.c₄ ≠ 0 ∨ W.Δ ≠ 0) :
    (formalGroup W).height p = 1 ∨ (formalGroup W).height p = 2 := by
  by_cases hΔ : W.Δ = 0
  · exact Or.inl (W.height_formalGroup_eq_one_of_Δ_eq_zero_of_c₄_ne_zero hΔ
      (h.resolve_right (not_not.mpr hΔ)))
  · have : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
    exact W.height_formalGroup_eq_one_or_eq_two

/-- *Trichotomy of formal-group heights for Weierstrass curves.* Over a field of characteristic
{lean}`p` (including $`p = 0`, where every curve has height $`\top`), the formal group of any
Weierstrass curve has height $`1`, $`2`, or $`\top`. -/
theorem height_formalGroup_eq_one_or_eq_two_or_eq_top :
    (formalGroup W).height p = 1 ∨ (formalGroup W).height p = 2 ∨ (formalGroup W).height p = ⊤ := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    by_cases h : W.c₄ ≠ 0 ∨ W.Δ ≠ 0
    · rcases W.height_formalGroup_eq_one_or_eq_two_of_c₄_ne_zero_or_Δ_ne_zero h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · push Not at h
      exact Or.inr (Or.inr
        (W.height_formalGroup_eq_top_of_Δ_eq_zero_of_c₄_eq_zero h.2 h.1 (CharP.cast_eq_zero K p)))
  · simp

/-- *Characterization of formal-group height $`2`.* Over a field of characteristic {lean}`p` (prime
or zero), a Weierstrass curve has formal group of height $`2` exactly when it is elliptic
($`\Delta \ne 0`) and the coefficient of $`T^{p - 1}` in its invariant differential vanishes. -/
theorem height_formalGroup_eq_two_iff :
    (formalGroup W).height p = 2 ↔
      W.Δ ≠ 0 ∧ PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential = 0 := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    constructor
    · intro h
      have hΔ : W.Δ ≠ 0 := by
        intro hΔ0
        by_cases hc₄ : W.c₄ = 0
        · rw [W.height_formalGroup_eq_top_of_Δ_eq_zero_of_c₄_eq_zero hΔ0 hc₄
            (CharP.cast_eq_zero K p)] at h
          exact ENat.natCast_ne_top 2 h.symm
        · rw [W.height_formalGroup_eq_one_of_Δ_eq_zero_of_c₄_ne_zero hΔ0 hc₄] at h
          exact absurd h (by decide)
      have : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
      exact ⟨hΔ,
        W.height_formalGroup_eq_two_iff_coeff_invariantDifferential_formalGroup_eq_zero.mp h⟩
    · rintro ⟨hΔ, hH⟩
      have : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
      exact W.height_formalGroup_eq_two_iff_coeff_invariantDifferential_formalGroup_eq_zero.mpr hH
  · simp

/-- *Characterization of formal-group height at most $`2`.* Over a field of prime characteristic
{lean}`p`, a Weierstrass curve has formal group of height at most $`2` exactly when it is smooth or
nodal ($`c_4 \ne 0 \lor \Delta \ne 0`). -/
theorem height_formalGroup_le_two_iff [Fact p.Prime] :
    (formalGroup W).height p ≤ 2 ↔ W.c₄ ≠ 0 ∨ W.Δ ≠ 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    rw [W.height_formalGroup_eq_top_of_Δ_eq_zero_of_c₄_eq_zero hne.2 hne.1
      (CharP.cast_eq_zero K p)] at h
    exact absurd h (by decide)
  · intro h
    rcases W.height_formalGroup_eq_one_or_eq_two_of_c₄_ne_zero_or_Δ_ne_zero h with h | h
    · rw [h]; decide
    · exact h.le

end Singular

end WeierstrassCurve

end
