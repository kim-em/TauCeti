/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import scripts.DocRoles

set_option doc.verso true

/-!
# The pullback of the invariant differential is additive in the morphism

A morphism $`f : W_1 \to W_2` of elliptic curves pulls the invariant differential $`\omega_2` of
$`W_2` back to a differential $`f^*\omega_2` on $`W_1`: along the isogeny when $`f` is nonzero, and
to $`0` when $`f = 0`. This file proves that the assignment $`f \mapsto f^*\omega_2` is additive
(Silverman III.5.2), $`(f + g)^*\omega_2 = f^*\omega_2 + g^*\omega_2`, together with
$`(-f)^*\omega_2 = -f^*\omega_2`.

The pullback is functorial in the morphism
({forward (full := TauCeti.Isogeny.Hom.pullbackDifferential_id)}`pullbackDifferential_id` and
{forward (full := TauCeti.Isogeny.Hom.pullbackDifferential_comp)}`pullbackDifferential_comp`), and
additivity makes $`f \mapsto f^*\omega_2` compatible with the group structure of
$`\operatorname{Hom} W_1 W_2`: the pullback of the invariant differential along a sum, a difference
or a negative of morphisms is computed termwise. Its first use is the separability of $`1 - \pi`
over a finite field,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Separable")}`TauCeti.Isogeny.isSeparable_oneSubFrobeniusIsogeny`:
$`(1 - \pi)^*\omega = \omega - \pi^*\omega = \omega \ne 0`.

## Main definitions

* {forward}`TauCeti.Isogeny.Hom.pullbackDifferential`: the pullback of differentials along a
  morphism.

## Main results

* {forward}`TauCeti.Isogeny.Hom.pullbackDifferential_add_invariantDifferential`:
  $`(f + g)^*\omega = f^*\omega + g^*\omega`.
* {forward}`TauCeti.Isogeny.Hom.pullbackDifferential_neg_invariantDifferential`:
  $`(-f)^*\omega = -f^*\omega`.
* {forward}`TauCeti.Isogeny.Hom.pullbackDifferential_sub_invariantDifferential`:
  $`(f - g)^*\omega = f^*\omega - g^*\omega`.
* {forward}`TauCeti.Isogeny.Hom.pullbackDifferential_zsmul_invariantDifferential`:
  $`(n \cdot f)^*\omega = n \cdot f^*\omega`.
* {forward}`TauCeti.Isogeny.Hom.pullbackDifferential_zsmul_id_invariantDifferential`:
  $`[n]^*\omega = n \cdot \omega`.
* {forward}`TauCeti.Isogeny.Hom.pullbackDifferential_id` and
  {forward (full := TauCeti.Isogeny.Hom.pullbackDifferential_comp)}`pullbackDifferential_comp`: the
  pullback is functorial in the morphism.
* {forward (full := TauCeti.Isogeny.Hom.pullbackDifferential_zsmul_sub_zsmul_id_invariantDifferential_of_pullbackDifferential_eq_zero)}`pullbackDifferential_zsmul_sub_zsmul_id_invariantDifferential_of_pullbackDifferential_eq_zero`:
  $`(r \cdot f - s \cdot \operatorname{id})^*\omega = -s \cdot \omega` when $`f^*\omega = 0`.
* {forward}`TauCeti.Isogeny.Hom.zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero` and
  {forward (full := TauCeti.Isogeny.Hom.isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero)}`Hom.isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero`:
  the pencil is nonzero when $`s \ne 0` in the field, and a nonzero pencil is separable exactly
  then.

## Provenance

The AINTLIB HasseWeil project (Chris Birkbeck, Apache 2.0, commit
[513e838][AINTLIB-513e838]) states the additivity only in the form
$`(1 + \alpha)^*\omega = \omega + \alpha^*\omega` for an endomorphism $`\alpha`, as
an auxiliary lemma of the source in the source file RouteBGeneral.lean, and for a scalar
coefficient [omegaPullbackCoeff][omegaPullbackCoeff-75] of the pulled-back $`dx` rather than for
the differential. Here the statement is for two arbitrary morphisms $`f, g : W_1 \to W_2` and
for the pulled-back differential itself; nothing is taken from the source.

The same revision proves Frobenius-pencil separability as an auxiliary lemma of the source
in the source file GapSpines.lean, using the scalar identity of the source, and
transports it across base change in [WeilPairing/PencilSeparable.lean][PencilSeparable]. The
pencil lemmas here are independent proofs for any endomorphism $`f` with $`f^*\omega = 0`, using
the pulled-back differential and function-field separability; no finite-field or Frobenius
hypothesis is needed.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.5.2.

[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[omegaPullbackCoeff-75]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/OmegaPullbackCoeff.lean#L75
[PencilSeparable]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/WeilPairing/PencilSeparable.lean
-/

public section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

namespace Hom

open scoped Classical in
/-- *The pullback of differentials along a morphism*: the pullback along the isogeny for a nonzero
morphism, and zero for the zero morphism. -/
noncomputable def pullbackDifferential (f : Hom W₁ W₂) :
    KaehlerDifferential F W₂.FunctionField →ₗ[F] KaehlerDifferential F W₁.FunctionField :=
  if hf : f = 0 then 0 else (toIsogeny hf).pullbackDifferential

@[simp]
theorem pullbackDifferential_zero : (0 : Hom W₁ W₂).pullbackDifferential = 0 :=
  dite_eq_left_of_eq_true (eq_true rfl)

@[simp]
theorem pullbackDifferential_ofIsogeny (φ : Isogeny W₁ W₂) :
    (ofIsogeny φ).pullbackDifferential = φ.pullbackDifferential := by
  rw [pullbackDifferential, dite_eq_right_of_eq_false (eq_false (ofIsogeny_ne_zero φ)),
    toIsogeny_ofIsogeny]

/-- *The identity morphism pulls differentials back trivially.* -/
@[simp]
theorem pullbackDifferential_id (W : WeierstrassCurve.Affine F) :
    (Hom.id W).pullbackDifferential = LinearMap.id := by
  rw [id_def, pullbackDifferential_ofIsogeny, Isogeny.pullbackDifferential_id]

/-- *The pullback of differentials along morphisms is functorial*: pulling back along a composite
is composing the pullbacks, in the reverse order. -/
@[simp]
theorem pullbackDifferential_comp {W₃ : WeierstrassCurve.Affine F} (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).pullbackDifferential = f.pullbackDifferential ∘ₗ g.pullbackDifferential := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp only [Hom.comp_zero, pullbackDifferential_zero, LinearMap.zero_comp]
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · simp only [Hom.zero_comp, pullbackDifferential_zero, LinearMap.comp_zero]
  rw [ofIsogeny_comp_ofIsogeny, pullbackDifferential_ofIsogeny, pullbackDifferential_ofIsogeny,
    pullbackDifferential_ofIsogeny, Isogeny.pullbackDifferential_comp]

/-- Pullback along a power is the corresponding power of the pullback operator. -/
@[simp]
theorem pullbackDifferential_pow (f : Hom W₁ W₁) (n : ℕ) :
    (f ^ n).pullbackDifferential = f.pullbackDifferential ^ n := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ', mul_def, pullbackDifferential_comp, ih,
      ← Module.End.mul_eq_comp, ← pow_succ]

/-- *Negation negates the pullback of the invariant differential.* -/
@[simp]
theorem pullbackDifferential_neg_invariantDifferential (f : Hom W₁ W₂) :
    (-f).pullbackDifferential (invariantDifferential W₂) =
      -f.pullbackDifferential (invariantDifferential W₂) := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [neg_zero, pullbackDifferential_zero, LinearMap.zero_apply, _root_.neg_zero]
  · rw [neg_ofIsogeny, pullbackDifferential_ofIsogeny, pullbackDifferential_ofIsogeny,
      Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_negIsogeny_invariantDifferential, map_neg]

variable [W₂.IsElliptic]

/-- *The pullback of the invariant differential is additive in the morphism*
(Silverman III.5.2): $`(f + g)^*\omega = f^*\omega + g^*\omega`. -/
@[simp]
theorem pullbackDifferential_add_invariantDifferential (f g : Hom W₁ W₂) :
    (f + g).pullbackDifferential (invariantDifferential W₂) =
      f.pullbackDifferential (invariantDifferential W₂) +
        g.pullbackDifferential (invariantDifferential W₂) := by
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rw [zero_add, pullbackDifferential_zero, LinearMap.zero_apply, zero_add]
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · rw [add_zero, pullbackDifferential_zero, LinearMap.zero_apply, add_zero]
  by_cases h : φ.pullback.tautologicalPoint + ψ.pullback.tautologicalPoint = 0
  · -- The tautological points cancel: `g = -f`.
    have hψ : ofIsogeny ψ = -ofIsogeny φ := tautologicalPoint_injective (by
      rw [tautologicalPoint_neg, tautologicalPoint_ofIsogeny, tautologicalPoint_ofIsogeny,
        eq_neg_iff_add_eq_zero, add_comm]
      exact h)
    rw [hψ, add_neg_cancel, pullbackDifferential_zero, LinearMap.zero_apply,
      pullbackDifferential_neg_invariantDifferential, add_neg_cancel]
  · -- The sum is the isogeny with pullback `CoordinatePullback.add`, whose tautological point is
    -- the sum of the two tautological points; read `ω` at all three points.
    set χ : Isogeny W₁ W₂ := ⟨φ.pullback.add ψ.pullback h,
      CoordinatePullback.mapsInfinity_add _ _ φ.mapsInfinity ψ.mapsInfinity h⟩ with hχ
    have hχP : χ.pullback.tautologicalPoint =
        φ.pullback.tautologicalPoint + ψ.pullback.tautologicalPoint :=
      CoordinatePullback.tautologicalPoint_add _ _ h
    have hu := evalEval_polynomialY_tautologicalPoint_ne_zero χ
    rw [hχP] at hu
    simp only [ofIsogeny_add_ofIsogeny φ ψ h, ← hχ, pullbackDifferential_ofIsogeny,
      pullbackDifferential_invariantDifferential, hχP]
    exact Point.inv_smul_derivation_xCoord_add (KaehlerDifferential.D F W₁.FunctionField)
      (fun _ ↦ evalEval_polynomialY_tautologicalPoint_ne_zero φ)
      (fun _ ↦ evalEval_polynomialY_tautologicalPoint_ne_zero ψ) hu

/-- *The pullback of the invariant differential respects subtraction.* -/
@[simp]
theorem pullbackDifferential_sub_invariantDifferential (f g : Hom W₁ W₂) :
    (f - g).pullbackDifferential (invariantDifferential W₂) =
      f.pullbackDifferential (invariantDifferential W₂) -
        g.pullbackDifferential (invariantDifferential W₂) := by
  rw [sub_eq_add_neg, pullbackDifferential_add_invariantDifferential,
    pullbackDifferential_neg_invariantDifferential, sub_eq_add_neg]

/-- *The pullback of $`\omega` scales with an integer multiple of a morphism*:
$`(n \cdot f)^*\omega = n \cdot f^*\omega`. -/
@[simp]
theorem pullbackDifferential_zsmul_invariantDifferential (f : Hom W₁ W₂) (n : ℤ) :
    (n • f).pullbackDifferential (invariantDifferential W₂) =
      n • f.pullbackDifferential (invariantDifferential W₂) := by
  induction n using Int.induction_on with
  | zero => simp [pullbackDifferential_zero]
  | succ k ih =>
    rw [add_smul, one_smul, pullbackDifferential_add_invariantDifferential, ih, add_smul, one_smul]
  | pred k ih =>
    rw [sub_smul, one_smul, pullbackDifferential_sub_invariantDifferential, ih, sub_smul, one_smul]

/-- *$`[n]^*\omega = n \cdot \omega`* (Silverman III.5.4): the invariant differential pulls back
along multiplication by {lean}`n` with the factor {lean}`n`. -/
-- Not `@[simp]`, unlike the two scaling rules above: they are what reduce this left-hand side, so
-- `simp` already closes this goal with
-- `simp only [pullbackDifferential_zsmul_invariantDifferential, pullbackDifferential_id,
-- LinearMap.id_coe, id_eq]`, and `simpNF` rejects a rule whose left-hand side is not normal.
theorem pullbackDifferential_zsmul_id_invariantDifferential (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (n : ℤ) :
    (n • Hom.id W).pullbackDifferential (invariantDifferential W) =
      n • invariantDifferential W := by
  rw [pullbackDifferential_zsmul_invariantDifferential, pullbackDifferential_id,
    LinearMap.id_apply]

variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- If {lean}`f` kills the invariant differential, the pencil $`r \cdot f - s \cdot id` pulls it
back to $`-s \cdot \omega`. -/
theorem
  pullbackDifferential_zsmul_sub_zsmul_id_invariantDifferential_of_pullbackDifferential_eq_zero
    {f : Hom W W}
    (hf : f.pullbackDifferential (invariantDifferential W) = 0) (r s : ℤ) :
    (r • f - s • id W).pullbackDifferential (invariantDifferential W) =
      -s • invariantDifferential W := by
  simp only [pullbackDifferential_sub_invariantDifferential,
    pullbackDifferential_zsmul_invariantDifferential, hf,
    pullbackDifferential_id, LinearMap.id_apply, smul_zero, zero_sub, neg_smul]

/-- If {lean}`f` kills the invariant differential and {lean}`s` is nonzero in the field, then
$`r \cdot f - s \cdot id` is nonzero. -/
theorem zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero {f : Hom W W}
    (hf : f.pullbackDifferential (invariantDifferential W) = 0) (r s : ℤ)
    (hs : (s : F) ≠ 0) : r • f - s • id W ≠ 0 := by
  intro h
  have hω :=
    pullbackDifferential_zsmul_sub_zsmul_id_invariantDifferential_of_pullbackDifferential_eq_zero
      hf r s
  rw [h, pullbackDifferential_zero, LinearMap.zero_apply] at hω
  exact hs ((zsmul_invariantDifferential_eq_zero_iff W s).mp (by
    simpa using hω.symm))

/-- If {lean}`f` kills the invariant differential, a nonzero pencil $`r \cdot f - s \cdot id` is
separable exactly when {lean}`s` is nonzero in the field. -/
theorem isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero {f : Hom W W}
    (hf : f.pullbackDifferential (invariantDifferential W) = 0) (r s : ℤ)
    (h : r • f - s • id W ≠ 0) :
    Algebra.IsSeparable (toIsogeny h).fieldPullback.fieldRange W.FunctionField ↔
      (s : F) ≠ 0 := by
  rw [isSeparable_iff_pullbackDifferential_ne_zero,
    ← pullbackDifferential_ofIsogeny, ofIsogeny_toIsogeny,
    pullbackDifferential_zsmul_sub_zsmul_id_invariantDifferential_of_pullbackDifferential_eq_zero
      hf]
  simp [zsmul_invariantDifferential_eq_zero_iff]

end Hom

end TauCeti.Isogeny

end
