/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The factorisation of an isogeny

The pointedness criterion in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic` discharges the
pointedness of a factor. If two isogenies $`\varphi : W_1 \to W_2` and $`\psi : W_1 \to W_3` satisfy
$`\psi^*F(W_3) \subseteq \varphi^*F(W_2)` as subfields of $`F(W_1)`, then inverting $`\varphi^*` on
its image gives an embedding $`\sigma : F(W_3) \to F(W_2)` with $`\varphi^* \circ \sigma = \psi^*`.
Restricting the place at infinity of $`W_1` along $`\varphi^*` and $`\psi^*` gives the places at
infinity of $`W_2` and $`W_3`, so restricting along $`\sigma` carries the one to the other; the
criterion then makes $`\sigma` an isogeny $`\lambda : W_2 \to W_3`, and
$`\lambda \circ \varphi = \psi`. Uniqueness is {name}`TauCeti.Isogeny.comp_right_injective`, and the
degree formula $`\deg \psi = \deg \lambda \cdot \deg \varphi` is the tower formula
{name}`TauCeti.Isogeny.degree_comp`.

The criterion is stated on subfields, not on kernels: over $`\mathbb{Q}` a curve with no rational
$`2`-torsion has $`\ker [2](\mathbb{Q}) = \ker (\operatorname{id})(\mathbb{Q}) = \{O\}` while
{name}`id` does not factor through $`[2]`, and relative Frobenius has trivial geometric point kernel
while {name}`id` does not factor through it. Both are correctly excluded here, the subfield
containment failing in each case.

When $`\#\ker \varphi = \deg \varphi`, however, $`\ker \varphi` cuts out $`\varphi^*F(W_2)`: the
kernel test $`\ker \varphi \le \ker \psi` is then equivalent to the subfield criterion. In this
development {name (full := TauCeti.Isogeny.ker)}`Isogeny.ker` consists of base-field points, and the
cardinality condition is equivalent to the relevant fixed-field equality
({name}`TauCeti.Isogeny.card_ker_eq_degree_iff`). Over a separably closed field it is the condition
a separable isogeny is expected to satisfy.

For isogenies with a common elliptic source, suppose $`\#\ker \varphi = \deg \varphi` and
$`\ker \varphi \le \ker \psi`. If $`\deg \psi \le \deg \varphi`, the degree formula forces
$`\deg \lambda = 1`, so the factor $`\lambda` identifies the two target curves.

## Main results

* {forward}`TauCeti.Isogeny.existsUnique_comp_eq_iff_fieldRange_le`: *the factorisation theorem*,
  that $`\psi` factors through $`\varphi` by a unique isogeny exactly when
  $`\psi^*F(W_3) \subseteq \varphi^*F(W_2)`.
* {forward}`TauCeti.Isogeny.existsUnique_comp_eq_iff_ker_le`: when $`\#\ker \varphi = \deg \varphi`,
  the same criterion can equivalently be stated as $`\ker \varphi \le \ker \psi`.
* {forward}`TauCeti.Isogeny.existsUnique_degree_eq_one_and_comp_eq_of_ker_le`: for an elliptic
  source, $`\#\ker \varphi = \deg \varphi`, $`\ker \varphi \le \ker \psi` and
  $`\deg \psi \le \deg \varphi` give a unique degree-one factor of $`\psi` through $`\varphi`.
* {forward}`TauCeti.Isogeny.exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one`: *a degree-one
  isogeny is an isomorphism*, the first consequence of the factorisation theorem.

The factorisation theorem is what the dual isogeny is built from.

## Provenance

Not ported. Silverman's III.4.11 is stated for separable isogenies and proved by Galois theory of
the function-field extension; the subfield criterion here subsumes it and needs no separability, and
the pointedness of the factor — which the classical account does not have to address, its morphisms
being maps of projective curves — is discharged by the place criterion above. The kernel form uses
the translation-action correspondence of
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.FixedField` for
the same Galois theory.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.4, III.4.11.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.1.13.
-/

public section

open Polynomial WeierstrassCurve.Affine

namespace TauCeti

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}

namespace Isogeny

/-- *The factorisation theorem* (Silverman, _The Arithmetic of Elliptic Curves_, III.4.11 in its
separable form): an isogeny $`\psi : W_1 \to W_3` factors through an isogeny
$`\varphi : W_1 \to W_2`, by a unique isogeny $`\lambda : W_2 \to W_3`, exactly when the function
field {lean}`ψ` pulls back sits inside the one {lean}`φ` pulls back.

The criterion is on subfields of $`F(W_1)`, not on kernels of point maps, and that is what makes it
correct in general: over $`\mathbb{Q}`, a curve with no rational $`2`-torsion has
$`\ker [2](\mathbb{Q}) = \{O\}` without the identity factoring through $`[2]`, and relative
Frobenius has trivial _geometric_ point kernel without the identity factoring through it. In both
cases the subfield containment fails, as it should. -/
theorem existsUnique_comp_eq_iff_fieldRange_le (φ : Isogeny W₁ W₂) (ψ : Isogeny W₁ W₃) :
    (∃! χ : Isogeny W₂ W₃, χ.comp φ = ψ) ↔
      ψ.fieldPullback.fieldRange ≤ φ.fieldPullback.fieldRange := by
  constructor
  · rintro ⟨χ, rfl, -⟩
    rintro z ⟨w, rfl⟩
    exact ⟨χ.fieldPullback w, by simp⟩
  · intro hle
    -- Invert `φ^*` on its image to get `σ : F(W₃) → F(W₂)` with `φ^* ∘ σ = ψ^*`.
    set σ : W₃.FunctionField →ₐ[F] W₂.FunctionField :=
      (AlgEquiv.ofInjectiveField φ.fieldPullback).symm.toAlgHom.comp
        (ψ.fieldPullback.codRestrict φ.fieldPullback.fieldRange.toSubalgebra
          fun z ↦ hle ⟨z, rfl⟩)
    have hcomp : ∀ z, φ.fieldPullback (σ z) = ψ.fieldPullback z := fun z ↦ by
      have := (AlgEquiv.ofInjectiveField φ.fieldPullback).apply_symm_apply
        ⟨ψ.fieldPullback z, hle ⟨z, rfl⟩⟩
      exact congrArg Subtype.val this
    -- The place at infinity restricts along `σ` to the place at infinity, by functoriality.
    have hplace : ((infinityPlace W₂).comap σ.toRingHom).IsEquiv (infinityPlace W₃) := by
      refine Valuation.IsEquiv.trans (Valuation.IsEquiv.comap σ.toRingHom
        (Isogeny.isEquiv_comap_infinityPlace φ).symm) ?_
      have : ((infinityPlace W₁).comap φ.fieldPullback.toRingHom).comap σ.toRingHom
          = (infinityPlace W₁).comap ψ.fieldPullback.toRingHom := by
        ext z
        exact congrArg (infinityPlace W₁) (hcomp z)
      exact this ▸ Isogeny.isEquiv_comap_infinityPlace ψ
    -- The criterion packages `σ` as an isogeny, and it is a factor of `ψ` by construction.
    set χ : Isogeny W₂ W₃ :=
      ⟨σ.comp (IsScalarTower.toAlgHom F W₃.CoordinateRing W₃.FunctionField),
        (CoordinatePullback.mapsInfinity_iff_isEquiv_comap_infinityPlace σ).2 hplace⟩
    have hfactor : χ.comp φ = ψ := by
      refine Isogeny.ext (AlgHom.ext fun c ↦ ?_)
      rw [comp_pullback]
      exact (hcomp _).trans (fieldPullback_algebraMap ψ c)
    exact ⟨χ, hfactor, fun _ h ↦ comp_right_injective φ (h.trans hfactor.symm)⟩

/-- *The kernel form of the factorisation theorem* (Silverman III.4.11). When the kernel of
$`\varphi : W_1 \to W_2` has $`\deg \varphi` points, an isogeny $`\psi : W_1 \to W_3` factors
through {lean}`φ`, by a unique isogeny, exactly when {lean}`ker φ ≤ ker ψ`.

Without the hypothesis only the forward implication holds ({name}`TauCeti.Isogeny.ker_le_ker_comp`).
The subfield criterion {name}`TauCeti.Isogeny.existsUnique_comp_eq_iff_fieldRange_le` needs no
hypothesis. -/
theorem existsUnique_comp_eq_iff_ker_le [DecidableEq F] [W₁.IsElliptic]
    {φ : Isogeny W₁ W₂} (hφ : Nat.card φ.ker = φ.degree) (ψ : Isogeny W₁ W₃) :
    (∃! χ : Isogeny W₂ W₃, χ.comp φ = ψ) ↔ φ.ker ≤ ψ.ker := by
  rw [existsUnique_comp_eq_iff_fieldRange_le]
  refine ⟨fun h ↦ by rw [ker_def, ker_def]; exact translationFixingSubgroup_antitone W₁ h,
    fun h ↦ ?_⟩
  -- `ψ^*F(W₃)` is fixed by `ker ψ`, hence by `ker φ`, and `hφ` says that `ker φ` fixes nothing
  -- beyond `φ^*F(W₂)`.
  calc ψ.fieldPullback.fieldRange ≤ translationFixedField W₁ ψ.ker :=
        by rw [ker_def]; exact le_translationFixedField_translationFixingSubgroup W₁ _
    _ ≤ translationFixedField W₁ φ.ker := translationFixedField_antitone W₁ h
    _ ≤ φ.fieldPullback.fieldRange := (card_ker_eq_degree_iff φ).1 hφ

/-- Let $`\varphi : W_1 \to W_2` and $`\psi : W_1 \to W_3` be isogenies with elliptic source
{lean}`W₁`. If the rational kernel of {lean}`φ` has $`\deg \varphi` points, {lean}`ker φ ≤ ker ψ`
and $`\deg \psi \le \deg \varphi`, there is a unique isogeny $`i : W_2 \to W_3` of degree one such
that $`i \circ \varphi = \psi`. -/
theorem existsUnique_degree_eq_one_and_comp_eq_of_ker_le [DecidableEq F] [W₁.IsElliptic]
    (φ : Isogeny W₁ W₂) (ψ : Isogeny W₁ W₃) (hd : ψ.degree ≤ φ.degree)
    (hc : Nat.card φ.ker = φ.degree) (hk : φ.ker ≤ ψ.ker) :
    ∃! i : Isogeny W₂ W₃, i.degree = 1 ∧ i.comp φ = ψ := by
  obtain ⟨i, hi, hu⟩ := (existsUnique_comp_eq_iff_ker_le hc ψ).mpr hk
  exact ⟨i, ⟨degree_eq_one_of_comp_eq_of_degree_le hi hd, hi⟩, fun _ h ↦ hu _ h.2⟩

/-- *An isogeny of degree one is an isomorphism* (Silverman, *The Arithmetic of Elliptic
Curves*, II.2.4.1): it has an isogeny which is both a left and a right inverse. -/
theorem exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one
    (φ : Isogeny W₁ W₂) (hφ : φ.degree = 1) :
    ∃ χ : Isogeny W₂ W₁, χ.comp φ = id W₁ ∧ φ.comp χ = id W₂ := by
  have htop : φ.fieldPullback.fieldRange = ⊤ :=
    AlgHom.fieldRange_eq_top.2 ((degree_eq_one_iff φ).1 hφ)
  obtain ⟨χ, hχ, -⟩ :=
    (existsUnique_comp_eq_iff_fieldRange_le φ (id W₁)).2 (htop ▸ le_top)
  refine ⟨χ, hχ, comp_right_injective φ ?_⟩
  simp [comp_assoc, hχ]

end Isogeny

end TauCeti

end
