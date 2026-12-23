/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.OrthogonalCoprod
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Countable
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal sums and point-norm limits of star homomorphisms on $`K_0`

For star homomorphisms of C⋆-algebras $`\varphi, \psi : A \to B` with $`\varphi(a) \psi(b) = 0` for
all $`a, b`, if a star homomorphism $`\chi` satisfies $`\chi a = \varphi a + \psi a`, then
$`\chi_* = \varphi_* + \psi_*` on $`K_0`
({forward}`TauCeti.UnitizationKZero.map_eq_add_of_orthogonal`): $`\chi` factors as the diagonal
$`A \to A \times A` followed by the star homomorphism $`(a, b) \mapsto \varphi a + \psi b`
({name}`NonUnitalStarAlgHom.orthogonalCoprod`), and $`K_0(A \times A) \simeq K_0(A) \times K_0(A)`
({name}`TauCeti.UnitizationKZero.prodFstSndEquiv`).

$`K_0` is continuous for the point-norm topology on star homomorphisms: if $`\varphi_s \to \psi`
pointwise along a filter, then for each class $`x` of $`K_0(A)`, eventually
$`(\varphi_s)_* x = \psi_* x`
({forward}`TauCeti.UnitizationKZero.eventually_map_apply_eq_of_tendsto`), since the class map on
matrix projections over $`B` is locally constant
({name}`TauCeti.ProjectionMonoid.isLocallyConstant_mk`).

## Main statements

* {forward}`TauCeti.UnitizationKZero.map_eq_add_of_orthogonal`,
  {forward (full := TauCeti.UnitizationKZero.map_apply_eq_add_of_orthogonal)}`map_apply_eq_add_of_orthogonal`:
  additivity of $`K_0` on orthogonal sums of star homomorphisms.
* {forward}`TauCeti.ProjectionMonoid.eventually_map_apply_eq_of_tendsto`,
  {forward}`TauCeti.ProjectionKZero.eventually_map_apply_eq_of_tendsto`,
  {forward}`TauCeti.UnitizationKZero.eventually_map_apply_eq_of_tendsto`: point-norm limits of star
  homomorphisms eventually induce the same map on each class of $`V`, of its Grothendieck group, and
  of $`K_0`.

## References

* B. Blackadar, _K-Theory for Operator Algebras_, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 5.2.4.
-/

public section

noncomputable section

open Filter Topology Algebra

namespace TauCeti

/-! ### Point-norm continuity -/

section Tendsto

variable {A B : Type*} [NonUnitalSemiring A] [StarRing A] [NonUnitalCStarAlgebra B]
  {ι : Type*} {l : Filter ι}

/-- *Point-norm continuity on $`V`.* If star ring homomorphisms $`\varphi s` into a C⋆-algebra
converge pointwise to {lean}`ψ` along a filter, then for every element {lean}`v` of $`V(A)`,
eventually $`(\varphi s)_* v = \psi_* v`. -/
theorem ProjectionMonoid.eventually_map_apply_eq_of_tendsto {φ : ι → A →⋆ₙ+* B} {ψ : A →⋆ₙ+* B}
    (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a))) (v : ProjectionMonoid A) :
    ∀ᶠ s in l, map (φ s) v = map ψ v := by
  induction v using ProjectionMonoid.ind with
  | mk k p hp =>
    have ht : Tendsto (fun s ↦ (⟨p.map (φ s), hp.matrix_map (φ s)⟩ :
        {q : Matrix (Fin k) (Fin k) B // IsStarProjection q})) l
        (𝓝 ⟨p.map ψ, hp.matrix_map ψ⟩) :=
      tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h (p i j))
    filter_upwards [ht.eventually ((IsLocallyConstant.iff_eventually_eq _).1
      (isLocallyConstant_mk k) _)] with s hs
    rw [map_mk, map_mk]
    exact hs

/-- *Point-norm continuity on the Grothendieck group of $`V`.* If star ring homomorphisms
$`\varphi s` into a C⋆-algebra converge pointwise to {lean}`ψ` along a filter, then for every
{lean}`x`, eventually $`(\varphi s)_* x = \psi_* x`. -/
theorem ProjectionKZero.eventually_map_apply_eq_of_tendsto {φ : ι → A →⋆ₙ+* B}
    {ψ : A →⋆ₙ+* B} (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a))) (x : ProjectionKZero A) :
    ∀ᶠ s in l, map (φ s) x = map ψ x := by
  obtain ⟨v, w, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  filter_upwards [ProjectionMonoid.eventually_map_apply_eq_of_tendsto h v,
    ProjectionMonoid.eventually_map_apply_eq_of_tendsto h w] with s hv hw
  rw [map_sub, map_sub, map_of, map_of, map_of, map_of, hv, hw]

end Tendsto

namespace UnitizationKZero

section Tendsto

variable {A B : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] [NonUnitalCStarAlgebra B]

/-- *Point-norm continuity of $`K_0`.* If star homomorphisms $`\varphi s` into a C⋆-algebra converge
pointwise to {lean}`ψ` along a filter, then for every class {lean}`x` of $`K_0(A)`, eventually
$`(\varphi s)_* x = \psi_* x`. -/
theorem eventually_map_apply_eq_of_tendsto {ι : Type*} {l : Filter ι} {φ : ι → A →⋆ₙₐ[ℂ] B}
    {ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a)))
    (x : UnitizationKZero ℂ A) : ∀ᶠ s in l, map (φ s) x = map ψ x := by
  -- The unitizations `(r, a) ↦ (r, φ s a)` converge pointwise to that of `ψ`.
  have h' (u : Unitization ℂ A) : Tendsto
      (fun s ↦ NonUnitalStarRingHom.ofClass (Unitization.starMap (φ s)) u) l
      (𝓝 (NonUnitalStarRingHom.ofClass (Unitization.starMap ψ) u)) := by
    simpa using tendsto_const_nhds.add ((Unitization.continuous_inr.tendsto _).comp (h u.snd))
  filter_upwards [ProjectionKZero.eventually_map_apply_eq_of_tendsto h' x] with s hs
  exact Subtype.ext (by rw [coe_map, coe_map]; exact hs)

end Tendsto

/-! ### Orthogonal sums -/

section Orthogonal

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- *$`K_0` is additive on orthogonal sums.* If $`\varphi(a) \psi(b) = 0` for all $`a, b` and
$`\chi(a) = \varphi(a) + \psi(a)`, then $`\chi_* = \varphi_* + \psi_*` on $`K_0`. -/
theorem map_eq_add_of_orthogonal {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) : map χ = map φ + map ψ := by
  let δ : A →⋆ₙₐ[ℂ] A × A :=
    (NonUnitalStarAlgHom.id ℂ A).prod (NonUnitalStarAlgHom.id ℂ A)
  have hχ' : χ = (NonUnitalStarAlgHom.orthogonalCoprod φ ψ hφψ).comp δ := by
    ext a
    simp [δ, hχ]
  refine AddMonoidHom.ext fun x ↦ ?_
  have hδ : map δ x = prodFstSndEquiv.symm (x, x) := by
    rw [AddEquiv.eq_symm_apply]
    simp [δ, map_map]
  rw [hχ', ← map_map, hδ]
  simp [map_map]

/-- Pointwise form of {name}`TauCeti.UnitizationKZero.map_eq_add_of_orthogonal`. -/
theorem map_apply_eq_add_of_orthogonal {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) (x : UnitizationKZero ℂ A) : map χ x = map φ x + map ψ x := by
  rw [map_eq_add_of_orthogonal hχ hφψ, AddMonoidHom.add_apply]

end Orthogonal

end UnitizationKZero

end TauCeti
