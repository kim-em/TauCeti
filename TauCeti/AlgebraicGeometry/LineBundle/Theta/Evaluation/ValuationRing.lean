/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.AnalyticFamily
public import TauCeti.Analysis.Complex.AppellHumbert.SchurOrthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta functions as theta evaluations of sections over a valuation ring

Let $`O` be a valuation ring with fraction field $`\mathbb{C}`, $`X` a scheme over $`O`, and
$`\varphi : V \to X(\mathbb{C})` a family of complex points of $`X` over $`O`, analytic everywhere
and periodic under a full lattice $`L`. Let $`\theta` be theta coordinates of type $`D` along
$`\varphi`, without common zero, for finitely many sections $`s(i)` of a line bundle $`M`, with $`D`
positive, and let $`N` be a natural number that is a unit of $`O` with $`N L^{\perp} \subseteq L`,
for the dual lattice $`L^{\perp}` of the Riemann form. The theta evaluation is an $`O`-linear map
from the global sections of $`M` to the functions on $`V`
({name}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEvalLinearMap`).

Suppose that for every $`a \in L^{\perp}` there is an endomorphism of $`X` that moves $`\varphi z`
to $`\varphi (z + a)`, with a lift $`\Lambda a` to the sections of $`M`, and that some $`u \in O`
has $`u \cdot \Lambda a (\Lambda (-a) t) = t` for every section $`t`. The theta evaluation carries
$`\Lambda a` to a multiple $`c (a) \cdot T_a` of the twisted translation, so it carries an
$`O`-module of sections stable under the $`\Lambda a` to an $`O`-module of functions stable under
the $`c (a) \cdot T_a`, and Schur orthogonality over $`O` applies: for every finite family $`f` of
theta functions of type $`D`, not all zero, there is one nonzero complex number $`\gamma` such that
an $`O`-module of sections stable under the lifts contains sections with theta evaluations
$`\theta_i` if and only if it contains sections with theta evaluations $`\gamma \cdot f k`.

## Main result

* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`:
  the scalar $`\gamma` and the equivalence, for all $`O`-modules of sections stable under the lifts.

## References

* D. Mumford, _Abelian Varieties_, §23, for the action of the lifts of translations on sections.
  Compare the source project's lemma on sections stable under the lifts of translations (the file
  Lib/Shimura/ArcExtension, {url}`https://github.com/lsernau/grh-lean`, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  the sections stable under the lifts of translations.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

variable {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Algebra O ℂ] [IsFractionRing O ℂ]
  {X : Scheme.{0}} [X.Over (Spec (.of O))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))}
  {M : X.Modules} [SheafOfModules.isInvertible X M] {ι : Type*} [Finite ι]
  {s : ι → Γ(M, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}

/-- *Schur orthogonality for sections over a valuation ring.* Let {lean}`O` be a valuation ring with
fraction field $`\mathbb{C}`, and {lean}`φ` a family of complex points of a scheme {lean}`X` over
{lean}`O`, analytic everywhere and periodic under a full lattice {lean}`L`. Let {lean}`θ` be theta
coordinates of positive type {lean}`D` along {lean}`φ`, without common zero, for finitely many
sections $`s(i)` of a line bundle {lean}`M`, and {lean}`N` a unit of {lean}`O` with
$`N L^{\perp} \subseteq L`. Suppose that for each $`a \in L^{\perp}` an endomorphism {lean}`g`
applied to $`a` of {lean}`X` moves $`\varphi z` to $`\varphi (z + a)` and has a lift $`\Lambda a` to
the sections of {lean}`M`, and that some $`u \in O` has $`u \cdot \Lambda a (\Lambda (-a) t) = t`
for every section $`t`. Then for every finite family {lean}`f` of theta functions of type {lean}`D`,
not all zero, there is $`\gamma \ne 0` such that every {lean}`O`-module $`P` of global sections of
{lean}`M` that is stable under the $`\Lambda a` contains sections with theta evaluations
$`\theta_i`, for all $`i`, if and only if it contains sections with theta evaluations
$`\gamma \cdot f k`, for all $`k`. -/
theorem exists_ne_zero_forall_exists_mem_thetaEval_eq_iff (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hD : D.IsPositive) {N : ℕ} (hN : IsUnit (N : O))
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L)
    {g : V → (X ⟶ X)} {Λ : V → Γ(M, ⊤) → Γ(M, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift M M (Λ a))
    (hg : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    {κ : Type*} [Finite κ] {f : κ → V → ℂ} (hf : ∀ k, f k ∈ D.thetaSpace)
    (hf₀ : ∃ k, f k ≠ 0) :
    ∃ γ : ℂ, γ ≠ 0 ∧ ∀ P : Submodule O Γ(M, ⊤),
      (∀ a ∈ D.riemannForm.dualSubmodule L, ∀ t ∈ P, Λ a t ∈ P) →
        ((∀ i, ∃ t ∈ P, h.thetaEval t = fun z ↦ θ z i) ↔
          ∀ k, ∃ t ∈ P, h.thetaEval t = γ • f k) := by
  -- the theta evaluation carries `Λ a` to `c a • T_a`
  have key (a : V) (ha : a ∈ D.riemannForm.dualSubmodule L) :
      ∃ c : ℂ, ∀ t, h.thetaEval (Λ a t) = c • D.twistedTranslate a (h.thetaEval t) := by
    obtain ⟨-, c, -, hc⟩ :=
      exists_thetaEval_eq_smul_twistedTranslate hφ hL h hθ (hΛ a ha) (hg a ha)
    exact ⟨c, hc⟩
  choose! c hc using key
  have hφ' (z : V) : (φ z).val ≫ X ↘ Spec (.of O) = Spec.algebraMap O ℂ := (φ z).property
  obtain ⟨i₀, hi₀⟩ := hθ 0
  -- `c a * c (-a)` is inverse to the image of an element of `O`
  have hcu : ∀ a ∈ D.riemannForm.dualSubmodule L,
      ∃ e : O, algebraMap O ℂ e * (c a * c (-a)) = 1 := by
    intro a ha
    obtain ⟨u, hu⟩ := hu a ha
    have h1 := congrFun (congrArg h.thetaEval (hu (s i₀))) 0
    rw [h.thetaEval_base_smul (hφ' 0), hc a ha, hc (-a) (neg_mem ha)] at h1
    simp only [map_smul, AppellHumbertData.twistedTranslate_twistedTranslate_neg, Pi.smul_apply,
      smul_eq_mul, thetaEval_section] at h1
    exact ⟨u, mul_right_cancel₀ hi₀ (by linear_combination h1)⟩
  obtain ⟨γ, hγ, hM⟩ := hD.exists_ne_zero_forall_mem_iff_forall_smul_mem hN hNL hcu hf
    h.mem_thetaSpace hf₀ ⟨i₀, fun h0 ↦ hi₀ (congrFun h0 0)⟩
  refine ⟨γ, hγ, fun P hP ↦ ?_⟩
  -- the image of `P` under the theta evaluation is stable under the `c a • T_a`
  have hst : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ x ∈ P.map (h.thetaEvalLinearMap hφ'),
      c a • D.twistedTranslate a x ∈ P.map (h.thetaEvalLinearMap hφ') := by
    rintro a ha _ ⟨t, ht, rfl⟩
    exact ⟨Λ a t, hP a ha t ht, by simp [hc a ha]⟩
  simpa only [Submodule.mem_map, thetaEvalLinearMap_apply] using hM _ hst

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
