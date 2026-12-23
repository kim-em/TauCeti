/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Sequential
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Nondegenerate
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.Algebra.Algebra.Unitization
import scripts.DocRoles

set_option doc.verso true

/-!
# Approximate unitary equivalence with multiplier unitaries

Two star homomorphisms $`\varphi \psi : A \to B` into a possibly nonunital C⋆-algebra $`B` are
approximately unitarily equivalent with multiplier unitaries when, for every finite set
$`F \subseteq A` and every $`\varepsilon > 0`, some unitary $`u` of the multiplier algebra
$`\mathcal{M}(\mathbb{C}, B)` satisfies $`\|u\,\varphi(a)\,u^\star - \psi(a)\| < \varepsilon` on
$`F`. A nonunital $`B` may have no unitaries of its own, so this is the form of the relation used
for nonunital and stable targets.

The relation is defined as the target-unitary relation
{name}`TauCeti.ApproximatelyUnitarilyEquivalent` for the composites of $`\varphi` and $`\psi` with
the inclusion $`B \to \mathcal{M}(\mathbb{C}, B)`. Since $`B` is an ideal of
$`\mathcal{M}(\mathbb{C}, B)` and the inclusion is isometric, the conjugates stay in $`B`
({name}`DoubleCentralizer.conjStarAlgAut`), and the relation can be read inside $`B`
({forward (full := TauCeti.multiplierApproximatelyUnitarilyEquivalent_iff)}`multiplierApproximatelyUnitarilyEquivalent_iff`).

## Main results

* {forward (full := TauCeti.MultiplierApproximatelyUnitarilyEquivalent.equivalence)}`MultiplierApproximatelyUnitarilyEquivalent.equivalence`:
  the relation is an equivalence relation.
* {forward (full := TauCeti.MultiplierApproximatelyUnitarilyEquivalent.precomp)}`MultiplierApproximatelyUnitarilyEquivalent.precomp`
  and
  {forward (full := TauCeti.MultiplierApproximatelyUnitarilyEquivalent.postcomp)}`MultiplierApproximatelyUnitarilyEquivalent.postcomp`:
  it is preserved by precomposition with any map and by postcomposition with a nondegenerate one,
  which extends to the multiplier algebras.
* {forward (full := TauCeti.MultiplierApproximatelyUnitarilyEquivalent.postcomp_multiplier)}`MultiplierApproximatelyUnitarilyEquivalent.postcomp_multiplier`:
  postcomposition with a nondegenerate star homomorphism $`B \to \mathcal{M}(\mathbb{C}, C)` gives
  approximate unitary equivalence with unitaries of $`\mathcal{M}(\mathbb{C}, C)`.
* {forward (full := TauCeti.MultiplierApproximatelyUnitarilyEquivalent.iff_exists_unitary_seq)}`MultiplierApproximatelyUnitarilyEquivalent.iff_exists_unitary_seq`:
  for a separable source it is implemented by a single sequence of unitary multipliers.
* {forward (full := TauCeti.multiplierApproximatelyUnitarilyEquivalent_iff_approximatelyUnitarilyEquivalent)}`multiplierApproximatelyUnitarilyEquivalent_iff_approximatelyUnitarilyEquivalent`:
  for a unital target it coincides with the relation implemented by unitaries of the target.
* {forward (full := TauCeti.MultiplierApproximatelyUnitarilyEquivalent.of_unitization)}`MultiplierApproximatelyUnitarilyEquivalent.of_unitization`:
  the relation implemented by unitaries of the minimal unitization {forward_lean}`Unitization ℂ B`
  implies it.

## References

* M. Rørdam, _Classification of nuclear, simple C_-algebras*, in: Classification of Nuclear
  C*-Algebras. Entropy in Operator Algebras, Encyclopaedia Math. Sci. 126, Springer, 2002,
  Definition 1.1.15 and §2.3.
-/

public section

open Filter Topology
open scoped CStarAlgebra MultiplierAlgebra

namespace TauCeti

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Approximate unitary equivalence implemented by unitaries of the multiplier algebra: on every
finite set of {lean}`A`, conjugation of {lean}`φ` by a unitary of $`\mathcal{M}(\mathbb{C}, B)`
approximates {lean}`ψ`. It is the target-unitary relation for the composites with the inclusion
$`B \to \mathcal{M}(\mathbb{C}, B)`. -/
def MultiplierApproximatelyUnitarilyEquivalent (φ ψ : A →⋆ₙₐ[ℂ] B) : Prop :=
  ApproximatelyUnitarilyEquivalent ((DoubleCentralizer.coeHom (𝕜 := ℂ)).comp φ)
    ((DoubleCentralizer.coeHom (𝕜 := ℂ)).comp ψ)

/-- The multiplier-unitary relation is the target-unitary relation inside
$`\mathcal{M}(\mathbb{C}, B)`. -/
theorem multiplierApproximatelyUnitarilyEquivalent_iff_coeHom (φ ψ : A →⋆ₙₐ[ℂ] B) :
    MultiplierApproximatelyUnitarilyEquivalent φ ψ ↔
      ApproximatelyUnitarilyEquivalent ((DoubleCentralizer.coeHom (𝕜 := ℂ)).comp φ)
        ((DoubleCentralizer.coeHom (𝕜 := ℂ)).comp ψ) :=
  Iff.rfl

/-- Finite-set characterization of the multiplier-unitary relation, with the conjugates computed
in {lean}`B`. -/
theorem multiplierApproximatelyUnitarilyEquivalent_iff (φ ψ : A →⋆ₙₐ[ℂ] B) :
    MultiplierApproximatelyUnitarilyEquivalent φ ψ ↔
      ∀ (F : Finset A) (ε : ℝ), 0 < ε →
        ∃ u : unitary 𝓜(ℂ, B), ∀ a ∈ F,
          ‖DoubleCentralizer.conjStarAlgAut u (φ a) - ψ a‖ < ε := by
  simp only [multiplierApproximatelyUnitarilyEquivalent_iff_coeHom,
    approximatelyUnitarilyEquivalent_def, NonUnitalStarAlgHom.comp_apply,
    DoubleCentralizer.coeHom_apply, DoubleCentralizer.norm_mul_coe_mul_star_sub_coe]

namespace MultiplierApproximatelyUnitarilyEquivalent

variable {φ ψ χ : A →⋆ₙₐ[ℂ] B}

/-- Conjugacy by a fixed unitary multiplier gives the multiplier-unitary relation. -/
theorem of_unitary (u : unitary 𝓜(ℂ, B))
    (h : ∀ a, DoubleCentralizer.conjStarAlgAut u (φ a) = ψ a) :
    MultiplierApproximatelyUnitarilyEquivalent φ ψ :=
  (multiplierApproximatelyUnitarilyEquivalent_iff φ ψ).2 fun _ _ hε ↦
    ⟨u, fun a _ ↦ by simpa [h a] using hε⟩

/-- The multiplier-unitary relation is reflexive. -/
@[refl, simp]
theorem refl (φ : A →⋆ₙₐ[ℂ] B) : MultiplierApproximatelyUnitarilyEquivalent φ φ :=
  ApproximatelyUnitarilyEquivalent.refl _

/-- The multiplier-unitary relation is symmetric. -/
@[symm]
theorem symm (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ) :
    MultiplierApproximatelyUnitarilyEquivalent ψ φ :=
  ApproximatelyUnitarilyEquivalent.symm h

/-- The multiplier-unitary relation is transitive. -/
@[trans]
theorem trans (h₁ : MultiplierApproximatelyUnitarilyEquivalent φ ψ)
    (h₂ : MultiplierApproximatelyUnitarilyEquivalent ψ χ) :
    MultiplierApproximatelyUnitarilyEquivalent φ χ :=
  ApproximatelyUnitarilyEquivalent.trans h₁ h₂

/-- The multiplier-unitary relation is an equivalence relation. -/
theorem equivalence :
    Equivalence (MultiplierApproximatelyUnitarilyEquivalent (A := A) (B := B)) :=
  ⟨refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Precomposition with any star homomorphism preserves the multiplier-unitary relation. -/
theorem precomp (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ) (ρ : C →⋆ₙₐ[ℂ] A) :
    MultiplierApproximatelyUnitarilyEquivalent (φ.comp ρ) (ψ.comp ρ) := by
  rw [multiplierApproximatelyUnitarilyEquivalent_iff_coeHom, ← NonUnitalStarAlgHom.comp_assoc,
    ← NonUnitalStarAlgHom.comp_assoc]
  exact ApproximatelyUnitarilyEquivalent.precomp h ρ

/-- Postcomposition with a nondegenerate star homomorphism
$`\rho : B \to \mathcal{M}(\mathbb{C}, C)` carries the multiplier-unitary relation to approximate
unitary equivalence with unitaries of $`\mathcal{M}(\mathbb{C}, C)`. Nondegeneracy is what lets
{lean}`ρ` extend unitally to $`\mathcal{M}(\mathbb{C}, B)`. -/
theorem postcomp_multiplier (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ)
    {ρ : B →⋆ₙₐ[ℂ] 𝓜(ℂ, C)} (hρ : ρ.IsMultiplierNondegenerate) :
    ApproximatelyUnitarilyEquivalent (ρ.comp φ) (ρ.comp ψ) :=
  ApproximatelyUnitarilyEquivalent.postcomp_of_comp_eq h
    (ρ.extendToMultiplier hρ).toNonUnitalStarAlgHom
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp)

/-- Postcomposition with a nondegenerate star homomorphism $`\rho : B \to C` preserves the
multiplier-unitary relation: the unital extension of {lean}`ρ` to the multiplier algebras carries
implementing unitaries to implementing unitaries. -/
theorem postcomp (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ) (ρ : B →⋆ₙₐ[ℂ] C)
    (hρ : ((DoubleCentralizer.coeHom (𝕜 := ℂ)).comp ρ).IsMultiplierNondegenerate) :
    MultiplierApproximatelyUnitarilyEquivalent (ρ.comp φ) (ρ.comp ψ) := by
  simpa only [multiplierApproximatelyUnitarilyEquivalent_iff_coeHom,
    NonUnitalStarAlgHom.comp_assoc] using h.postcomp_multiplier hρ

/-- Maps related by the multiplier-unitary relation have the same pointwise norm. -/
theorem norm_eq (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ) (a : A) :
    ‖φ a‖ = ‖ψ a‖ := by
  simpa only [NonUnitalStarAlgHom.comp_apply, DoubleCentralizer.coeHom_apply,
    DoubleCentralizer.norm_coe] using ApproximatelyUnitarilyEquivalent.norm_eq h a

/-- The multiplier-unitary relation preserves injectivity. -/
theorem injective_iff (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ) :
    Function.Injective φ ↔ Function.Injective ψ := by
  have hi : Function.Injective (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := B)) :=
    DoubleCentralizer.coe_injective
  simpa only [NonUnitalStarAlgHom.coe_comp, hi.of_comp_iff] using
    ApproximatelyUnitarilyEquivalent.injective_iff h

/-- A net of unitary multipliers whose conjugates of {lean}`φ` converge pointwise to {lean}`ψ` gives
the multiplier-unitary relation. The filter must be nontrivial; no separability is needed. -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (u : ι → unitary 𝓜(ℂ, B))
    (h : ∀ a, Tendsto (fun i ↦ DoubleCentralizer.conjStarAlgAut (u i) (φ a)) l (𝓝 (ψ a))) :
    MultiplierApproximatelyUnitarilyEquivalent φ ψ :=
  ApproximatelyUnitarilyEquivalent.of_tendsto u fun a ↦ by
    simpa only [NonUnitalStarAlgHom.comp_apply, DoubleCentralizer.coeHom_apply,
      ← DoubleCentralizer.coe_conjStarAlgAut_apply, DoubleCentralizer.tendsto_coe_iff] using h a

/-- For a separable source, the multiplier-unitary relation is equivalent to pointwise
convergence of conjugates along a sequence of unitary multipliers. -/
theorem iff_exists_unitary_seq [TopologicalSpace.SeparableSpace A] :
    MultiplierApproximatelyUnitarilyEquivalent φ ψ ↔
      ∃ u : ℕ → unitary 𝓜(ℂ, B), ∀ a,
        Tendsto (fun n ↦ DoubleCentralizer.conjStarAlgAut (u n) (φ a)) atTop (𝓝 (ψ a)) := by
  simp only [multiplierApproximatelyUnitarilyEquivalent_iff_coeHom,
    ApproximatelyUnitarilyEquivalent.iff_exists_unitary_seq, NonUnitalStarAlgHom.comp_apply,
    DoubleCentralizer.coeHom_apply, ← DoubleCentralizer.coe_conjStarAlgAut_apply,
    DoubleCentralizer.tendsto_coe_iff]

/-- The relation implemented by unitaries of the minimal unitization {lean}`Unitization ℂ B`, that
is the target-unitary relation for the composites with {lean}`B → Unitization ℂ B`, implies the
multiplier-unitary relation. -/
theorem of_unitization
    (h : ApproximatelyUnitarilyEquivalent ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp φ)
      ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp ψ)) :
    MultiplierApproximatelyUnitarilyEquivalent φ ψ :=
  ApproximatelyUnitarilyEquivalent.postcomp_of_comp_eq h _
    (Unitization.starLift_comp_inr (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := B)))

end MultiplierApproximatelyUnitarilyEquivalent

/-- For a unital target, implementing unitaries may be taken in {lean}`B` or in
$`\mathcal{M}(\mathbb{C}, B)`: the multiplier-unitary relation coincides with the target-unitary
relation, since {lean}`B` is isomorphic to its multiplier algebra. -/
theorem multiplierApproximatelyUnitarilyEquivalent_iff_approximatelyUnitarilyEquivalent
    {B : Type*} [CStarAlgebra B] {φ ψ : A →⋆ₙₐ[ℂ] B} :
    MultiplierApproximatelyUnitarilyEquivalent φ ψ ↔ ApproximatelyUnitarilyEquivalent φ ψ := by
  rw [multiplierApproximatelyUnitarilyEquivalent_iff_coeHom]
  constructor
  · intro h
    simpa only [NonUnitalStarAlgHom.id_comp] using
      ApproximatelyUnitarilyEquivalent.postcomp_of_comp_eq (κ := NonUnitalStarAlgHom.id ℂ B) h
        (DoubleCentralizer.coeStarAlgEquiv ℂ B).symm.toNonUnitalStarAlgHom (by simp)
  · intro h
    simpa only [DoubleCentralizer.coeStarAlgEquiv_toNonUnitalStarAlgHom] using
      ApproximatelyUnitarilyEquivalent.postcomp h
        (DoubleCentralizer.coeStarAlgEquiv ℂ B).toNonUnitalStarAlgHom

end TauCeti
