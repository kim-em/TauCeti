/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
public import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Exponential.Classification
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie map of a conjugated homomorphism

Let $`\varphi : K \to G` be a smooth homomorphism of Lie groups and $`g \in G`. The homomorphism
$`\psi x = g \varphi(x) g^{-1}` has differential $`d\psi = \operatorname{Ad}(g) \circ d\varphi` at
the identity ({forward}`ContMDiffMonoidMorphism.lieMap_eq_Ad_comp_of_apply_eq`, and
{forward}`ContMDiffMonoidMorphism.lieMap_conj` for {name}`ContMDiffMonoidMorphism.conj`): both sides
carry the one-parameter subgroup $`\exp(t X)` of $`K` to the one-parameter subgroup
$`g \exp(t\, d\varphi(X)) g^{-1} = \exp(t \operatorname{Ad}(g)(d\varphi(X)))` of $`G`, and a
one-parameter subgroup determines its generator. In particular, conjugating a homomorphism by $`g`
transports the data read off from its differential, for instance the coroot and root vectors of a
rank-one homomorphism $`\operatorname{SU}(2) \to G`, by $`\operatorname{Ad}(g)`.
-/

public section

noncomputable section

open TauCeti.Lie
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [LieGroup I' ∞ K]

namespace ContMDiffMonoidMorphism

/-- *The Lie map of a conjugated homomorphism.* If the smooth homomorphisms
$`\varphi \psi : K \to G` satisfy $`\psi x = g \varphi(x) g^{-1}` for every $`x`, then
$`d\psi = \operatorname{Ad}(g) \circ d\varphi`. -/
theorem lieMap_eq_Ad_comp_of_apply_eq (φ ψ : ContMDiffMonoidMorphism I' I ∞ K G) (g : G)
    (h : ∀ x, ψ x = g * φ x * g⁻¹) :
    lieMap ψ = (Ad (I := I) g).toLieHom.comp (lieMap φ) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space K := I'.t2Space_of_lieGroup ∞
  refine LieHom.ext fun X ↦ oneParameterSubgroup_injective (I := I) (G := G) ?_
  ext t
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← map_lieExp, h, map_lieExp, conj_lieExp, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    ← map_smul, ← map_smul]

/-- *The Lie map of a conjugate.* The differential of
$`\operatorname{conj}(\varphi, g) : x \mapsto g \varphi(x) g^{-1}` is
$`\operatorname{Ad}(g) \circ d\varphi`. -/
theorem lieMap_conj (φ : ContMDiffMonoidMorphism I' I ∞ K G) (g : G) :
    lieMap (φ.conj g) = (Ad (I := I) g).toLieHom.comp (lieMap φ) :=
  lieMap_eq_Ad_comp_of_apply_eq φ _ g (φ.conj_apply g)

end ContMDiffMonoidMorphism
