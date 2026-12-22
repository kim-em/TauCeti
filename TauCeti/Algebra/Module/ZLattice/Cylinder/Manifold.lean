/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Cylinder
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Topology.Algebra.Module.Quotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotients by discrete subgroups are cylinders $`T^r \times \mathbb{R}^{n-r}` as manifolds

Let $`L` be a discrete subgroup of a finite-dimensional real normed space $`E`, and let $`B` be a
real basis of $`E` indexed by $`\iota \oplus \kappa` whose vectors $`B(\operatorname{inl}(i))` span
$`L` over $`\mathbb{Z}`; every discrete subgroup has such an adapted basis
({name}`AddSubgroup.exists_basis_span_range_comp_inl_eq`). Cylinder coordinates, the
$`\iota`-coordinates in $`B` reduced modulo one and the $`\kappa`-coordinates, identify the quotient
with a cylinder as topological groups ({name}`Module.Basis.quotientCylinderEquiv`):

$`E / L \simeq (\mathbb{R} / \mathbb{Z})^{\iota} \times \mathbb{R}^{\kappa}`.

This file shows that this identification is a $`C^n` diffeomorphism for every $`n`, analytic
included, for the quotient manifold structure of the orbit space of translation by $`L`
({name}`AddAction.instIsManifoldQuotient`) and the product of the torus
$`(\mathbb{R} / \mathbb{Z})^{\iota}`, modelled on the product model {name}`ModelWithCorners.pi` of
copies of {lean}`modelWithCornersSelf ℝ ℝ`, with the vector space $`\mathbb{R}^{\kappa}`
({forward}`Module.Basis.orbitRelQuotientCylinderDiffeomorph`).

Both directions are smooth because both are linear maps read through local diffeomorphisms: the
orbit projection $`E \to E / L` is a surjective local diffeomorphism
({name}`TauCeti.isLocalDiffeomorph_addQuotientMk`), and composed with it the cylinder map is the
linear coordinate map of $`B` followed by reduction modulo one on the $`\iota`-coordinates; the map
$`(t, y) \mapsto (([t_i])_i, y)` from $`\mathbb{R}^{\iota} \times \mathbb{R}^{\kappa}` onto the
cylinder is a surjective local diffeomorphism ({name}`AddCircle.isLocalDiffeomorph_coe_pi`), and
composed with it the inverse map is the linear map
$`(t, y) \mapsto \sum_i t_i B(\operatorname{inl}(i)) + \sum_k y_k B(\operatorname{inr}(k))` followed
by the orbit projection. Smoothness descends along surjective local diffeomorphisms
({name}`IsLocalDiffeomorph.contMDiff_comp_iff`).

For a full lattice ($`\kappa` empty) the quotient is a torus; in general the rank $`|\iota|` of $`L`
may be smaller than the dimension of $`E`, and the quotient is a noncompact cylinder.

## Main definitions

* {forward}`Module.Basis.orbitRelQuotientCylinderDiffeomorph`: the $`C^n` diffeomorphism
  $`E / L \simeq (\mathbb{R} / \mathbb{Z})^{\iota} \times \mathbb{R}^{\kappa}` of cylinder
  coordinates.

## Main results

* {forward}`Module.Basis.orbitRelQuotientCylinderDiffeomorph_apply_mk`: it sends the orbit of $`x`
  to the cylinder coordinates of $`x`.
* {forward}`Module.Basis.orbitRelQuotientCylinderDiffeomorph_symm_apply`: its inverse sends reduced
  coordinates $`t` and coordinates $`y` to the orbit of the vector with coordinates $`t` and $`y`.

## References

* N. Bourbaki, _General Topology_, Chapter VII, § 1, no. 2, Theorem 2 (discrete subgroups of
  $`\mathbb{R}^n` and the quotients $`T^r \times \mathbb{R}^{n-r}`).
* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in Mathematics
  218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
-/

public section

noncomputable section

open Module Submodule
open scoped Manifold ContDiff

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Basis (ι ⊕ κ) ℝ E)
  {L : Submodule ℤ E} (hL : L = span ℤ (Set.range (B ∘ Sum.inl)))

include hL

omit [Fintype ι] [Fintype κ] in
/-- Cylinder coordinates on the orbit space of translation by {lean}`L`: the isomorphism of
topological groups {name}`Module.Basis.quotientCylinderEquiv` read on the orbit space through
{name}`Submodule.orbitRelQuotientContinuousAddEquiv`. The two compose because the quotient $`E / L`
by the submodule and the quotient {lean}`E ⧸ L.toAddSubgroup` by its underlying subgroup are the
same type, by structure projections. -/
private def orbitRelQuotientCylinderEquiv :
    AddAction.orbitRel.Quotient L E ≃ₜ+ UnitAddTorus ι × (κ → ℝ) :=
  L.orbitRelQuotientContinuousAddEquiv.trans
    (B.quotientCylinderEquiv (L := L.toAddSubgroup) (by rw [hL]))

omit [Fintype ι] [Fintype κ] in
/-- In cylinder coordinates, the orbit of {lean}`x` under translation by {lean}`L` is sent to the
cylinder coordinates of {lean}`x`. -/
private theorem orbitRelQuotientCylinderEquiv_apply_mk (x : E) :
    B.orbitRelQuotientCylinderEquiv hL (Quotient.mk (AddAction.orbitRel L E) x) =
      B.cylinderCoordinates x :=
  (congrArg (B.quotientCylinderEquiv (L := L.toAddSubgroup) (by rw [hL]))
    (L.orbitRelQuotientContinuousAddEquiv_mk x)).trans
    (B.quotientCylinderEquiv_apply_mk (L := L.toAddSubgroup) _ x)

omit [Fintype ι] [Fintype κ] in
/-- The inverse cylinder coordinates send reduced coordinates {lean}`t` and coordinates {lean}`y` to
the orbit of the vector with coordinates {lean}`t` and {lean}`y`. -/
private theorem orbitRelQuotientCylinderEquiv_symm_apply [Finite ι] [Finite κ]
    (t : ι → ℝ) (y : κ → ℝ) :
    (B.orbitRelQuotientCylinderEquiv hL).symm (fun i ↦ (t i : UnitAddCircle), y) =
      Quotient.mk (AddAction.orbitRel L E) (B.equivFun.symm (Sum.elim t y)) :=
  (congrArg L.orbitRelQuotientContinuousAddEquiv.symm
    (B.quotientCylinderEquiv_symm_apply (L := L.toAddSubgroup) _ t y)).trans
    (L.orbitRelQuotientContinuousAddEquiv_symm_mk _)

variable [DiscreteTopology L] (n : ℕ∞ω)

/-- Cylinder coordinates on the orbit space are smooth: composed with the orbit projection, they
are the linear coordinate map of {lean}`B` followed by reduction modulo one on the torus factor. -/
private theorem contMDiff_orbitRelQuotientCylinderEquiv :
    ContMDiff 𝓘(ℝ, E) ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) n
      (B.orbitRelQuotientCylinderEquiv hL) := by
  refine (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, E)) (n := n)).contMDiff_comp_iff
    Quotient.mk_surjective le_rfl |>.1 ?_
  have h : ⇑(B.orbitRelQuotientCylinderEquiv hL) ∘ Quotient.mk (AddAction.orbitRel L E) = fun x ↦
      ((fun i ↦ ((B.coord (.inl i) x : ℝ) : UnitAddCircle)), fun k ↦ B.coord (.inr k) x) := by
    funext x
    rw [Function.comp_apply, B.orbitRelQuotientCylinderEquiv_apply_mk hL]
    ext i <;> simp
  rw [h]
  exact ((AddCircle.contMDiff_coe_pi (fun _ ↦ 1) n).comp
    (ContinuousLinearMap.pi fun i ↦ (B.coord (.inl i)).toContinuousLinearMap).contMDiff).prodMk
    (ContinuousLinearMap.pi fun k ↦ (B.coord (.inr k)).toContinuousLinearMap).contMDiff

/-- The inverse cylinder coordinates are smooth: composed with the covering map
$`\mathbb{R}^{\iota} \times \mathbb{R}^{\kappa} \to (\mathbb{R} / \mathbb{Z})^{\iota} \times \mathbb{R}^{\kappa}`,
they are the orbit projection of the vector with the given coordinates, a linear function of them.
-/
private theorem contMDiff_orbitRelQuotientCylinderEquiv_symm :
    ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) 𝓘(ℝ, E) n
      (B.orbitRelQuotientCylinderEquiv hL).symm := by
  -- The covering map, reduction modulo one on the first factor, is a surjective local
  -- diffeomorphism.
  have hq : IsLocalDiffeomorph (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, κ → ℝ))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)) n
      (Prod.map (fun t : ι → ℝ ↦ fun i ↦ (t i : UnitAddCircle)) (id : (κ → ℝ) → κ → ℝ)) :=
    (AddCircle.isLocalDiffeomorph_coe_pi (fun _ ↦ 1) n).prodMap
      (Diffeomorph.refl 𝓘(ℝ, κ → ℝ) (κ → ℝ) n).isLocalDiffeomorph
  have hqs : Function.Surjective
      (Prod.map (fun t : ι → ℝ ↦ fun i ↦ (t i : UnitAddCircle)) (id : (κ → ℝ) → κ → ℝ)) :=
    (Function.Surjective.piMap fun _ ↦ QuotientAddGroup.mk_surjective).prodMap
      Function.surjective_id
  refine (hq.contMDiff_comp_iff hqs le_rfl).1 ?_
  -- The vector with coordinates `(t, y)` is their image under a linear equivalence.
  have h : ⇑(B.orbitRelQuotientCylinderEquiv hL).symm ∘
        Prod.map (fun t : ι → ℝ ↦ fun i ↦ (t i : UnitAddCircle)) (id : (κ → ℝ) → κ → ℝ) =
      Quotient.mk (AddAction.orbitRel L E) ∘
        ⇑(((ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ fun _ ↦ ℝ).symm.trans
          B.equivFun.toContinuousLinearEquiv.symm : (ι → ℝ) × (κ → ℝ) →L[ℝ] E)) := by
    funext ⟨t, y⟩
    -- The inverse of `ContinuousLinearEquiv.sumPiEquivProdPi` is `Sum.rec`, which agrees with
    -- `Sum.elim` on both summands.
    have hs : (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ fun _ ↦ ℝ).symm (t, y) =
        Sum.elim t y := by
      ext (i | k) <;> rfl
    simpa [hs] using B.orbitRelQuotientCylinderEquiv_symm_apply hL t y
  rw [h]
  -- `(fst, snd)` passes from the product model to the model of the product vector space.
  exact (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, E)) (n := n)).contMDiff.comp
    ((ContinuousLinearMap.contMDiff _).comp (contMDiff_fst.prodMk_space contMDiff_snd))

/-- *Cylinder coordinates are a $`C^n` diffeomorphism.* If {lean}`L` is the integer span of the
vectors $`B(\operatorname{inl}(i))` of a real basis {lean}`B` of {lean}`E` indexed by
$`\iota \oplus \kappa`, reducing the {lean}`ι`-coordinates in {lean}`B` modulo one and keeping the
{lean}`κ`-coordinates identifies the orbit space $`E / L` of translation by {lean}`L` with the
cylinder $`(\mathbb{R} / \mathbb{Z})^{\iota} \times \mathbb{R}^{\kappa}`, as $`C^n` manifolds, for
every {lean}`n` (analytic included). The underlying isomorphism of topological groups is
{name}`Module.Basis.quotientCylinderEquiv`, read on the orbit space through
{name}`Submodule.orbitRelQuotientContinuousAddEquiv`. -/
def orbitRelQuotientCylinderDiffeomorph :
    AddAction.orbitRel.Quotient L E ≃ₘ^n⟮𝓘(ℝ, E),
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, κ → ℝ)⟯ UnitAddTorus ι × (κ → ℝ) :=
  { toEquiv := (B.orbitRelQuotientCylinderEquiv hL).toEquiv
    contMDiff_toFun := B.contMDiff_orbitRelQuotientCylinderEquiv hL n
    contMDiff_invFun := B.contMDiff_orbitRelQuotientCylinderEquiv_symm hL n }

/-- The cylinder diffeomorphism sends the orbit of {lean}`x` to the cylinder coordinates of
{lean}`x`: the {lean}`ι`-coordinates of {lean}`x` in {lean}`B` modulo one, and its
{lean}`κ`-coordinates. -/
@[simp]
theorem orbitRelQuotientCylinderDiffeomorph_apply_mk (x : E) :
    B.orbitRelQuotientCylinderDiffeomorph hL n (Quotient.mk (AddAction.orbitRel L E) x) =
      B.cylinderCoordinates x :=
  B.orbitRelQuotientCylinderEquiv_apply_mk hL x

/-- The inverse of the cylinder diffeomorphism sends reduced coordinates {lean}`t` and coordinates
{lean}`y` to the orbit of the vector with coordinates {lean}`t` and {lean}`y` in the basis
{lean}`B`. -/
@[simp]
theorem orbitRelQuotientCylinderDiffeomorph_symm_apply (t : ι → ℝ) (y : κ → ℝ) :
    (B.orbitRelQuotientCylinderDiffeomorph hL n).symm (fun i ↦ (t i : UnitAddCircle), y) =
      Quotient.mk (AddAction.orbitRel L E) (B.equivFun.symm (Sum.elim t y)) :=
  B.orbitRelQuotientCylinderEquiv_symm_apply hL t y

end Module.Basis
