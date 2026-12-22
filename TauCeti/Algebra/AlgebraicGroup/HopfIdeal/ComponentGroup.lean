/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Functor
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Component groups of closed subgroups

Let $`G = \operatorname{Spec} H` be an affine group of finite type over an algebraically closed
field $`k` and let $`N \subseteq G` be the closed subgroup cut out by a Hopf ideal $`I`. Its
component group $`\pi_0(N)` is the group of connected components of $`\operatorname{Spec} (H / I)`,
with the group structure {name}`TauCeti.FiniteTypeCommHopfAlgCat.instGroupConnectedComponents`. This
file describes it through the rational points of $`N`, viewed inside $`G(k)`:

* {forward}`TauCeti.HopfIdeal.ComponentGroup` of $`I` is $`\pi_0(N)`, a finite group.
* {forward}`TauCeti.HopfIdeal.rationalComponentMap` of $`I`, a group homomorphism
  $`N(k) \to \pi_0(N)`, sends a rational point of $`N` to its connected component. It is
  surjective, and its kernel is $`N^\circ(k)`, the rational points of the identity component
  {name}`TauCeti.HopfIdeal.identityComponent` of $`I`. Hence
  $`\pi_0(N) \simeq_{*} N(k) / N^\circ(k)`
  ({forward}`TauCeti.HopfIdeal.quotientMulEquivComponentGroup`).
* {forward}`TauCeti.HopfIdeal.componentGroupInclusion` of $`I`, a group homomorphism
  $`\pi_0(N) \to \pi_0(G)`, is induced by the inclusion $`N \subseteq G`.
* {forward}`TauCeti.HopfIdeal.componentGroupConjugationEquiv` is the isomorphism
  $`\pi_0(N) \simeq_{*} \pi_0(gNg^{-1})` induced by conjugation by a rational point $`g`; on
  rational points it sends the component of $`n` to the component of $`gng^{-1}`.
* {forward}`TauCeti.HopfIdeal.componentGroupMap` of $`I`, $`J`, $`f` and $`h`, a group
  homomorphism $`\pi_0(N') \to \pi_0(N)`, is induced by a homomorphism $`\varphi : G' \to G`
  mapping the closed subgroup $`N'` cut out by $`J` into $`N`. It is surjective when the
  coordinate map of $`\varphi` is injective and $`N'` is the inverse image of
  $`N` ({forward}`TauCeti.HopfIdeal.componentGroupMap_surjective`).

These are the maps by which component groups of particular closed subgroups, such as
centralizers, are compared under inclusion, conjugation and homomorphisms.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Proposition 2.37 and Section 5.
* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_,
  Van Nostrand Reinhold, 1993, §6.1, for component groups of centralizers.
* {forward (full := TauCeti.HopfIdeal.componentGroupConjugationEquiv_mk)}`componentGroupConjugationEquiv_mk`
  and
  {forward (full := TauCeti.HopfIdeal.componentGroupConjugationEquiv_quotient_rationalComponentMap)}`componentGroupConjugationEquiv_quotient_rationalComponentMap`
  are adapted from the closed Tau Ceti pull request
  https://github.com/TauCetiProject/TauCeti/pull/24762.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u

open FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The component group $`\pi_0(N)` of the closed subgroup $`N` cut out by {lean}`I`: the connected
components of $`\operatorname{Spec} (H / I)`. -/
abbrev ComponentGroup (I : HopfIdeal k H) : Type u :=
  ConnectedComponents (PrimeSpectrum (quotient H I))

variable [IsAlgClosed k]

/-- The group structure on $`\pi_0(N)` is that of the component group of the finite-type affine
group $`H / I`. Instance search does not see through the bundled quotient {lean}`quotient H I`, so
the instance is restated here. -/
noncomputable instance (I : HopfIdeal k H) : Group I.ComponentGroup :=
  instGroupConnectedComponents (quotient H I)

section RationalComponentMap

/-- The component map of the closed subgroup $`N` cut out by {lean}`I`: a rational point of $`N`,
viewed in $`G(k)`, goes to the connected component of $`\operatorname{Spec} (H / I)` containing it.
-/
noncomputable def rationalComponentMap (I : HopfIdeal k H) :
    CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) →* I.ComponentGroup :=
  (FiniteTypeCommHopfAlgCat.rationalComponentMap (quotient H I)).comp
    (CommHopfAlgCat.quotientPointsSubgroupIso H.obj I (CommAlgCat.of k k)).inv.hom

/-- The component map of {lean}`I` is the rational component map of the finite-type affine group
$`H / I`, applied to the point of $`H / I` through which {lean}`n` factors. -/
theorem rationalComponentMap_apply (I : HopfIdeal k H)
    (n : CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) :
    I.rationalComponentMap n =
      FiniteTypeCommHopfAlgCat.rationalComponentMap (quotient H I)
        (CommHopfAlgCat.liftQuotientPoint H.obj I (CommAlgCat.of k k) n
          ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj I _
            (n : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k))).mp n.property)) :=
  congrArg (FiniteTypeCommHopfAlgCat.rationalComponentMap (quotient H I))
    (CommHopfAlgCat.quotientPointsSubgroupIso_inv_apply H.obj I _ n)

/-- On an included point of $`H / I`, the component map of {lean}`I` is the rational component map
of the finite-type affine group $`H / I`. -/
@[simp]
theorem rationalComponentMap_quotientPointsHom (I : HopfIdeal k H)
    (f : HopfAlgebra.points (R := k) (H := quotient H I) (CommAlgCat.of k k)) :
    I.rationalComponentMap
        ⟨CommHopfAlgCat.quotientPointsHom H.obj I (CommAlgCat.of k k) f,
          CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H.obj I _ f⟩ =
      FiniteTypeCommHopfAlgCat.rationalComponentMap (quotient H I) f := by
  rw [HopfIdeal.rationalComponentMap_apply,
    (CommHopfAlgCat.liftQuotientPoint_eq_iff _ _ _ _ _ f).mpr rfl]

/-- Every connected component of a closed subgroup contains a rational point. -/
theorem rationalComponentMap_surjective (I : HopfIdeal k H) :
    Function.Surjective I.rationalComponentMap := by
  intro c
  obtain ⟨f, rfl⟩ := FiniteTypeCommHopfAlgCat.rationalComponentMap_surjective _ c
  exact ⟨_, rationalComponentMap_quotientPointsHom I f⟩

/-- A rational point of the closed subgroup $`N` cut out by {lean}`I` lies in the identity component
of $`N` exactly when it is a rational point of $`N^\circ`. -/
@[simp]
theorem rationalComponentMap_eq_one_iff (I : HopfIdeal k H)
    (n : CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) :
    I.rationalComponentMap n = 1 ↔
      (n : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) ∈
        CommHopfAlgCat.quotientPointsSubgroup H.obj I.identityComponent (CommAlgCat.of k k) := by
  rw [HopfIdeal.rationalComponentMap_apply,
    FiniteTypeCommHopfAlgCat.rationalComponentMap_eq_one_iff,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff (quotient H I).obj,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj I.identityComponent]
  -- `N°` is cut out in `G` by the functions whose restriction to `N` vanishes on `N°`.
  constructor
  · intro h x hx
    have hx' := h _ ((mem_identityComponent I x).mp hx)
    rwa [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
      CommHopfAlgCat.liftQuotientPoint_mk] at hx'
  · intro h y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [CommHopfAlgCat.liftQuotientPoint_mk]
    exact h x ((mem_identityComponent I x).mpr
      (by rwa [CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk]))

/-- The kernel of the component map of $`N` consists of the rational points of $`N^\circ`. -/
theorem ker_rationalComponentMap (I : HopfIdeal k H) :
    I.rationalComponentMap.ker =
      (CommHopfAlgCat.quotientPointsSubgroup H.obj I.identityComponent
        (CommAlgCat.of k k)).subgroupOf
        (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, rationalComponentMap_eq_one_iff]

/-- The identity-component points $`N^\circ(k)` form a normal subgroup of $`N(k)`. -/
instance normal_quotientPointsSubgroup_identityComponent_subgroupOf (I : HopfIdeal k H) :
    ((CommHopfAlgCat.quotientPointsSubgroup H.obj I.identityComponent
        (CommAlgCat.of k k)).subgroupOf
        (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k))).Normal :=
  I.ker_rationalComponentMap ▸ MonoidHom.normal_ker _

/-- *The component group of a closed subgroup on rational points.* The component group of the
closed subgroup $`N` cut out by {lean}`I` is $`N(k) / N^\circ(k)`. -/
noncomputable def quotientMulEquivComponentGroup (I : HopfIdeal k H) :
    CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k) ⧸
        (CommHopfAlgCat.quotientPointsSubgroup H.obj I.identityComponent
          (CommAlgCat.of k k)).subgroupOf
          (CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ≃*
      I.ComponentGroup :=
  (QuotientGroup.quotientMulEquivOfEq I.ker_rationalComponentMap.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ I.rationalComponentMap_surjective)

/-- The isomorphism $`N(k) / N^\circ(k) \simeq_{*} \pi_0(N)` sends the class of {lean}`n` to its
component. -/
@[simp]
theorem quotientMulEquivComponentGroup_mk (I : HopfIdeal k H)
    (n : CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) :
    I.quotientMulEquivComponentGroup (QuotientGroup.mk n) = I.rationalComponentMap n :=
  (rfl)

/-- If the coordinate morphism $`u : H / I \longrightarrow K / J` is induced by an algebra map
$`F : H \to K`, then $`\pi_0(u)` sends the component of a rational point {lean}`n` of {lean}`J` to
the component of the point $`n \circ F` of {lean}`I`. -/
private theorem mapComponentGroup_rationalComponentMap_of_mk
    {K : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H} {J : HopfIdeal k K}
    (u : quotient H I ⟶ quotient K J) (F : H →ₐ[k] K)
    (hu : ∀ a : H, toBialgHom u (Ideal.Quotient.mk I.toIdeal a) =
      Ideal.Quotient.mk J.toIdeal (F a))
    (n : CommHopfAlgCat.quotientPointsSubgroup K.obj J (CommAlgCat.of k k))
    (m : CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k))
    (hm : (m : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) =
      toConv ((n : HopfAlgebra.points (R := k) (H := K) (CommAlgCat.of k k)).ofConv.comp F)) :
    mapComponentGroup u (J.rationalComponentMap n) = I.rationalComponentMap m := by
  rw [HopfIdeal.rationalComponentMap_apply, mapComponentGroup_rationalComponentMap,
    HopfIdeal.rationalComponentMap_apply]
  congr 1
  refine ((CommHopfAlgCat.liftQuotientPoint_eq_iff H.obj I (CommAlgCat.of k k) _ _ _).mpr ?_).symm
  rw [hm]
  apply WithConv.ofConv_injective
  ext a
  rw [CommHopfAlgCat.quotientPointsHom_apply_apply, BialgHom.mapDomain_apply_apply,
    Ideal.Quotient.mkₐ_eq_mk, hu, CommHopfAlgCat.liftQuotientPoint_mk, WithConv.ofConv_toConv,
    AlgHom.comp_apply]

end RationalComponentMap

section Inclusion

/-- The homomorphism from $`\pi_0(N)` to $`\pi_0(G)` induced by the inclusion of the closed subgroup
$`N` cut out by {lean}`I`. It need not be injective. -/
noncomputable def componentGroupInclusion (I : HopfIdeal k H) :
    I.ComponentGroup →* ConnectedComponents (PrimeSpectrum H) :=
  mapComponentGroup (mkQuotient H I)

/-- The inclusion of components sends the component of a rational point {lean}`n` of $`N` to the
component of {lean}`n` in $`G`. -/
@[simp]
theorem componentGroupInclusion_rationalComponentMap (I : HopfIdeal k H)
    (n : CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) :
    I.componentGroupInclusion (I.rationalComponentMap n) =
      FiniteTypeCommHopfAlgCat.rationalComponentMap H n := by
  rw [HopfIdeal.rationalComponentMap_apply, componentGroupInclusion,
    mapComponentGroup_rationalComponentMap]
  have h := CommHopfAlgCat.quotientPointsHom_liftQuotientPoint H.obj I (CommAlgCat.of k k)
    (n : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k))
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff H.obj I _ _).mp n.property)
  rw [CommHopfAlgCat.quotientPointsHom_apply] at h
  rw [BialgHom.mapDomain_apply]
  exact congrArg _ h

end Inclusion

section Conjugation

/-- *Conjugation of component groups.* Conjugation by a rational point {lean}`g` induces an
isomorphism $`\pi_0(N) \simeq_{*} \pi_0(gNg^{-1})`, where $`N` is cut out by {lean}`I` and
$`gNg^{-1}` by {lean}`J = I.conjugate g`. -/
noncomputable def componentGroupConjugationEquiv (I J : HopfIdeal k H)
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) (hJ : J = I.conjugate g) :
    I.ComponentGroup ≃* J.ComponentGroup :=
  mapComponentGroupMulEquiv (I.quotientConjugationIso J g hJ)

/-- On rational points, the conjugation isomorphism sends the component of {lean}`n` to the
component of $`gng^{-1}`. -/
@[simp]
theorem componentGroupConjugationEquiv_rationalComponentMap (I J : HopfIdeal k H)
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) (hJ : J = I.conjugate g)
    (n : CommHopfAlgCat.quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) :
    componentGroupConjugationEquiv I J g hJ (I.rationalComponentMap n) =
      J.rationalComponentMap ⟨g * n * g⁻¹,
        hJ ▸ (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff I g n).mpr n.property⟩ := by
  rw [componentGroupConjugationEquiv, mapComponentGroupMulEquiv_apply]
  -- `gng⁻¹` is the point `n ∘ conj g`, which is what the coordinate isomorphism pulls back to.
  exact mapComponentGroup_rationalComponentMap_of_mk _ (HopfAlgebra.pointConjugationAlgHom g)
    (fun a ↦ by rw [quotientConjugationIso_hom_apply, quotientConjugationEquiv_mk]) _ _
    (HopfAlgebra.comp_pointConjugationAlgHom_self g _).symm

/-- On a represented component, the conjugation isomorphism of component groups is contraction
along the coordinate isomorphism of conjugation. -/
@[simp]
theorem componentGroupConjugationEquiv_mk (I J : HopfIdeal k H)
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) (hJ : J = I.conjugate g)
    (p : PrimeSpectrum (quotient H I)) :
    componentGroupConjugationEquiv I J g hJ (ConnectedComponents.mk p) =
      ConnectedComponents.mk (PrimeSpectrum.comap
        ((I.quotientConjugationEquiv J g hJ).toAlgEquiv : H ⧸ J.toIdeal →+* H ⧸ I.toIdeal) p) := by
  rw [componentGroupConjugationEquiv, mapComponentGroupMulEquiv_apply, mapComponentGroup_mk]
  congr 2
  exact RingHom.ext (quotientConjugationIso_hom_apply I J g hJ)

/-- The conjugation isomorphism of component groups sends the component of a rational point
{lean}`y` of $`N` to the component of the rational point $`gyg^{-1}` of $`gNg^{-1}`. In coordinates,
that point is the composite of {lean}`y` with the coordinate isomorphism of conjugation. -/
theorem componentGroupConjugationEquiv_quotient_rationalComponentMap (I J : HopfIdeal k H)
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) (hJ : J = I.conjugate g)
    (y : HopfAlgebra.points (R := k) (H := quotient H I) (CommAlgCat.of k k)) :
    componentGroupConjugationEquiv I J g hJ (FiniteTypeCommHopfAlgCat.rationalComponentMap _ y) =
      FiniteTypeCommHopfAlgCat.rationalComponentMap _
        (BialgHom.mapDomain (A := k) (I.quotientConjugationEquiv J g hJ).toBialgHom y) := by
  rw [componentGroupConjugationEquiv, mapComponentGroupMulEquiv_apply,
    mapComponentGroup_rationalComponentMap]
  congr 3
  exact BialgHom.ext fun x ↦ quotientConjugationIso_hom_apply I J g hJ x

/-- Conjugation by the identity point induces the identity of $`\pi_0(N)`. -/
@[simp]
theorem componentGroupConjugationEquiv_one (I : HopfIdeal k H) :
    componentGroupConjugationEquiv I I 1 (conjugate_one I).symm =
      MulEquiv.refl I.ComponentGroup := by
  ext c
  obtain ⟨n, rfl⟩ := I.rationalComponentMap_surjective c
  rw [componentGroupConjugationEquiv_rationalComponentMap, MulEquiv.refl_apply]
  congr 1
  exact Subtype.ext (by simp)

/-- Conjugating by {lean}`g` and then by {lean}`g'` is conjugating by $`g' \cdot g`. -/
theorem componentGroupConjugationEquiv_trans (I J L : HopfIdeal k H)
    (g g' : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k))
    (hJ : J = I.conjugate g) (hL : L = J.conjugate g') :
    (componentGroupConjugationEquiv I J g hJ).trans
        (componentGroupConjugationEquiv J L g' hL) =
      componentGroupConjugationEquiv I L (g' * g) (by rw [hL, hJ, conjugate_mul]) := by
  ext c
  obtain ⟨n, rfl⟩ := I.rationalComponentMap_surjective c
  rw [MulEquiv.trans_apply, componentGroupConjugationEquiv_rationalComponentMap,
    componentGroupConjugationEquiv_rationalComponentMap,
    componentGroupConjugationEquiv_rationalComponentMap]
  congr 1
  exact Subtype.ext (by simp [mul_assoc])

end Conjugation

section Map

variable {K : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- *Component groups under homomorphisms.* Let $`\varphi : G' \to G` be a homomorphism of affine
groups with coordinate arrow $`f : H \longrightarrow K`, mapping the closed subgroup $`N'` cut out
by {lean}`J` into the closed subgroup $`N` cut out by {lean}`I` (that is,
{lean}`I.map (toBialgHom f) ≤ J`). Then $`\varphi` induces the homomorphism from $`\pi_0(N')` to
$`\pi_0(N)`. -/
noncomputable def componentGroupMap (I : HopfIdeal k H) (J : HopfIdeal k K) (f : H ⟶ K)
    (h : I.map (toBialgHom f) ≤ J) : J.ComponentGroup →* I.ComponentGroup :=
  mapComponentGroup (quotientMap I J f h)

/-- On rational points, the induced map of component groups sends the component of {lean}`c` to the
component of $`\varphi(c)`. -/
@[simp]
theorem componentGroupMap_rationalComponentMap (I : HopfIdeal k H) (J : HopfIdeal k K)
    (f : H ⟶ K) (h : I.map (toBialgHom f) ≤ J)
    (c : CommHopfAlgCat.quotientPointsSubgroup K.obj J (CommAlgCat.of k k)) :
    componentGroupMap I J f h (J.rationalComponentMap c) =
      I.rationalComponentMap
        ⟨BialgHom.mapDomain (A := k) (toBialgHom f) c,
          CommHopfAlgCat.mapDomain_mem_quotientPointsSubgroup_of_map_le f.hom h _ c.property⟩ :=
  mapComponentGroup_rationalComponentMap_of_mk _ (toBialgHom f) (quotientMap_mk I J f h) _ _
    (BialgHom.mapDomain_apply _ _)

/-- Along the identity morphism, the induced map of component groups is the identity. -/
@[simp]
theorem componentGroupMap_id (I : HopfIdeal k H) (h : I.map (toBialgHom (𝟙 H)) ≤ I) :
    componentGroupMap I I (𝟙 H) h = MonoidHom.id I.ComponentGroup := by
  rw [componentGroupMap, quotientMap_id, quotientMapOfLe_refl, mapComponentGroup_id]

/-- Induced maps of component groups compose contravariantly along composites of
homomorphisms. -/
@[simp]
theorem componentGroupMap_comp {L : FiniteTypeCommHopfAlgCat.{u, u} k} (I : HopfIdeal k H)
    (J : HopfIdeal k K) (M : HopfIdeal k L) (f : H ⟶ K) (g : K ⟶ L)
    (hf : I.map (toBialgHom f) ≤ J) (hg : J.map (toBialgHom g) ≤ M) :
    (componentGroupMap I J f hf).comp (componentGroupMap J M g hg) =
      componentGroupMap I M (f ≫ g) (by
        rw [toBialgHom_comp, ← HopfIdeal.map_map]
        exact (HopfIdeal.map_mono (toBialgHom g) hf).trans hg) := by
  rw [componentGroupMap, componentGroupMap, componentGroupMap, ← mapComponentGroup_comp,
    quotientMap_comp]

/-- *Surjectivity of component group maps.* Let $`\varphi : G' \to G` be a homomorphism of affine
groups whose coordinate map is injective, so that $`\varphi` is surjective on rational points, and
suppose the closed subgroup $`N'` cut out by {lean}`J` is the scheme-theoretic inverse image of the
closed subgroup $`N` cut out by {lean}`I` (that is, {lean}`I.map (toBialgHom f) = J`). Then the
homomorphism from $`\pi_0(N')` to $`\pi_0(N)` is surjective. -/
theorem componentGroupMap_surjective (I : HopfIdeal k H) (J : HopfIdeal k K) (f : H ⟶ K)
    (hf : Function.Injective (toBialgHom f)) (h : I.map (toBialgHom f) = J) :
    Function.Surjective (componentGroupMap I J f h.le) := by
  intro a
  obtain ⟨n, rfl⟩ := I.rationalComponentMap_surjective a
  obtain ⟨(c : HopfAlgebra.points (R := k) (H := K) (CommAlgCat.of k k)), hc⟩ :=
    CommHopfAlgCat.mapPointsFunctor_app_surjective_of_injective k f.hom hf
      (n : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hc
  have hmap : BialgHom.mapDomain (A := k) (toBialgHom f) c = n := by
    rw [BialgHom.mapDomain_apply]
    exact hc
  -- The lift `c` lies in `N'`, since `N'` is the inverse image of `N`.
  have hcJ : c ∈ CommHopfAlgCat.quotientPointsSubgroup K.obj J (CommAlgCat.of k k) := by
    rw [← h, CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff f.hom,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, hc]
    exact n.property
  refine ⟨J.rationalComponentMap ⟨c, hcJ⟩, ?_⟩
  rw [componentGroupMap_rationalComponentMap]
  exact congrArg _ (Subtype.ext hmap)

end Map

end TauCeti.HopfIdeal
