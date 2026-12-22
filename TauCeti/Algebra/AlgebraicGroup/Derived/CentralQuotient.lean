/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Image
public import TauCeti.Algebra.AlgebraicGroup.Derived.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Dimension
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Dimension
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Image
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import scripts.DocRoles

set_option doc.verso true

/-!
# Derived subgroups through central quotients

Let $`f : G \to Q` be a surjective homomorphism of connected reductive groups over a field of
characteristic zero whose kernel is central. This file shows that the derived subgroups
$`G_{\mathrm{der}}` and $`Q_{\mathrm{der}}` have the same dimension, and that containment of the
derived subgroup lifts along $`f`: a closed subgroup $`J \subseteq G` whose image $`f(J)` contains
$`Q_{\mathrm{der}}` itself contains $`G_{\mathrm{der}}`. Over an algebraically closed field, applied
to the identity component $`J^{\circ}`, which is again a closed subgroup, this says that
$`f(J^{\circ}) \supseteq Q_{\mathrm{der}}` implies $`J^{\circ} \supseteq G_{\mathrm{der}}`.

For the dimension statement, $`f` restricts to a homomorphism
$`G_{\mathrm{der}} \to Q_{\mathrm{der}}` whose kernel $`\ker f \cap G_{\mathrm{der}}` is central in
the semisimple group $`G_{\mathrm{der}}`, so lies in its finite centre. For the lifting statement,
let $`D(J)` be the derived subgroup of $`J`. Its image is the derived subgroup of the image,
$`f(D(J)) = D(f(J))`, which contains $`D(Q_{\mathrm{der}}) = Q_{\mathrm{der}}` because semisimple
groups are perfect in characteristic zero. Hence $`D(J)` is a closed subgroup of $`G_{\mathrm{der}}`
of dimension at least $`\dim Q_{\mathrm{der}} = \dim G_{\mathrm{der}}`, and it is all of
$`G_{\mathrm{der}}` because a proper closed subgroup of a connected smooth group has smaller
dimension.

The centrality of the kernel is needed: for $`\det : \operatorname{GL}_2 \to \mathbb{G}_m` and the
diagonal torus $`J`, the image of $`J` contains the trivial derived subgroup of $`\mathbb{G}_m`, but
$`J` does not contain $`\operatorname{SL}_2`.

Everything is stated in coordinate Hopf algebras, where arrows reverse: the coordinate morphism
$`f : Q \longrightarrow G` of $`\operatorname{Spec} G \to \operatorname{Spec} Q` is injective
exactly when the homomorphism is schematically dominant, a closed subgroup is a Hopf ideal, larger
Hopf ideals cut out smaller subgroups, and the image of the closed subgroup cut out by $`J` is cut
out by {name}`TauCeti.HopfIdeal.comap` of $`J` along $`f`.

## Main declarations

* {forward}`TauCeti.reductiveCommHopfAlgProperty.ringKrullDim_derived_eq_of_isCentral`: a central
  quotient of reductive groups preserves the dimension of the derived subgroup.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.comap_mkQuotient_derivedDefiningIdeal_of_le`: a
  closed subgroup of a reductive group containing its derived subgroup has the same derived
  subgroup.
* {forward}`TauCeti.reductiveCommHopfAlgProperty.le_derivedDefiningIdeal_of_comap_le`: a closed
  subgroup whose image under a central quotient contains the derived subgroup of the target
  contains the derived subgroup of the source.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Proposition 8.20, Corollaries 8.21 and 8.23
  (derived subgroups of connected groups).
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195, Proposition 6.7, whose crystalline step uses this lifting.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [CharZero k] {Q G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- *A central quotient preserves the dimension of the derived subgroup.* Let the injective
coordinate morphism $`f : Q \longrightarrow G` represent a surjective homomorphism
$`\operatorname{Spec} G \to \operatorname{Spec} Q` from a reductive group, in characteristic zero,
with central kernel. Then the derived subgroups of $`\operatorname{Spec} G` and
$`\operatorname{Spec} Q` have the same dimension. -/
theorem ringKrullDim_derived_eq_of_isCentral (hG : reductiveCommHopfAlgProperty k G)
    (f : Q.obj ⟶ G.obj) (hf : Function.Injective f.hom)
    (hcent : (kernelHopfIdeal f).IsCentral) :
    ringKrullDim (Q ⧸ (derivedDefiningIdeal (R := k) Q.obj).toIdeal) =
      ringKrullDim (G ⧸ (derivedDefiningIdeal (R := k) G.obj).toIdeal) := by
  let D := derivedDefiningIdeal (R := k) G.obj
  let φ := derivedMap f
  have : Algebra.Smooth k (Q ⧸ (derivedDefiningIdeal (R := k) Q.obj).toIdeal) :=
    (of_injective hG f hf).derived.smooth
  have hdim := ringKrullDim_kernel_add_eq_of_injective φ (derivedMap_injective f hf)
  -- The kernel of `φ` is central in the semisimple derived subgroup, hence lies in its finite
  -- centre, so its coordinate algebra is finite-dimensional.
  have hker : (kernelHopfIdeal φ).IsCentral := by
    rw [kernelHopfIdeal_derivedMap]
    exact hcent.map_of_surjective _ (mkQuotient_surjective G.obj D)
  have hle : centerDefiningIdeal (quotient G.obj D) ≤ kernelHopfIdeal φ :=
    (centerDefiningIdeal_le_iff _ _).mpr hker
  have : Module.Finite k (centerCoordinateHopfAlgebra (quotient G.obj D)) :=
    (semisimple_derived hG).moduleFinite_centerCoordinate
  have : Module.Finite k (quotient (quotient G.obj D) (kernelHopfIdeal φ)) :=
    Module.Finite.of_surjective (quotientMapOfLe _ hle).hom.toLinearMap
      (quotientMapOfLe_surjective _ hle)
  have : IsArtinianRing (quotient (quotient G.obj D) (kernelHopfIdeal φ)) :=
    IsArtinianRing.of_finite k _
  have : Nontrivial (quotient (quotient G.obj D) (kernelHopfIdeal φ)) :=
    Bialgebra.nontrivial k
  rw [ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance, zero_add] at hdim
  exact hdim

/-- *A closed subgroup containing the derived subgroup has the same derived subgroup.* In
characteristic zero, if {lean}`I` cuts out a closed subgroup $`S` of a reductive group
$`\operatorname{Spec} G` that contains the derived subgroup $`G_{\mathrm{der}}`, then the derived
subgroup of $`S`, pulled back to a Hopf ideal of {lean}`G`, is the derived defining ideal of
{lean}`G`: $`D(S) = G_{\mathrm{der}}`. -/
theorem comap_mkQuotient_derivedDefiningIdeal_of_le (hG : reductiveCommHopfAlgProperty k G)
    {I : HopfIdeal k G} (hI : I ≤ derivedDefiningIdeal (R := k) G.obj) :
    (derivedDefiningIdeal (R := k) (quotient G.obj I)).comap (mkQuotient G.obj I).hom =
      derivedDefiningIdeal (R := k) G.obj := by
  refine le_antisymm (fun x hx ↦ ?_) (mkQuotient G.obj I).hom.derivedDefiningIdeal_le_comap
  -- `D(S)` maps into `D(G_der)`, which is trivial.
  have h := HopfIdeal.map_le_iff.mp
    (derivedDefiningIdeal_map_le (quotientMapOfLe G.obj hI).hom) (HopfIdeal.mem_comap.mp hx)
  rw [(semisimple_derived hG).derivedDefiningIdeal_eq_bot, HopfIdeal.mem_bot, mkQuotient_apply,
    quotientMapOfLe_mk] at h
  exact (mkQuotient_eq_zero_iff _ _ x).mp h

/-- *Containment of the derived subgroup lifts through central quotients.* Let the injective
coordinate morphism $`f : Q \longrightarrow G` represent a surjective homomorphism
$`\operatorname{Spec} G \to \operatorname{Spec} Q` from a reductive group, in characteristic zero,
with central kernel, and let {lean}`J` cut out a closed subgroup of $`\operatorname{Spec} G`. If the
image of that subgroup, cut out by {name}`TauCeti.HopfIdeal.comap` of $`J` along $`f`, contains the
derived subgroup of $`\operatorname{Spec} Q`, then the subgroup contains the derived subgroup of
$`\operatorname{Spec} G`.

The subgroup need not be connected. Over an algebraically closed field, applied to
{lean}`J.identityComponent` it gives the statement for identity components. -/
theorem le_derivedDefiningIdeal_of_comap_le (hG : reductiveCommHopfAlgProperty k G)
    (f : Q.obj ⟶ G.obj) (hf : Function.Injective f.hom)
    (hcent : (kernelHopfIdeal f).IsCentral) (J : HopfIdeal k G)
    (hJ : J.comap f.hom ≤ derivedDefiningIdeal (R := k) Q.obj) :
    J ≤ derivedDefiningIdeal (R := k) G.obj := by
  let D := derivedDefiningIdeal (R := k) G.obj
  let DQ := derivedDefiningIdeal (R := k) Q.obj
  have hQ : reductiveCommHopfAlgProperty k Q := of_injective hG f hf
  -- `E` cuts out the derived subgroup `D(J)` of the closed subgroup `J`, inside `Spec G`.
  let E : HopfIdeal k G :=
    (derivedDefiningIdeal (R := k) (quotient G.obj J)).comap (mkQuotient G.obj J).hom
  have hJE : J ≤ E := fun x hx ↦ by
    rw [HopfIdeal.mem_comap, (mkQuotient_eq_zero_iff G.obj J x).mpr hx]
    exact zero_mem _
  have hDE : D ≤ E := (mkQuotient G.obj J).hom.derivedDefiningIdeal_le_comap
  -- `f(D(J)) = D(f(J)) = Q_der`.
  have hEQ : E.comap f.hom = DQ := by
    rw [comap_comap_mkQuotient_derivedDefiningIdeal,
      comap_mkQuotient_derivedDefiningIdeal_of_le hQ hJ]
  refine hJE.trans fun x hxE ↦ by_contra fun hxD ↦ ?_
  -- Dimension count: `D(J) ⊆ G_der` maps onto `Q_der` and `dim Q_der = dim G_der`, but `x`
  -- shows that `D(J)` is a proper closed subgroup of the connected smooth group `G_der`.
  let g := quotientMap DQ E f
    (HopfIdeal.map_le_iff.mpr fun _ hy ↦ HopfIdeal.mem_comap.mp (hEQ.ge hy))
  have hg : Function.Injective g.hom := quotientMap_injective_of_comap_le DQ E f _
    (hEQ ▸ (HopfIdeal.comap_toIdeal E f.hom).ge)
  have : Algebra.Smooth k (Q ⧸ DQ.toIdeal) := hQ.derived.smooth
  have hdim := ringKrullDim_kernel_add_eq_of_injective g hg
  rw [ringKrullDim_derived_eq_of_isCentral hG f hf hcent] at hdim
  have : Nontrivial (quotient (quotient G.obj E) (kernelHopfIdeal g)) := Bialgebra.nontrivial k
  have hle : ringKrullDim (G ⧸ D.toIdeal) ≤ ringKrullDim (G ⧸ E.toIdeal) :=
    hdim ▸ le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
  let E' : HopfIdeal k (quotient G.obj D) := E.map (mkQuotient G.obj D).hom
  have hE' : E' ≠ ⊥ := fun h ↦ hxD <| (mkQuotient_eq_zero_iff G.obj D x).mp <| by
    have hx : (mkQuotient G.obj D).hom x ∈ E' := HopfIdeal.mem_map_of_mem _ hxE
    rwa [h, HopfIdeal.mem_bot] at hx
  have : Algebra.Smooth k (G ⧸ D.toIdeal) := hG.derived.smooth
  have : IsReduced (G ⧸ D.toIdeal) := isReduced_of_smooth k _
  have hsucc := E'.ringKrullDim_quotient_add_one_le hG.derived.geometricallyConnected hE'
  -- The quotient of `G_der` by `D(J)` is the coordinate ring of `D(J)`.
  have heq : ringKrullDim (quotient G.obj D ⧸ E'.toIdeal) = ringKrullDim (G ⧸ E.toIdeal) := by
    rw [HopfIdeal.map_toIdeal]
    exact ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotOfLE (HopfIdeal.toIdeal_le_toIdeal.mpr hDE))
  rw [heq] at hsucc
  rw [HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra D,
    HopfIdeal.ringKrullDim_quotient_eq_finrank_lieSubalgebra E] at hle hsucc
  exact Nat.not_succ_le_self _ (by exact_mod_cast hsucc.trans hle)

end TauCeti.reductiveCommHopfAlgProperty
