/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.JetAlgebra.Basic
public import TauCeti.RingTheory.WeilRestriction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The jet algebra is a Weil restriction

For a commutative ring $`R`, an $`R`-algebra $`A` and $`m : \mathbb{N}`, write $`R[u]/(u^{m+1})` for
the truncated polynomial ring $`R[X]/(X^{m+1})`, which is finite free over $`R`. Both the jet
algebra $`\operatorname{JetAlgebra}(R, A, m)` and the Weil restriction of the scalar extension
$`R[u]/(u^{m+1}) \otimes_{R} A` along $`R[u]/(u^{m+1})` represent the functor of
$`T[u]/(u^{m+1})`-points of $`\operatorname{Spec} A` on $`R`-algebras $`T`: the first by
{name}`TauCeti.JetAlgebra.homEquiv`, the second by
{name}`TauCeti.Algebra.WeilRestriction.tensorHomEquiv` composed with the base change
$`T \otimes_{R} R[u]/(u^{m+1}) \simeq T[u]/(u^{m+1})` ({name}`AdjoinRoot.tensorXPowAlgEquiv'`). This
file builds the resulting isomorphism, so that the jet scheme $`J_m(\operatorname{Spec} A)` is the
Weil restriction
$`\operatorname{Res}_{R[u]/(u^{m+1})/R}(\operatorname{Spec} A \times \operatorname{Spec} R[u]/(u^{m+1}))`.
No finiteness hypothesis on $`A` is needed. Through it, the jet algebra of an algebra of finite
type, resp. of finite presentation, is of finite type, resp. of finite presentation (Vojta,
Corollary 5.3).

## Main definitions

* {forward}`TauCeti.JetAlgebra.weilRestrictionAlgEquiv` applied to $`R`, $`A` and $`m`: the
  $`R`-algebra isomorphism from the jet algebra of order $`m` to the Weil restriction of
  $`R[u]/(u^{m+1}) \otimes_{R} A` along $`R[u]/(u^{m+1})`.

## Main results

* {forward}`TauCeti.JetAlgebra.weilRestrictionAlgEquiv_jetCoord`: the jet coordinate $`a^{(k)}` goes
  to the coefficient of $`u^k` of the universal point at $`1 \otimes a`.
* {forward}`TauCeti.JetAlgebra.homEquiv_comp_weilRestrictionAlgEquiv`: the isomorphism is compatible
  with the universal properties of both sides.
* {forward}`TauCeti.JetAlgebra.weilRestrictionAlgEquiv_comp_map`: the isomorphism is natural in
  $`A`; it identifies {name}`TauCeti.HasseSchmidtAlgebra.map` with
  {name}`TauCeti.Algebra.WeilRestriction.map`.
* {forward}`TauCeti.JetAlgebra.instFiniteType`,
  {forward}`TauCeti.JetAlgebra.instFinitePresentation`: the jet algebra of an algebra of finite type
  (resp. finite presentation) is of finite type (resp. finite presentation).

## References

* P. Vojta, _Jets via Hasse–Schmidt derivations_, in _Diophantine geometry_, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Corollary 1.8 and Corollary 5.3.
* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, §7.6.
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace TauCeti.JetAlgebra

open HasseSchmidtAlgebra TauCeti.Algebra.WeilRestriction
open TauCeti.Algebra (WeilRestriction)

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A] (m : ℕ)

/-- The jet algebra and the Weil restriction of $`R[u]/(u^{m+1}) \otimes_{R} A` represent the same
functor: both classify the $`T[u]/(u^{m+1})`-points of $`\operatorname{Spec} A`. -/
private def homEquivWeil (T : Type*) [CommRing T] [Algebra R T] :
    (JetAlgebra R A m →ₐ[R] T) ≃ (WeilRestriction R (AdjoinRoot (X ^ (m + 1) : R[X]))
      (AdjoinRoot (X ^ (m + 1) : R[X]) ⊗[R] A) →ₐ[R] T) :=
  (homEquiv R A m T).trans
    ((AlgEquiv.arrowCongr AlgEquiv.refl (AdjoinRoot.tensorXPowAlgEquiv' R T (m + 1))).symm.trans
      (tensorHomEquiv R _ A T).symm)

variable {R A m}

private theorem tensorHomEquiv_homEquivWeil {T : Type*} [CommRing T] [Algebra R T]
    (g : JetAlgebra R A m →ₐ[R] T) (a : A) :
    tensorHomEquiv R _ A T (homEquivWeil R A m T g) a =
      (AdjoinRoot.tensorXPowAlgEquiv' R T (m + 1)).symm (homEquiv R A m T g a) := by
  simp only [homEquivWeil, Equiv.trans_apply, Equiv.apply_symm_apply, AlgEquiv.arrowCongr_symm,
    AlgEquiv.arrowCongr_apply, AlgHom.comp_apply, AlgEquiv.symm_symm, AlgEquiv.toAlgHom_apply,
    AlgEquiv.coe_refl, id_eq]

private theorem homEquivWeil_comp {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T']
    [Algebra R T'] (g : JetAlgebra R A m →ₐ[R] T) (h : T →ₐ[R] T') :
    homEquivWeil R A m T' (h.comp g) = h.comp (homEquivWeil R A m T g) := by
  apply (tensorHomEquiv R _ A T').injective
  ext a
  rw [tensorHomEquiv_comp, AlgHom.comp_apply, tensorHomEquiv_homEquivWeil,
    tensorHomEquiv_homEquivWeil, AlgEquiv.symm_apply_eq, homEquiv_comp_apply]
  simpa using congr($(AdjoinRoot.tensorXPowAlgEquiv'_comp_map h)
    ((AdjoinRoot.tensorXPowAlgEquiv' R T (m + 1)).symm (homEquiv R A m T g a))).symm

variable (R A m)

/-- *The jet algebra is a Weil restriction*: the jet algebra of order {lean}`m` of {lean}`A` is
isomorphic to the Weil restriction of $`R[u]/(u^{m+1}) \otimes_{R} A` along
$`R[u]/(u^{m+1}) = R[X]/(X^{m + 1})`, both representing the functor
$`T \mapsto \operatorname{Hom}_{R\text{-alg}}(A, T[u]/(u^{m+1}))`.
The jet coordinate $`a^{(k)}` goes to the coefficient of $`u^k` of the universal point at
$`1 \otimes a`, see {forward}`TauCeti.JetAlgebra.weilRestrictionAlgEquiv_jetCoord`. -/
def weilRestrictionAlgEquiv :
    JetAlgebra R A m ≃ₐ[R] WeilRestriction R (AdjoinRoot (X ^ (m + 1) : R[X]))
      (AdjoinRoot (X ^ (m + 1) : R[X]) ⊗[R] A) :=
  AlgEquiv.ofAlgHom ((homEquivWeil R A m _).symm (AlgHom.id R _))
    (homEquivWeil R A m _ (AlgHom.id R _))
    -- the Yoneda argument: both composites are determined by naturality of `homEquivWeil`
    (by rw [← homEquivWeil_comp, AlgHom.comp_id, Equiv.apply_symm_apply])
    ((homEquivWeil R A m _).injective <| by
      rw [homEquivWeil_comp, Equiv.apply_symm_apply, AlgHom.comp_id])

variable {R A m}

/-- {name}`TauCeti.JetAlgebra.weilRestrictionAlgEquiv` is compatible with the universal properties:
for {lean}`g` out of the Weil restriction, the $`T[u]/(u^{m+1})`-point of $`\operatorname{Spec} A`
classified by {lean}`g.comp (weilRestrictionAlgEquiv R A m).toAlgHom` sends {lean}`a` to the image
in $`T[u]/(u^{m+1})` of the value at $`1 \otimes a` of the point
$`R[u]/(u^{m+1}) \otimes_{R} A \to R[u]/(u^{m+1}) \otimes_{R} T` classified by {lean}`g`. -/
theorem homEquiv_comp_weilRestrictionAlgEquiv {T : Type*} [CommRing T] [Algebra R T]
    (g : WeilRestriction R (AdjoinRoot (X ^ (m + 1) : R[X]))
      (AdjoinRoot (X ^ (m + 1) : R[X]) ⊗[R] A) →ₐ[R] T) (a : A) :
    homEquiv R A m T (g.comp (weilRestrictionAlgEquiv R A m).toAlgHom) a =
      AdjoinRoot.tensorXPowAlgEquiv R T (m + 1)
        (Algebra.WeilRestriction.homEquiv R _ _ T g (1 ⊗ₜ a)) := by
  have h : homEquivWeil R A m T (g.comp (weilRestrictionAlgEquiv R A m).toAlgHom) = g := by
    rw [weilRestrictionAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, homEquivWeil_comp,
      Equiv.apply_symm_apply, AlgHom.comp_id]
  rw [← AdjoinRoot.tensorXPowAlgEquiv'_comm, ← AlgEquiv.symm_apply_eq,
    ← tensorHomEquiv_homEquivWeil, h, tensorHomEquiv_apply]

/-- The isomorphism {name}`TauCeti.JetAlgebra.weilRestrictionAlgEquiv` sends the jet coordinate
$`a^{(k)}` to the coefficient of $`u^k` of the universal point at $`1 \otimes a`, extracted by the
functional $`p \mapsto \operatorname{coeff}_k(p \bmod u^{m+1})` on $`R[u]/(u^{m+1})`. -/
@[simp]
theorem weilRestrictionAlgEquiv_jetCoord (a : A) (k : ℕ) :
    weilRestrictionAlgEquiv R A m (jetCoord R m a k) =
      universalCoefficient ((lcoeff R k).comp (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1))))
        ((1 : AdjoinRoot (X ^ (m + 1) : R[X])) ⊗ₜ[R] a) := by
  -- the jet classified by `weilRestrictionAlgEquiv` is the universal point at `1 ⊗ a`, read in
  -- `W[u]/(u^{m+1})`; its coefficients are the universal coefficients
  have h := homEquiv_comp_weilRestrictionAlgEquiv (m := m) (AlgHom.id R _) a
  rw [AlgHom.id_comp] at h
  have hW := homEquiv_symm_apply_jetCoord
    (homEquiv R A m _ (weilRestrictionAlgEquiv R A m).toAlgHom) a k
  rw [Equiv.symm_apply_apply, h, AdjoinRoot.coeff_modByMonicHom_tensorXPowAlgEquiv] at hW
  rw [← AlgEquiv.toAlgHom_apply, hW]
  exact (map_universalCoefficient (AlgHom.id R _) _ _).symm

/-- The inverse of {name}`TauCeti.JetAlgebra.weilRestrictionAlgEquiv` sends the coefficient of
$`u^k` of the universal point at $`1 \otimes a` to the jet coordinate $`a^{(k)}`. -/
@[simp]
theorem weilRestrictionAlgEquiv_symm_universalCoefficient (a : A) (k : ℕ) :
    (weilRestrictionAlgEquiv R A m).symm
        (universalCoefficient ((lcoeff R k).comp (AdjoinRoot.modByMonicHom (monic_X_pow (m + 1))))
          ((1 : AdjoinRoot (X ^ (m + 1) : R[X])) ⊗ₜ[R] a)) =
      jetCoord R m a k := by
  rw [AlgEquiv.symm_apply_eq, weilRestrictionAlgEquiv_jetCoord]

/-- {name}`TauCeti.JetAlgebra.weilRestrictionAlgEquiv` is natural in {lean}`A`: it identifies the
map of jet algebras induced by {lean}`φ : A →ₐ[R] A'` with the map of Weil restrictions induced by
$`R[u]/(u^{m+1}) \otimes \varphi`. -/
theorem weilRestrictionAlgEquiv_comp_map {A' : Type*} [CommRing A'] [Algebra R A']
    (φ : A →ₐ[R] A') :
    (weilRestrictionAlgEquiv R A' m).toAlgHom.comp (HasseSchmidtAlgebra.map φ) =
      (Algebra.WeilRestriction.map R (AdjoinRoot (X ^ (m + 1) : R[X]))
        (Algebra.TensorProduct.map (AlgHom.id _ _) φ)).comp
        (weilRestrictionAlgEquiv R A m).toAlgHom := by
  ext a k
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_jetCoord,
    weilRestrictionAlgEquiv_jetCoord, map_universalCoefficient, homEquiv_map,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact universalCoefficient_def _ _

/-- The jet algebra of an algebra of finite type is of finite type (Vojta, Corollary 5.3). -/
instance instFiniteType [Algebra.FiniteType R A] : Algebra.FiniteType R (JetAlgebra R A m) :=
  .equiv inferInstance (weilRestrictionAlgEquiv R A m).symm

/-- The jet algebra of a finitely presented algebra is finitely presented (Vojta,
Corollary 5.3). -/
instance instFinitePresentation [Algebra.FinitePresentation R A] :
    Algebra.FinitePresentation R (JetAlgebra R A m) :=
  .equiv (weilRestrictionAlgEquiv R A m).symm

end TauCeti.JetAlgebra
