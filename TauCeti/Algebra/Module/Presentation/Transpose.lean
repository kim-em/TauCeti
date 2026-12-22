/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.LinearAlgebra.Dual.Contragredient.Dual
public import TauCeti.Algebra.Module.Presentation.Quadratic

import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.AuslanderReiten.BaseChange
import TauCeti.Algebra.Module.AuslanderReiten.FinitePresentation
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Matrix
import TauCeti.RingTheory.FittingIdeal.Semilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Transposed presentations and their Fitting ideals

Let $`R` and $`S` be commutative rings connected by a ring isomorphism $`\sigma : S \simeq_{+*} R`
(such as the contragredient involution $`\# : R^\# \simeq_{+*} R` on a commutative group ring or
character group ring), and let $`P_1 \to f P_0 \to M \to 0` be a presentation of an $`R`-module
$`M`. Applying the contragredient dual $`P^*` =
{name (full := TauCeti.ContragredientDual)}`ContragredientDual` σ P reverses $`f` into an
$`S`-linear map $`f^*` from $`P_0^*` to $`P_1^*`. Its cokernel

  {forward_lean (ns := TauCeti)}`PresentationTranspose σ f` =
  $`P_1^* / \operatorname{range}(f^*)`

is the *transpose* attached to the presentation, using the standard quotient API
({name}`Submodule.mkQ`, {name}`Submodule.liftQ`, {name}`Submodule.quot_hom_ext`) and identified
$`\sigma`-semilinearly with {name}`TauCeti.AuslanderReitenTranspose` of $`f` via
{forward (full := TauCeti.PresentationTranspose.auslanderReitenTransposeEquiv)}`PresentationTranspose.auslanderReitenTransposeEquiv`.
Note that Dasgupta and Kakde write the presentation with indices swapped ($`P_0 \to P_1 \to M`).

The transpose belongs to the presentation map $`f`, not to the isomorphism class of $`M` alone:
$`\operatorname{id}`, the $`R`-linear map from $`R` to $`R` and $`\operatorname{fst}`, the
$`R`-linear map from $`R \times R` to $`R` both present the zero module, yet the transpose of
{name}`id` vanishes
({forward (full := TauCeti.PresentationTranspose.subsingleton_id)}`PresentationTranspose.subsingleton_id`)
while the transpose of {name (full := LinearMap.fst)}`fst` is isomorphic to $`S`
({forward (full := TauCeti.PresentationTranspose.fstEquiv)}`PresentationTranspose.fstEquiv`).

When $`f` comes from a quadratic presentation $`P` of $`M` with relation matrix
{name}`TauCeti.QuadraticPresentation.rel` of $`P`, the transpose carries a canonical quadratic
presentation over $`S` with relation matrix the transpose of
{name}`TauCeti.QuadraticPresentation.rel` of $`P` with $`\sigma^{-1}` applied entrywise up to
canonical index identification
({forward (full := TauCeti.PresentationTranspose.quadraticPresentation)}`PresentationTranspose.quadraticPresentation`),
of determinant $`\sigma^{-1}(\det(\operatorname{rel}(P)))`
({forward (full := TauCeti.PresentationTranspose.det_quadraticPresentation_rel)}`PresentationTranspose.det_quadraticPresentation_rel`),
and therefore its zeroth Fitting ideal over $`S` is $`\sigma^{-1}(\operatorname{Fitt}_0(M))`
({forward (full := TauCeti.PresentationTranspose.fittingIdeal_eq_of_quadraticPresentation)}`PresentationTranspose.fittingIdeal_eq_of_quadraticPresentation`,
Dasgupta–Kakde Lemma 6.1). More generally, if $`P_1 \to f P_0 \to M \to 0` is an exact presentation
by finitely generated projective $`R`-modules of constant ranks $`t` and $`t + s` (without assuming
$`P_1` or $`P_0` free), localizing at maximal ideals of $`R` reduces to the free case
({forward (full := TauCeti.PresentationTranspose.fittingIdeal_eq_of_free)}`PresentationTranspose.fittingIdeal_eq_of_free`)
and shows $`\operatorname{Fitt}_{0,S}(M^{\mathrm{tr}}) = \sigma^{-1}(\operatorname{Fitt}_s(M))`
({forward (full := TauCeti.PresentationTranspose.fittingIdeal_eq_of_projective)}`PresentationTranspose.fittingIdeal_eq_of_projective`,
Dasgupta–Kakde equation (171)).

## Main definitions

* {forward}`TauCeti.PresentationTranspose` σ f: the cokernel
  $`\operatorname{coker}(f^* : P_0^* \to P_1^*)` as the $`S`-module quotient
  $`P_1^* / \operatorname{range}(f^*)`.
* {forward}`TauCeti.PresentationTranspose.auslanderReitenTransposeEquiv`: the $`\sigma`-semilinear
  identification with {name}`TauCeti.AuslanderReitenTranspose` of $`f`, constructed via
  {name}`Submodule.Quotient.equiv` and
  {name (full := TauCeti.AuslanderReitenTranspose.cokernelDualMapEquiv)}`AuslanderReitenTranspose.cokernelDualMapEquiv`.
* {forward}`TauCeti.PresentationTranspose.congr`: functoriality of the transpose under an
  isomorphism of presenting arrows.
* {forward}`TauCeti.PresentationTranspose.fstEquiv` and
  {forward}`TauCeti.PresentationTranspose.mulLeftEquiv`: explicit $`S`-linear equivalences
  $`\operatorname{PresentationTranspose}(\sigma, \operatorname{fst} : R \times R \to R) \simeq_S S`
  and $`\operatorname{PresentationTranspose}(\sigma, a \cdot - : R \to R)
  \simeq_S S / (\sigma^{-1}(a))`, characterized on representatives by
  {forward (full := TauCeti.PresentationTranspose.fstEquiv_mk)}`fstEquiv_mk`,
  {forward (full := TauCeti.PresentationTranspose.fstEquiv_symm_apply)}`fstEquiv_symm_apply`,
  {forward (full := TauCeti.PresentationTranspose.mulLeftEquiv_mk)}`mulLeftEquiv_mk`, and
  {forward (full := TauCeti.PresentationTranspose.mulLeftEquiv_symm_mk)}`mulLeftEquiv_symm_mk`.
* {forward}`TauCeti.PresentationTranspose.quadraticPresentation`: the quadratic presentation over
  $`S` attached to a quadratic presentation $`P` over $`R`, characterized by
  {forward (full := TauCeti.PresentationTranspose.quadraticPresentation_size)}`quadraticPresentation_size`,
  {forward (full := TauCeti.PresentationTranspose.quadraticPresentation_rel)}`quadraticPresentation_rel`,
  and
  {forward (full := TauCeti.PresentationTranspose.quadraticPresentation_gen_apply)}`quadraticPresentation_gen_apply`.

## Main results

* {forward}`TauCeti.PresentationTranspose.det_quadraticPresentation_rel` and
  {forward}`TauCeti.PresentationTranspose.fittingIdeal_eq_of_quadraticPresentation`: for a quadratic
  presentation $`P` of an $`R`-module $`M`, the transposed relation determinant is
  $`\sigma^{-1}(\det(\operatorname{rel}(P)))` and
  $`\operatorname{Fitt}_{0,S}(\operatorname{PresentationTranspose}(\sigma,
  \operatorname{toLin'}(\operatorname{rel}(P)))) = \sigma^{-1}(\operatorname{Fitt}_{0,R}(M))`.
* {forward}`TauCeti.PresentationTranspose.fittingIdeal_toLin'_eq_minorsIdeal` and
  {forward}`TauCeti.PresentationTranspose.fittingIdeal_eq_of_free`: the free excess-generators
  formula identifying $`\operatorname{Fitt}_{0,S}(M^{\mathrm{tr}})` with the $`t \times t` minors of
  the transposed matrix and with $`\sigma^{-1}(\operatorname{Fitt}_s(M))`.
* {forward}`TauCeti.PresentationTranspose.fittingIdeal_eq_of_projective`: for an exact sequence
  $`P_1 \to f P_0 \to\pi M \to 0` with $`P_1`, $`P_0` finitely generated projective of constant
  stalk ranks $`t` and $`t + s`,
  $`\operatorname{Fitt}_{0,S}(\operatorname{PresentationTranspose}(\sigma, f)) = \sigma^{-1}(\operatorname{Fitt}_s(M))`.

## References

* S. Dasgupta, M. Kakde, _On the Brumer–Stark conjecture_, Ann. of Math. (2) 197 (2023), §6.1,
  equation (81) and Lemma 6.1, p. 40; Appendix A.4, proof of Lemma A.8, p. 86; Appendix B.2,
  proof of Lemma B.4, equation (171), p. 93.
* M. Auslander, M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969), Section 2.1.
-/

public section

noncomputable section

open scoped Matrix TensorProduct

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti

section Basic

variable {R S P₀ P₁ Q₀ Q₁ : Type*} [CommRing R] [CommRing S]
  [AddCommMonoid P₀] [Module R P₀] [AddCommMonoid P₁] [Module R P₁]
  [AddCommMonoid Q₀] [Module R Q₀] [AddCommMonoid Q₁] [Module R Q₁]

/-- The *transpose* $`\operatorname{coker}(f^* : P_0^* \to P_1^*)` of a presentation arrow
{lean}`f : P₁ →ₗ[R] P₀`, viewed as an {lean}`S`-module quotient along a ring isomorphism
{lean}`σ : S ≃+* R` through {name}`ContragredientDual`. It depends on the presentation arrow
{lean}`f` rather than on $`\operatorname{coker}(f)` alone. -/
abbrev PresentationTranspose (σ : S ≃+* R) (f : P₁ →ₗ[R] P₀) : Type _ :=
  ContragredientDual σ P₁ ⧸ LinearMap.range (ContragredientDual.map σ f)

namespace PresentationTranspose

/-- {lean}`PresentationTranspose σ f` is {lean}`σ`-semilinearly equivalent to
{lean}`AuslanderReitenTranspose f`, constructed from {name}`ContragredientDual.toDualLinearEquiv`,
{name}`Submodule.Quotient.equiv`, and {name}`AuslanderReitenTranspose.cokernelDualMapEquiv`. -/
def auslanderReitenTransposeEquiv (σ : S ≃+* R) (f : P₁ →ₗ[R] P₀) :
    PresentationTranspose σ f ≃ₛₗ[(σ : S →+* R)] AuslanderReitenTranspose f :=
  (Submodule.Quotient.equiv _ (LinearMap.range f.dualMap)
    (ContragredientDual.toDualLinearEquiv σ P₁)
    (ContragredientDual.map_toDualLinearEquiv_range_map f)).trans
    (AuslanderReitenTranspose.cokernelDualMapEquiv f).symm

/-- {name}`auslanderReitenTransposeEquiv` sends the quotient class of {lean}`φ` to
{lean}`AuslanderReitenTranspose.mk f φ.toDual`. -/
@[simp]
theorem auslanderReitenTransposeEquiv_mk {σ : S ≃+* R} {f : P₁ →ₗ[R] P₀}
    (φ : ContragredientDual σ P₁) :
    auslanderReitenTransposeEquiv σ f (Submodule.Quotient.mk φ) =
      AuslanderReitenTranspose.mk f φ.toDual := by
  simp [auslanderReitenTransposeEquiv, Submodule.Quotient.equiv_apply]

/-- The inverse of {name}`auslanderReitenTransposeEquiv` sends
{lean}`AuslanderReitenTranspose.mk f φ` to the quotient class of
{lean}`(ContragredientDual.ofDual φ : ContragredientDual σ P₁)`. -/
@[simp]
theorem auslanderReitenTransposeEquiv_symm_mk {σ : S ≃+* R} {f : P₁ →ₗ[R] P₀}
    (φ : Module.Dual R P₁) :
    (auslanderReitenTransposeEquiv σ f).symm (AuslanderReitenTranspose.mk f φ) =
      Submodule.Quotient.mk (ContragredientDual.ofDual φ) := by
  apply (auslanderReitenTransposeEquiv σ f).injective
  simp

/-- An isomorphism of presentation arrows $`(e_1, e_0)` with $`e_0 \circ f = g \circ e_1` induces an
{lean}`S`-linear equivalence between their transposes. -/
def congr (σ : S ≃+* R) {f : P₁ →ₗ[R] P₀} {g : Q₁ →ₗ[R] Q₀}
    (e₁ : P₁ ≃ₗ[R] Q₁) (e₀ : P₀ ≃ₗ[R] Q₀)
    (hfg : e₀.toLinearMap ∘ₗ f = g ∘ₗ e₁.toLinearMap) :
    PresentationTranspose σ f ≃ₗ[S] PresentationTranspose σ g :=
  ((auslanderReitenTransposeEquiv σ f).trans
    ((AuslanderReitenTranspose.linearEquiv e₀ e₁ hfg).restrictScalars R)).trans
    (auslanderReitenTransposeEquiv σ g).symm

@[simp]
theorem congr_mk (σ : S ≃+* R) {f : P₁ →ₗ[R] P₀} {g : Q₁ →ₗ[R] Q₀}
    (e₁ : P₁ ≃ₗ[R] Q₁) (e₀ : P₀ ≃ₗ[R] Q₀)
    (hfg : e₀.toLinearMap ∘ₗ f = g ∘ₗ e₁.toLinearMap) (φ : ContragredientDual σ P₁) :
    congr σ e₁ e₀ hfg (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (ContragredientDual.congr σ e₁.symm φ) := by
  simp only [congr, LinearEquiv.trans_apply, auslanderReitenTransposeEquiv_mk,
    LinearEquiv.restrictScalars_apply, AuslanderReitenTranspose.linearEquiv_mk,
    auslanderReitenTransposeEquiv_symm_mk]
  refine congrArg Submodule.Quotient.mk ?_
  ext x
  simp [LinearMap.lcomp_apply]

@[simp]
theorem congr_symm_mk (σ : S ≃+* R) {f : P₁ →ₗ[R] P₀} {g : Q₁ →ₗ[R] Q₀}
    (e₁ : P₁ ≃ₗ[R] Q₁) (e₀ : P₀ ≃ₗ[R] Q₀)
    (hfg : e₀.toLinearMap ∘ₗ f = g ∘ₗ e₁.toLinearMap) (ψ : ContragredientDual σ Q₁) :
    (congr σ e₁ e₀ hfg).symm (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk (ContragredientDual.congr σ e₁ ψ) := by
  apply (congr σ e₁ e₀ hfg).injective
  rw [LinearEquiv.apply_symm_apply, congr_mk, ← ContragredientDual.congr_symm,
    LinearEquiv.symm_apply_apply]

/-- The transpose of the identity presentation {lean}`id : P₁ →ₗ[R] P₁` vanishes. -/
instance subsingleton_id (σ : S ≃+* R) :
    Subsingleton (PresentationTranspose σ (LinearMap.id : P₁ →ₗ[R] P₁)) :=
  (auslanderReitenTransposeEquiv σ (LinearMap.id : P₁ →ₗ[R] P₁)).toEquiv.subsingleton_congr.2
    inferInstance

/-- The presentation $`\operatorname{fst}`, the $`R`-linear map from $`R \times R` to $`R`,
$`(a, b) \mapsto a`, of the zero module has transpose isomorphic to {lean}`S` via
$`[\varphi] \mapsto \sigma^{-1}(\varphi (0, 1))`. This exhibits the dependence of the transpose on
the chosen presentation. -/
def fstEquiv (σ : S ≃+* R) : PresentationTranspose σ (LinearMap.fst R R R) ≃ₗ[S] S :=
  ((auslanderReitenTransposeEquiv σ (LinearMap.fst R R R)).trans
    ((AuslanderReitenTranspose.fstEquiv R R).restrictScalars R)).trans
    ((LinearMap.ringLmapEquivSelf R R R).trans σ.toSemilinearEquiv.symm)

/-- {name}`fstEquiv` sends the class of {lean}`φ` to $`\sigma^{-1}(\varphi (0, 1))`. -/
@[simp]
theorem fstEquiv_mk (σ : S ≃+* R) (φ : ContragredientDual σ (R × R)) :
    fstEquiv σ (Submodule.Quotient.mk φ) = σ.symm (φ (0, 1)) := by
  simp [fstEquiv]

/-- The inverse of {name}`fstEquiv` sends $`s : S` to $`s \cdot [\operatorname{snd}]`. -/
@[simp]
theorem fstEquiv_symm_apply (σ : S ≃+* R) (s : S) :
    (fstEquiv σ).symm s =
      s • (Submodule.Quotient.mk (ContragredientDual.ofDual (LinearMap.snd R R R)) :
        PresentationTranspose σ (LinearMap.fst R R R)) := by
  apply (fstEquiv σ).injective
  simp

/-- The transpose of multiplication by $`a : R` ($`R \to(a) R`) is {lean}`S`-linearly isomorphic to
{lean}`S ⧸ Ideal.span {σ.symm a}` via $`[\varphi] \mapsto [\sigma^{-1}(\varphi 1)]`. -/
def mulLeftEquiv (σ : S ≃+* R) (a : R) :
    PresentationTranspose σ (LinearMap.mulLeft R a) ≃ₗ[S] S ⧸ Ideal.span {σ.symm a} :=
  Submodule.Quotient.equiv _ (Ideal.span {σ.symm a})
    ((ContragredientDual.toDualLinearEquiv σ R).trans
      ((LinearMap.ringLmapEquivSelf R R R).trans σ.toSemilinearEquiv.symm))
    (ContragredientDual.map_range_map_mulLeft σ a)

/-- {name}`mulLeftEquiv` sends the class of {lean}`φ` to the quotient class of
$`\sigma^{-1}(\varphi 1)` modulo {lean}`Ideal.span {σ.symm a}`. -/
@[simp]
theorem mulLeftEquiv_mk (σ : S ≃+* R) (a : R) (φ : ContragredientDual σ R) :
    mulLeftEquiv σ a (Submodule.Quotient.mk φ) =
      Ideal.Quotient.mk (Ideal.span {σ.symm a}) (σ.symm (φ 1)) := by
  rw [← Ideal.Quotient.mk_eq_mk]
  simp [mulLeftEquiv, Submodule.Quotient.equiv_apply]

/-- The inverse of {name}`mulLeftEquiv` sends $`[s]` to $`s \cdot [id]`. -/
@[simp]
theorem mulLeftEquiv_symm_mk (σ : S ≃+* R) (a : R) (s : S) :
    (mulLeftEquiv σ a).symm (Ideal.Quotient.mk (Ideal.span {σ.symm a}) s) =
      s • (Submodule.Quotient.mk (ContragredientDual.ofDual LinearMap.id) :
        PresentationTranspose σ (LinearMap.mulLeft R a)) := by
  apply (mulLeftEquiv σ a).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, mulLeftEquiv_mk]
  simp [← Ideal.Quotient.algebraMap_eq, Algebra.smul_def]

instance finitePresentation {σ : S ≃+* R} {f : P₁ →ₗ[R] P₀}
    [Module.Finite R P₀] [Module.Projective R P₀] [Module.Finite R P₁] [Module.Projective R P₁] :
    Module.FinitePresentation S (PresentationTranspose σ f) := by
  have : Module.FinitePresentation S (ContragredientDual σ P₁) :=
    Module.finitePresentation_of_projective _ _
  refine Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _) ?_
  rw [Submodule.ker_mkQ]
  exact Submodule.fg_range _

end PresentationTranspose

end Basic

section FittingIdeal

variable {R S M P₀ P₁ : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]

namespace PresentationTranspose

/-- *Quadratic presentation of the transpose.* If {lean}`P` is a quadratic presentation of {lean}`M`
over {lean}`R` with square relation matrix {lean}`P.rel`, then
{lean}`PresentationTranspose σ (Matrix.toLin' P.rel)` is quadratically presented over {lean}`S` of
the same size {lean}`P.size` with relation matrix {lean}`P.relᵀ.map σ.symm` up to
{forward}`quadraticPresentation_size`. -/
def quadraticPresentation (σ : S ≃+* R) (P : QuadraticPresentation R M) :
    QuadraticPresentation S (PresentationTranspose σ (Matrix.toLin' P.rel)) :=
  QuadraticPresentation.ofExact P.size_pos
    ((Pi.basisFun R (Fin P.size)).contragredientDual σ)
    ((Pi.basisFun R (Fin P.size)).contragredientDual σ)
    (LinearMap.exact_iff.2 (Submodule.ker_mkQ _))
    (Submodule.mkQ_surjective _)

/-- The quadratic presentation of the transpose has the same size as {lean}`P`. -/
@[simp]
theorem quadraticPresentation_size (σ : S ≃+* R) (P : QuadraticPresentation R M) :
    (quadraticPresentation σ P).size = P.size :=
  (rfl)

/-- The relation matrix of {lean}`quadraticPresentation σ P` is {lean}`P.relᵀ.map σ.symm`, reindexed
along {lean}`quadraticPresentation_size σ P`. -/
@[simp]
theorem quadraticPresentation_rel (σ : S ≃+* R) (P : QuadraticPresentation R M) :
    (quadraticPresentation σ P).rel =
      Matrix.reindex (finCongr (quadraticPresentation_size σ P)).symm
        (finCongr (quadraticPresentation_size σ P)).symm (P.relᵀ.map σ.symm) := by
  rw [Matrix.reindex_apply]
  ext i j
  simp only [quadraticPresentation, QuadraticPresentation.ofExact_rel,
    ContragredientDual.toMatrix_map_toLin', Equiv.symm_symm]
  -- `(quadraticPresentation σ P).size` is definitionally `P.size`.
  refine congrArg₂ (P.relᵀ.map σ.symm) (Fin.ext ?_) (Fin.ext ?_) <;>
    simp

/-- The relation matrix of {lean}`quadraticPresentation σ P` has determinant
$`\sigma^{-1}(\det(\operatorname{rel}(P)))`. -/
theorem det_quadraticPresentation_rel (σ : S ≃+* R) (P : QuadraticPresentation R M) :
    (quadraticPresentation σ P).rel.det = σ.symm P.rel.det := by
  rw [quadraticPresentation_rel, Matrix.det_reindex_self, ← P.rel.det_transpose]
  exact ((σ.symm : R →+* S).map_det P.relᵀ).symm

/-- The generator map of {lean}`quadraticPresentation σ P` sends {lean}`v` to the linear combination
of the classes of the coordinate projections in
{lean}`PresentationTranspose σ (Matrix.toLin' P.rel)`. -/
@[simp]
theorem quadraticPresentation_gen_apply (σ : S ≃+* R) (P : QuadraticPresentation R M)
    (v : Fin (quadraticPresentation σ P).size → S) :
    dsimp% only [Matrix.toLin'_apply']
    (quadraticPresentation σ P).gen v =
      ∑ i : Fin P.size, v ((finCongr (quadraticPresentation_size σ P)).symm i) •
        (Submodule.Quotient.mk (ContragredientDual.ofDual (LinearMap.proj i)) :
          PresentationTranspose σ (Matrix.toLin' P.rel)) := by
  have hcoord (i : Fin P.size) : (Pi.basisFun R (Fin P.size)).coord i = LinearMap.proj i :=
    LinearMap.ext fun x ↦ by simp [Module.Basis.coord_apply]
  have hgen : (quadraticPresentation σ P).gen v =
      (LinearMap.range (ContragredientDual.map σ (Matrix.toLin' P.rel))).mkQ
        (((Pi.basisFun R (Fin P.size)).contragredientDual σ).equivFun.symm
          (v ∘ (finCongr (quadraticPresentation_size σ P)).symm)) := by
    simp only [quadraticPresentation, QuadraticPresentation.ofExact_gen]
    -- `(quadraticPresentation σ P).size` is definitionally `P.size`, so `finCongr` acts trivially.
    exact congrArg _ (funext fun i ↦ congrArg v (Fin.ext
      (finCongr_symm_apply_coe (quadraticPresentation_size σ P) i).symm))
  -- Restate the goal with the generator map's type as `hgen` has it.
  change (quadraticPresentation σ P).gen v = _
  rw [hgen, Module.Basis.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Module.Basis.contragredientDual_apply, Submodule.mkQ_apply, hcoord,
    Function.comp_apply]
  rfl

/-- *Fitting ideal of a transposed quadratic presentation* (Dasgupta–Kakde, Lemma 6.1): for a
quadratic presentation {lean}`P` of an {lean}`R`-module {lean}`M`,
{lean}`TauCeti.fittingIdeal S (PresentationTranspose σ (Matrix.toLin' P.rel)) 0 =
Ideal.map σ.symm (letI := P.finite; TauCeti.fittingIdeal R M 0)`. -/
theorem fittingIdeal_eq_of_quadraticPresentation (σ : S ≃+* R) (P : QuadraticPresentation R M) :
    TauCeti.fittingIdeal S (PresentationTranspose σ (Matrix.toLin' P.rel)) 0 =
      Ideal.map σ.symm (letI := P.finite; TauCeti.fittingIdeal R M 0) := by
  let := P.finite
  rw [(quadraticPresentation σ P).fittingIdeal_eq, P.fittingIdeal_eq,
    det_quadraticPresentation_rel, Ideal.map_span, Set.image_singleton, RingHom.coe_coe]

/-- For an $`m \times t` matrix {lean}`A` over {lean}`R`, the zeroth Fitting ideal over {lean}`S` of
the transpose of {lean}`Matrix.toLin' A : (Fin t → R) →ₗ[R] (Fin m → R)` is the ideal of
$`t \times t` minors of the transposed matrix {lean}`Aᵀ.map σ.symm`. -/
theorem fittingIdeal_toLin'_eq_minorsIdeal (σ : S ≃+* R) {m t : ℕ} (A : Matrix (Fin m) (Fin t) R) :
    TauCeti.fittingIdeal S (PresentationTranspose σ (Matrix.toLin' A)) 0 =
      (LinearMap.range (Aᵀ.map σ.symm).mulVecLin).minorsIdeal t := by
  let d₀ := (Pi.basisFun R (Fin m)).contragredientDual σ
  let d₁ := (Pi.basisFun R (Fin t)).contragredientDual σ
  let q : (Fin t → S) →ₗ[S] PresentationTranspose σ (Matrix.toLin' A) :=
    (LinearMap.range (ContragredientDual.map σ (Matrix.toLin' A))).mkQ ∘ₗ
      d₁.equivFun.symm.toLinearMap
  have hq : Function.Surjective q := (Submodule.mkQ_surjective _).comp d₁.equivFun.symm.surjective
  have hex₀ : Function.Exact (ContragredientDual.map σ (Matrix.toLin' A))
      (LinearMap.range (ContragredientDual.map σ (Matrix.toLin' A))).mkQ :=
    LinearMap.exact_iff.2 (Submodule.ker_mkQ _)
  have hex₁ : Function.Exact (Aᵀ.map σ.symm).mulVecLin q := by
    rw [← ContragredientDual.toMatrix_map_toLin' σ A]
    exact hex₀.toMatrix_mulVecLin d₀ d₁
  rw [hex₁.fittingIdeal_eq_minorsIdeal_range_mulVecLin hq 0, Fintype.card_fin, Nat.sub_zero]

/-- For an $`m \times t` matrix {lean}`A` over {lean}`R`, the zeroth Fitting ideal over {lean}`S` of
the transpose of {lean}`Matrix.toLin' A` is the image along $`\sigma^{-1}` of the ideal of
$`t \times t` minors of {lean}`A`. -/
theorem fittingIdeal_toLin'_eq_map_minorsIdeal (σ : S ≃+* R) {m t : ℕ}
    (A : Matrix (Fin m) (Fin t) R) :
    TauCeti.fittingIdeal S (PresentationTranspose σ (Matrix.toLin' A)) 0 =
      Ideal.map σ.symm ((LinearMap.range A.mulVecLin).minorsIdeal t) := by
  rw [fittingIdeal_toLin'_eq_minorsIdeal]
  exact (Matrix.minorsIdeal_range_map_mulVecLin (σ.symm : R →+* S) Aᵀ t).trans
    (by rw [Matrix.minorsIdeal_range_transpose_mulVecLin])

/-- *Free form of the excess-generators Fitting-ideal identity*: if $`P_1 \to f P_0 \to\pi M \to 0`
is an exact sequence of {lean}`R`-modules with {lean}`P₁` and {lean}`P₀` finite free of ranks
{lean}`t` and $`t + s`, then
$`\operatorname{Fitt}_{0,S}(\operatorname{PresentationTranspose}(\sigma, f)) = \sigma^{-1}(\operatorname{Fitt}_s(M))`.
-/
theorem fittingIdeal_eq_of_free (σ : S ≃+* R) {t s : ℕ}
    [Module.Finite R P₀] [Module.Free R P₀] [Module.Finite R P₁] [Module.Free R P₁]
    (f : P₁ →ₗ[R] P₀) (π : P₀ →ₗ[R] M) (hπ : Function.Surjective π)
    (hf : LinearMap.range f = LinearMap.ker π)
    (h₁ : Module.finrank R P₁ = t) (h₀ : Module.finrank R P₀ = t + s) :
    TauCeti.fittingIdeal S (PresentationTranspose σ f) 0 =
      Ideal.map σ.symm (letI := Module.Finite.of_surjective π hπ; TauCeti.fittingIdeal R M s) := by
  let := Module.Finite.of_surjective π hπ
  nontriviality S
  have : Nontrivial R := σ.symm.toEquiv.nontrivial
  let b₁ : Module.Basis (Fin t) R P₁ := Module.finBasisOfFinrankEq R P₁ h₁
  let b₀ : Module.Basis (Fin (t + s)) R P₀ := Module.finBasisOfFinrankEq R P₀ h₀
  let A : Matrix (Fin (t + s)) (Fin t) R := LinearMap.toMatrix b₁ b₀ f
  have hcomm : b₀.equivFun.toLinearMap ∘ₗ f = Matrix.toLin' A ∘ₗ b₁.equivFun.toLinearMap :=
    (LinearMap.toLin'_toMatrix_comp_equivFun b₁ b₀ f).symm
  let π' : (Fin (t + s) → R) →ₗ[R] M := π ∘ₗ b₀.equivFun.symm.toLinearMap
  have hπ' : Function.Surjective π' := hπ.comp b₀.equivFun.symm.surjective
  have hex : Function.Exact A.mulVecLin π' :=
    (LinearMap.exact_iff.2 hf.symm).toMatrix_mulVecLin b₁ b₀
  rw [TauCeti.fittingIdeal_congr (congr σ b₁.equivFun b₀.equivFun hcomm) 0,
    fittingIdeal_toLin'_eq_map_minorsIdeal, hex.fittingIdeal_eq_minorsIdeal_range_mulVecLin hπ' s,
    Fintype.card_fin, Nat.add_sub_cancel]

/-- *Higher Fitting ideals and transposes with excess generators* (Dasgupta–Kakde, equation (171),
proof of Lemma B.4): if $`P_1 \to f P_0 \to\pi M \to 0` is an exact sequence of {lean}`R`-modules in
which {lean}`P₁` and {lean}`P₀` are finitely generated projective of constant stalk ranks {lean}`t`
and $`t + s` (without assuming freeness), then
$`\operatorname{Fitt}_{0,S}(\operatorname{PresentationTranspose}(\sigma, f)) = \sigma^{-1}(\operatorname{Fitt}_s(M))`.
-/
theorem fittingIdeal_eq_of_projective (σ : S ≃+* R) {t s : ℕ}
    [Module.Finite R P₀] [Module.Projective R P₀] [Module.Finite R P₁] [Module.Projective R P₁]
    (f : P₁ →ₗ[R] P₀) (π : P₀ →ₗ[R] M) (hπ : Function.Surjective π)
    (hf : LinearMap.range f = LinearMap.ker π)
    (h₁ : ∀ 𝔭 : PrimeSpectrum R, Module.rankAtStalk P₁ 𝔭 = t)
    (h₀ : ∀ 𝔭 : PrimeSpectrum R, Module.rankAtStalk P₀ 𝔭 = t + s) :
    TauCeti.fittingIdeal S (PresentationTranspose σ f) 0 =
      Ideal.map σ.symm (letI := Module.Finite.of_surjective π hπ; TauCeti.fittingIdeal R M s) := by
  let := Module.Finite.of_surjective π hπ
  have : Module.Finite R (AuslanderReitenTranspose f) := Module.Finite.trans Rᵐᵒᵖ _
  rw [TauCeti.fittingIdeal_eq_map_of_semilinearEquiv (auslanderReitenTransposeEquiv σ f).symm 0]
  refine congrArg (Ideal.map (σ.symm : R →+* S)) ?_
  -- Check equality of ideals of `R` after localizing at every maximal ideal `𝔪`, where the
  -- finitely generated projective modules `P₁` and `P₀` become free of ranks `t` and `t + s`.
  refine Ideal.eq_of_localization_maximal fun 𝔪 h𝔪 ↦ ?_
  have : 𝔪.IsPrime := h𝔪.isPrime
  let T := Localization.AtPrime 𝔪
  have : Module.Free T (T ⊗[R] P₁) := Module.free_of_flat_of_isLocalRing
  have : Module.Free T (T ⊗[R] P₀) := Module.free_of_flat_of_isLocalRing
  have hrank₁ : Module.finrank T (T ⊗[R] P₁) = t :=
    TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq
      (funext fun 𝔭 ↦ (h₁ 𝔭).trans (by simp))
  have hrank₀ : Module.finrank T (T ⊗[R] P₀) = t + s :=
    TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq
      (funext fun 𝔭 ↦ (h₀ 𝔭).trans (by simp))
  have hexact0 : Function.Exact (f.baseChange T) (π.baseChange T) :=
    lTensor_exact T (LinearMap.exact_iff.2 hf.symm) hπ
  have hexact : LinearMap.range (f.baseChange T) = LinearMap.ker (π.baseChange T) :=
    (LinearMap.exact_iff.1 hexact0).symm
  have hsurj : Function.Surjective (π.baseChange T) := LinearMap.lTensor_surjective T hπ
  let eT : T ⊗[R] AuslanderReitenTranspose f ≃ₗ[T]
      PresentationTranspose (RingEquiv.refl T) (f.baseChange T) :=
    (AuslanderReitenTranspose.baseChangeEquiv T f).trans
      (auslanderReitenTransposeEquiv (RingEquiv.refl T) (f.baseChange T)).symm
  have hfree := fittingIdeal_eq_of_free (RingEquiv.refl T) (f.baseChange T) (π.baseChange T)
    hsurj hexact hrank₁ hrank₀
  rw [← TauCeti.fittingIdeal_baseChange (AuslanderReitenTranspose f) T 0,
    ← TauCeti.fittingIdeal_baseChange M T s, TauCeti.fittingIdeal_congr eT 0, hfree]
  ext x
  simp

end PresentationTranspose

end FittingIdeal

section Examples

-- The transpose of `id : R →ₗ[R] R` vanishes.
example {R S : Type*} [CommRing R] [CommRing S] (σ : S ≃+* R) :
    Subsingleton (PresentationTranspose σ (LinearMap.id : R →ₗ[R] R)) :=
  inferInstance

-- The presentation `R × R →ₗ[R] R, (a, b) ↦ a` of the zero module has transpose `≃ₗ[S] S`,
-- which is nontrivial whenever `S` is nontrivial.
example {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (σ : S ≃+* R) :
    Nontrivial (PresentationTranspose σ (LinearMap.fst R R R)) :=
  (PresentationTranspose.fstEquiv σ).toEquiv.nontrivial

-- The transpose of `R →(a) R` is `S`-linearly isomorphic to `S ⧸ Ideal.span {σ.symm a}`.
example {R S : Type*} [CommRing R] [CommRing S] (σ : S ≃+* R) (a : R) :
    Nonempty (PresentationTranspose σ (LinearMap.mulLeft R a) ≃ₗ[S] S ⧸ Ideal.span {σ.symm a}) :=
  ⟨PresentationTranspose.mulLeftEquiv σ a⟩

end Examples

end TauCeti
