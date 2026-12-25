/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Formation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Every layer of the idele formation as a Galois module

Let $`K` be a number field and $`V \triangleleft U` a finite normal layer of the idele formation
$`\operatorname{ideleFormation}(K)`, whose ground subgroup $`U` is any open subgroup of $`G_K`. Let
$`E` be the fixed field of $`V`, let $`F` be a field over which $`E` is an algebra, and let
$`e : U / V \simeq_{*} \operatorname{Gal}(E/F)` send the class of each $`u \in U` to the restriction
of $`u` to $`E`.

The coefficient module $`(I_{K^s})^V` of the layer is the idele group $`I_E`, through
{name (full := TauCeti.ClassFieldTheory.ideleLevelEquiv)}`ideleLevelEquiv`. This file proves that,
along $`e`, this identification intertwines the action of $`U / V` on the layer with the Galois
action of $`\operatorname{Gal}(E/F)` on $`I_E`
({forward (full := TauCeti.ClassFieldTheory.NormalLayer.ideleLevelEquiv_ρ)}`NormalLayer.ideleLevelEquiv_ρ`).
Consequently the cohomology of the layer is the Galois cohomology
$`H^n(\operatorname{Gal}(E/F), I_E)` in every degree
({forward (full := TauCeti.ClassFieldTheory.NormalLayer.ideleCohomologyEquiv)}`NormalLayer.ideleCohomologyEquiv`).

This identification applies in particular to a prime-degree layer $`V \triangleleft U`. It allows a
class constructed place by place in $`H^2(\operatorname{Gal}(E/F), I_E)` to be read as a class of
the idele formation, which is the input required by the prime-degree step in the construction of the
global invariant.

## Main results

* {forward}`TauCeti.ClassFieldTheory.NormalLayer.ideleLevelEquiv_ρ`: the identification of $`I_E`
  with the coefficient module of the layer is equivariant along $`e`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.ideleCohomologyEquiv`: the cohomology of the layer
  is $`H^n(\operatorname{Gal}(E/F), I_E)`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §2.
-/

public section

noncomputable section

open IntermediateField IsDedekindDomain NumberField
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]

/-- The Galois action on the idele representation is transport through the corresponding
automorphism of the adele ring. -/
theorem idelesRep_ρ_apply {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    (σ : Gal(E/F)) (a : (idelesRep F E).V) :
    (idelesRep F E).ρ σ a =
      .ofMul (Units.map (adeleEquiv E E σ.toRingEquiv).toMonoidHom
        (Additive.toMul (α := IdeleGroup (RingOfIntegers E) E) a)) :=
  (Rep.ofMulDistribMulAction_ρ_apply_apply (G := IdeleGroup (RingOfIntegers E) E) σ a).trans <|
    congrArg Additive.ofMul <| idele_smul_eq_unitsMap_adeleEquiv σ _

namespace NormalLayer

variable (L : NormalLayer (AbsoluteGaloisGroup K))
  {E : IntermediateField K (SeparableClosure K)} [NumberField E] {F : Type} [Field F]
  [Algebra F E] (hE : fixedField L.top.toSubgroup = E) {e : L.Gal ≃* Gal(E/F)}
  (he : ∀ (u : L.ground) (x : E),
    ((e u x : E) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)

/-! ### The coefficient module -/

include he in
/-- *The coefficient module of a layer of the idele formation is $`I_E` as a Galois module*: if
{lean}`E` is the fixed field of the top subgroup of the layer and
$`e : U / V \simeq_{*} \operatorname{Gal}(E/F)` sends the class of each $`u` to its restriction to
{lean}`E`, then $`\tau \in \operatorname{Gal}(E/F)` acts on $`I_E` as $`e^{-1} \tau` acts on the
coefficient module $`(I_{K^s})^V` of the layer, through {name}`ideleLevelEquiv`. -/
theorem ideleLevelEquiv_ρ (τ : Gal(E/F)) (a : (idelesRep F E).V) :
    ideleLevelEquiv hE ((idelesRep F E).ρ τ a) =
      (L.rep (ideleFormation K)).ρ (e.symm τ) (ideleLevelEquiv hE a) := by
  obtain ⟨γ, rfl⟩ := e.surjective τ
  rw [MulEquiv.symm_apply_apply]
  induction γ using QuotientGroup.induction_on with | H u =>
    rw [idelesRep_ρ_apply]
    exact Subtype.ext ((ideleLevelEquiv_units_map_adeleEquiv hE
      (u : AbsoluteGaloisGroup K) (e u).toRingEquiv (he u) (Additive.toMul a)).trans
        (L.rep_ρ_mk_apply_coe _ u _).symm)

/-! ### Cohomology -/

/-- *The cohomology of a layer of the idele formation is the Galois cohomology of the ideles*: if
{lean}`E` is the fixed field of the top subgroup of the layer and
$`e : U / V \simeq_{*} \operatorname{Gal}(E/F)` sends the class of each $`u` to its restriction to
{lean}`E`, then $`H^n(U / V, (I_{K^s})^V) \simeq H^n(\operatorname{Gal}(E/F), I_E)` in every degree
{lean}`n`. -/
def ideleCohomologyEquiv (n : ℕ) :
    L.H (ideleFormation K) n ≃+ groupCohomology (idelesRep F E) n :=
  (groupCohomology.mapIso e.symm (ideleLevelEquiv hE).toIntLinearEquiv
    (fun τ ↦ LinearMap.ext (L.ideleLevelEquiv_ρ hE he τ))
    n).toLinearEquiv.toAddEquiv.symm

/-- {name}`ideleCohomologyEquiv` is the inverse of {name}`groupCohomology.mapIso` along $`e^{-1}`
and {name}`ideleLevelEquiv`. -/
@[simp]
theorem ideleCohomologyEquiv_apply (n : ℕ) (x : L.H (ideleFormation K) n) :
    L.ideleCohomologyEquiv hE he n x =
      (groupCohomology.mapIso e.symm (ideleLevelEquiv hE).toIntLinearEquiv
        (fun τ ↦ LinearMap.ext (L.ideleLevelEquiv_ρ hE he τ)) n).inv x :=
  (rfl)

/-- The inverse of {name}`ideleCohomologyEquiv` is {name}`groupCohomology.mapIso` along $`e^{-1}`
and {name}`ideleLevelEquiv`. -/
@[simp]
theorem ideleCohomologyEquiv_symm_apply (n : ℕ)
    (x : groupCohomology (idelesRep F E) n) :
    (L.ideleCohomologyEquiv hE he n).symm x =
      (groupCohomology.mapIso e.symm (ideleLevelEquiv hE).toIntLinearEquiv
        (fun τ ↦ LinearMap.ext (L.ideleLevelEquiv_ρ hE he τ)) n).hom x :=
  (rfl)

end NormalLayer

end TauCeti.ClassFieldTheory
