/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Level
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Every layer of the idele-class formation as a Galois module

Let $`K` be a number field and $`V \trianglelefteq U` a finite normal layer of the idele-class
formation $`\operatorname{globalFormation}(K)`, whose ground subgroup $`U` is any open subgroup of
$`G_K`. Let $`E` be the fixed field of $`V`, a finite subextension of $`K^s/K`, let $`F` be a field
over which $`E` is an algebra, and let $`e : U / V \simeq_{*} \operatorname{Gal}(E/F)` send the
class of each $`u \in U` to the restriction of $`u` to $`E`. Such an $`e` is unique when it exists,
and it exists when $`F` is the fixed field of $`U`, by the Galois correspondence for $`K^s/K`.

The coefficient module $`(C_{K^s})^V` of the layer is the idele class group $`C_E` of $`E`, through
{name (full := TauCeti.ClassFieldTheory.ideleClassLevelEquiv)}`ideleClassLevelEquiv`. This file
proves that, along $`e`, this identification intertwines the action of $`U / V` on the layer with
the Galois action of $`\operatorname{Gal}(E/F)` on $`C_E`, the module of
{name}`TauCeti.ClassFieldTheory.ideleClassRep` applied to $`F` and $`E`
({forward (full := TauCeti.ClassFieldTheory.NormalLayer.ideleClassLevelEquiv_ρ)}`NormalLayer.ideleClassLevelEquiv_ρ`).
Consequently the cohomology of the layer is the Galois cohomology
$`H^n(\operatorname{Gal}(E/F), C_E)` in every degree
({forward (full := TauCeti.ClassFieldTheory.NormalLayer.ideleClassCohomologyEquiv)}`NormalLayer.ideleClassCohomologyEquiv`),
its Tate cohomology is the Tate cohomology $`H^n_T(\operatorname{Gal}(E/F), C_E)` in every integer
degree
({forward (full := TauCeti.ClassFieldTheory.NormalLayer.ideleClassTateCohomologyIso)}`NormalLayer.ideleClassTateCohomologyIso`),
and its Herbrand quotient is $`h(C_E)`, computed for the action of $`\operatorname{Gal}(E/F)`
({forward (full := TauCeti.ClassFieldTheory.NormalLayer.herbrandQuotient_rep_globalFormation)}`NormalLayer.herbrandQuotient_rep_globalFormation`).

For a finite Galois extension $`L/K` given abstractly, the layer of
$`\operatorname{fixingOpenNormalSubgroup}(K, L)` has fixed field the image $`E` of a $`K`-embedding
$`\iota` from $`L` to $`K^s`, and $`C_E` is $`C_L` transported along $`\iota`. A $`K`-isomorphism of
extensions identifies the cohomology of their idele classes
({forward (full := TauCeti.ClassFieldTheory.ideleClassCohomologyCongr)}`ideleClassCohomologyCongr`),
so the cohomology of the layer is $`H^n(\operatorname{Gal}(L/K), C_L)`
({forward (full := TauCeti.ClassFieldTheory.globalLayerCohomologyEquiv)}`globalLayerCohomologyEquiv`).
This is the form in which vanishing statements on the layers of
$`\operatorname{globalFormation}(K)`, such as that of $`H^1`, apply to the idele classes of a finite
Galois extension.

The reductions of {module -checked}`TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree`
derive the vanishing of $`H^1` and the bound $`\#H^2 \mid [U : V]` for a layer from the two
fundamental inequalities on all the layers of prime degree inside it, and the ground subgroups of
those layers are proper open subgroups of $`G_K` in general. The Herbrand quotient of each such
layer is the Herbrand quotient of the idele classes of a cyclic extension $`E/F` of number fields,
which {name}`TauCeti.ClassFieldTheory.herbrandQuotient_ideleClassRep` reduces to the $`S`-ideles and
the $`S`-units of $`E`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.NormalLayer.ideleClassLevelEquiv_ρ`: the identification
  of $`C_E` with the coefficient module of the layer is equivariant along $`e`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.isIntertwiningMap_ideleClassLevelEquiv`: the same
  statement in the form of a compatible pair, as taken by the change-of-group maps of cohomology.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.ideleClassCohomologyEquiv`: the cohomology of the
  layer is $`H^n(\operatorname{Gal}(E/F), C_E)`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.ideleClassTateCohomologyIso`: the Tate cohomology
  of the layer is $`H^n_T(\operatorname{Gal}(E/F), C_E)`.
* {forward}`TauCeti.ClassFieldTheory.NormalLayer.herbrandQuotient_rep_globalFormation`: the Herbrand
  quotient of the layer is $`h(C_E)`.
* {forward}`TauCeti.ClassFieldTheory.ideleClassCohomologyCongr`: a $`K`-isomorphism
  $`L \simeq_{K} M` identifies $`H^n(\operatorname{Aut}(L/K), C_L)` with
  $`H^n(\operatorname{Aut}(M/K), C_M)`.
* {forward}`TauCeti.ClassFieldTheory.globalLayerCohomologyEquiv`: the cohomology of the layer of a
  finite Galois extension $`L/K` is $`H^n(\operatorname{Gal}(L/K), C_L)`.
* {forward}`TauCeti.ClassFieldTheory.subsingleton_groupCohomology_ideleClassRep_iff_subsingleton_H`:
  $`H^n(\operatorname{Gal}(L/K), C_L)` vanishes exactly when the cohomology of the layer does.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter VII, §§4–5.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §§2 and 4.
-/

public section

noncomputable section

open IntermediateField NumberField
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory.NormalLayer

variable {K : Type} [Field K] [NumberField K] (L : NormalLayer (AbsoluteGaloisGroup K))
  {E : IntermediateField K (SeparableClosure K)} [NumberField E] {F : Type} [Field F]
  [Algebra F E] (hE : fixedField L.top.toSubgroup = E) {e : L.Gal ≃* Gal(E/F)}
  (he : ∀ (u : L.ground) (x : E),
    ((e u x : E) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)

/-! ### The coefficient module -/

include he in
/-- *The coefficient module of a layer of the idele-class formation is $`C_E` as a Galois module*:
if {lean}`E` is the fixed field of the top subgroup of the layer and
$`e : U / V \simeq_{*} \operatorname{Gal}(E/F)` sends the class of each $`u` to its restriction to
{lean}`E`, then $`\tau \in \operatorname{Gal}(E/F)` acts on $`C_E` as $`e^{-1} \tau` acts on the
coefficient module $`(C_{K^s})^V` of the layer, through {name}`ideleClassLevelEquiv`. -/
theorem ideleClassLevelEquiv_ρ (τ : Gal(E/F)) (c : (ideleClassRep F E).V) :
    ideleClassLevelEquiv hE ((ideleClassRep F E).ρ τ c) =
      (L.rep (globalFormation K)).ρ (e.symm τ) (ideleClassLevelEquiv hE c) := by
  obtain ⟨γ, rfl⟩ := e.surjective τ
  rw [MulEquiv.symm_apply_apply]
  induction γ using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨a, rfl⟩ : ∃ a : IdeleGroup (𝓞 E) E,
      (Additive.ofMul (a : IdeleClassGroup (𝓞 E) E) : (ideleClassRep F E).V) = c :=
    (QuotientGroup.mk_surjective (Additive.toMul c)).imp fun _ ha ↦ congrArg Additive.ofMul ha
  -- `e u` acts on the class of an idele `a` of `E` through the adele ring of `E`, which is how `u`
  -- acts on the class of `a` read as an idele of `Kˢ`.
  rw [ideleClassRep_ρ_mk]
  exact Subtype.ext ((ideleClassLevelEquiv_units_map_adeleEquiv hE (u : AbsoluteGaloisGroup K)
    (e u).toRingEquiv (he u) a).trans (L.rep_ρ_mk_apply_coe _ u _).symm)

include he in
/-- {name}`ideleClassLevelEquiv` and the inverse of {lean}`e` form a compatible pair, in the form
taken by the change-of-group maps of Tate cohomology. -/
theorem isIntertwiningMap_ideleClassLevelEquiv :
    (ideleClassRep F E).ρ.IsIntertwiningMap
      ((L.rep (globalFormation K)).ρ.comp (e.symm : Gal(E/F) →* L.Gal))
      ((ideleClassLevelEquiv hE : (ideleClassRep F E).V ≃+ (L.rep (globalFormation K)).V)
        |>.toIntLinearEquiv.toLinearMap) :=
  ⟨L.ideleClassLevelEquiv_ρ hE he⟩

/-! ### Cohomology and the Herbrand quotient -/

/-- *The cohomology of a layer of the idele-class formation is the Galois cohomology of the idele
classes*: if {lean}`E` is the fixed field of the top subgroup of the layer and
$`e : U / V \simeq_{*} \operatorname{Gal}(E/F)` sends the class of each $`u` to its restriction to
{lean}`E`, then $`H^n(U / V, (C_{K^s})^V) \simeq H^n(\operatorname{Gal}(E/F), C_E)` in every degree
{lean}`n`. -/
def ideleClassCohomologyEquiv (n : ℕ) :
    L.H (globalFormation K) n ≃+ groupCohomology (ideleClassRep F E) n :=
  (groupCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
    (fun τ ↦ LinearMap.ext (L.ideleClassLevelEquiv_ρ hE he τ))
    n).toLinearEquiv.toAddEquiv.symm

/-- {name}`ideleClassCohomologyEquiv` is the inverse of the isomorphism
{name}`groupCohomology.mapIso` along $`e^{-1}` and {name}`ideleClassLevelEquiv`. -/
@[simp]
theorem ideleClassCohomologyEquiv_apply (n : ℕ) (x : L.H (globalFormation K) n) :
    L.ideleClassCohomologyEquiv hE he n x =
      (groupCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
        (fun τ ↦ LinearMap.ext (L.ideleClassLevelEquiv_ρ hE he τ)) n).inv x :=
  (rfl)

/-- The inverse of {name}`ideleClassCohomologyEquiv` is the isomorphism
{name}`groupCohomology.mapIso` along $`e^{-1}` and {name}`ideleClassLevelEquiv`. -/
@[simp]
theorem ideleClassCohomologyEquiv_symm_apply (n : ℕ)
    (x : groupCohomology (ideleClassRep F E) n) :
    (L.ideleClassCohomologyEquiv hE he n).symm x =
      (groupCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
        (fun τ ↦ LinearMap.ext (L.ideleClassLevelEquiv_ρ hE he τ)) n).hom x :=
  (rfl)

variable [NumberField F]

/-- *The Tate cohomology of a layer of the idele-class formation is the Tate cohomology of the idele
classes*: if {lean}`E` is the fixed field of the top subgroup of the layer and
$`e : U / V \simeq_{*} \operatorname{Gal}(E/F)` sends the class of each $`u` to its restriction to
{lean}`E`, then $`H^n_T(U / V, (C_{K^s})^V) \cong H^n_T(\operatorname{Gal}(E/F), C_E)` in every
integer degree {lean}`n`. -/
def ideleClassTateCohomologyIso (n : ℤ) :
    L.TateH (globalFormation K) n ≅ tateCohomology (ideleClassRep F E) n :=
  (TateCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
      (fun γ ↦ LinearMap.ext
          ((L.isIntertwiningMap_ideleClassLevelEquiv hE he).isIntertwining γ)) n).symm

/-- The forward map of {name}`ideleClassTateCohomologyIso` is the inverse of the isomorphism
{name}`TateCohomology.mapIso` along $`e^{-1}` and {name}`ideleClassLevelEquiv`. -/
@[simp]
theorem ideleClassTateCohomologyIso_hom (n : ℤ) :
    (L.ideleClassTateCohomologyIso hE he n).hom =
      (TateCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
          (fun γ ↦ LinearMap.ext
              ((L.isIntertwiningMap_ideleClassLevelEquiv hE he).isIntertwining γ)) n).inv :=
  (rfl)

/-- The inverse of {name}`ideleClassTateCohomologyIso` is the isomorphism
{name}`TateCohomology.mapIso` along $`e^{-1}` and {name}`ideleClassLevelEquiv`. -/
@[simp]
theorem ideleClassTateCohomologyIso_inv (n : ℤ) :
    (L.ideleClassTateCohomologyIso hE he n).inv =
      (TateCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
          (fun γ ↦ LinearMap.ext
              ((L.isIntertwiningMap_ideleClassLevelEquiv hE he).isIntertwining γ)) n).hom :=
  (rfl)

include hE he in
/-- *The Herbrand quotient of a layer of the idele-class formation is that of the idele classes*: if
{lean}`E` is the fixed field of the top subgroup of the layer and
$`e : U / V \simeq_{*} \operatorname{Gal}(E/F)` sends the class of each $`u` to its restriction to
{lean}`E`, then the coefficient module of the layer has Herbrand quotient $`h(C_E)`, computed for
the action of $`\operatorname{Gal}(E/F)`. -/
theorem herbrandQuotient_rep_globalFormation :
    TateCohomology.herbrandQuotient (L.rep (globalFormation K)) =
      TateCohomology.herbrandQuotient (ideleClassRep F E) := by
  exact (TateCohomology.herbrandQuotient_eq_of_isIntertwiningMap
    (L.isIntertwiningMap_ideleClassLevelEquiv hE he)).symm

end TauCeti.ClassFieldTheory.NormalLayer

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] {L : Type} [Field L] [NumberField L] [Algebra K L]

/-! ### Transport along isomorphisms of extensions -/

section Congr

variable {M : Type} [Field M] [NumberField M] [Algebra K M]

/-- *The cohomology of the idele classes is invariant under isomorphism of extensions*: a
{lean}`K`-isomorphism {lean}`e : L ≃ₐ[K] M` identifies $`H^n(\operatorname{Aut}(L/K), C_L)` with
$`H^n(\operatorname{Aut}(M/K), C_M)`, along conjugation by {lean}`e` on the automorphism groups
({name}`AlgEquiv.autCongr`) and transport of idele classes on the coefficients
({name}`GlobalNumberFields.ideleClassEquiv`). -/
def ideleClassCohomologyCongr (e : L ≃ₐ[K] M) (n : ℕ) :
    groupCohomology (ideleClassRep K L) n ≃+ groupCohomology (ideleClassRep K M) n :=
  (groupCohomology.mapIso e.autCongr
    (GlobalNumberFields.ideleClassEquiv (e : L ≃+* M)).toAdditive.toIntLinearEquiv
    (fun σ ↦ LinearMap.ext fun c ↦
      congrArg Additive.ofMul (GlobalNumberFields.ideleClassEquiv_smul e σ (Additive.toMul c)))
    n).toLinearEquiv.toAddEquiv

/-- {lean}`ideleClassCohomologyCongr e` is the isomorphism {name}`groupCohomology.mapIso` along
{lean}`e.autCongr` and the transport of idele classes. -/
theorem ideleClassCohomologyCongr_apply (e : L ≃ₐ[K] M) (n : ℕ)
    (x : groupCohomology (ideleClassRep K L) n) :
    ideleClassCohomologyCongr e n x =
      (groupCohomology.mapIso e.autCongr
        (GlobalNumberFields.ideleClassEquiv (e : L ≃+* M)).toAdditive.toIntLinearEquiv
        (fun σ ↦ LinearMap.ext fun c ↦
          congrArg Additive.ofMul (GlobalNumberFields.ideleClassEquiv_smul e σ (Additive.toMul c)))
        n).hom x :=
  (rfl)

end Congr

/-! ### The layer of a finite Galois extension -/

section Layer

variable [NumberField K] [IsGalois K L]

/-- *The cohomology of the layer of a finite Galois extension is the Galois cohomology of its idele
classes*: for $`L/K` finite Galois and a {lean}`K`-embedding $`\iota` from $`L` to $`K^s`, the
cohomology of the layer of {lean}`fixingOpenNormalSubgroup K L` in the idele-class formation is
$`H^n(\operatorname{Gal}(L/K), C_L)` in every degree {lean}`n`. The layer is read on the image $`E`
of {lean}`ι`
({name (full := TauCeti.ClassFieldTheory.NormalLayer.ideleClassCohomologyEquiv)}`ideleClassCohomologyEquiv`),
whose Galois group is identified with $`\operatorname{Gal}(L/K)` by restriction along {lean}`ι`
({name}`layerGalEquiv`), and $`C_E` is identified with $`C_L` along {lean}`ι`
({name}`ideleClassCohomologyCongr`). -/
def globalLayerCohomologyEquiv (ι : L →ₐ[K] SeparableClosure K) (n : ℕ) :
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (globalFormation K) n ≃+
      groupCohomology (ideleClassRep K L) n :=
  haveI : NumberField ι.fieldRange :=
    have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
    .of_module_finite K _
  ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ideleClassCohomologyEquiv
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)
    (e := (layerGalEquiv ι).trans ι.equivFieldRange.autCongr)
    (coe_autCongr_layerGalEquiv_mk_apply ι) n).trans
    (ideleClassCohomologyCongr ι.equivFieldRange.symm n)

/-- {lean}`globalLayerCohomologyEquiv ι` reads the layer on the image of {lean}`ι`
({name}`NormalLayer.ideleClassCohomologyEquiv`) and transports the result to {lean}`L` along
{lean}`ι` ({name}`ideleClassCohomologyCongr`). -/
theorem globalLayerCohomologyEquiv_apply (ι : L →ₐ[K] SeparableClosure K) (n : ℕ)
    [NumberField ι.fieldRange]
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (globalFormation K) n) :
    globalLayerCohomologyEquiv ι n x =
      ideleClassCohomologyCongr ι.equivFieldRange.symm n
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ideleClassCohomologyEquiv
          (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)
          (e := (layerGalEquiv ι).trans ι.equivFieldRange.autCongr)
          (coe_autCongr_layerGalEquiv_mk_apply ι) n x) :=
  (rfl)

/-- *The idele-class cohomology of a finite Galois extension vanishes with that of its layer*: for
$`L/K` finite Galois, $`H^n(\operatorname{Gal}(L/K), C_L)` is trivial exactly when $`H^n` of the
layer of {lean}`fixingOpenNormalSubgroup K L` in the idele-class formation is. -/
theorem subsingleton_groupCohomology_ideleClassRep_iff_subsingleton_H (n : ℕ) :
    Subsingleton (groupCohomology (ideleClassRep K L) n) ↔
      Subsingleton
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (globalFormation K) n) :=
  (globalLayerCohomologyEquiv IsSepClosed.lift n).subsingleton_congr.symm

end Layer

end TauCeti.ClassFieldTheory
