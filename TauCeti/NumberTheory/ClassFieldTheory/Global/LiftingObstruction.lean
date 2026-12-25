/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.CoefficientMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Formation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# The obstruction to lifting idele-class cohomology to the ideles

Let $`K` be a number field and $`L/F` a finite Galois layer inside $`K^s`, cut out by open subgroups
$`V \triangleleft U` of $`G_K`. The exact sequence $`0 \to (K^s)^x \to I_{K^s} \to C_{K^s} \to 0` of
discrete $`G_K`-modules stays exact on $`V`-invariants, because Hilbert 90 kills $`H^1(V, (K^s)^x)`:
every idele class fixed by $`V` is the class of an idele fixed by $`V`
({forward}`Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq`). On the layer this is the short
exact sequence of $`\operatorname{Gal}(L/F)`-modules

$$`0 \to L^x \to I_L \to C_L \to 0`

({forward (full := TauCeti.ClassFieldTheory.ideleShortComplex_shortExact)}`ideleShortComplex_shortExact`).
Its long exact cohomology sequence contains

$$`H^2(\operatorname{Gal}(L/F), I_L) \to H^2(\operatorname{Gal}(L/F), C_L) \to H^3(\operatorname{Gal}(L/F), L^x),`

whose first map is {forward (full := TauCeti.ClassFieldTheory.ideleToClassH2)}`ideleToClassH2` and
whose second, the connecting homomorphism, is
{forward (full := TauCeti.ClassFieldTheory.classToMultiplicativeH3)}`classToMultiplicativeH3`. The
sum of local invariants is computed on $`H^2(\operatorname{Gal}(L/F), I_L)` and descends only to the
image of {forward (full := TauCeti.ClassFieldTheory.ideleToClassH2)}`ideleToClassH2`;
{forward (full := TauCeti.ClassFieldTheory.range_ideleToClassH2)}`range_ideleToClassH2` says that a
class of $`H^2(\operatorname{Gal}(L/F), C_L)` lies in that image exactly when its obstruction in
$`H^3(\operatorname{Gal}(L/F), L^x)` vanishes. Two lifts of one class differ by the image of
$`H^2(\operatorname{Gal}(L/F), L^x)` under the map
{forward (full := TauCeti.ClassFieldTheory.multiplicativeToIdeleH2)}`multiplicativeToIdeleH2`
induced by the principal ideles
({forward (full := TauCeti.ClassFieldTheory.ker_ideleToClassH2)}`ker_ideleToClassH2`), and
{forward (full := TauCeti.ClassFieldTheory.ideleToClassH2)}`ideleToClassH2` commutes with inflation
to a refinement of the layer
({forward (full := TauCeti.ClassFieldTheory.ideleToClassH2_cohomologyInfl)}`ideleToClassH2_cohomologyInfl`).

The obstruction does not vanish in general: for the biquadratic field
$`\mathbb{Q}(\sqrt{13}, \sqrt{17})` every decomposition group has order at most two, so the image of
$`H^2(\operatorname{Gal}, I_L)` is killed by $`2`, while $`H^2(\operatorname{Gal}, C_L)` is cyclic
of order $`4`. For a cyclic layer it does vanish
({forward (full := TauCeti.ClassFieldTheory.surjective_ideleToClassH2_of_isCyclic)}`surjective_ideleToClassH2_of_isCyclic`),
since there $`H^3(\operatorname{Gal}(L/F), L^x) \cong H^1(\operatorname{Gal}(L/F), L^x)` by
two-periodicity and the latter is zero by Hilbert 90.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.ideleShortExact` applied to $`K`: the sequence
  $`0 \to (K^s)^x \to I_{K^s} \to C_{K^s} \to 0` of discrete $`G_K`-modules.
* {forward}`TauCeti.ClassFieldTheory.principalIdeleHom` applied to $`K`,
  {forward}`TauCeti.ClassFieldTheory.ideleClassHom` applied to $`K`: its two maps, between the
  coefficient modules of $`\operatorname{unitsFormation}(K)`, $`\operatorname{ideleFormation}(K)`
  and $`\operatorname{globalFormation}(K)`.
* {forward}`TauCeti.ClassFieldTheory.ideleShortComplex` applied to $`K` and $`L`: the
  sequence $`L^x \to I_L \to C_L` of a layer.
* {forward}`TauCeti.ClassFieldTheory.multiplicativeToIdeleH2` applied to $`K` and $`L`: the map
  $`H^2(\operatorname{Gal}(L/F), L^x) \to H^2(\operatorname{Gal}(L/F), I_L)`.
* {forward}`TauCeti.ClassFieldTheory.ideleToClassH2` applied to $`K` and $`L`: the map
  $`H^2(\operatorname{Gal}(L/F), I_L) \to H^2(\operatorname{Gal}(L/F), C_L)`.
* {forward}`TauCeti.ClassFieldTheory.classToMultiplicativeH3` applied to $`K` and $`L`: the
  connecting homomorphism
  $`H^2(\operatorname{Gal}(L/F), C_L) \to H^3(\operatorname{Gal}(L/F), L^x)`.

## Main statements

* {forward}`Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq`: idele classes fixed by a
  subgroup of $`G_K` are classes of ideles fixed by it.
* {forward}`TauCeti.ClassFieldTheory.ideleShortComplex_shortExact`:
  $`0 \to L^x \to I_L \to C_L \to 0` is exact.
* {forward}`TauCeti.ClassFieldTheory.ker_ideleToClassH2`: the kernel of
  {forward (full := TauCeti.ClassFieldTheory.ideleToClassH2)}`ideleToClassH2` is the image of
  {forward (full := TauCeti.ClassFieldTheory.multiplicativeToIdeleH2)}`multiplicativeToIdeleH2`.
* {forward}`TauCeti.ClassFieldTheory.range_ideleToClassH2`: the image of
  {forward (full := TauCeti.ClassFieldTheory.ideleToClassH2)}`ideleToClassH2` is the kernel of
  {forward (full := TauCeti.ClassFieldTheory.classToMultiplicativeH3)}`classToMultiplicativeH3`.
* {forward}`TauCeti.ClassFieldTheory.ideleToClassH2_cohomologyInfl`:
  {forward (full := TauCeti.ClassFieldTheory.ideleToClassH2)}`ideleToClassH2` commutes with
  inflation to a refinement of the layer.
* {forward}`TauCeti.ClassFieldTheory.surjective_ideleToClassH2_of_isCyclic`: on a cyclic layer every
  class of $`H^2(\operatorname{Gal}(L/F), C_L)` lifts to $`H^2(\operatorname{Gal}(L/F), I_L)`.

## Implementation notes

The formation of the multiplicative groups is $`\operatorname{unitsFormation}(K)`; its coefficient
module is $`(K^s)^x`, written additively as $`\operatorname{UnitsCoeff}(K)`, so $`L^x` is its level
at the top subgroup of the layer.

## References

* J. S. Milne, _Class Field Theory_, Chapter VII.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §2.
-/

public noncomputable section

open CategoryTheory TauCeti.ContCohomology

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-! ### The exact sequence of ideles and idele classes -/

/-- *The sequence $`0 \to (K^s)^x \to I_{K^s} \to C_{K^s} \to 0`* of discrete $`G_K`-modules, given
by the principal ideles and the quotient map onto the idele classes. -/
def ideleShortExact :
    DiscreteShortExact (AbsoluteGaloisGroup K) (UnitsCoeff K) (IdeleCoeff K) (IdeleClassCoeff K)
    where
  incl := principalIdele K
  proj := ideleClassMk K
  incl_equivariant := map_smul (principalIdele K)
  proj_equivariant := map_smul (ideleClassMk K)
  incl_injective := principalIdele_injective
  proj_surjective := ideleClassMk_surjective
  exact _ := ideleClassMk_eq_zero_iff

/-- The inclusion of {lean}`ideleShortExact K` is the embedding of the principal ideles. -/
@[simp]
theorem ideleShortExact_incl : (ideleShortExact K).incl = principalIdele K :=
  (rfl)

/-- The projection of {lean}`ideleShortExact K` is the quotient map onto the idele classes. -/
@[simp]
theorem ideleShortExact_proj : (ideleShortExact K).proj = ideleClassMk K :=
  (rfl)

variable {K} in
/-- *Idele classes fixed by a subgroup lift to fixed ideles.* If a subgroup {lean}`V` of $`G_K`
fixes an idele class {lean}`c`, then {lean}`c` is the class of an idele fixed by {lean}`V`. In field
notation: the idele classes of the fixed field $`L` of {lean}`V` are $`I_L / L^x`. -/
theorem _root_.Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq
    (V : Subgroup (AbsoluteGaloisGroup K))
    {c : IdeleClassCoeff K} (hc : ∀ v ∈ V, v • c = c) :
    ∃ x : IdeleCoeff K, (∀ v ∈ V, v • x = x) ∧ ideleClassMk K x = c := by
  have hcl : IsClosed
      (MulAction.stabilizer (AbsoluteGaloisGroup K) c : Set (AbsoluteGaloisGroup K)) :=
    Subgroup.isClosed_of_isOpen _ (continuousSMul_iff_stabilizer_isOpen.1 inferInstance c)
  have hW : V.topologicalClosure ≤ MulAction.stabilizer (AbsoluteGaloisGroup K) c :=
    Subgroup.topologicalClosure_minimal V (fun v hv ↦ (MulAction.mem_stabilizer_iff).2 (hc v hv))
      hcl
  have hV := V.isClosed_topologicalClosure
  have := subsingleton_H1_unitsCoeff_of_isClosed K V.topologicalClosure hV
  let S := (ideleShortExact K).restrict V.topologicalClosure
  obtain ⟨x, hx⟩ := S.explicitCoeff0_surjective_of_subsingleton
    ⟨c, (FixedPoints.mem_addSubgroup _ _ _).2 fun v ↦ (MulAction.mem_stabilizer_iff).1
        (hW v.property)⟩
  refine ⟨x, fun v hv ↦ (FixedPoints.mem_addSubgroup _ _ _).1 x.property
    ⟨v, V.le_topologicalClosure hv⟩, ?_⟩
  simpa [S] using congrArg Subtype.val hx

/-! ### The maps of formations -/

/-- *The principal ideles as a map of formations*: $`(K^s)^x \to I_{K^s}`, read on the coefficient
modules of {lean}`unitsFormation K` and {lean}`ideleFormation K`. -/
def principalIdeleHom : (unitsFormation K).toRep ⟶ (ideleFormation K).toRep :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((ideleCoeffEquivIdeleFormation K).toAddMonoidHom.comp <| (principalIdele K).toAddMonoidHom.comp
      (unitsCoeffEquivUnitsFormation K).symm.toAddMonoidHom).toIntLinearMap
    fun g x ↦ by
      obtain ⟨x, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective x
      rw [← unitsCoeffEquivUnitsFormation_smul]
      simpa using ideleCoeffEquivIdeleFormation_smul K g (principalIdele K x)

/-- {lean}`principalIdeleHom K` sends a unit of $`K^s` to its principal idele. -/
@[simp]
theorem principalIdeleHom_hom_apply (x : UnitsCoeff K) :
    (principalIdeleHom K).hom (unitsCoeffEquivUnitsFormation K x) =
      ideleCoeffEquivIdeleFormation K (principalIdele K x) := by
  simp [principalIdeleHom]

/-- *The quotient map onto the idele classes as a map of formations*: $`I_{K^s} \to C_{K^s}`, read
on the coefficient modules of {lean}`ideleFormation K` and {lean}`globalFormation K`. -/
def ideleClassHom : (ideleFormation K).toRep ⟶ (globalFormation K).toRep :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((ideleClassCoeffEquivGlobalFormation K).toAddMonoidHom.comp <|
      (ideleClassMk K).toAddMonoidHom.comp
        (ideleCoeffEquivIdeleFormation K).symm.toAddMonoidHom).toIntLinearMap
    fun g x ↦ by
      obtain ⟨x, rfl⟩ := (ideleCoeffEquivIdeleFormation K).surjective x
      rw [← ideleCoeffEquivIdeleFormation_smul]
      simpa using ideleClassCoeffEquivGlobalFormation_smul K g (ideleClassMk K x)

/-- {lean}`ideleClassHom K` sends an idele of $`K^s` to its idele class. -/
@[simp]
theorem ideleClassHom_hom_apply (x : IdeleCoeff K) :
    (ideleClassHom K).hom (ideleCoeffEquivIdeleFormation K x) =
      ideleClassCoeffEquivGlobalFormation K (ideleClassMk K x) := by
  simp [ideleClassHom]

/-! ### The exact sequence $`0 \to L^x \to I_L \to C_L \to 0` of a layer -/

variable (L : NormalLayer (AbsoluteGaloisGroup K))

/-- The exactness of $`(K^s)^x \to I_{K^s} \to C_{K^s}`, read on the coefficient modules of the
three formations. -/
theorem exact_principalIdeleHom_ideleClassHom :
    Function.Exact (principalIdeleHom K).hom (ideleClassHom K).hom := by
  intro x
  obtain ⟨x, rfl⟩ := (ideleCoeffEquivIdeleFormation K).surjective x
  rw [ideleClassHom_hom_apply, AddEquiv.map_eq_zero_iff, ideleClassMk_eq_zero_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨unitsCoeffEquivUnitsFormation K y, by rw [principalIdeleHom_hom_apply,
    hy]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective y
  rw [principalIdeleHom_hom_apply] at hy
  exact ⟨y, (ideleCoeffEquivIdeleFormation K).injective hy⟩

/-- *The sequence $`L^x \to I_L \to C_L` of a layer*: the coefficient modules of the units, idele
and idele-class formations at the top of the layer, with the maps induced by the principal ideles
and the quotient map onto the idele classes. -/
-- The body is exposed so that the terms of the sequence unfold to the layer coefficient modules
-- `L.rep F`: the connecting map of the sequence is only typed as a map between the cohomology of
-- the layer in `globalFormation K` and in `unitsFormation K` through that unfolding.
@[expose]
def ideleShortComplex : ShortComplex (Rep ℤ L.Gal) :=
  ShortComplex.mk (L.repMap (principalIdeleHom K)) (L.repMap (ideleClassHom K))
    (L.repMap_comp_eq_zero (exact_principalIdeleHom_ideleClassHom K))

/-- *The sequence $`0 \to L^x \to I_L \to C_L \to 0` of a layer is exact.* Exactness on the right is
Hilbert 90 for the top subgroup of the layer, through
{name}`Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq`. -/
theorem ideleShortComplex_shortExact : (ideleShortComplex K L).ShortExact := by
  refine L.shortExact_repMap (fun x y h ↦ ?_) (exact_principalIdeleHom_ideleClassHom K)
    fun y hy ↦ ?_
  · obtain ⟨x, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective x
    obtain ⟨y, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective y
    rw [principalIdeleHom_hom_apply, principalIdeleHom_hom_apply] at h
    rw [principalIdele_injective ((ideleCoeffEquivIdeleFormation K).injective h)]
  · obtain ⟨c, rfl⟩ := (ideleClassCoeffEquivGlobalFormation K).surjective y
    obtain ⟨x, hx, rfl⟩ := Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq L.top.toSubgroup
      (c := c) fun v hv ↦ (ideleClassCoeffEquivGlobalFormation K).injective <| by
        rw [ideleClassCoeffEquivGlobalFormation_smul]
        exact (globalFormation K).mem_level.1 hy v hv
    refine ⟨ideleCoeffEquivIdeleFormation K x, (ideleFormation K).mem_level.2 fun v hv ↦ ?_,
      ideleClassHom_hom_apply K x⟩
    rw [← ideleCoeffEquivIdeleFormation_smul, hx v hv]

/-! ### The lifting obstruction -/

/-- *The map $`H^2(\operatorname{Gal}(L/F), L^x) \to H^2(\operatorname{Gal}(L/F), I_L)`* induced by
the embedding $`L^x \to I_L` of the principal ideles of the layer. -/
def multiplicativeToIdeleH2 : L.H (unitsFormation K) 2 →+ L.H (ideleFormation K) 2 :=
  ((groupCohomology.functor ℤ L.Gal 2).map (L.repMap (principalIdeleHom K))).hom.toAddMonoidHom

/-- {lean}`multiplicativeToIdeleH2 K L` is the map induced in degree two by the principal ideles of
the layer. -/
theorem multiplicativeToIdeleH2_def :
    multiplicativeToIdeleH2 K L =
      ((groupCohomology.functor ℤ L.Gal 2).map
        (L.repMap (principalIdeleHom K))).hom.toAddMonoidHom :=
  (rfl)

/-- {lean}`multiplicativeToIdeleH2 K L` applies Mathlib's cohomology map of the principal ideles of
the layer. -/
theorem multiplicativeToIdeleH2_apply (y : L.H (unitsFormation K) 2) :
    multiplicativeToIdeleH2 K L y =
      groupCohomology.map (MonoidHom.id L.Gal) (L.repMap (principalIdeleHom K)) 2 y :=
  (rfl)

/-- *The comparison $`H^2(\operatorname{Gal}(L/F), I_L) \to H^2(\operatorname{Gal}(L/F), C_L)`*
induced by the quotient map $`I_L \to C_L` onto the idele classes of the layer. -/
def ideleToClassH2 : L.H (ideleFormation K) 2 →+ L.H (globalFormation K) 2 :=
  ((groupCohomology.functor ℤ L.Gal 2).map (L.repMap (ideleClassHom K))).hom.toAddMonoidHom

/-- {lean}`ideleToClassH2 K L` is the map induced in degree two by the quotient map onto the idele
classes of the layer. -/
theorem ideleToClassH2_def :
    ideleToClassH2 K L =
      ((groupCohomology.functor ℤ L.Gal 2).map (L.repMap (ideleClassHom K))).hom.toAddMonoidHom :=
  (rfl)

/-- {lean}`ideleToClassH2 K L` applies Mathlib's cohomology map of the quotient map onto the idele
classes of the layer. -/
theorem ideleToClassH2_apply (x : L.H (ideleFormation K) 2) :
    ideleToClassH2 K L x =
      groupCohomology.map (MonoidHom.id L.Gal) (L.repMap (ideleClassHom K)) 2 x :=
  (rfl)

/-- *The obstruction to lifting*: the connecting homomorphism
$`H^2(\operatorname{Gal}(L/F), C_L) \to H^3(\operatorname{Gal}(L/F), L^x)` of the exact sequence
$`0 \to L^x \to I_L \to C_L \to 0`. Its target is the third cohomology of the layer in the
multiplicative formation {lean}`unitsFormation K`. -/
def classToMultiplicativeH3 : L.H (globalFormation K) 2 →+ L.H (unitsFormation K) 3 :=
  (groupCohomology.δ (ideleShortComplex_shortExact K L) 2 3 rfl).hom.toAddMonoidHom

/-- {lean}`classToMultiplicativeH3 K L` is Mathlib's connecting homomorphism
{name}`groupCohomology.δ` of the exact sequence $`0 \to L^x \to I_L \to C_L \to 0`. -/
theorem classToMultiplicativeH3_def :
    classToMultiplicativeH3 K L =
      (groupCohomology.δ (ideleShortComplex_shortExact K L) 2 3 rfl).hom.toAddMonoidHom :=
  (rfl)

/-- *Exactness at the idele layer*: a class of $`H^2(\operatorname{Gal}(L/F), I_L)` vanishes in
$`H^2(\operatorname{Gal}(L/F), C_L)` exactly when it comes from
$`H^2(\operatorname{Gal}(L/F), L^x)`. -/
theorem ker_ideleToClassH2 : (ideleToClassH2 K L).ker = (multiplicativeToIdeleH2 K L).range := by
  have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (groupCohomology.mapShortComplex₂_exact (ideleShortComplex_shortExact K L) 2)
  exact (congrArg Submodule.toAddSubgroup h).symm

/-- *The comparison with idele classes commutes with inflation*: for a refinement $`L'/F` of the
layer $`L/F`, mapping the inflation of a class of $`H^2(\operatorname{Gal}(L/F), I_L)` to
$`H^2(\operatorname{Gal}(L'/F), C_{L'})` is inflating its image in
$`H^2(\operatorname{Gal}(L/F), C_L)`. -/
theorem ideleToClassH2_cohomologyInfl {old new : NormalLayer (AbsoluteGaloisGroup K)}
    (T : LayerRefinement old new) (x : old.H (ideleFormation K) 2) :
    ideleToClassH2 K new (T.cohomologyInfl (ideleFormation K) 2 x) =
      T.cohomologyInfl (globalFormation K) 2 (ideleToClassH2 K old x) :=
  ConcreteCategory.congr_hom (T.cohomologyInfl_comp_map_repMap (ideleClassHom K) 2) x

/-- *Exactness at the idele-class layer*: a class of $`H^2(\operatorname{Gal}(L/F), C_L)` lifts to
$`H^2(\operatorname{Gal}(L/F), I_L)` exactly when its obstruction in
$`H^3(\operatorname{Gal}(L/F), L^x)` vanishes. -/
theorem range_ideleToClassH2 :
    (ideleToClassH2 K L).range = (classToMultiplicativeH3 K L).ker := by
  have h := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (groupCohomology.mapShortComplex₃_exact (ideleShortComplex_shortExact K L) (i := 2) rfl)
  exact congrArg Submodule.toAddSubgroup h

/-- *On a cyclic layer every class of $`H^2(\operatorname{Gal}(L/F), C_L)` lifts to the ideles.* For
cyclic $`\operatorname{Gal}(L/F)`,
$`H^3(\operatorname{Gal}(L/F), L^x) \cong H^1(\operatorname{Gal}(L/F), L^x)` by two-periodicity, and
the latter vanishes by Hilbert 90, so the obstruction {name}`classToMultiplicativeH3` is zero. -/
theorem surjective_ideleToClassH2_of_isCyclic [IsCyclic L.Gal] :
    Function.Surjective (ideleToClassH2 K L) := by
  have : Subsingleton (L.H (unitsFormation K) 1) := subsingleton_h1_unitsFormation L
  have e : L.H (unitsFormation K) 3 ≅ L.H (unitsFormation K) 1 :=
    (L.tateHIsoH _ 3).symm ≪≫ Rep.FiniteCyclicGroup.periodicIso _ (3 : ℕ) (1 : ℕ) (by decide) ≪≫
      L.tateHIsoH _ 1
  have : Subsingleton (L.H (unitsFormation K) 3) := e.toLinearEquiv.toEquiv.subsingleton
  intro x
  have hx : x ∈ (classToMultiplicativeH3 K L).ker := Subsingleton.elim _ _
  rw [← range_ideleToClassH2] at hx
  exact hx

end TauCeti.ClassFieldTheory
