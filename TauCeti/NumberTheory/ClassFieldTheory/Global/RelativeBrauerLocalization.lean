/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.InvariantSum
public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro
import scripts.DocRoles

set_option doc.verso true

/-!
# The localizations of a relative Brauer class and the cohomology of the ideles

Let $`L/K` be a finite Galois extension of number fields with Galois group $`G`, embedded in $`K^s`
by $`\sigma`. A class $`x \in H^2(G, L^x)` gives the Brauer class
$`\operatorname{relBrInfl}(K, L, \sigma, x) \in \operatorname{Br} K`, whose localization at a place
$`v` of $`K` is its base change to the completion $`K_v`. It also gives, through the principal
ideles $`L^x \to I_L` ({forward_lean (ns := TauCeti.ClassFieldTheory)}`unitsToIdeles`), a class of
$`H^2(G, I_L)`, which has a semi-local component in $`H^2(G, (K_v \otimes_{K} L)^x)` at every place
$`v`, finite
({name (full := TauCeti.ClassFieldTheory.idelesToSemilocalUnits)}`idelesToSemilocalUnits`) or
infinite
({name (full := TauCeti.ClassFieldTheory.idelesToInfiniteSemilocalUnits)}`idelesToInfiniteSemilocalUnits`).
This file shows that the two families carry the same information: the semi-local component of $`x`
at $`v` vanishes exactly when the localization of its Brauer class at $`v` does. Hence the image of
$`x` in $`H^2(G, I_L)` vanishes exactly when every localization of its Brauer class vanishes
({forward (full := TauCeti.ClassFieldTheory.map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero)}`map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero`).

This is the idelic half of the injectivity of
$`\operatorname{Br} K \to \bigoplus_v \operatorname{Br} K_v` (Albert–Brauer–Hasse–Noether): a split
class with trivial localizations dies in $`H^2(G, I_L)`, so by the exact sequence
$`1 \to L^x \to I_L \to C_L \to 1` it comes from $`H^1(G, C_L)`.

The comparison at a place $`v` goes through Shapiro's lemma. For a place $`w` of $`L` above $`v`,
the semi-local units are coinduced from the units of the completion $`L_w` as a representation of
the decomposition group $`D_w`
({name (full := TauCeti.semilocalUnitsCoindIso)}`semilocalUnitsCoindIso`,
{name (full := TauCeti.GlobalNumberFields.infiniteSemilocalUnitsCoindIso)}`infiniteSemilocalUnitsCoindIso`),
so the semi-local component of $`x` is determined by its restriction to $`D_w`, read in $`L_w^x`
({name}`groupCohomology.map_id_eq_zero_iff_of_comp_eq_resCoindToHom`). The decomposition group is
the Galois group of $`L_w/K_v`
({name (full := IsDedekindDomain.HeightOneSpectrum.decompositionHom)}`decompositionHom`,
{name (full := NumberField.InfinitePlace.decompositionHom)}`decompositionHom`), and there the
restriction is the map
$`H^2(\operatorname{Gal}(L/K), L^x) \to H^2(\operatorname{Gal}(L_w/K_v), L_w^x)` along restriction
of automorphisms and the inclusion $`L^x \to L_w^x`
({forward (full := TauCeti.ClassFieldTheory.map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff)}`map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff`).
That map is how base change to $`K_v` acts on inflated Brauer classes
({name (full := TauCeti.ClassFieldTheory.brBaseChange_relBrInfl)}`brBaseChange_relBrInfl`), and
inflation into $`\operatorname{Br} K_v` is injective
({name (full := TauCeti.ClassFieldTheory.relBrInfl_injective)}`relBrInfl_injective`).

## Main results

* {forward}`TauCeti.ClassFieldTheory.map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff`,
  {forward}`TauCeti.ClassFieldTheory.map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff`:
  in every degree, the semi-local component of a class of $`H^n(G, L^x)` at a finite or infinite
  place $`v` vanishes exactly when its image in $`H^n(\operatorname{Gal}(L_w/K_v), L_w^x)` does.
* {forward (full := TauCeti.ClassFieldTheory.map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero)}`map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero`,
  {forward (full := TauCeti.ClassFieldTheory.map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero)}`map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero`:
  in degree two, it vanishes exactly when the localization at $`v` of the Brauer class does.
* {forward}`TauCeti.ClassFieldTheory.map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero`: the
  image of $`x \in H^2(G, L^x)` in $`H^2(G, I_L)` vanishes exactly when every localization of
  $`\operatorname{relBrInfl}(K, L, \sigma, x)` vanishes.

## References

* J. S. Milne, _Class Field Theory_, Chapter VII, Lemma 2.4 and Proposition 2.5, and Chapter VIII,
  §4.
* J. Tate, _Global class field theory_, in J. W. S. Cassels and A. Fröhlich (eds.),
  _Algebraic Number Theory_, Chapter VII, §§6–7.
-/

public section
noncomputable section

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped AdicCompletionExtension Pointwise TensorProduct

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]

section Finite

variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

/-- The inclusion $`L^x \to L_w^x`, as a morphism of representations of the decomposition group of
{lean}`w`. -/
private def unitsToDecompositionUnits :
    Rep.res (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal).subtype
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) ⟶ decompositionUnitsRep v w :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Units.map (algebraMap L (w.adicCompletion L) : L →* _)).toAdditive.toIntLinearMap
    fun d a ↦ Additive.toMul.injective <| Units.ext <|
      (decompositionHom_algebraMap (v := v) d (Additive.toMul a : Lˣ)).symm

/-- {name}`unitsToDecompositionUnits` sends $`a \in L^x` to its image in $`L_w`. -/
private theorem coe_unitsToDecompositionUnits_hom_apply (a : Additive Lˣ) :
    ((Additive.toMul ((unitsToDecompositionUnits v w).hom a) : (w.adicCompletion L)ˣ) :
      w.adicCompletion L) = algebraMap L (w.adicCompletion L) (Additive.toMul a : Lˣ) :=
  rfl

/-- The semi-local component at {lean}`v` of the principal idele of $`a \in L^x` is $`1 \otimes a`.
-/
private theorem coe_unitsToIdeles_idelesToSemilocalUnits_hom_apply
    (a : Additive Lˣ) :
    ((Additive.toMul (α := (v.adicCompletion K ⊗[K] L)ˣ)
      ((unitsToIdeles K L ≫ idelesToSemilocalUnits L v).hom a) : (v.adicCompletion K ⊗[K] L)ˣ) :
        v.adicCompletion K ⊗[K] L) = 1 ⊗ₜ[K] ((Additive.toMul a : Lˣ) : L) := by
  have h : (unitsToIdeles K L ≫ idelesToSemilocalUnits L v).hom a =
      Additive.ofMul (finiteIdeleSemilocalHom L v
        (FiniteAdeleRing.unitEmbedding (𝓞 L) L (Additive.toMul a))) :=
    (congrArg (idelesToSemilocalUnits L v).hom (unitsToIdeles_hom_apply (K := K) L a)).trans
      ((idelesToSemilocalUnits_hom_apply L v _).trans
        (congrArg (fun z ↦ Additive.ofMul (finiteIdeleSemilocalHom L v z))
          (IdeleGroup.toFiniteIdele_unitEmbedding (𝓞 L) L _)))
  rw [h, toMul_ofMul, coe_finiteIdeleSemilocalHom, FiniteAdeleRing.unitEmbedding_apply,
    finiteAdeleSemilocalHom_algebraMap]

/-- The principal ideles followed by the semi-local component at {lean}`v` and the coinduction map
of the semi-local units are the adjunct of the inclusion $`L^x \to L_w^x`. -/
private theorem unitsToIdeles_comp_semilocalUnitsToCoind :
    unitsToIdeles K L ≫ idelesToSemilocalUnits L v ≫ semilocalUnitsToCoind v w =
      Rep.resCoindToHom _ _ _ (unitsToDecompositionUnits v w) := by
  ext (a : Additive Lˣ) g
  refine (Additive.toMul (α := (w.adicCompletion L)ˣ)).injective (Units.ext ?_)
  refine (semilocalUnitsToCoind_apply v w (Additive.toMul (α := (v.adicCompletion K ⊗[K] L)ˣ)
    ((unitsToIdeles K L ≫ idelesToSemilocalUnits L v).hom a)) g).trans ?_
  rw [coe_unitsToIdeles_idelesToSemilocalUnits_hom_apply,
    Algebra.TensorProduct.baseChangeAutHom_tmul,
    HeightOneSpectrum.adicCompletionSemilocalEquiv_tmul, map_one, one_mul]
  rw [Representation.IntertwiningMap.coe_toLinearMap]
  refine Eq.trans ?_ ((congrArg (fun z ↦ Units.val (Additive.toMul z : (w.adicCompletion L)ˣ))
    (Rep.resCoindToHom_hom_apply_coe _ _ _ (unitsToDecompositionUnits v w) a g)).trans <|
      (coe_unitsToDecompositionUnits_hom_apply v w _).trans <| congrArg (algebraMap L _) <|
        congrArg (fun z ↦ Units.val (Additive.toMul z : Lˣ))
          (Rep.ofMulDistribMulAction_ρ_apply_apply g a)).symm
  rw [toMul_ofMul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]

variable [IsGalois K L]

/-- *The semi-local component of a class of $`H^n(\operatorname{Gal}(L/K), L^x)` at a finite place*
{lean}`v` vanishes exactly when the class vanishes in $`H^n(\operatorname{Gal}(L_w/K_v), L_w^x)`,
for any place {lean}`w` of {lean}`L` above {lean}`v`, along restriction of automorphisms and the
inclusion $`L^x \to L_w^x`. -/
theorem map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff (n : ℕ)
    (x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) n) :
    groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L ≫ idelesToSemilocalUnits L v) n x = 0 ↔
      groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K L (v.adicCompletion K) (w.adicCompletion L)) n x = 0 :=
  groupCohomology.map_id_eq_zero_iff_of_comp_eq_resCoindToHom _
    ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩
    restrictNormalHom_restrictScalarsHom_decompositionHom _ (unitsToDecompositionUnits v w)
    -- both are the inclusion `Lˣ → L_wˣ`
    (LinearMap.ext fun a ↦ (unitsBaseChangeHom_apply K L (v.adicCompletion K)
      (w.adicCompletion L) (Additive.toMul a)).symm)
    _ (semilocalUnitsCoindIso v w)
    (by rw [semilocalUnitsCoindIso_hom, Category.assoc,
      unitsToIdeles_comp_semilocalUnitsToCoind]) n x

variable {v} in
/-- *The semi-local component of a class of $`H^2(\operatorname{Gal}(L/K), L^x)` at a finite place*
{lean}`v` vanishes exactly when the localization at {lean}`v` of its Brauer class vanishes. -/
theorem map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero
    (σ : L →ₐ[K] SeparableClosure K)
    (x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) :
    groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L ≫ idelesToSemilocalUnits L v) 2 x = 0 ↔
      brBaseChange K (v.adicCompletion K) (relBrInfl K L σ x) = 0 := by
  obtain ⟨w, hw⟩ := under_surjective (𝓞 K) (𝓞 L) v
  have : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
  rw [map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff v w,
    brBaseChange_relBrInfl K (v.adicCompletion K) L (w.adicCompletion L) σ IsSepClosed.lift,
    map_eq_zero_iff _ (relBrInfl_injective _ _ _)]

end Finite

section Infinite

open NumberField.InfinitePlace GlobalNumberFields
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]

/-- The inclusion $`L^x \to L_w^x` at an infinite place {lean}`w`, as a morphism of representations
of the decomposition group of {lean}`w`. -/
private def unitsToInfiniteDecompositionUnits :
    Rep.res (MulAction.stabilizer (L ≃ₐ[K] L) w).subtype
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) ⟶ infiniteDecompositionUnitsRep v w :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Units.map (algebraMap L w.Completion : L →* _)).toAdditive.toIntLinearMap
    fun d a ↦ Additive.toMul.injective <| Units.ext <| by
      -- Removing `Additive` and unit wrappers leaves the two field-valued maps.
      -- State that equality explicitly so the public completion comparison applies.
      change algebraMap L w.Completion ((d : L ≃ₐ[K] L) ((Additive.toMul a : Lˣ) : L)) =
        (decompositionHom v w d) (algebraMap L w.Completion ((Additive.toMul a : Lˣ) : L))
      simpa only [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe] using
        (decompositionHom_algebraMap (v := v) d ((Additive.toMul a : Lˣ) : L)).symm

omit [NumberField K] [NumberField L] in
/-- {name}`unitsToInfiniteDecompositionUnits` sends $`a \in L^x` to its image in $`L_w`. -/
private theorem coe_unitsToInfiniteDecompositionUnits_hom_apply (a : Additive Lˣ) :
    ((Additive.toMul ((unitsToInfiniteDecompositionUnits v w).hom a) : w.Completionˣ) :
      w.Completion) = algebraMap L w.Completion (Additive.toMul a : Lˣ) :=
  rfl

/-- The semi-local component at the infinite place {lean}`v` of the principal idele of $`a \in L^x`
is $`1 \otimes a`. -/
private theorem coe_unitsToIdeles_idelesToInfiniteSemilocalUnits_hom_apply
    (a : Additive Lˣ) :
    ((Additive.toMul (α := (v.Completion ⊗[K] L)ˣ)
      ((unitsToIdeles K L ≫ idelesToInfiniteSemilocalUnits L v).hom a) : (v.Completion ⊗[K] L)ˣ) :
        v.Completion ⊗[K] L) = 1 ⊗ₜ[K] ((Additive.toMul a : Lˣ) : L) :=
  (coe_idelesToInfiniteSemilocalUnits_hom_apply L v _).trans <|
    (congrArg (fun z : Additive (IdeleGroup (𝓞 L) L) ↦
      infiniteAdeleSemilocalHom L v ((Additive.toMul z : IdeleGroup (𝓞 L) L) : AdeleRing (𝓞 L) L).1)
      (unitsToIdeles_hom_apply (K := K) L a)).trans
    (infiniteAdeleSemilocalHom_algebraMap (L := L) (v := v) _)

/-- The principal ideles followed by the semi-local component at the infinite place {lean}`v` and
the coinduction map of the semi-local units are the adjunct of the inclusion $`L^x \to L_w^x`. -/
private theorem unitsToIdeles_comp_infiniteSemilocalUnitsToCoind :
    unitsToIdeles K L ≫ idelesToInfiniteSemilocalUnits L v ≫ infiniteSemilocalUnitsToCoind v w =
      Rep.resCoindToHom _ _ _ (unitsToInfiniteDecompositionUnits v w) := by
  ext (a : Additive Lˣ) g
  refine (Additive.toMul (α := w.Completionˣ)).injective (Units.ext ?_)
  refine (infiniteSemilocalUnitsToCoind_apply v w (Additive.toMul (α := (v.Completion ⊗[K] L)ˣ)
    ((unitsToIdeles K L ≫ idelesToInfiniteSemilocalUnits L v).hom a)) g).trans ?_
  rw [coe_unitsToIdeles_idelesToInfiniteSemilocalUnits_hom_apply,
    Algebra.TensorProduct.baseChangeAutHom_tmul, infiniteSemilocalEquiv_tmul, map_one, one_mul]
  rw [Representation.IntertwiningMap.coe_toLinearMap]
  refine Eq.trans ?_ ((congrArg (fun z ↦ Units.val (Additive.toMul z : w.Completionˣ))
    (Rep.resCoindToHom_hom_apply_coe _ _ _ (unitsToInfiniteDecompositionUnits v w) a g)).trans <|
      (coe_unitsToInfiniteDecompositionUnits_hom_apply v w _).trans <| congrArg (algebraMap L _) <|
        congrArg (fun z ↦ Units.val (Additive.toMul z : Lˣ))
          (Rep.ofMulDistribMulAction_ρ_apply_apply g a)).symm
  rw [toMul_ofMul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]

variable [IsGalois K L]

/-- *The semi-local component of a class of $`H^n(\operatorname{Gal}(L/K), L^x)` at an infinite
place* {lean}`v` vanishes exactly when the class vanishes in
$`H^n(\operatorname{Gal}(L_w/K_v), L_w^x)`, for any place {lean}`w` of {lean}`L` above {lean}`v`,
along restriction of automorphisms and the inclusion $`L^x \to L_w^x`. -/
theorem map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff (n : ℕ)
    (x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) n) :
    groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L ≫ idelesToInfiniteSemilocalUnits L v) n
        x = 0 ↔
      groupCohomology.map ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K L v.Completion w.Completion) n x = 0 :=
  groupCohomology.map_id_eq_zero_iff_of_comp_eq_resCoindToHom _
    ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩
    InfinitePlace.restrictNormalHom_restrictScalarsHom_decompositionHom _
    (unitsToInfiniteDecompositionUnits v w)
    -- both are the inclusion `Lˣ → L_wˣ`
    (LinearMap.ext fun a ↦ (unitsBaseChangeHom_apply K L v.Completion w.Completion
      (Additive.toMul a)).symm)
    _ (infiniteSemilocalUnitsCoindIso v w)
    (by rw [infiniteSemilocalUnitsCoindIso_hom, Category.assoc,
      unitsToIdeles_comp_infiniteSemilocalUnitsToCoind]) n x

variable {v} in
/-- *The semi-local component of a class of $`H^2(\operatorname{Gal}(L/K), L^x)` at an infinite
place* {lean}`v` vanishes exactly when the localization at {lean}`v` of its Brauer class vanishes.
-/
theorem map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero
    (σ : L →ₐ[K] SeparableClosure K)
    (x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) :
    groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L ≫ idelesToInfiniteSemilocalUnits L v) 2
        x = 0 ↔
      brBaseChange K v.Completion (relBrInfl K L σ x) = 0 := by
  obtain ⟨w, _⟩ : ∃ w : InfinitePlace L, w.LiesOver v := by
    obtain ⟨w, rfl⟩ := comap_surjective (K := L) v
    exact ⟨w, inferInstance⟩
  have := isGalois_completion v w
  rw [map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff v w,
    brBaseChange_relBrInfl K v.Completion L w.Completion σ IsSepClosed.lift,
    map_eq_zero_iff _ (relBrInfl_injective _ _ _)]

end Infinite

/-! ### All places together -/

variable [IsGalois K L]

/-- *A split Brauer class has trivial localizations exactly when it dies in the cohomology of the
ideles.* For $`L/K` finite Galois, embedded in $`K^s` by {lean}`σ`, a class
$`x \in H^2(\operatorname{Gal}(L/K), L^x)` maps to zero in $`H^2(\operatorname{Gal}(L/K), I_L)`
under the principal ideles exactly when every localization of the Brauer class
{lean}`relBrInfl K L σ x`, at the finite and at the infinite places, vanishes. -/
theorem map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero (σ : L →ₐ[K] SeparableClosure K)
    (x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) :
    groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L) 2 x = 0 ↔
      brLocalization K (relBrInfl K L σ x) = 0 := by
  set y := groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L) 2 x
  -- the semi-local components of `y` are those of `x`
  have hfin (v : HeightOneSpectrum (𝓞 K)) :
      groupCohomology.map (MonoidHom.id _) (idelesToSemilocalUnits L v) 2 y = 0 ↔
        brBaseChange K (v.adicCompletion K) (relBrInfl K L σ x) = 0 := by
    rw [← map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero σ x,
      groupCohomology.map_id_comp, ModuleCat.comp_apply]
  have hinf (w : InfinitePlace K) :
      groupCohomology.map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits L w) 2 y = 0 ↔
        brBaseChange K w.Completion (relBrInfl K L σ x) = 0 := by
    rw [← map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero σ x,
      groupCohomology.map_id_comp, ModuleCat.comp_apply]
  constructor
  · intro hy
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply, ← hfin, hy, map_zero]
    · rw [brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply, ← hinf, hy, map_zero]
  · intro hx
    -- `y` is detected by its semi-local components, read in Tate cohomology
    let e := (_root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := L ≃ₐ[K] L) 2)
    have h {Y : Rep ℤ (L ≃ₐ[K] L)} (f : idelesRep K L ⟶ Y)
        (hf : groupCohomology.map (MonoidHom.id _) f 2 y = 0) :
        ((tateCohomologyFunctor ((2 : ℕ) : ℤ)).map f).hom (e.inv.app _ y) = 0 :=
      calc ((tateCohomologyFunctor ((2 : ℕ) : ℤ)).map f).hom (e.inv.app _ y)
          _ = (e.inv.app _ ≫ (tateCohomologyFunctor ((2 : ℕ) : ℤ)).map f).hom y :=
            (ModuleCat.comp_apply _ _ y).symm
          _ = ((groupCohomology.functor ℤ (L ≃ₐ[K] L) 2).map f ≫ e.inv.app _).hom y := by
            rw [e.inv.naturality]
          _ = (e.inv.app _).hom (groupCohomology.map (MonoidHom.id _) f 2 y) := by
            rw [groupCohomology.functor_map]
            exact ModuleCat.comp_apply _ _ y
          _ = 0 := by rw [hf]; exact map_zero _
    suffices e.inv.app _ y = 0 from
      (e.app _).symm.toLinearEquiv.injective (this.trans (map_zero _).symm)
    exact eq_zero_of_forall_map_semilocal_eq_zero L 2
      (fun v ↦ h _ ((hfin v).2 (by simpa using congrArg (fun z ↦ z.1 v) hx)))
      (fun w ↦ h _ ((hinf w).2 (by simpa using congrArg (fun z ↦ z.2 w) hx)))

end TauCeti.ClassFieldTheory
