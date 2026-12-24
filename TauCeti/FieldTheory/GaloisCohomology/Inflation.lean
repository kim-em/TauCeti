/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The units along a tower of Galois extensions

Let $`K \subseteq L \subseteq M` be a tower of fields with $`L/K` normal. Restriction
$`\operatorname{Gal}(M/K) \to \operatorname{Gal}(L/K)` and the inclusion $`L^x \to M^x` are
compatible: $`\sigma(\iota(a)) = \iota(\sigma|_L(a))` for $`\sigma \in \operatorname{Gal}(M/K)` and
$`a \in L^x`. This file records the inclusion as a morphism {forward}`TauCeti.unitsInflationHom`
applied to $`K`, $`L` and $`M` from the restriction of the $`\operatorname{Gal}(L/K)`-representation
$`L^x` to the $`\operatorname{Gal}(M/K)`-representation $`M^x`. Through {name}`groupCohomology.map`
applied to {name}`AlgEquiv.restrictNormalHom` of $`L` it induces the inflation maps

$`H^n(\operatorname{Gal}(L/K), L^x) \to H^n(\operatorname{Gal}(M/K), M^x)`,

in particular the inflation of relative Brauer groups
$`H^2(\operatorname{Gal}(L/K), L^x) \to H^2(\operatorname{Gal}(M/K), M^x)` along which local
invariants are compared.

More generally, for $`K \subseteq K'` and $`L \subseteq M'` with $`M'` a $`K'`-algebra, every
$`\sigma \in \operatorname{Gal}(M'/K')` is $`K`-linear and restricts to $`L`. The inclusion
$`L^x \to M'^x` is then a morphism {forward}`TauCeti.unitsBaseChangeHom` applied to $`K`, $`L`,
$`K'` and $`M'` from the restriction of $`L^x` along
$`\operatorname{Gal}(M'/K') \to \operatorname{Gal}(L/K)` to $`M'^x`. Together with that homomorphism
it induces the base change map
$`H^n(\operatorname{Gal}(L/K), L^x) \to H^n(\operatorname{Gal}(M'/K'), M'^x)`.

For $`K' = L` and $`M' = M` the base change map is restriction
$`H^n(\operatorname{Gal}(M/K), M^x) \to H^n(\operatorname{Gal}(M/L), M^x)`, and inflation from
$`\operatorname{Gal}(E/K)` followed by restriction to $`\operatorname{Gal}(M/L)` is base change from
$`E/K` to $`M/L`
({forward (full := TauCeti.map_unitsInflationHom_comp_map_unitsBaseChangeHom)}`map_unitsInflationHom_comp_map_unitsBaseChangeHom`).
In degree two, for $`M/K` finite Galois, inflation and restriction form the exact sequence

$`0 \to H^2(\operatorname{Gal}(L/K), L^x) \to H^2(\operatorname{Gal}(M/K), M^x) \to H^2(\operatorname{Gal}(M/L), M^x)`

({forward (full := TauCeti.map_unitsInflationHom_two_injective)}`map_unitsInflationHom_two_injective`,
{forward (full := TauCeti.mem_range_map_unitsInflationHom_two_iff)}`mem_range_map_unitsInflationHom_two_iff`):
this is the inflation-restriction sequence of
$`\operatorname{Gal}(M/L) \to \operatorname{Gal}(M/K) \to \operatorname{Gal}(L/K)`, whose hypothesis
$`H^1(\operatorname{Gal}(M/L), M^x) = 0` is Hilbert's Theorem 90, and whose quotient term is
identified with $`H^2(\operatorname{Gal}(L/K), L^x)` because the units of $`M` fixed by
$`\operatorname{Gal}(M/L)` are the units of $`L`. In the language of relative Brauer groups,
$`\operatorname{Br}(M/K) \cap \ker(\operatorname{res}_{M/L}) = \operatorname{Br}(L/K)`.

## Main definitions

* {forward}`TauCeti.unitsInflationHom`: the inclusion $`L^x \to M^x` as a morphism of
  $`\operatorname{Gal}(M/K)`-representations from the restriction of $`L^x` along
  $`\operatorname{Gal}(M/K) \to \operatorname{Gal}(L/K)`.
* {forward}`TauCeti.unitsBaseChangeHom`: the inclusion $`L^x \to M'^x` as a morphism of
  $`\operatorname{Gal}(M'/K')`-representations from the restriction of $`L^x` along
  $`\operatorname{Gal}(M'/K') \to \operatorname{Gal}(L/K)`.

## Main results

* {forward}`TauCeti.exists_unitsMap_eq_of_forall_apply_eq`: a Galois-fixed unit of $`E` comes from
  the base field, for any Galois extension $`E/F`.
* {forward}`TauCeti.map_unitsInflationHom_comp_map_unitsBaseChangeHom`: inflation followed by
  restriction is base change.
* {forward}`TauCeti.map_unitsInflationHom_two_injective`: inflation
  $`H^2(\operatorname{Gal}(L/K), L^x) \to H^2(\operatorname{Gal}(M/K), M^x)` is injective.
* {forward}`TauCeti.mem_range_map_unitsInflationHom_two_iff`: a class of
  $`H^2(\operatorname{Gal}(M/K), M^x)` is inflated from $`H^2(\operatorname{Gal}(L/K), L^x)` exactly
  when its restriction to $`\operatorname{Gal}(M/L)` vanishes.

## References

* J.-P. Serre, _Local Fields_, Chapter X, §4.
* J. S. Milne, _Class Field Theory_, v4.03, Chapter II, Proposition 1.34.
-/

public section

namespace TauCeti

universe u

section Fixed

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]

/-- *A Galois-fixed unit comes from the base field*: a unit of a Galois extension $`E/F`, not
necessarily finite, that is fixed by $`\operatorname{Gal}(E/F)` is the image of a unit of {lean}`F`.
-/
theorem exists_unitsMap_eq_of_forall_apply_eq {x : Eˣ} (hx : ∀ σ : Gal(E/F), σ (x : E) = x) :
    ∃ a : Fˣ, Units.map (algebraMap F E : F →* E) a = x :=
  (mem_range_iff_exists_units_map_eq (algebraMap F E) x).1
    ((InfiniteGalois.mem_range_algebraMap_iff_fixed (x : E)).2 hx)

end Fixed

variable (K L M : Type u) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M] [Normal K L]

/-- *The units along a tower of Galois extensions*: for $`K \subseteq L \subseteq M` with $`L/K`
normal, the inclusion $`L^x \to M^x` is a morphism of $`\operatorname{Gal}(M/K)`-representations
from $`L^x`, on which $`\operatorname{Gal}(M/K)` acts through restriction to {lean}`L`, to $`M^x`.
It is the coefficient map of inflation
$`H^n(\operatorname{Gal}(L/K), L^x) \to H^n(\operatorname{Gal}(M/K), M^x)`. -/
noncomputable def unitsInflationHom :
    Rep.res (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K))
        (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) ⟶
      Rep.ofMulDistribMulAction Gal(M/K) Mˣ :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Units.map (algebraMap L M : L →* M)).toAdditive.toIntLinearMap fun σ a =>
      Additive.toMul.injective <| Units.ext <|
        AlgEquiv.restrictNormal_commutes σ L (Rep.toAdditive a).toMul

/-- {lean}`unitsInflationHom K L M` is the inclusion $`L^x \to M^x`. -/
theorem unitsInflationHom_apply (a : Lˣ) :
    (unitsInflationHom K L M).hom
        ((Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm (Additive.ofMul a)) =
      (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)).symm
        (Additive.ofMul (Units.map (algebraMap L M : L →* M) a)) :=
  (rfl)

/-- Read through {name}`Rep.toAdditive`, {lean}`unitsInflationHom K L M` is
{lean}`Units.map (algebraMap L M : L →* M)`. -/
private theorem toAdditive_comp_unitsInflationHom :
    Rep.toAdditive (M := Gal(M/K)) (G := Mˣ) ∘ (unitsInflationHom K L M).hom =
      Additive.ofMul ∘ Units.map (algebraMap L M : L →* M) ∘ Additive.toMul ∘
        Rep.toAdditive (M := Gal(L/K)) (G := Lˣ) := by
  ext x
  obtain ⟨a, rfl⟩ := (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm.surjective x
  rw [← ofMul_toMul a, Function.comp_apply, unitsInflationHom_apply]
  simp

section BaseChange

variable (K' M' : Type u) [Field K'] [Field M'] [Algebra K K'] [Algebra K' M'] [Algebra K M']
  [IsScalarTower K K' M'] [Algebra L M'] [IsScalarTower K L M']

/-- *The units along a base change of Galois extensions*: for $`K \subseteq K'` and
$`L \subseteq M'` with $`L/K` normal and {lean}`M'` a {lean}`K'`-algebra, the inclusion
$`L^x \to M'^x` is a morphism of $`\operatorname{Gal}(M'/K')`-representations from $`L^x`, on which
$`\operatorname{Gal}(M'/K')` acts through restriction to {lean}`L`, to $`M'^x`. Together with the
homomorphism $`\operatorname{Gal}(M'/K') \to \operatorname{Gal}(L/K)` it induces the cohomology map
$`H^n(\operatorname{Gal}(L/K), L^x) \to H^n(\operatorname{Gal}(M'/K'), M'^x)`. -/
noncomputable def unitsBaseChangeHom :
    Rep.res ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) :
        Gal(M'/K') →* Gal(L/K))
        (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) ⟶
      Rep.ofMulDistribMulAction Gal(M'/K') M'ˣ :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (Units.map (algebraMap L M' : L →* M')).toAdditive.toIntLinearMap fun σ a =>
      Additive.toMul.injective <| Units.ext <|
        AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L (Rep.toAdditive a).toMul

/-- {lean}`unitsBaseChangeHom K L K' M'` is the inclusion $`L^x \to M'^x`. -/
theorem unitsBaseChangeHom_apply (a : Lˣ) :
    (unitsBaseChangeHom K L K' M').hom
        ((Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm (Additive.ofMul a)) =
      (Rep.toAdditive (M := Gal(M'/K')) (G := M'ˣ)).symm
        (Additive.ofMul (Units.map (algebraMap L M' : L →* M') a)) :=
  (rfl)

/-- Read through {name}`Rep.toAdditive`, {lean}`unitsBaseChangeHom K L K' M'` is
{lean}`Units.map (algebraMap L M' : L →* M')`. -/
private theorem toAdditive_comp_unitsBaseChangeHom :
    Rep.toAdditive (M := Gal(M'/K')) (G := M'ˣ) ∘ (unitsBaseChangeHom K L K' M').hom =
      Additive.ofMul ∘ Units.map (algebraMap L M' : L →* M') ∘ Additive.toMul ∘
        Rep.toAdditive (M := Gal(L/K)) (G := Lˣ) := by
  ext x
  obtain ⟨a, rfl⟩ := (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm.surjective x
  rw [← ofMul_toMul a, Function.comp_apply, unitsBaseChangeHom_apply]
  simp

end BaseChange

open CategoryTheory

section Composition

variable (K E L M : Type) [Field K] [Field E] [Field L] [Field M] [Algebra K E] [Algebra K L]
  [Algebra K M] [Algebra E M] [Algebra L M] [IsScalarTower K E M] [IsScalarTower K L M]
  [Normal K E] [Normal K M]

omit [Normal K M] in
/-- The values of a $`2`-cocycle pushed along {lean}`unitsBaseChangeHom K E L M` are the images in
$`M^x` of its values at the restrictions to {lean}`E`. -/
theorem toMul_mapCocycles₂_unitsBaseChangeHom
    (c : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction Gal(E/K) Eˣ)) (g h : Gal(M/L)) :
    Additive.toMul (Rep.toAdditive ((groupCohomology.mapCocycles₂
        ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K E L M) c) (g, h))) =
      Units.map (algebraMap E M : E →* M) (Additive.toMul (Rep.toAdditive
        (c ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K) g,
          (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K) h)))) := by
  have h := congrFun (toAdditive_comp_unitsBaseChangeHom K E L M)
  simp only [Function.comp_apply] at h
  rw [groupCohomology.mapCocycles₂_apply, h, toMul_ofMul]

/-- Including $`E^x` into $`M^x` and then base changing from $`M/K` to $`M/L` is base change from
$`E/K` to $`M/L`. -/
private theorem unitsBaseChangeHom_unitsInflationHom
    (x : Rep.res (AlgEquiv.restrictNormalHom E : Gal(M/K) →* Gal(E/K))
      (Rep.ofMulDistribMulAction Gal(E/K) Eˣ)) :
    (unitsBaseChangeHom K M L M).hom ((unitsInflationHom K E M).hom x) =
      (unitsBaseChangeHom K E L M).hom x := by
  apply (Rep.toAdditive (M := Gal(M/L)) (G := Mˣ)).injective
  have h₁ := congrFun (toAdditive_comp_unitsBaseChangeHom K M L M) ((unitsInflationHom K E M).hom x)
  have h₂ := congrFun (toAdditive_comp_unitsInflationHom K E M) x
  have h₃ := congrFun (toAdditive_comp_unitsBaseChangeHom K E L M) x
  simp only [Function.comp_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp

/-- *Inflation followed by restriction is base change.* For $`K \subseteq E \subseteq M` and
$`K \subseteq L \subseteq M`, inflating a class of $`H^n(\operatorname{Gal}(E/K), E^x)` to
$`H^n(\operatorname{Gal}(M/K), M^x)` and restricting it to $`H^n(\operatorname{Gal}(M/L), M^x)` is
the base change map from $`E/K` to $`M/L`. -/
theorem map_unitsInflationHom_comp_map_unitsBaseChangeHom (n : ℕ) :
    groupCohomology.map (AlgEquiv.restrictNormalHom E) (unitsInflationHom K E M) n ≫
        groupCohomology.map ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K))
          (unitsBaseChangeHom K M L M) n =
      groupCohomology.map ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K E L M) n := by
  rw [← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · rw [AlgEquiv.restrictNormalHom_id, MonoidHom.id_comp]
  · ext x
    simpa using unitsBaseChangeHom_unitsInflationHom K E L M x

end Composition

section InflationRestriction

variable (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- {lean}`unitsBaseChangeHom K M L M` is the identity of $`M^x`, so it is bijective. -/
private theorem unitsBaseChangeHom_self_bijective [Normal K M] :
    Function.Bijective (unitsBaseChangeHom K M L M).hom := by
  refine (Function.Bijective.of_comp_iff' (Rep.toAdditive (M := Gal(M/L)) (G := Mˣ)).bijective
    _).1 ?_
  -- The underlying unit is unchanged, `Units.map (algebraMap M M)` being the identity.
  rw [toAdditive_comp_unitsBaseChangeHom]
  exact Additive.ofMul.bijective.comp <| (Units.map_bijective Function.bijective_id).comp <|
    Additive.toMul.bijective.comp (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)).bijective

variable [Normal K L]

/-- {lean}`unitsInflationHom K L M` maps a unit of {lean}`L` to its image in {lean}`M`. -/
private theorem coe_toMul_unitsInflationHom_apply
    (x : Rep.res (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K))
      (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)) :
    ((Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)
        ((unitsInflationHom K L M).hom x)) : Mˣ) : M) =
      algebraMap L M (Additive.toMul (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ) x) : Lˣ) := by
  obtain ⟨a, rfl⟩ := (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm.surjective x
  rw [← ofMul_toMul a, unitsInflationHom_apply]
  simp

/-- {lean}`unitsInflationHom K L M` is injective. -/
private theorem unitsInflationHom_injective :
    Function.Injective (unitsInflationHom K L M).hom := by
  refine Function.Injective.of_comp (f := Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)) ?_
  rw [toAdditive_comp_unitsInflationHom]
  exact Additive.ofMul.injective.comp <| (Units.map_injective (algebraMap L M).injective).comp <|
    Additive.toMul.injective.comp (Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).injective

variable [FiniteDimensional K M] [IsGalois K M]

/-- The units of {lean}`M` fixed by $`\operatorname{Gal}(M/L)`, the kernel of restriction to
{lean}`L`, are the units of {lean}`L`. -/
private theorem range_unitsInflationHom :
    LinearMap.range (unitsInflationHom K L M).hom.toLinearMap =
      Representation.invariants ((Rep.ofMulDistribMulAction Gal(M/K) Mˣ).ρ.comp
        (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker.subtype) := by
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  ext v
  simp only [LinearMap.mem_range, Representation.mem_invariants,
    Representation.IntertwiningMap.toLinearMap_apply]
  constructor
  · rintro ⟨x, rfl⟩ ⟨s, hs⟩
    refine (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)).injective <| Additive.toMul.injective <|
      Units.ext ?_
    -- `s` acts on a unit of `M` by acting on its underlying element.
    have hρ : ((Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)
        ((Rep.ofMulDistribMulAction Gal(M/K) Mˣ).ρ s ((unitsInflationHom K L M).hom x))) : Mˣ) :
          M) = s (Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)
            ((unitsInflationHom K L M).hom x)) : Mˣ) :=
      rfl
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, hρ, coe_toMul_unitsInflationHom_apply,
      ← AlgEquiv.restrictNormal_commutes,
      ← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M, MonoidHom.mem_ker.1 hs,
      AlgEquiv.one_apply]
  · intro hv
    set u : Mˣ := Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ) v)
    have hfix (τ : Gal(M/L)) : τ (u : M) = u :=
      congrArg (fun w => ((Additive.toMul (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ) w) : Mˣ) : M))
        (hv ⟨τ.restrictScalars K,
          AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L M ▸ ⟨τ, rfl⟩⟩)
    obtain ⟨a, ha⟩ := exists_unitsMap_eq_of_forall_apply_eq hfix
    refine ⟨(Rep.toAdditive (M := Gal(L/K)) (G := Lˣ)).symm (Additive.ofMul a),
      (Rep.toAdditive (M := Gal(M/K)) (G := Mˣ)).injective <| Additive.toMul.injective <|
        Units.ext ?_⟩
    rw [coe_toMul_unitsInflationHom_apply, AddEquiv.apply_symm_apply, toMul_ofMul]
    exact congrArg Units.val ha

/-- *Inflation into $`H^2(\operatorname{Gal}(M/K), M^x)` is injective.* For a tower
$`K \subseteq L \subseteq M` with $`M/K` finite Galois and $`L/K` normal, inflation
$`H^2(\operatorname{Gal}(L/K), L^x) \to H^2(\operatorname{Gal}(M/K), M^x)` is injective: by Hilbert
90, $`H^1(\operatorname{Gal}(M/L), M^x) = 0`. -/
theorem map_unitsInflationHom_two_injective :
    Function.Injective
      (groupCohomology.map (AlgEquiv.restrictNormalHom L) (unitsInflationHom K L M) 2).hom :=
  groupCohomology.map_succ_injective (AlgEquiv.restrictNormalHom_surjective M)
    (unitsInflationHom_injective K L M) (range_unitsInflationHom K L M) 1 fun i hi => by
      obtain rfl : i = 0 := by omega
      exact isZero_groupCohomology_one_res_units (Subgroup.subtype_injective _)

/-- *The inflation-restriction sequence of relative Brauer groups.* For a tower
$`K \subseteq L \subseteq M` with $`M/K` finite Galois and $`L/K` normal, a class of
$`H^2(\operatorname{Gal}(M/K), M^x)` is inflated from $`H^2(\operatorname{Gal}(L/K), L^x)` exactly
when its restriction to $`H^2(\operatorname{Gal}(M/L), M^x)` vanishes. Restriction is the base
change map {lean}`unitsBaseChangeHom K M L M` along
$`\operatorname{Gal}(M/L) \to \operatorname{Gal}(M/K)`. -/
theorem mem_range_map_unitsInflationHom_two_iff
    (x : groupCohomology (Rep.ofMulDistribMulAction Gal(M/K) Mˣ) 2) :
    x ∈ LinearMap.range
        (groupCohomology.map (AlgEquiv.restrictNormalHom L) (unitsInflationHom K L M) 2).hom ↔
      groupCohomology.map ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K))
        (unitsBaseChangeHom K M L M) 2 x = 0 := by
  have hι : Function.Injective
      ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K) :
        Gal(M/L) →* Gal(M/K)) := by
    rw [AlgEquiv.restrictNormalHom_id]
    exact AlgEquiv.restrictScalarsHom_injective K
  have hιπ : ((AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom K) :
        Gal(M/L) →* Gal(M/K)).range =
      (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker := by
    rw [AlgEquiv.restrictNormalHom_id, MonoidHom.id_comp]
    exact AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L M
  have hC : ∀ i < 1, Limits.IsZero
      (groupCohomology (Rep.ofMulDistribMulAction Gal(M/L) Mˣ) (i + 1)) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    have : FiniteDimensional L M := FiniteDimensional.right K L M
    have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
    -- `Rep.ofAlgebraAutOnUnits` unfolds to `Rep.ofMulDistribMulAction`, and `H1` to degree one.
    have : Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Gal(M/L) Mˣ) 1) :=
      inferInstanceAs <| Subsingleton <| groupCohomology.H1 (Rep.ofAlgebraAutOnUnits L M)
    exact ModuleCat.isZero_of_subsingleton _
  rw [groupCohomology.range_map_succ_eq_ker_map_succ (AlgEquiv.restrictNormalHom_surjective M)
    (unitsInflationHom_injective K L M) (range_unitsInflationHom K L M) hι hιπ
    (unitsBaseChangeHom_self_bijective K L M) 1 hC]
  rfl

end InflationRestriction

end TauCeti
