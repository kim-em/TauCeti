/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
public import TauCeti.NumberTheory.ClassFieldTheory.Global.RelativeBrauerLocalization
import scripts.DocRoles

set_option doc.verso true

/-!
# Idele-class $`H^1` and the kernel of Brauer localization

Let $`L/K` be a finite Galois extension of number fields with Galois group $`G`, embedded in $`K^s`
by $`\sigma`. The long exact cohomology sequence of $`0 \to L^x \to I_L \to C_L \to 0`
({name (full := TauCeti.ClassFieldTheory.principalIdeleShortComplex_shortExact)}`principalIdeleShortComplex_shortExact`)
contains

```
H¹(G, I_L) → H¹(G, C_L) → H²(G, Lˣ) → H²(G, I_L).
```

Its first term vanishes by Hilbert 90 for ideles
({name (full := TauCeti.ClassFieldTheory.subsingleton_groupCohomology_one_idelesRep)}`subsingleton_groupCohomology_one_idelesRep`),
so the connecting map
{forward (full := TauCeti.ClassFieldTheory.ideleClassToUnitsH2)}`ideleClassToUnitsH2`, of type
$`H^1(G, C_L) \to H^2(G, L^\times)`, is injective
({forward (full := TauCeti.ClassFieldTheory.ideleClassToUnitsH2_injective)}`ideleClassToUnitsH2_injective`),
and its image is the kernel of the map induced by the principal ideles
({forward (full := TauCeti.ClassFieldTheory.mem_range_ideleClassToUnitsH2_iff)}`mem_range_ideleClassToUnitsH2_iff`).
A class $`x \in H^2(G, L^x)` dies in $`H^2(G, I_L)` exactly when every localization of its Brauer
class $`\operatorname{relBrInfl}(K, L, \sigma, x)` vanishes
({name (full := TauCeti.ClassFieldTheory.map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero)}`map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero`).
Hence the split Brauer classes with trivial localizations are exactly the images of $`H^1(G, C_L)`
({forward (full := TauCeti.ClassFieldTheory.brLocalization_relBrInfl_eq_zero_iff_mem_range_ideleClassToUnitsH2)}`brLocalization_relBrInfl_eq_zero_iff_mem_range_ideleClassToUnitsH2`),
and

```
0 → H¹(G, C_L) → Br(L/K) → ⨁_v Br K_v
```

is exact. In particular $`H^1(G, C_L)` vanishes exactly when localization is injective on the Brauer
classes split by $`L`
({forward (full := TauCeti.ClassFieldTheory.subsingleton_groupCohomology_one_ideleClassRep_iff)}`subsingleton_groupCohomology_one_ideleClassRep_iff`).
Since every Brauer class is split by some finite Galois extension, the injectivity of
$`\operatorname{Br}(K) \to \bigoplus_v \operatorname{Br}(K_v)` (Albert–Brauer–Hasse–Noether) follows
from the vanishing of $`H^1(\operatorname{Gal}(L/K), C_L)` for all finite Galois $`L/K`
({forward (full := TauCeti.ClassFieldTheory.brLocalization_injective_of_subsingleton_groupCohomology_one)}`brLocalization_injective_of_subsingleton_groupCohomology_one`),
which comes from the fundamental inequalities. Equivalently, it follows from the vanishing of $`H^1`
on the layers $`V \trianglelefteq G_K` of the idele-class formation
$`\operatorname{globalFormation}(K)`
({forward (full := TauCeti.ClassFieldTheory.brLocalization_injective_of_subsingleton_h1_globalFormation)}`brLocalization_injective_of_subsingleton_h1_globalFormation`),
the form in which the fundamental inequalities give it.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.ideleClassToUnitsH2` of $`K` and $`L`: the connecting map
  $`H^1(G, C_L) \to H^2(G, L^x)`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.ideleClassToUnitsH2_injective`: the connecting map is
  injective.
* {forward}`TauCeti.ClassFieldTheory.mem_range_ideleClassToUnitsH2_iff`: its image is the kernel of
  $`H^2(G, L^x) \to H^2(G, I_L)`.
* {forward}`TauCeti.ClassFieldTheory.brLocalization_relBrInfl_eq_zero_iff_mem_range_ideleClassToUnitsH2`:
  a split Brauer class has trivial localizations exactly when it comes from $`H^1(G, C_L)`.
* {forward}`TauCeti.ClassFieldTheory.subsingleton_groupCohomology_one_ideleClassRep_iff`:
  $`H^1(G, C_L) = 0` exactly when every Brauer class split by $`L` with trivial localizations is
  zero.
* {forward}`TauCeti.ClassFieldTheory.brLocalization_injective_of_subsingleton_groupCohomology_one`:
  the Hasse principle $`\operatorname{Br}(K) \hookrightarrow \bigoplus_v \operatorname{Br}(K_v)`, if
  idele-class $`H^1` vanishes for every finite Galois extension of $`K`.
* {forward}`TauCeti.ClassFieldTheory.brLocalization_injective_of_subsingleton_h1_globalFormation`:
  the Hasse principle, if $`H^1` vanishes on every layer $`V \trianglelefteq G_K` of the idele-class
  formation.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter VII, Proposition 2.5 and Corollary 2.6, and
  Chapter VIII, §4.
* J. Tate, _Global class field theory_, in J. W. S. Cassels and A. Fröhlich (eds.),
  _Algebraic Number Theory_, Chapter VII, §§6–7 and §9.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] [Algebra K L]

/-- *The connecting map $`H^1(\operatorname{Gal}(L/K), C_L) \to H^2(\operatorname{Gal}(L/K), L^x)`*
of the exact sequence $`0 \to L^x \to I_L \to C_L \to 0`. -/
def ideleClassToUnitsH2 :
    groupCohomology (ideleClassRep K L) 1 →+
      groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2 :=
  (groupCohomology.δ (principalIdeleShortComplex_shortExact K L) 1 2 rfl).hom.toAddMonoidHom

variable {K L}

omit [NumberField K] in
/-- *Exactness at $`H^2(\operatorname{Gal}(L/K), L^x)`*: a class comes from
$`H^1(\operatorname{Gal}(L/K), C_L)` exactly when it dies in $`H^2(\operatorname{Gal}(L/K), I_L)`.
-/
theorem mem_range_ideleClassToUnitsH2_iff
    (x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) :
    x ∈ (ideleClassToUnitsH2 K L).range ↔
      groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L) 2 x = 0 :=
  SetLike.ext_iff.1 (congrArg Submodule.toAddSubgroup <|
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 <|
      groupCohomology.mapShortComplex₁_exact (principalIdeleShortComplex_shortExact K L) rfl) x

variable [IsGalois K L]

/-- *The connecting map $`H^1(\operatorname{Gal}(L/K), C_L) \to H^2(\operatorname{Gal}(L/K), L^x)`
is injective*, since $`H^1(\operatorname{Gal}(L/K), I_L)` vanishes by Hilbert 90 for ideles. -/
theorem ideleClassToUnitsH2_injective : Function.Injective (ideleClassToUnitsH2 K L) :=
  (ModuleCat.mono_iff_injective _).1 <| groupCohomology.mono_δ_of_isZero _ 1 <|
    ModuleCat.isZero_of_subsingleton (groupCohomology (idelesRep K L) 1)

/-- *A split Brauer class has trivial localizations exactly when it comes from idele-class $`H^1`.*
For $`L/K` finite Galois, embedded in $`K^s` by {lean}`σ`, every localization of the Brauer class
{lean}`relBrInfl K L σ x` of $`x \in H^2(\operatorname{Gal}(L/K), L^x)` vanishes exactly when
{lean}`x` is the image of a class of $`H^1(\operatorname{Gal}(L/K), C_L)` under the connecting map
of $`0 \to L^x \to I_L \to C_L \to 0`. -/
theorem brLocalization_relBrInfl_eq_zero_iff_mem_range_ideleClassToUnitsH2
    (σ : L →ₐ[K] SeparableClosure K)
    (x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) :
    brLocalization K (relBrInfl K L σ x) = 0 ↔ x ∈ (ideleClassToUnitsH2 K L).range :=
  (map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero σ x).symm.trans
    (mem_range_ideleClassToUnitsH2_iff x).symm

/-- *Idele-class $`H^1` vanishes exactly when localization is injective on the Brauer classes split
by {lean}`L`.* For $`L/K` finite Galois, embedded in $`K^s` by {lean}`σ`,
$`H^1(\operatorname{Gal}(L/K), C_L) = 0` exactly when every
$`x \in H^2(\operatorname{Gal}(L/K), L^x)` whose Brauer class
$`\operatorname{relBrInfl}(K, L, \sigma, x)` has trivial localizations at all places of {lean}`K` is
zero. -/
theorem subsingleton_groupCohomology_one_ideleClassRep_iff (σ : L →ₐ[K] SeparableClosure K) :
    Subsingleton (groupCohomology (ideleClassRep K L) 1) ↔
      ∀ x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2,
        brLocalization K (relBrInfl K L σ x) = 0 → x = 0 := by
  simp_rw [brLocalization_relBrInfl_eq_zero_iff_mem_range_ideleClassToUnitsH2 σ,
    AddMonoidHom.mem_range]
  refine ⟨fun _ x ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨fun c d ↦ ideleClassToUnitsH2_injective ?_⟩⟩
  · rw [← hc, Subsingleton.elim c 0, map_zero]
  · rw [h _ ⟨c, rfl⟩, h _ ⟨d, rfl⟩]

variable (K) in
/-- *The Hasse principle for Brauer classes, from idele-class $`H^1`.* If
$`H^1(\operatorname{Gal}(L/K), C_L)` vanishes for every finite Galois extension $`L/K`, then a
Brauer class of {lean}`K` whose localizations at all places vanish is zero:
$`\operatorname{Br}(K) \to \bigoplus_v \operatorname{Br}(K_v)` is injective. -/
theorem brLocalization_injective_of_subsingleton_groupCohomology_one
    (h : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
      Subsingleton (groupCohomology (ideleClassRep K L) 1)) :
    Function.Injective (brLocalization K) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨E, _, _, y, rfl⟩ := exists_relBrInfl_eq x
  have : NumberField E := NumberField.of_module_finite K E
  have : IsGalois K E := {}
  rw [(subsingleton_groupCohomology_one_ideleClassRep_iff E.val).1 (h E) y hx, map_zero]

variable (K) in
/-- *The Hasse principle from the vanishing of $`H^1` on the idele-class formation*: if $`H^1`
vanishes on every layer $`V \trianglelefteq G_K` of {lean}`globalFormation K`, then a Brauer class
of {lean}`K` whose localizations all vanish is zero:
$`\operatorname{Br}(K) \to \bigoplus_v \operatorname{Br}(K_v)` is injective. -/
theorem brLocalization_injective_of_subsingleton_h1_globalFormation
    (h : ∀ V : OpenNormalSubgroup (AbsoluteGaloisGroup K),
      Subsingleton ((NormalLayer.ofOpenNormal V).H (globalFormation K) 1)) :
    Function.Injective (brLocalization K) :=
  brLocalization_injective_of_subsingleton_groupCohomology_one K fun _ _ _ _ _ ↦
    (subsingleton_groupCohomology_ideleClassRep_iff_subsingleton_H 1).2 (h _)

end TauCeti.ClassFieldTheory
