/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral long exact sequences relating $`\widehat{HF}`, $`HF^-`, $`HF^\infty` and $`HF^+`

For signs $`\varepsilon(x, y, D) \in \mathbb{Z}^x` on domains, standing for an orientation system,
the signed minus, infinity and plus differentials of a Heegaard diagram
({module}`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic`) and the signed hat differential
({name}`TauCeti.HeegaardRegionSystem.signedHatDifferential`) are the integral Heegaard Floer
differentials. When the signed minus differential squares to zero, they define the integral
homologies $`HF^-`, $`HF^\infty` and $`HF^+`, modules over $`\mathbb{Z}[X]` in which $`X` acts as
$`U` ({forward}`TauCeti.HeegaardRegionSystem.signedMinusHomology`,
{forward}`TauCeti.HeegaardRegionSystem.signedInfinityHomology`,
{forward}`TauCeti.HeegaardRegionSystem.signedPlusHomology`), and, when the counts are finite, the
integral hat homology $`\widehat{HF}` ({forward}`TauCeti.HeegaardRegionSystem.signedHatHomology`).
This file proves that they are related by the three long exact sequences of Ozsváth and Szabó, over
$`\mathbb{Z}`. Since the modules are not graded here, each closes up into an exact triangle:

* $`HF^- \xrightarrow{U} HF^- \to \widehat{HF} \to HF^- \xrightarrow{U} HF^-`, from
  $`0 \to CF^- \xrightarrow{U} CF^- \to \widehat{CF} \to 0`. The map
  {forward}`TauCeti.HeegaardRegionSystem.signedMinusToHat` sets $`U = 0`, and the connecting map is
  the Bockstein map {forward}`TauCeti.HeegaardRegionSystem.signedHatToMinus`: the class of the
  reduction of $`b` modulo $`U`, where $`\partial^- b = U a`, goes to the class of $`a`.
* $`\widehat{HF} \to HF^+ \xrightarrow{U} HF^+ \to \widehat{HF} \to HF^+`, from
  $`0 \to \widehat{CF} \to CF^+ \xrightarrow{U} CF^+ \to 0`. The map
  {forward}`TauCeti.HeegaardRegionSystem.signedHatToPlusHomology` sends the class of $`x` to the
  class of $`U^{-1} x`, and the connecting map
  {forward}`TauCeti.HeegaardRegionSystem.signedPlusToHat` sends the class of $`U b`, where
  $`\partial^+ b` is the class of $`U^{-1} a`, to the class of $`a`.
* $`HF^- \to HF^\infty \to HF^+ \to HF^- \to HF^\infty`, from
  $`0 \to CF^- \to CF^\infty \to CF^+ \to 0`. The connecting map
  {forward}`TauCeti.HeegaardRegionSystem.signedPlusToMinus` sends the class of the image of $`b` in
  $`CF^+`, where $`\partial^\infty b` has polynomial coefficients, to the class of
  $`\partial^\infty b` in $`HF^-`. Since $`HF^\infty` is the localization of $`HF^-` at the powers
  of $`U` ({forward}`TauCeti.HeegaardRegionSystem.isLocalizedModule_signedMinusToInfinity`), its
  image is the $`U`-power torsion of $`HF^-`
  ({forward}`TauCeti.HeegaardRegionSystem.mem_range_signedPlusToMinus_iff`).

The three short exact sequences of chain modules are the instances for the signed differentials of
the coefficient-free short exact sequences of
{module}`TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence`, and the maps and triangles of
homology are the instances of the coefficient-free ones of
{module}`TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence`. In the sequence through
$`\widehat{HF}` and $`HF^-`,
{forward (full := TauCeti.HeegaardRegionSystem.signedMinusToHat)}`signedMinusToHat` is semilinear
along the constant coefficient $`\mathbb{Z}[X] \to \mathbb{Z}`. In the sequence through
$`\widehat{HF}` and $`HF^+`, the inclusion of $`\widehat{CF}` is only $`\mathbb{Z}`-linear, so it is
taken on $`CF^+` regarded as an abelian group, whose homology is $`HF^+` again
({name}`LinearMap.homologyRestrictScalarsEquiv`). As a consequence of either triangle,
$`\widehat{HF}` vanishes exactly when $`U` acts bijectively on $`HF^-`, and exactly when it acts
bijectively on $`HF^+` ({name}`Function.Exact.subsingleton_iff_bijective_smul`).

The same sequences with coefficients in {lean}`ZMod 2` are
{module}`TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence`. As there, these are homologies
of counts of domains: $`\partial \circ \partial = 0` for the signed minus differential is a
hypothesis, and so is the finiteness of the counts for the sequences through $`\widehat{HF}`, which
makes the signed hat differential the reduction of the signed minus differential modulo $`U`.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.signedMinusHomology`,
  {forward}`TauCeti.HeegaardRegionSystem.signedInfinityHomology`,
  {forward}`TauCeti.HeegaardRegionSystem.signedPlusHomology` and
  {forward}`TauCeti.HeegaardRegionSystem.signedHatHomology`: the integral homologies.
* {forward}`TauCeti.HeegaardRegionSystem.signedMinusToInfinity` and
  {forward}`TauCeti.HeegaardRegionSystem.signedInfinityToPlus`: the maps
  $`HF^- \to HF^\infty \to HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.signedMinusToHat`: the map $`HF^- \to \widehat{HF}` setting
  $`U = 0`.
* {forward}`TauCeti.HeegaardRegionSystem.signedHatToMinus`: the Bockstein map
  $`\widehat{HF} \to HF^-`.
* {forward}`TauCeti.HeegaardRegionSystem.signedHatToPlusHomology`: the map $`\widehat{HF} \to HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.signedPlusToHat`: the connecting map
  $`HF^+ \to \widehat{HF}`.
* {forward}`TauCeti.HeegaardRegionSystem.signedPlusToMinus`: the connecting map $`HF^+ \to HF^-`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.exact_X_smul_signedMinusToHat`,
  {forward}`TauCeti.HeegaardRegionSystem.exact_signedMinusToHat_signedHatToMinus` and
  {forward}`TauCeti.HeegaardRegionSystem.exact_signedHatToMinus_X_smul`: the exact triangle of
  $`HF^-` and $`\widehat{HF}`.
* {forward}`TauCeti.HeegaardRegionSystem.exact_signedHatToPlusHomology_X_smul`,
  {forward}`TauCeti.HeegaardRegionSystem.exact_X_smul_signedPlusToHat` and
  {forward}`TauCeti.HeegaardRegionSystem.exact_signedPlusToHat_signedHatToPlusHomology`: the exact
  triangle of $`\widehat{HF}` and $`HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.exact_signedMinusToInfinity_signedInfinityToPlus`,
  {forward}`TauCeti.HeegaardRegionSystem.exact_signedInfinityToPlus_signedPlusToMinus` and
  {forward}`TauCeti.HeegaardRegionSystem.exact_signedPlusToMinus_signedMinusToInfinity`: the exact
  triangle of $`HF^-`, $`HF^\infty` and $`HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.isLocalizedModule_signedMinusToInfinity`,
  {forward}`TauCeti.HeegaardRegionSystem.X_smul_signedInfinityHomology_bijective`,
  {forward}`TauCeti.HeegaardRegionSystem.exists_X_pow_smul_eq_signedMinusToInfinity` and
  {forward}`TauCeti.HeegaardRegionSystem.signedMinusToInfinity_eq_zero_iff`: $`HF^\infty` is the
  localization of $`HF^-` at the powers of $`U`, so $`U` is bijective on $`HF^\infty`, every class
  of $`HF^\infty` is a class of $`HF^-` divided by a power of $`U`, and the kernel of
  $`HF^- \to HF^\infty` is the $`U`-power torsion.
* {forward}`TauCeti.HeegaardRegionSystem.signedMinusToHat_surjective_iff`: $`HF^- \to \widehat{HF}`
  is onto exactly when $`HF^-` has no $`U`-torsion.
* {forward (full := TauCeti.HeegaardRegionSystem.subsingleton_signedHatHomology_iff_bijective_X_smul_signedMinusHomology)}`subsingleton_signedHatHomology_iff_bijective_X_smul_signedMinusHomology`
  and
  {forward (full := TauCeti.HeegaardRegionSystem.subsingleton_signedHatHomology_iff_bijective_X_smul_signedPlusHomology)}`subsingleton_signedHatHomology_iff_bijective_X_smul_signedPlusHomology`,
  in the namespace {name}`TauCeti.HeegaardRegionSystem`: $`\widehat{HF}` vanishes exactly when $`U`
  is bijective on $`HF^-`, and exactly when it is bijective on $`HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.mem_range_signedPlusToMinus_iff`: the image of
  $`HF^+ \to HF^-` is the $`U`-power torsion of $`HF^-`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems)
  and §4.1 (the long exact sequences relating $`\widehat{HF}`, $`HF^-`, $`HF^\infty` and $`HF^+`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ}

/-! ### The integral homologies -/

section Homology

variable (H ε χ) in
/-- The integral $`HF^-`: the homology of the signed minus differential, a module over
$`\mathbb{Z}[X]` in which {name}`X` acts as $`U`. -/
abbrev signedMinusHomology
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) : Type _ :=
  (H.signedMinusDifferential ε χ).homology h

variable (H ε χ) in
/-- The integral $`HF^\infty`: the homology of the signed infinity differential, as a module over
$`\mathbb{Z}[X]` in which {name}`X` acts as $`U`. -/
abbrev signedInfinityHomology
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) : Type _ :=
  ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X]).homology
    (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)

variable (H ε χ) in
/-- The integral $`HF^+`: the homology of the signed plus differential on
$`CF^+ = CF^\infty / CF^-`, a module over $`\mathbb{Z}[X]` in which {name}`X` acts as $`U`. -/
abbrev signedPlusHomology
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) : Type _ :=
  (H.signedPlusDifferential ε χ).homology (signedPlusDifferential_comp_self_eq_zero h)

variable (H ε χ) in
/-- The integral $`\widehat{HF}`: the homology of the signed hat differential, an abelian group. -/
abbrev signedHatHomology
    (hd : H.signedHatDifferential ε χ ∘ₗ H.signedHatDifferential ε χ = 0) : Type _ :=
  (H.signedHatDifferential ε χ).homology hd

variable (H) in
/-- The map $`HF^- \to HF^\infty` on integral homology induced by the inclusion of $`CF^-` into
$`CF^\infty`. -/
noncomputable def signedMinusToInfinity
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    H.signedMinusHomology ε χ h →ₗ[ℤ[X]] H.signedInfinityHomology ε χ h :=
  LinearMap.homologyMap _ h (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)
    (H.mapRange_linearMap_comp_signedMinusDifferential ε χ)

variable (H) in
/-- The map $`HF^\infty \to HF^+` on integral homology induced by the quotient map from $`CF^\infty`
to $`CF^+ = CF^\infty / CF^-`. -/
noncomputable def signedInfinityToPlus
    (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0) :
    H.signedInfinityHomology ε χ h →ₗ[ℤ[X]] H.signedPlusHomology ε χ h :=
  LinearMap.homologyMap _ (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)
    (signedPlusDifferential_comp_self_eq_zero h) (H.mkQ_comp_signedInfinityDifferential ε χ)

variable (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0)

/-- $`HF^- \to HF^\infty` sends the class of a cycle to the class of the same chain with Laurent
coefficients. -/
@[simp]
theorem signedMinusToInfinity_mk (z : LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedMinusToInfinity h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Finsupp.mapRange.linearMap
        (Algebra.linearMap ℤ[X] ℤ[T;T⁻¹]) z,
        LinearMap.map_mem_ker_of_comp_eq _ (H.mapRange_linearMap_comp_signedMinusDifferential ε χ)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- $`HF^\infty \to HF^+` sends the class of a cycle to the class of its image in $`CF^+`. -/
@[simp]
theorem signedInfinityToPlus_mk
    (z : LinearMap.ker ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X])) :
    H.signedInfinityToPlus h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (z : H.Generator →₀ ℤ[T;T⁻¹]),
        LinearMap.map_mem_ker_of_comp_eq _ (H.mkQ_comp_signedInfinityDifferential ε χ)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- $`HF^- \to HF^\infty` is the map induced on integral homology by the inclusion
$`CF^- \to CF^\infty`, in the form consumed by the generic {name}`LinearMap.homologyMap` API outside
this module. -/
theorem homologyMap_mapRange_eq_signedMinusToInfinity :
    LinearMap.homologyMap _ h (restrictScalars_signedInfinityDifferential_comp_self_eq_zero h)
      (H.mapRange_linearMap_comp_signedMinusDifferential ε χ) = H.signedMinusToInfinity h :=
  (rfl)

/-- $`HF^\infty \to HF^+` is the map induced on integral homology by the quotient map
$`CF^\infty \to CF^+`, in the form consumed by the generic {name}`LinearMap.homologyMap` API outside
this module. -/
theorem homologyMap_mkQ_eq_signedInfinityToPlus :
    LinearMap.homologyMap (H.minusLattice ℤ).mkQ _ (signedPlusDifferential_comp_self_eq_zero h)
      (H.mkQ_comp_signedInfinityDifferential ε χ) = H.signedInfinityToPlus h :=
  (rfl)

/-- *$`HF^\infty` is the localization of $`HF^-` at the powers of $`U`*, over $`\mathbb{Z}`: the
inclusion of $`CF^-` into $`CF^\infty` is the localization of $`CF^-` at the powers of $`U = X`, and
homology commutes with localization. -/
theorem isLocalizedModule_signedMinusToInfinity :
    IsLocalizedModule (Submonoid.powers (X : ℤ[X])) (H.signedMinusToInfinity h) :=
  isLocalizedModule_homologyMap_mapRange signedInfinityDifferential_mapRange_toLaurent h

/-- *$`U` acts bijectively on the integral $`HF^\infty`.* -/
theorem X_smul_signedInfinityHomology_bijective :
    Function.Bijective fun b : H.signedInfinityHomology ε χ h => (X : ℤ[X]) • b :=
  X_smul_homology_restrictScalars_bijective signedInfinityDifferential_mapRange_toLaurent h

/-- Every class of the integral $`HF^\infty` becomes the image of a class of the integral $`HF^-`
after multiplication by a power of $`U`. -/
theorem exists_X_pow_smul_eq_signedMinusToInfinity (b : H.signedInfinityHomology ε χ h) :
    ∃ (k : ℕ) (a : H.signedMinusHomology ε χ h), (X : ℤ[X]) ^ k • b = H.signedMinusToInfinity h a :=
  exists_X_pow_smul_eq_homologyMap_mapRange signedInfinityDifferential_mapRange_toLaurent h b

/-- *The kernel of $`HF^- \to HF^\infty` is the $`U`-power torsion of the integral $`HF^-`.* -/
theorem signedMinusToInfinity_eq_zero_iff (a : H.signedMinusHomology ε χ h) :
    H.signedMinusToInfinity h a = 0 ↔ ∃ k : ℕ, (X : ℤ[X]) ^ k • a = 0 :=
  homologyMap_mapRange_eq_zero_iff signedInfinityDifferential_mapRange_toLaurent h a

end Homology

variable (hfin : ∀ x y, (H.minusDomains χ x y).Finite)
  (h : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0)

/-! ### $`HF^- \xrightarrow{U} HF^- \to \widehat{HF} \to HF^-` -/

section MinusHat

variable (H) in
/-- The map $`HF^- \to \widehat{HF}` on integral homology induced by setting $`U = 0`. It is
semilinear along the constant coefficient $`\mathbb{Z}[X] \to \mathbb{Z}`. -/
noncomputable def signedMinusToHat :
    H.signedMinusHomology ε χ h →ₛₗ[(constantCoeff : ℤ[X] →+* ℤ)]
      H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) :=
  LinearMap.homologyMap H.reduceU h _ (reduceU_comp_signedMinusDifferential hfin)

/-- $`HF^- \to \widehat{HF}` sends the class of a cycle {lean}`z` to the class of its reduction
modulo $`U`. -/
@[simp]
theorem signedMinusToHat_mk (z : LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedMinusToHat hfin h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.reduceU z,
        LinearMap.map_mem_ker_of_comp_eq _ (reduceU_comp_signedMinusDifferential hfin)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- $`HF^- \to \widehat{HF}` sends the class of a cycle {lean}`c` to the class of its reduction
modulo $`U`, stated on {name}`LinearMap.homologyπ`. -/
theorem signedMinusToHat_homologyπ {c : H.Generator →₀ ℤ[X]}
    (hc : c ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedMinusToHat hfin h ((H.signedMinusDifferential ε χ).homologyπ h ⟨c, hc⟩) =
      (H.signedHatDifferential ε χ).homologyπ _ ⟨H.reduceU c,
        LinearMap.map_mem_ker_of_comp_eq _ (reduceU_comp_signedMinusDifferential hfin) hc⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ hc

/-- $`HF^- \to \widehat{HF}` is the map induced on integral homology by setting $`U = 0`, in the
form consumed by the generic {name}`LinearMap.homologyMap` API outside this module. -/
theorem homologyMap_reduceU_eq_signedMinusToHat :
    LinearMap.homologyMap H.reduceU h (signedHatDifferential_comp_self_eq_zero hfin h)
      (reduceU_comp_signedMinusDifferential hfin) = H.signedMinusToHat hfin h :=
  (rfl)

variable (H) in
/-- The *integral Bockstein map* $`\widehat{HF} \to HF^-`, the connecting map of
$`0 \to CF^- \xrightarrow{U} CF^- \to \widehat{CF} \to 0` over $`\mathbb{Z}`: the class of the
reduction of $`b` modulo $`U`, where $`\partial^- b = U a`, goes to the class of $`a`
({forward}`TauCeti.HeegaardRegionSystem.signedHatToMinus_homologyπ`).
-/
noncomputable def signedHatToMinus :
    H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) →ₗ[ℤ]
      H.signedMinusHomology ε χ h :=
  H.homologyHatToMinus (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- *The integral Bockstein map on classes.* If $`\partial^- b = U a` for a cycle {lean}`a`, the
Bockstein map sends the class of the reduction of {lean}`b` modulo $`U` to the class of {lean}`a`.
-/
theorem signedHatToMinus_homologyπ {a b : H.Generator →₀ ℤ[X]}
    (hab : H.signedMinusDifferential ε χ b = (X : ℤ[X]) • a)
    (hb : H.reduceU b ∈ LinearMap.ker (H.signedHatDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedHatToMinus hfin h ((H.signedHatDifferential ε χ).homologyπ _ ⟨H.reduceU b, hb⟩) =
      (H.signedMinusDifferential ε χ).homologyπ h ⟨a, ha⟩ :=
  homologyHatToMinus_homologyπ _ _ hab hb ha

/-- The integral Bockstein map is {name}`TauCeti.HeegaardRegionSystem.homologyHatToMinus` for the
signed minus differential, in the form consumed by the generic API outside this module. -/
theorem homologyHatToMinus_eq_signedHatToMinus :
    H.homologyHatToMinus (mapRange_constantCoeff_signedMinusDifferential hfin) h =
      H.signedHatToMinus hfin h :=
  (rfl)

/-- *Exactness at the source of $`HF^- \to \widehat{HF}`.* A class of the integral $`HF^-` vanishes
in $`\widehat{HF}` exactly when it is divisible by $`U`. -/
theorem exact_X_smul_signedMinusToHat :
    Function.Exact (fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a)
      (H.signedMinusToHat hfin h) :=
  exact_X_smul_homologyMap_reduceU (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- *Exactness at $`\widehat{HF}`.* A class of the integral $`\widehat{HF}` comes from $`HF^-`
exactly when its Bockstein vanishes. -/
theorem exact_signedMinusToHat_signedHatToMinus :
    Function.Exact (H.signedMinusToHat hfin h) (H.signedHatToMinus hfin h) :=
  exact_homologyMap_reduceU_homologyHatToMinus _ _

/-- *Exactness at the target of the Bockstein map.* The Bocksteins are exactly the classes of the
integral $`HF^-` killed by $`U`. -/
theorem exact_signedHatToMinus_X_smul :
    Function.Exact (H.signedHatToMinus hfin h)
      (fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a) :=
  exact_homologyHatToMinus_X_smul _ _

/-- *The integral $`\widehat{HF}` vanishes exactly when $`U` acts bijectively on the integral
$`HF^-`.* -/
theorem subsingleton_signedHatHomology_iff_bijective_X_smul_signedMinusHomology :
    Subsingleton (H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun a : H.signedMinusHomology ε χ h => (X : ℤ[X]) • a :=
  subsingleton_homology_iff_bijective_X_smul_minus
    (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- *$`HF^- \to \widehat{HF}` is onto exactly when the integral $`HF^-` has no $`U`-torsion*: by
exactness, the Bockstein map vanishes exactly when $`U` is injective on $`HF^-`. -/
theorem signedMinusToHat_surjective_iff :
    Function.Surjective (H.signedMinusToHat hfin h) ↔
      IsSMulRegular (H.signedMinusHomology ε χ h) (X : ℤ[X]) :=
  homologyMap_reduceU_surjective_iff (mapRange_constantCoeff_signedMinusDifferential hfin) h

end MinusHat

/-! ### $`\widehat{HF} \to HF^+ \xrightarrow{U} HF^+ \to \widehat{HF}` -/

section HatPlus

variable (H) in
/-- The map $`\widehat{HF} \to HF^+` on integral homology induced by the inclusion
{name}`TauCeti.HeegaardRegionSystem.hatToPlus` of $`\widehat{CF}` into $`CF^+` as the kernel of
$`U`: the class of $`x` goes to the class of $`U^{-1} x`. -/
noncomputable def signedHatToPlusHomology :
    H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) →ₗ[ℤ]
      H.signedPlusHomology ε χ h :=
  H.homologyHatToPlus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- $`\widehat{HF} \to HF^+` sends the class of a cycle {lean}`z` to the class of
$`\operatorname{hatToPlus}(z)`.
-/
@[simp]
theorem signedHatToPlusHomology_mk (z : LinearMap.ker (H.signedHatDifferential ε χ)) :
    H.signedHatToPlusHomology hfin h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.hatToPlus z,
        LinearMap.map_mem_ker_of_comp_eq _ (hatToPlus_comp_signedHatDifferential hfin)
          z.property⟩ :=
  homologyHatToPlus_mk _ _ _ _ z

/-- $`\widehat{HF} \to HF^+` sends the class of a cycle {lean}`c` to the class of
$`\operatorname{hatToPlus}(c)`, stated on {name}`LinearMap.homologyπ`. -/
theorem signedHatToPlusHomology_homologyπ {c : H.Generator →₀ ℤ}
    (hc : c ∈ LinearMap.ker (H.signedHatDifferential ε χ)) :
    H.signedHatToPlusHomology hfin h ((H.signedHatDifferential ε χ).homologyπ _ ⟨c, hc⟩) =
      (H.signedPlusDifferential ε χ).homologyπ (signedPlusDifferential_comp_self_eq_zero h)
        ⟨H.hatToPlus c,
          LinearMap.map_mem_ker_of_comp_eq _ (hatToPlus_comp_signedHatDifferential hfin) hc⟩ := by
  rw [LinearMap.homologyπ_apply, LinearMap.homologyπ_apply]
  exact signedHatToPlusHomology_mk hfin h ⟨c, hc⟩

/-- The integral map $`\widehat{HF} \to HF^+` is
{name}`TauCeti.HeegaardRegionSystem.homologyHatToPlus` for the signed differentials, in the form
consumed by the generic API outside this module. -/
theorem homologyHatToPlus_eq_signedHatToPlusHomology :
    H.homologyHatToPlus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
      (mapRange_constantCoeff_signedMinusDifferential hfin) h = H.signedHatToPlusHomology hfin h :=
  (rfl)

variable (H) in
/-- The connecting map $`HF^+ \to \widehat{HF}` of
$`0 \to \widehat{CF} \to CF^+ \xrightarrow{U} CF^+ \to 0` over $`\mathbb{Z}`: the class of $`U b`,
where $`\partial^+ b = \operatorname{hatToPlus}(a)`, goes to the class of $`a`
({forward}`TauCeti.HeegaardRegionSystem.signedPlusToHat_homologyπ`). -/
noncomputable def signedPlusToHat :
    H.signedPlusHomology ε χ h →ₗ[ℤ]
      H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h) :=
  H.homologyPlusToHat signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin) h

/-- *The connecting map $`HF^+ \to \widehat{HF}` on classes.* If
$`\partial^+ b = \operatorname{hatToPlus}(a)` for a cycle {lean}`a` of $`\widehat{CF}`, the
connecting map sends the class of $`U b` to the class of {lean}`a`. -/
theorem signedPlusToHat_homologyπ {a : H.Generator →₀ ℤ}
    {b : (H.Generator →₀ ℤ[T;T⁻¹]) ⧸ H.minusLattice ℤ}
    (hab : H.signedPlusDifferential ε χ b = H.hatToPlus a)
    (hb : H.plusXSMul b ∈ LinearMap.ker (H.signedPlusDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedHatDifferential ε χ)) :
    H.signedPlusToHat hfin h ((H.signedPlusDifferential ε χ).homologyπ _ ⟨H.plusXSMul b, hb⟩) =
      (H.signedHatDifferential ε χ).homologyπ _ ⟨a, ha⟩ :=
  homologyPlusToHat_homologyπ _ _ _ _ hab hb ha

/-- The integral connecting map $`HF^+ \to \widehat{HF}` is
{name}`TauCeti.HeegaardRegionSystem.homologyPlusToHat` for the signed differentials, in the form
consumed by the generic API outside this module. -/
theorem homologyPlusToHat_eq_signedPlusToHat :
    H.homologyPlusToHat signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
      (mapRange_constantCoeff_signedMinusDifferential hfin) h = H.signedPlusToHat hfin h :=
  (rfl)

/-- *Exactness at the source of $`U` on $`HF^+`.* A class of the integral $`HF^+` is killed by $`U`
exactly when it comes from $`\widehat{HF}`. -/
theorem exact_signedHatToPlusHomology_X_smul :
    Function.Exact (H.signedHatToPlusHomology hfin h)
      (fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y) :=
  exact_homologyHatToPlus_X_smul _ _ _ _

/-- *Exactness at the target of $`U` on $`HF^+`.* A class of the integral $`HF^+` is divisible by
$`U` exactly when its image under the connecting map vanishes. -/
theorem exact_X_smul_signedPlusToHat :
    Function.Exact (fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y)
      (H.signedPlusToHat hfin h) :=
  exact_X_smul_homologyPlusToHat _ _ _ _

/-- *Exactness at $`\widehat{HF}`.* A class of the integral $`\widehat{HF}` vanishes in $`HF^+`
exactly when it is the image of the connecting map $`HF^+ \to \widehat{HF}`. -/
theorem exact_signedPlusToHat_signedHatToPlusHomology :
    Function.Exact (H.signedPlusToHat hfin h) (H.signedHatToPlusHomology hfin h) :=
  exact_homologyPlusToHat_homologyHatToPlus _ _ _ _

/-- *The integral $`\widehat{HF}` vanishes exactly when $`U` acts bijectively on the integral
$`HF^+`.* -/
theorem subsingleton_signedHatHomology_iff_bijective_X_smul_signedPlusHomology :
    Subsingleton (H.signedHatHomology ε χ (signedHatDifferential_comp_self_eq_zero hfin h)) ↔
      Function.Bijective fun y : H.signedPlusHomology ε χ h => (X : ℤ[X]) • y :=
  subsingleton_homology_iff_bijective_X_smul_plus signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk (mapRange_constantCoeff_signedMinusDifferential hfin) h

end HatPlus

/-! ### $`HF^- \to HF^\infty \to HF^+ \to HF^-` -/

section MinusPlus

/-- *Exactness at $`HF^\infty`.* A class of the integral $`HF^\infty` vanishes in $`HF^+` exactly
when it comes from $`HF^-`. -/
theorem exact_signedMinusToInfinity_signedInfinityToPlus :
    Function.Exact (H.signedMinusToInfinity h) (H.signedInfinityToPlus h) :=
  exact_homologyMap_mapRange_homologyMap_mkQ signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk h

variable (H) in
/-- The connecting map $`HF^+ \to HF^-` of $`0 \to CF^- \to CF^\infty \to CF^+ \to 0` over
$`\mathbb{Z}`: the class of the image of $`b` in $`CF^+`, where $`\partial^\infty b` is a chain $`a`
with polynomial coefficients, goes to the class of $`a`
({forward}`TauCeti.HeegaardRegionSystem.signedPlusToMinus_homologyπ`). -/
noncomputable def signedPlusToMinus :
    H.signedPlusHomology ε χ h →ₗ[ℤ[X]] H.signedMinusHomology ε χ h :=
  H.homologyPlusToMinus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk h

/-- *The connecting map $`HF^+ \to HF^-` on classes.* If $`\partial^\infty b` is a cycle {lean}`a`
of $`CF^-` viewed in $`CF^\infty`, the connecting map sends the class of the image of {lean}`b` in
$`CF^+` to the class of {lean}`a`. -/
theorem signedPlusToMinus_homologyπ {a : H.Generator →₀ ℤ[X]}
    {b : H.Generator →₀ ℤ[T;T⁻¹]}
    (hab : H.signedInfinityDifferential ε χ b = Finsupp.mapRange toLaurent (map_zero _) a)
    (hb : Submodule.Quotient.mk b ∈ LinearMap.ker (H.signedPlusDifferential ε χ))
    (ha : a ∈ LinearMap.ker (H.signedMinusDifferential ε χ)) :
    H.signedPlusToMinus h ((H.signedPlusDifferential ε χ).homologyπ _ ⟨Submodule.Quotient.mk b, hb⟩)
      = (H.signedMinusDifferential ε χ).homologyπ h ⟨a, ha⟩ :=
  homologyPlusToMinus_homologyπ _ _ _ hab hb ha

/-- The integral connecting map $`HF^+ \to HF^-` is
{name}`TauCeti.HeegaardRegionSystem.homologyPlusToMinus` for the signed differentials, in the form
consumed by the generic API outside this module. -/
theorem homologyPlusToMinus_eq_signedPlusToMinus :
    H.homologyPlusToMinus signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
      h = H.signedPlusToMinus h :=
  (rfl)

/-- *Exactness at $`HF^+`.* A class of the integral $`HF^+` comes from $`HF^\infty` exactly when its
image in $`HF^-` under the connecting map vanishes. -/
theorem exact_signedInfinityToPlus_signedPlusToMinus :
    Function.Exact (H.signedInfinityToPlus h) (H.signedPlusToMinus h) :=
  exact_homologyMap_mkQ_homologyPlusToMinus _ _ _

/-- *Exactness at $`HF^-`.* A class of the integral $`HF^-` vanishes in $`HF^\infty` exactly when it
is the image of the connecting map $`HF^+ \to HF^-`. -/
theorem exact_signedPlusToMinus_signedMinusToInfinity :
    Function.Exact (H.signedPlusToMinus h) (H.signedMinusToInfinity h) :=
  exact_homologyPlusToMinus_homologyMap_mapRange _ _ _

/-- *The image of $`HF^+ \to HF^-` is the $`U`-power torsion of the integral $`HF^-`*, its reduced
part: by exactness it is the kernel of the localization $`HF^- \to HF^\infty`. -/
theorem mem_range_signedPlusToMinus_iff (a : H.signedMinusHomology ε χ h) :
    a ∈ LinearMap.range (H.signedPlusToMinus h) ↔ ∃ k : ℕ, (X : ℤ[X]) ^ k • a = 0 :=
  mem_range_homologyPlusToMinus_iff _ _ h a

end MinusPlus

end HeegaardRegionSystem

end TauCeti
