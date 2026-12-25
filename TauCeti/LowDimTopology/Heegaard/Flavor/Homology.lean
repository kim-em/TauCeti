/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Localization
public import TauCeti.Algebra.Module.LocalizedModule.Away.Cokernel
public import TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the flavors of a Heegaard diagram and the image of $`HF^\infty` in $`HF^+`

Let $`H` be a Heegaard diagram, given by its region incidence data
{name}`TauCeti.HeegaardRegionSystem`, whose combinatorial minus differential
({name}`TauCeti.HeegaardRegionSystem.minusDifferential`) squares to zero. Then so do the infinity
and plus differentials ({module}`TauCeti.LowDimTopology.Heegaard.Flavor.ExactSequence`), and this
file studies their homologies as modules over $`(\mathbb{Z}/2)[X]`, where $`X` acts as $`U`:

* $`HF^-`, that is {forward}`TauCeti.HeegaardRegionSystem.minusHomology` of $`H`, $`\chi` and $`h`,
  the homology of $`CF^-`;
* $`HF^\infty = \operatorname{infinityHomology}(H, \chi, h)`, the homology of $`CF^\infty`, whose
  coefficients are Laurent polynomials in $`U`;
* $`HF^+`, that is {forward}`TauCeti.HeegaardRegionSystem.plusHomology` of $`H`, $`\chi` and $`h`,
  the homology of $`CF^+ = CF^\infty / CF^-`;

together with the maps $`\operatorname{minusToInfinity}(H, h) : HF^- \to HF^\infty` and
$`\operatorname{infinityToPlus}(H, h) : HF^\infty \to HF^+` induced by the inclusion
$`CF^- \to CF^\infty` and the quotient map $`CF^\infty \to CF^+`.

* *$`HF^\infty` is $`U^{-1} HF^-`.* The inclusion $`CF^- \to CF^\infty` is the localization of
  $`CF^-` at the powers of $`U`, and homology commutes with localization
  ({name}`LinearMap.isLocalizedModule_homologyMap`), so $`HF^- \to HF^\infty` is the localization of
  $`HF^-` at the powers of $`U`
  ({forward}`TauCeti.HeegaardRegionSystem.isLocalizedModule_minusToInfinity`). Concretely, $`U` acts
  bijectively on $`HF^\infty`, every class of $`HF^\infty` becomes the image of a class of $`HF^-`
  after multiplication by a power of $`U`, and the kernel of $`HF^- \to HF^\infty` is the $`U`-power
  torsion of $`HF^-` ({forward}`TauCeti.HeegaardRegionSystem.minusToInfinity_eq_zero_iff`). This
  localization holds for any coefficients and any matrix intertwined by the inclusion
  ({forward}`TauCeti.HeegaardRegionSystem.isLocalizedModule_homologyMap_mapRange`,
  {forward}`TauCeti.HeegaardRegionSystem.X_smul_homology_restrictScalars_bijective`,
  {forward}`TauCeti.HeegaardRegionSystem.exists_X_pow_smul_eq_homologyMap_mapRange` and
  {forward}`TauCeti.HeegaardRegionSystem.homologyMap_mapRange_eq_zero_iff`); the mod-two statements,
  and the integral ones of
  {module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`, are instances.
* *Exactness.* The long exact sequence of $`0 \to CF^- \to CF^\infty \to CF^+ \to 0` is exact at
  $`HF^\infty` ({forward}`TauCeti.HeegaardRegionSystem.exact_minusToInfinity_infinityToPlus`).
* *The image of $`HF^\infty` in $`HF^+`.* Consequently the image of $`HF^\infty \to HF^+` is
  $`U`-power torsion and $`U`-divisible: every element is killed by a power of $`U` and is $`U`
  times another element of the image
  ({forward}`TauCeti.HeegaardRegionSystem.exists_X_pow_smul_infinityToPlus_eq_zero` and
  {forward}`TauCeti.HeegaardRegionSystem.exists_X_smul_infinityToPlus_eq`). By exactness this image
  is $`HF^\infty / N` for the image $`N` of $`HF^-`, and $`HF^\infty = U^{-1} N`.
* *The towers.* So the image of $`HF^\infty` in $`HF^+` is the cokernel of the localization
  $`HF^- \to U^{-1} HF^-`, which is a direct sum of $`r` copies of the tower
  $`(\mathbb{Z}/2)[U, U^{-1}] / (\mathbb{Z}/2)[U]`, where $`r` is the rank of $`HF^-` over
  $`(\mathbb{Z}/2)[U]`
  ({forward}`TauCeti.HeegaardRegionSystem.nonempty_range_infinityToPlus_linearEquiv_pi`). The tower
  has basis the classes of $`U^{-1}, U^{-2}, \ldots`, and $`U` sends the class of $`U^{-k-1}` to
  that of $`U^{-k}` and kills the class of $`U^{-1}`; multiplication by $`U` identifies it with the
  tower $`\mathcal{T}^+ = (\mathbb{Z}/2)[U, U^{-1}] / U (\mathbb{Z}/2)[U]` of Ozsváth and Szabó. The
  $`U`-torsion of $`HF^-` does not contribute to this image, which therefore vanishes exactly when
  $`HF^-` has rank zero ({forward}`TauCeti.HeegaardRegionSystem.range_infinityToPlus_eq_bot_iff`).
* *Finite generation.* $`HF^-` is a finitely generated $`(\mathbb{Z}/2)[X]`-module, since $`CF^-` is
  free of finite rank over the noetherian ring $`(\mathbb{Z}/2)[X]`; Mathlib's instances for
  submodules and quotients of finite modules over noetherian rings provide {name}`Module.Finite` for
  it.

When the minus differential vanishes, as for the genus-one diagrams of lens spaces
({name (scope := "TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram")}`TauCeti.HeegaardRegionSystem.minusDifferential_lensSpace`),
$`HF^- \to HF^\infty` is injective and $`HF^\infty \to HF^+` is surjective
({forward}`TauCeti.HeegaardRegionSystem.minusToInfinity_injective_of_minusDifferential_eq_zero` and
{forward}`TauCeti.HeegaardRegionSystem.infinityToPlus_surjective_of_minusDifferential_eq_zero`), so
that $`HF^+` is entirely the image of $`HF^\infty`.

As in {module}`TauCeti.LowDimTopology.Heegaard.MinusDifferential`, these are homologies of counts of
domains, which agree with the holomorphic complexes only for diagrams in which every counted domain
carries exactly one holomorphic disk; $`\partial^- \circ \partial^- = 0` is a hypothesis throughout.
The modules carry no grading here; they are graded by a Maslov grading, and the least degree of the
image of $`HF^\infty` in $`HF^+` is located, in
{module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.Tower`.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.minusHomology`,
  {forward}`TauCeti.HeegaardRegionSystem.infinityHomology`,
  {forward}`TauCeti.HeegaardRegionSystem.plusHomology`: $`HF^-`, $`HF^\infty` and $`HF^+` as
  $`(\mathbb{Z}/2)[X]`-modules.
* {forward}`TauCeti.HeegaardRegionSystem.minusToInfinity`: the map $`HF^- \to HF^\infty`.
* {forward}`TauCeti.HeegaardRegionSystem.infinityToPlus`: the map $`HF^\infty \to HF^+`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.isLocalizedModule_minusToInfinity`: $`HF^\infty` is the
  localization of $`HF^-` at the powers of $`U`.
* {forward}`TauCeti.HeegaardRegionSystem.X_smul_infinityHomology_bijective` and
  {forward}`TauCeti.HeegaardRegionSystem.X_pow_smul_infinityHomology_bijective`: $`U` and its powers
  act bijectively on $`HF^\infty`.
* {forward}`TauCeti.HeegaardRegionSystem.exists_X_pow_smul_eq_minusToInfinity` and
  {forward}`TauCeti.HeegaardRegionSystem.minusToInfinity_eq_zero_iff`: every class of $`HF^\infty`
  is a class of $`HF^-` divided by a power of $`U`, and the kernel of $`HF^- \to HF^\infty` is the
  $`U`-power torsion.
* {forward}`TauCeti.HeegaardRegionSystem.exact_minusToInfinity_infinityToPlus`: exactness at
  $`HF^\infty`.
* {forward}`TauCeti.HeegaardRegionSystem.exists_X_pow_smul_infinityToPlus_eq_zero` and
  {forward}`TauCeti.HeegaardRegionSystem.exists_X_smul_infinityToPlus_eq`: the image of $`HF^\infty`
  in $`HF^+` is $`U`-power torsion and $`U`-divisible.
* {forward}`TauCeti.HeegaardRegionSystem.nonempty_range_infinityToPlus_linearEquiv_pi`: the image of
  $`HF^\infty` in $`HF^+` is a direct sum of towers, one for each unit of rank of $`HF^-`.
* {forward}`TauCeti.HeegaardRegionSystem.range_infinityToPlus_eq_bot_iff`: this image vanishes
  exactly when $`HF^-` has rank zero.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes $`CF^\infty`,
  $`CF^-`, $`CF^+` and their long exact sequence).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4 (the tower $`\mathcal{T}^+` in
  $`HF^+` as the image of $`HF^\infty`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

/-! ### Any coefficients and any matrix

The localization of the homology of $`CF^-` at the powers of $`U` holds for any coefficient ring
$`R` and any linear maps $`\mathit{dm}` of $`CF^-` and $`\mathit{di}` of $`CF^\infty` intertwined by
the inclusion of $`CF^-` into $`CF^\infty`. The mod-two flavors below, and the signed flavors over
$`\mathbb{Z}` ({module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`),
are instances.
-/

section Generic

variable {R : Type*} [CommRing R]
  {dm : (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[X]}
  {di : (H.Generator →₀ R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] H.Generator →₀ R[T;T⁻¹]}
  (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
    Finsupp.mapRange toLaurent (map_zero _) (dm c))
  (h : dm ∘ₗ dm = 0)

/-- *The homology of $`CF^\infty` is the localization of the homology of $`CF^-` at the powers of
$`U`.* The inclusion of $`CF^-` into $`CF^\infty` is the localization of $`CF^-` at the powers of
$`U = X`, and homology commutes with localization. -/
theorem isLocalizedModule_homologyMap_mapRange :
    IsLocalizedModule (Submonoid.powers (X : R[X]))
      (LinearMap.homologyMap _ h
        (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
        (mapRange_linearMap_comp hdi)) :=
  LinearMap.isLocalizedModule_homologyMap _ _ _ _ _

/-- *The kernel of the map from the homology of $`CF^-` to that of $`CF^\infty` is the $`U`-power
torsion.* -/
theorem homologyMap_mapRange_eq_zero_iff (a : dm.homology h) :
    LinearMap.homologyMap _ h (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
        (mapRange_linearMap_comp hdi) a = 0 ↔
      ∃ k : ℕ, (X : R[X]) ^ k • a = 0 := by
  have := isLocalizedModule_homologyMap_mapRange hdi h
  exact IsLocalizedModule.Away.eq_zero_iff _

/-- *$`U` acts bijectively on the homology of $`CF^\infty`.* -/
theorem X_smul_homology_restrictScalars_bijective :
    Function.Bijective fun b : (di.restrictScalars R[X]).homology
        (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h) => (X : R[X]) • b :=
  (Module.End.isUnit_iff _).mp <|
    (isLocalizedModule_homologyMap_mapRange hdi h).map_units ⟨X, Submonoid.mem_powers X⟩

/-- Every class of the homology of $`CF^\infty` becomes the image of a class of the homology of
$`CF^-` after multiplication by a power of $`U`. -/
theorem exists_X_pow_smul_eq_homologyMap_mapRange
    (b : (di.restrictScalars R[X]).homology
      (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)) :
    ∃ (k : ℕ) (a : dm.homology h), (X : R[X]) ^ k • b =
      LinearMap.homologyMap _ h
        (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
        (mapRange_linearMap_comp hdi) a := by
  have := isLocalizedModule_homologyMap_mapRange hdi h
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha⟩ := IsLocalizedModule.surj (Submonoid.powers X)
    (LinearMap.homologyMap _ h
      (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
      (mapRange_linearMap_comp hdi)) b
  exact ⟨k, a, ha⟩

end Generic

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}

section ChainMaps

variable (H χ) in
/-- The inclusion $`CF^- \to CF^\infty` of the chains with polynomial coefficients is a chain map:
it intertwines the minus differential with the infinity differential. -/
theorem mapRange_linearMap_comp_minusDifferential :
    Finsupp.mapRange.linearMap (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]) ∘ₗ
        H.minusDifferential χ =
      (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] ∘ₗ
        Finsupp.mapRange.linearMap (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]) :=
  mapRange_linearMap_comp infinityDifferential_mapRange_toLaurent

variable (H χ) in
/-- The quotient map $`CF^\infty \to CF^+` is a chain map: it intertwines the infinity differential
with the plus differential. -/
theorem mkQ_comp_infinityDifferential :
    (H.minusLattice (ZMod 2)).mkQ ∘ₗ (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] =
      H.plusDifferential χ ∘ₗ (H.minusLattice (ZMod 2)).mkQ :=
  mkQ_comp plusDifferential_mk

/-- When the minus differential squares to zero, so does the infinity differential viewed as a
{lean}`(ZMod 2)[X]`-linear map. -/
theorem restrictScalars_infinityDifferential_comp_self_eq_zero
    (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] ∘ₗ
        (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] = 0 :=
  restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent
    infinityDifferential_mapRange_toLaurent h

end ChainMaps

section Homology

variable (H χ) in
/-- $`HF^-`: the homology of the minus differential, a module over {lean}`(ZMod 2)[X]` in which
{name}`X` acts as $`U`. -/
abbrev minusHomology (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) : Type _ :=
  (H.minusDifferential χ).homology h

variable (H χ) in
/-- $`HF^\infty`: the homology of the infinity differential, as a module over {lean}`(ZMod 2)[X]` in
which {name}`X` acts as $`U`. -/
abbrev infinityHomology (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) : Type _ :=
  ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]).homology
    (restrictScalars_infinityDifferential_comp_self_eq_zero h)

variable (H χ) in
/-- $`HF^+`: the homology of the plus differential on $`CF^+ = CF^\infty / CF^-`, a module over
{lean}`(ZMod 2)[X]` in which {name}`X` acts as $`U`. -/
abbrev plusHomology (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) : Type _ :=
  (H.plusDifferential χ).homology (plusDifferential_comp_self_eq_zero h)

variable (H) in
/-- The map $`HF^- \to HF^\infty` induced by the inclusion of $`CF^-` into $`CF^\infty`. -/
noncomputable def minusToInfinity (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.minusHomology χ h →ₗ[(ZMod 2)[X]] H.infinityHomology χ h :=
  LinearMap.homologyMap _ h (restrictScalars_infinityDifferential_comp_self_eq_zero h)
    (H.mapRange_linearMap_comp_minusDifferential χ)

variable (H) in
/-- The map $`HF^\infty \to HF^+` induced by the quotient map from $`CF^\infty` to
$`CF^+ = CF^\infty / CF^-`. -/
noncomputable def infinityToPlus (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) :
    H.infinityHomology χ h →ₗ[(ZMod 2)[X]] H.plusHomology χ h :=
  LinearMap.homologyMap _ (restrictScalars_infinityDifferential_comp_self_eq_zero h)
    (plusDifferential_comp_self_eq_zero h) (H.mkQ_comp_infinityDifferential χ)

variable (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-- $`HF^- \to HF^\infty` sends the class of a cycle to the class of the same chain with Laurent
coefficients. -/
@[simp]
theorem minusToInfinity_mk (z : LinearMap.ker (H.minusDifferential χ)) :
    H.minusToInfinity h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Finsupp.mapRange.linearMap
        (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]) z,
        LinearMap.map_mem_ker_of_comp_eq _ (H.mapRange_linearMap_comp_minusDifferential χ)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- $`HF^\infty \to HF^+` sends the class of a cycle to the class of its image in $`CF^+`. -/
@[simp]
theorem infinityToPlus_mk
    (z : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])) :
    H.infinityToPlus h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk (z : H.Generator →₀ (ZMod 2)[T;T⁻¹]),
        LinearMap.map_mem_ker_of_comp_eq _ (H.mkQ_comp_infinityDifferential χ) z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- $`HF^- \to HF^\infty` is the map induced on homology by the inclusion $`CF^- \to CF^\infty`, in
the form consumed by the generic {name}`LinearMap.homologyMap` API outside this module. -/
theorem homologyMap_mapRange_eq_minusToInfinity :
    LinearMap.homologyMap _ h (restrictScalars_infinityDifferential_comp_self_eq_zero h)
      (H.mapRange_linearMap_comp_minusDifferential χ) = H.minusToInfinity h :=
  (rfl)

/-- $`HF^\infty \to HF^+` is the map induced on homology by the quotient map $`CF^\infty \to CF^+`,
in the form consumed by the generic {name}`LinearMap.homologyMap` API outside this module. -/
theorem homologyMap_mkQ_eq_infinityToPlus :
    LinearMap.homologyMap (H.minusLattice (ZMod 2)).mkQ _ (plusDifferential_comp_self_eq_zero h)
      (H.mkQ_comp_infinityDifferential χ) = H.infinityToPlus h :=
  (rfl)

end Homology

section Localization

variable (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-- *$`HF^\infty` is the localization of $`HF^-` at the powers of $`U`.* The inclusion of $`CF^-`
into $`CF^\infty` is the localization of $`CF^-` at the powers of $`U = X`, and homology commutes
with localization. -/
theorem isLocalizedModule_minusToInfinity :
    IsLocalizedModule (Submonoid.powers (X : (ZMod 2)[X])) (H.minusToInfinity h) :=
  isLocalizedModule_homologyMap_mapRange infinityDifferential_mapRange_toLaurent h

/-- *$`U` acts bijectively on $`HF^\infty`.* -/
theorem X_smul_infinityHomology_bijective :
    Function.Bijective fun b : H.infinityHomology χ h => (X : (ZMod 2)[X]) • b :=
  X_smul_homology_restrictScalars_bijective infinityDifferential_mapRange_toLaurent h

/-- *Every power of $`U` acts bijectively on $`HF^\infty`.* -/
theorem X_pow_smul_infinityHomology_bijective (k : ℕ) :
    Function.Bijective fun b : H.infinityHomology χ h => (X : (ZMod 2)[X]) ^ k • b := by
  simpa only [smul_iterate] using (X_smul_infinityHomology_bijective h).iterate k

/-- Every class of $`HF^\infty` becomes the image of a class of $`HF^-` after multiplication by a
power of $`U`. -/
theorem exists_X_pow_smul_eq_minusToInfinity (b : H.infinityHomology χ h) :
    ∃ (k : ℕ) (a : H.minusHomology χ h), (X : (ZMod 2)[X]) ^ k • b = H.minusToInfinity h a :=
  exists_X_pow_smul_eq_homologyMap_mapRange infinityDifferential_mapRange_toLaurent h b

/-- *The kernel of $`HF^- \to HF^\infty` is the $`U`-power torsion of $`HF^-`.* -/
theorem minusToInfinity_eq_zero_iff (a : H.minusHomology χ h) :
    H.minusToInfinity h a = 0 ↔ ∃ k : ℕ, (X : (ZMod 2)[X]) ^ k • a = 0 :=
  homologyMap_mapRange_eq_zero_iff infinityDifferential_mapRange_toLaurent h a

end Localization

section Tower

variable (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-- *Exactness at $`HF^\infty`.* A class of $`HF^\infty` vanishes in $`HF^+` exactly when it comes
from $`HF^-`. -/
theorem exact_minusToInfinity_infinityToPlus :
    Function.Exact (H.minusToInfinity h) (H.infinityToPlus h) :=
  exact_homologyMap_mapRange_homologyMap_mkQ infinityDifferential_mapRange_toLaurent
    plusDifferential_mk h

/-- *The image of $`HF^\infty` in $`HF^+` is $`U`-power torsion.* Every class of $`HF^+` coming from
$`HF^\infty` is killed by a power of $`U`. -/
theorem exists_X_pow_smul_infinityToPlus_eq_zero (b : H.infinityHomology χ h) :
    ∃ k : ℕ, (X : (ZMod 2)[X]) ^ k • H.infinityToPlus h b = 0 := by
  obtain ⟨k, a, ha⟩ := exists_X_pow_smul_eq_minusToInfinity h b
  exact ⟨k, by rw [← map_smul, ha, (exact_minusToInfinity_infinityToPlus h).apply_apply_eq_zero]⟩

/-- *The image of $`HF^\infty` in $`HF^+` is $`U`-divisible.* Every class of $`HF^+` coming from
$`HF^\infty` is $`U` times a class coming from $`HF^\infty`. -/
theorem exists_X_smul_infinityToPlus_eq (b : H.infinityHomology χ h) :
    ∃ b' : H.infinityHomology χ h,
      (X : (ZMod 2)[X]) • H.infinityToPlus h b' = H.infinityToPlus h b := by
  obtain ⟨b', hb'⟩ := (X_smul_infinityHomology_bijective h).2 b
  exact ⟨b', by rw [← map_smul]; exact congrArg _ hb'⟩

/-- *The image of $`HF^\infty` in $`HF^+` is a sum of towers.* It is isomorphic, as a
$`(\mathbb{Z}/2)[U]`-module, to the direct sum of $`r` copies of the tower
$`(\mathbb{Z}/2)[U, U^{-1}] / (\mathbb{Z}/2)[U]`, where $`r` is the rank of $`HF^-` over
$`(\mathbb{Z}/2)[U]`. By exactness the image is the cokernel of the localization
$`HF^- \to HF^\infty` at the powers of $`U`, in which the $`U`-torsion of $`HF^-` dies and each free
summand of $`HF^-` contributes a tower. -/
theorem nonempty_range_infinityToPlus_linearEquiv_pi :
    Nonempty (LinearMap.range (H.infinityToPlus h) ≃ₗ[(ZMod 2)[X]]
      (Fin (Module.finrank (ZMod 2)[X] (H.minusHomology χ h)) →
        (ZMod 2)[T;T⁻¹] ⧸ LinearMap.range (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]))) := by
  have := isLocalizedModule_minusToInfinity h
  exact IsLocalizedModule.nonempty_range_linearEquiv_pi_of_exact irreducible_X _
    (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]) (exact_minusToInfinity_infinityToPlus h)

/-- *The image of $`HF^\infty` in $`HF^+` vanishes exactly when $`HF^-` has rank zero* over
$`(\mathbb{Z}/2)[U]`: the image is a sum of one tower
$`(\mathbb{Z}/2)[U, U^{-1}] / (\mathbb{Z}/2)[U]` for each unit of rank of $`HF^-`, and the tower is
nonzero, as it contains the class of $`U^{-1}`. -/
theorem range_infinityToPlus_eq_bot_iff :
    LinearMap.range (H.infinityToPlus h) = ⊥ ↔
      Module.finrank (ZMod 2)[X] (H.minusHomology χ h) = 0 := by
  have := isLocalizedModule_minusToInfinity h
  exact IsLocalizedModule.range_eq_bot_iff_of_exact irreducible_X _
    (Algebra.linearMap (ZMod 2)[X] (ZMod 2)[T;T⁻¹]) (exact_minusToInfinity_infinityToPlus h)

end Tower

section ZeroDifferential

variable (h : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-- When the minus differential vanishes, $`HF^- \to HF^\infty` is injective: the infinity
differential vanishes too, so this is the inclusion $`CF^- \to CF^\infty`. -/
theorem minusToInfinity_injective_of_minusDifferential_eq_zero
    (h₀ : H.minusDifferential χ = 0) : Function.Injective (H.minusToInfinity h) := by
  have hinf := infinityDifferential_eq_zero_of_minusDifferential_eq_zero h₀
  refine (LinearMap.homologyMap_injective_iff _ _ _ _).mpr fun m _ ⟨c, hc⟩ => ?_
  -- The infinity differential vanishes, so `m` maps to zero in `CF^∞`, and the inclusion
  -- `CF⁻ → CF^∞` is injective.
  have hm : m = 0 := Finsupp.mapRange_injective _ (map_zero _) toLaurent_injective <| by
    simpa [hinf, coe_algebraLinearMap_eq_toLaurent] using hc.symm
  exact hm ▸ zero_mem _

/-- When the minus differential vanishes, $`HF^\infty \to HF^+` is surjective: every cycle of
$`CF^+` lifts to a cycle of $`CF^\infty`, since the infinity differential vanishes too. -/
theorem infinityToPlus_surjective_of_minusDifferential_eq_zero
    (h₀ : H.minusDifferential χ = 0) : Function.Surjective (H.infinityToPlus h) := by
  have hinf := infinityDifferential_eq_zero_of_minusDifferential_eq_zero h₀
  intro c
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact ⟨Submodule.Quotient.mk ⟨y, by simp [hinf]⟩, by rw [infinityToPlus_mk]⟩

end ZeroDifferential

end HeegaardRegionSystem

end TauCeti
