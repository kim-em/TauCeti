/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local integral bases of extensions of algebraic function fields

Let $`F' / F` be a finite separable extension and let $`P` be a place of $`F / k`.  Its local
integral closure

$`\mathcal{O}'_P = \operatorname{integralClosure}(\mathcal{O}_P, F')`

is a finite free module over the discrete valuation ring $`\mathcal{O}_P`, of rank $`[F' : F]`.
Choosing a basis of that module and extending scalars from $`\mathcal{O}_P` to its fraction field
$`F` gives a basis of $`F' / F` consisting of elements integral over $`\mathcal{O}_P`. This is the
local integral basis of Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., Corollary
3.3.5.

The local model $`\mathcal{O}_P \subseteq \mathcal{O}'_P` and its fraction-field, localization,
Dedekind, finiteness, and separability infrastructure are supplied by
{module}`TauCeti.FieldTheory.FunctionField.Place.Extension.Basic`.

The freeness is a specialization of Mathlib's generic integral-closure theorem
{name}`IsIntegralClosure.module_free`. The rank comes from $`F'` being the localization of
$`\mathcal{O}'_P` at $`\mathcal{O}_P^0` ({name}`IsLocalizedModule.finrank_eq`,
{name}`IsFractionRing.finrank_right_eq`, through the local instance
{name (full := TauCeti.Place.isLocalization_integralClosure)}`isLocalization_integralClosure`) and
holds without separability. The point of this file is the function-field interface: the basis is
indexed by $`\operatorname{Fin}([F' : F])`, its vectors are visibly integral, and their
$`\mathcal{O}_P`-span inside $`F'` is exactly $`\mathcal{O}'_P`. These are the forms used by the
subsequent constructions of the complementary module and different.

The basis material is the place-local analogue of Mathlib's
{name (scope := "Mathlib.NumberTheory.NumberField.Basic")}`NumberField.integralBasis` API in
{module -checked}`Mathlib.NumberTheory.NumberField.Basic`, and is built the same way:
{forward}`TauCeti.Place.finrank_integralClosure` matches
{name (scope := "Mathlib.NumberTheory.NumberField.Basic")}`NumberField.RingOfIntegers.rank`,
{forward}`TauCeti.Place.localIntegralBasis` matches
{name (scope := "Mathlib.NumberTheory.NumberField.Basic")}`NumberField.integralBasis`,
{forward}`TauCeti.Place.localIntegralBasis_apply` and
{forward}`TauCeti.Place.localIntegralBasis_repr_algebraMap` match
{name (scope := "Mathlib.NumberTheory.NumberField.Basic")}`NumberField.integralBasis_apply` and
{name (scope := "Mathlib.NumberTheory.NumberField.Basic")}`NumberField.integralBasis_repr_apply`,
and {forward}`TauCeti.Place.isIntegralBasis_localizationLocalization` plays the role of
{name (scope := "Mathlib.NumberTheory.NumberField.Basic")}`NumberField.mem_span_integralBasis`.

## Main definitions

* {forward}`TauCeti.Place.IsIntegralBasis`: the property that an $`F`-basis of $`F'` is an integral
  basis at $`P`.
* {forward}`TauCeti.Place.integralClosureFinBasis`: an $`\mathcal{O}_P`-basis of $`\mathcal{O}'_P`,
  indexed by $`\operatorname{Fin}([F' : F])`.
* {forward}`TauCeti.Place.localIntegralBasis`: the resulting $`F`-basis of $`F'`.

## Main results

* {forward}`TauCeti.Place.IsIntegralBasis.isIntegral` and
  {forward}`TauCeti.Place.IsIntegralBasis.mem_span_iff_isIntegral`: what an integral basis at $`P`
  gives — integral vectors, and an integral span that detects integrality.
* {forward}`TauCeti.Place.isIntegralBasis_iff_isIntegral_iff_repr_mem`: an arbitrary basis is
  integral exactly when integrality is detected coordinatewise over $`\mathcal{O}_P`.
* {forward}`TauCeti.Place.IsIntegralBasis.of_isIntegral_of_isIntegral_traceDual`: a basis and its
  trace dual being integral at a place is sufficient for the basis to be an integral basis there.
* {forward}`TauCeti.Place.finrank_integralClosure`:
  $`\operatorname{rank}_{\mathcal{O}_P} \mathcal{O}'_P = [F' : F]`.
* {forward}`TauCeti.Place.isIntegralBasis_localizationLocalization`: extending any
  $`\mathcal{O}_P`-basis of $`\mathcal{O}'_P` to the fraction fields gives an integral basis at
  $`P`.
* {forward}`TauCeti.Place.isIntegralBasis_localIntegralBasis`: the chosen basis
  {forward}`TauCeti.Place.localIntegralBasis` is one; this is the existence statement of
  Stichtenoth, Corollary 3.3.5.
* {forward}`TauCeti.Place.localIntegralBasis_repr_algebraMap`: the coordinates of an integral
  element in the local integral basis are the images of its coordinates in the
  $`\mathcal{O}_P`-basis of $`\mathcal{O}'_P`.
* {forward}`TauCeti.Place.isIntegral_iff_repr_mem`: an element of $`F'` is integral over
  $`\mathcal{O}_P` exactly when all its coordinates in the local integral basis lie in
  $`\mathcal{O}_P`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Corollary 3.3.5.
-/

public section

open IsDedekindDomain
open Module

open scoped nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace TauCeti

namespace Place

universe u v v'

variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F'] [Algebra k F] [Algebra F F']

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

/-! ### Integral bases at a place -/

variable (F') (P : Place k F)

/-- An {lean}`F`-basis of {lean}`F'` is an *integral basis at {lean}`P`* when its
$`\mathcal{O}_P`-span is exactly the integral closure $`\mathcal{O}'_P` inside {lean}`F'`
(Stichtenoth, Section III.3). -/
def IsIntegralBasis {ι : Type*} (b : Basis ι F F') : Prop :=
  Submodule.span (P.integers) (Set.range b) = (integralClosure (P.integers) F').toSubmodule

/-- A basis is an integral basis at {lean}`P` exactly when integrality over $`\mathcal{O}_P` is
equivalent to all of its coordinates lying in $`\mathcal{O}_P`. -/
theorem isIntegralBasis_iff_isIntegral_iff_repr_mem {ι : Type*} (b : Basis ι F F') :
    P.IsIntegralBasis F' b ↔
      ∀ x, IsIntegral (P.integers) x ↔ ∀ i, b.repr x i ∈ P.integers := by
  rw [IsIntegralBasis, Submodule.ext_iff]
  apply forall_congr'
  intro x
  rw [Basis.mem_span_iff_repr_mem, Subalgebra.mem_toSubmodule,
    mem_integralClosure_iff]
  have hmem (y : F) :
      y ∈ Set.range (algebraMap (P.integers) F) ↔ y ∈ P.integers :=
    ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  simp only [hmem, iff_comm]

/-- Every vector of an integral basis at {lean}`P` is integral over $`\mathcal{O}_P`. -/
theorem IsIntegralBasis.isIntegral {ι : Type*} {b : Basis ι F F'} (hb : P.IsIntegralBasis F' b)
    (i : ι) : IsIntegral (P.integers) (b i) := by
  rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubmodule, ← hb]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- Membership in the integral span of an integral basis at {lean}`P` is the same as integrality
over $`\mathcal{O}_P`. -/
theorem IsIntegralBasis.mem_span_iff_isIntegral {ι : Type*} {b : Basis ι F F'}
    (hb : P.IsIntegralBasis F' b) {x : F'} :
    x ∈ Submodule.span (P.integers) (Set.range b) ↔ IsIntegral (P.integers) x := by
  rw [hb, Subalgebra.mem_toSubmodule]
  exact mem_integralClosure_iff (P.integers) F'

/-- Integrality over $`\mathcal{O}_P`, expressed in the coordinate normal form supplied by an
integral basis at {lean}`P`. -/
theorem IsIntegralBasis.isIntegral_iff_repr_mem {ι : Type*} {b : Basis ι F F'}
    (hb : P.IsIntegralBasis F' b) {x : F'} :
    IsIntegral (P.integers) x ↔ ∀ i, b.repr x i ∈ P.integers :=
  (isIntegralBasis_iff_isIntegral_iff_repr_mem F' P b).mp hb x

/-- If an {lean}`F`-basis of {lean}`F'` and its trace-dual basis are integral over $`\mathcal{O}_P`,
then the basis is an integral basis at {lean}`P`. -/
theorem IsIntegralBasis.of_isIntegral_of_isIntegral_traceDual {ι : Type*} [Finite ι]
    [DecidableEq ι] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (P : Place k F)
    (b : Basis ι F F')
    (hb : ∀ i, IsIntegral P.integers (b i))
    (hbdual : ∀ i, IsIntegral P.integers (b.traceDual i)) :
    P.IsIntegralBasis F' b := by
  rw [IsIntegralBasis]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_integralClosure_iff (P.integers) F').mpr (hb i)
  · simpa only [← Basis.traceDual_def, Basis.traceDual_traceDual] using
      (integralClosure_le_span_dualBasis (A := P.integers) b.traceDual hbdual)

/-! ### The local integral closure -/

section Localization

variable [IsLocalization
  (Algebra.algebraMapSubmonoid (integralClosure (P.integers) F') (P.integers)⁰) F']

/-- Extending any $`\mathcal{O}_P`-basis of the local integral closure $`\mathcal{O}'_P` to the
fraction fields gives an integral basis at {lean}`P`. This is Stichtenoth, Corollary 3.3.5. -/
theorem isIntegralBasis_localizationLocalization {ι : Type*}
    (c : Basis ι (P.integers) (integralClosure (P.integers) F')) :
    P.IsIntegralBasis F' (c.localizationLocalization F (P.integers)⁰ F') := by
  rw [IsIntegralBasis, Basis.localizationLocalization_span F (P.integers)⁰ F']
  ext x
  simp

end Localization

variable [FiniteDimensional F F']

attribute [local instance] isLocalization_integralClosure

/-- The rank of the local integral closure is the degree of the field extension:
$`\operatorname{rank}_{\mathcal{O}_P} \mathcal{O}'_P = [F' : F]`. -/
theorem finrank_integralClosure :
    Module.finrank (P.integers) (integralClosure (P.integers) F') = Module.finrank F F' :=
  (IsLocalizedModule.finrank_eq (P.integers)⁰
    (IsScalarTower.toAlgHom (P.integers) (integralClosure (P.integers) F') F').toLinearMap
    le_rfl).symm.trans (IsFractionRing.finrank_right_eq (P.integers) F F').symm

variable [Algebra.IsSeparable F F']

/-! ### A local integral basis -/

/-- An $`\mathcal{O}_P`-basis of the local integral closure $`\mathcal{O}'_P`, indexed by the degree
$`[F' : F]`. -/
noncomputable def integralClosureFinBasis :
    Basis (Fin (Module.finrank F F')) (P.integers) (integralClosure (P.integers) F') :=
  Module.finBasisOfFinrankEq (P.integers) (integralClosure (P.integers) F')
    (finrank_integralClosure F' P)

/-- *A local integral basis at {lean}`P`* (Stichtenoth, Corollary 3.3.5): extend an
$`\mathcal{O}_P`-basis of the local integral closure $`\mathcal{O}'_P` to the fraction fields. The
resulting {lean}`F`-basis of {lean}`F'` is indexed by $`\operatorname{Fin}([F' : F])`, and its
$`\mathcal{O}_P`-span is exactly $`\mathcal{O}'_P`. -/
noncomputable def localIntegralBasis : Basis (Fin (Module.finrank F F')) F F' :=
  (integralClosureFinBasis F' P).localizationLocalization F (P.integers)⁰ F'

/-- A vector of the local integral basis is the image in {lean}`F'` of the corresponding vector of
the $`\mathcal{O}_P`-basis of $`\mathcal{O}'_P`. -/
@[simp]
theorem localIntegralBasis_apply (i : Fin (Module.finrank F F')) :
    localIntegralBasis F' P i =
      algebraMap (integralClosure (P.integers) F') F' (integralClosureFinBasis F' P i) :=
  Basis.localizationLocalization_apply F (P.integers)⁰ F' (integralClosureFinBasis F' P) i

/-- The coordinates of an integral element in the local integral basis are the images in {lean}`F`
of its coordinates in the $`\mathcal{O}_P`-basis of $`\mathcal{O}'_P`. -/
@[simp]
theorem localIntegralBasis_repr_algebraMap (x : integralClosure (P.integers) F')
    (i : Fin (Module.finrank F F')) :
    (localIntegralBasis F' P).repr (x : F') i =
      algebraMap (P.integers) F ((integralClosureFinBasis F' P).repr x i) := by
  simpa only [localIntegralBasis, Subalgebra.algebraMap_apply] using
    Basis.localizationLocalization_repr_algebraMap F (P.integers)⁰ F'
      (integralClosureFinBasis F' P) x i

/-- *The chosen {name}`localIntegralBasis` is an integral basis at {lean}`P`*: its
$`\mathcal{O}_P`-span is exactly the local integral closure $`\mathcal{O}'_P`. This is the existence
statement of Stichtenoth, Corollary 3.3.5. -/
theorem isIntegralBasis_localIntegralBasis :
    P.IsIntegralBasis F' (localIntegralBasis F' P) :=
  isIntegralBasis_localizationLocalization F' P (integralClosureFinBasis F' P)

/-- *An element of {lean}`F'` is integral over $`\mathcal{O}_P` exactly when all of its coordinates
in the local integral basis lie in $`\mathcal{O}_P`* (Stichtenoth, Corollary 3.3.5). -/
@[simp]
theorem isIntegral_iff_repr_mem {x : F'} :
    IsIntegral (P.integers) x ↔
      ∀ i, (localIntegralBasis F' P).repr x i ∈ P.integers := by
  exact (isIntegralBasis_localIntegralBasis F' P).isIntegral_iff_repr_mem

end Place

end TauCeti

end
