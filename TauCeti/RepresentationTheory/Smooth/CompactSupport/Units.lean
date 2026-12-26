/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension by zero from the units of a topological monoid

Let $`M` be a Hausdorff topological monoid whose units form an open subspace
({name}`IsOpenUnits` of $`M`), for instance a Hausdorff topological field, or more generally a
group with zero with continuous inversion. The group $`M^x` acts by left translation on itself
and by left multiplication on $`M`,
so it acts on the test functions $`C_c^{\infty}(M^x, V)` and $`C_c^{\infty}(M, V)` by
{name}`TauCeti.compactlySupportedRep`, with $`(a \cdot f)(x) = f(a^{-1} x)`. Extension by zero
$`C_c^{\infty}(M^x, V) \to C_c^{\infty}(M, V)` ({forward}`TauCeti.extendByZeroUnits`) intertwines
these two representations; its image consists of the test functions vanishing off $`M^x`. For a
group with zero, these are the test functions vanishing at $`0`.

In Tate's thesis, for a local field $`F`, this is the inclusion
$`C_c^{\infty}(F^\times) \subset S(F)` of the test functions with compact support in $`F^\times`
into the Schwartz–Bruhat space; restricting distributions along it separates an eigendistribution
into its part on $`F^\times` and its part supported at $`0`.

## Main definitions

* {forward}`TauCeti.extendByZeroUnits` applied to $`R`, $`M` and $`V`: extension by zero
  $`C_c^{\infty}(M^x, V) \to C_c^{\infty}(M, V)`, as an intertwining map of the translation
  representations of $`M^x`.

## Main results

* {forward}`TauCeti.extendByZeroUnits_apply_val`,
  {forward}`TauCeti.extendByZeroUnits_apply_of_not_isUnit`: the extension agrees with the function
  on $`M^x` and vanishes off it.
* {forward}`TauCeti.extendByZeroUnits_injective`: extension by zero is injective.
* {forward}`TauCeti.mem_range_extendByZeroUnits_iff`: a test function on $`M` is an extension by
  zero exactly when it vanishes off $`M^x`.
* {forward}`TauCeti.range_extendByZeroUnits`: for a group with zero $`G_0`, the image of extension
  by zero is the kernel of evaluation at $`0`.
* {forward}`TauCeti.dualAnnihilator_range_extendByZeroUnits`: for a group with zero $`G_0`, the
  functionals on $`C_c^{\infty}(G_0, R)` vanishing on $`C_c^{\infty}(G_0^x, R)` are the multiples of
  evaluation at $`0`.

## References

* S. S. Kudla, _Tate's thesis_, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, (3.2).
* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2, Proposition 2, p. 8.
-/

public section

noncomputable section

open Function Set Topology LocallyConstant

namespace TauCeti

variable (R M V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] [Monoid M]
  [TopologicalSpace M] [IsOpenUnits M] [T2Space M]

omit [T2Space M] in
/-- The units of {lean}`M` form an open subset of {lean}`M`. -/
private theorem isOpen_range_unitsVal : IsOpen (range (Units.val : Mˣ → M)) :=
  IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range

/-- The units of {lean}`M`, as a subspace of {lean}`M`, are homeomorphic to $`M^x`. -/
private def unitsHomeomorphRange : Mˣ ≃ₜ range (Units.val : Mˣ → M) :=
  IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.toHomeomorph

/-- Extension by zero from the units, as a linear map: restriction along the homeomorphism of $`M^x`
with the open subspace of units, followed by extension by zero from that subspace. -/
private def extendByZeroUnitsAux : compactlySupported R Mˣ V →ₗ[R] compactlySupported R M V :=
  compactlySupported.extendByZero R V (isOpen_range_unitsVal M) ∘ₗ
    (compactlySupported.congrLeftₗ R V (unitsHomeomorphRange M)).toLinearMap

variable {R M V} in
private theorem extendByZeroUnitsAux_apply_val (f : compactlySupported R Mˣ V) (u : Mˣ) :
    (extendByZeroUnitsAux R M V f : LocallyConstant M V) u = (f : LocallyConstant Mˣ V) u := by
  -- `extendByZero_apply_coe` evaluates at a point of the subspace, here `⟨u, _⟩`.
  refine (compactlySupported.extendByZero_apply_coe (isOpen_range_unitsVal M) _
    ⟨(u : M), mem_range_self u⟩).trans ?_
  simp [unitsHomeomorphRange]

variable {R M V} in
private theorem extendByZeroUnitsAux_apply_of_not_isUnit (f : compactlySupported R Mˣ V) {x : M}
    (hx : ¬IsUnit x) : (extendByZeroUnitsAux R M V f : LocallyConstant M V) x = 0 :=
  compactlySupported.extendByZero_apply_of_notMem _ _ hx

variable [ContinuousMul M]

/-- *Extension by zero from the units*: the test function on {lean}`M` equal to $`f` on $`M^x` and
to $`0` off $`M^x`, as an intertwining map $`C_c^{\infty}(M^x, V) \to C_c^{\infty}(M, V)` of the
translation representations of $`M^x`. -/
def extendByZeroUnits :
    (compactlySupportedRep R Mˣ Mˣ V).IntertwiningMap (compactlySupportedRep R Mˣ M V) where
  toLinearMap := extendByZeroUnitsAux R M V
  isIntertwining' g := LinearMap.ext fun f => compactlySupported.ext fun x => by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      simp [compactlySupportedRep_apply_coe, Units.smul_def, ← Units.val_mul,
        extendByZeroUnitsAux_apply_val]
    · have hx' : ¬IsUnit (g⁻¹ • x) := fun h => hx <| by
        simpa [Units.smul_def] using (g.isUnit).mul h
      simp [extendByZeroUnitsAux_apply_of_not_isUnit, hx, hx']

variable {R M V}

/-- The extension by zero of {lean}`f` agrees with {lean}`f` on $`M^x`. -/
@[simp]
theorem extendByZeroUnits_apply_val (f : compactlySupported R Mˣ V) (u : Mˣ) :
    (extendByZeroUnits R M V f : LocallyConstant M V) u = (f : LocallyConstant Mˣ V) u :=
  extendByZeroUnitsAux_apply_val f u

/-- The extension by zero vanishes off $`M^x`. -/
@[simp]
theorem extendByZeroUnits_apply_of_not_isUnit (f : compactlySupported R Mˣ V) {x : M}
    (hx : ¬IsUnit x) : (extendByZeroUnits R M V f : LocallyConstant M V) x = 0 :=
  extendByZeroUnitsAux_apply_of_not_isUnit f hx

/-- Extension by zero from the units is injective. -/
theorem extendByZeroUnits_injective : Injective (extendByZeroUnits R M V) := fun f g h =>
  compactlySupported.ext fun u => by
    rw [← extendByZeroUnits_apply_val, h, extendByZeroUnits_apply_val]

/-- Extension by zero from $`M^x` has the same image as extension by zero from the open subspace
{lean}`range (Units.val : Mˣ → M)`, since restriction along {lean}`Mˣ ≃ₜ range (Units.val : Mˣ → M)`
is surjective. -/
private theorem range_extendByZeroUnits_eq_range_extendByZero :
    LinearMap.range (extendByZeroUnits R M V).toLinearMap =
      LinearMap.range (compactlySupported.extendByZero R V (isOpen_range_unitsVal M)) :=
  LinearMap.range_comp_of_range_eq_top _ <|
    LinearEquiv.range (compactlySupported.congrLeftₗ R V (unitsHomeomorphRange M))

/-- *The image of extension by zero.* A test function on {lean}`M` is the extension by zero of a
test function on $`M^x` exactly when it vanishes off $`M^x`. -/
theorem mem_range_extendByZeroUnits_iff {f : compactlySupported R M V} :
    f ∈ LinearMap.range (extendByZeroUnits R M V).toLinearMap ↔
      ∀ x : M, ¬IsUnit x → (f : LocallyConstant M V) x = 0 := by
  -- The image is that of extension by zero from the open subspace of units, which is the kernel
  -- of restriction to its closed complement.
  rw [range_extendByZeroUnits_eq_range_extendByZero,
    ← (compactlySupported.exact_extendByZero_restrict (isOpen_range_unitsVal M)).linearMap_ker_eq,
    LinearMap.mem_ker]
  -- A point lies off `range Units.val` exactly when it is not a unit, by definition of `IsUnit`.
  refine ⟨fun hf x hx => ?_, fun hf => compactlySupported.ext fun x => ?_⟩
  · simpa using congr_arg
      (fun g : compactlySupported R ((range (Units.val : Mˣ → M))ᶜ : Set M) V => g.val ⟨x, hx⟩) hf
  · simpa using hf x x.property

/-- *Test functions on a group with zero vanishing at $`0`.* For a group with zero {lean}`G₀`, the
image of extension by zero from $`G_0^x` is the kernel of evaluation at $`0`. -/
theorem range_extendByZeroUnits {G₀ : Type*} [GroupWithZero G₀] [TopologicalSpace G₀]
    [ContinuousMul G₀] [IsOpenUnits G₀] [T2Space G₀] :
    LinearMap.range (extendByZeroUnits R G₀ V).toLinearMap =
      LinearMap.ker (compactlySupported.evalₗ R V (0 : G₀)) := by
  ext f
  rw [mem_range_extendByZeroUnits_iff, LinearMap.mem_ker, compactlySupported.evalₗ_apply]
  exact ⟨fun h => h 0 not_isUnit_zero, fun h x hx => by
    rwa [not_ne_iff.1 (isUnit_iff_ne_zero.not.1 hx)]⟩

/-- *Distributions supported at $`0`.* On a group with zero {lean}`G₀`, the functionals on
$`C_c^{\infty}(G_0, R)` vanishing on every extension by zero from $`G_0^x` are the multiples of
evaluation at $`0`. -/
theorem dualAnnihilator_range_extendByZeroUnits {R : Type*} [CommRing R] {G₀ : Type*}
    [GroupWithZero G₀] [TopologicalSpace G₀] [ContinuousMul G₀] [IsOpenUnits G₀] [T2Space G₀] :
    (LinearMap.range (extendByZeroUnits R G₀ R).toLinearMap).dualAnnihilator =
      R ∙ compactlySupported.evalₗ R R (0 : G₀) := by
  rw [range_extendByZeroUnits, compactlySupported.dualAnnihilator_ker_evalₗ]

end TauCeti
