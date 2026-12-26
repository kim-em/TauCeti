/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Huber.TateGauge.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate gauges on the away localisation $`A_0[1/\pi]`

Let $`A_0` be a commutative ring, $`\pi \in A_0` a nonzerodivisor such that $`A_0` is
$`\pi`-adically separated, and $`A` a localisation of $`A_0` away from $`\pi`. Any radius
$`\alpha \in (0, 1)` produces a norm datum {forward}`TauCeti.Huber.awayTateNormDatum` (for any
topology on $`A` with separately continuous addition and zero-neighbourhood basis $`\pi^n A_0`),
with ring of definition the range of {name}`algebraMap` from $`A_0` to $`A` and pseudo-uniformiser
$`\pi`, and hence an ultrametric {name}`NormedCommRing` structure
{forward}`TauCeti.Huber.awayNormedCommRing` on $`A` whose underlying {name}`CommRing`,
{name}`UniformSpace`, and {name}`TopologicalSpace` structures are definitionally the given
{name}`CommRing` instance on $`A`, {name}`TauCeti.Huber.awayUniformSpace` of $`\pi` and $`A`,
and {name}`TauCeti.Huber.awayTopology` of $`\pi` and $`A`.

When $`A_0` is additionally $`\pi`-adically precomplete,
{forward (full := TauCeti.Huber.awayNormedCommRing)}`awayNormedCommRing` is complete; when $`A` is
nontrivial, it is a normalised normed Tate ring in which $`\pi` is a multiplicative
pseudo-uniformiser of norm $`\alpha`. None of these structures are registered as global instances.

## Main definitions

* {forward}`TauCeti.Huber.awayTateNormDatum`: the {name}`TauCeti.Huber.TateNormDatum` on $`A`
  attached to $`\operatorname{range}(\operatorname{algebraMap}(A_0, A))`, $`\pi`, and
  $`\alpha \in (0, 1)` for any topology on $`A` with separately continuous addition and
  zero-neighbourhood basis $`\pi^n A_0`.
* {forward}`TauCeti.Huber.awayNormedCommRing`: the ultrametric {forward_lean}`NormedCommRing A`
  induced by the $`\pi`-adic Tate gauge of radius $`\alpha \in (0, 1)`.
* {forward}`TauCeti.Huber.awayNormedPseudoUniformizer`: $`\pi` as a multiplicative
  pseudo-uniformiser for {forward (full := TauCeti.Huber.awayNormedCommRing)}`awayNormedCommRing`.

## Main results

* {forward}`TauCeti.Huber.completeSpace_awayNormedCommRing`,
  {forward}`TauCeti.Huber.isUltrametricDist_awayNormedCommRing`,
  {forward}`TauCeti.Huber.normOneClass_awayNormedCommRing`,
  {forward}`TauCeti.Huber.awayNormedPseudoUniformizer_unit`,
  {forward}`TauCeti.Huber.isTate_awayNormedCommRing`: Banach–Tate properties of
  {forward (full := TauCeti.Huber.awayNormedCommRing)}`awayNormedCommRing`.
* {forward}`TauCeti.Huber.norm_le_one_iff_awayNormedCommRing`: the closed unit ball is the image of
  $`A_0`.
* {forward}`TauCeti.Huber.norm_pseudoUniformizer_zpow_mul_awayNormedCommRing`,
  {forward}`TauCeti.Huber.norm_pseudoUniformizer_mul_awayNormedCommRing`,
  {forward}`TauCeti.Huber.norm_pseudoUniformizer_awayNormedCommRing`: scaling and norm of $`\pi`.
-/

public noncomputable section

open Filter Topology
open scoped nonZeroDivisors

namespace TauCeti.Huber

section AwayDatum

variable {A₀ : Type*} [CommRing A₀] {π : A₀} {A : Type*} [CommRing A] [Algebra A₀ A]
  [IsLocalization.Away π A] [TopologicalSpace A]
  (hb : (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A))

section Datum

variable [SeparatelyContinuousAdd A]

/-- The {name}`TateNormDatum` on $`A_0[1/\pi]` given by the ring of definition
{lean}`(algebraMap A₀ A).range`, the pseudo-uniformiser {lean}`π`, and a chosen radius
$`\alpha \in (0, 1)`, for any topology on {lean}`A` with separately continuous addition and
zero-neighbourhood basis $`\pi^n A_0`. -/
def awayTateNormDatum {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : TateNormDatum A where
  ringOfDefinition := (algebraMap A₀ A).range
  isOpen_ringOfDefinition := isOpen_range_algebraMap_of_hasBasis hb
  isBounded_ringOfDefinition := isBounded_range_algebraMap_of_hasBasis hb
  pseudoUniformizer := (IsLocalization.Away.algebraMap_isUnit π).unit
  isTopologicallyNilpotent_pseudoUniformizer :=
    (isPseudoUniformizer_algebraMap_of_hasBasis hb).isTopologicallyNilpotent
  pseudoUniformizer_mem := ⟨π, rfl⟩
  radius := α
  radius_pos := hα₀
  radius_lt_one := hα₁

@[simp] theorem awayTateNormDatum_ringOfDefinition {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (awayTateNormDatum hb hα₀ hα₁).ringOfDefinition = (algebraMap A₀ A).range := (rfl)

@[simp] theorem awayTateNormDatum_pseudoUniformizer {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (awayTateNormDatum hb hα₀ hα₁).pseudoUniformizer =
      (IsLocalization.Away.algebraMap_isUnit π).unit := (rfl)

theorem coe_awayTateNormDatum_pseudoUniformizer {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ((awayTateNormDatum hb hα₀ hα₁).pseudoUniformizer : A) = algebraMap A₀ A π := (rfl)

@[simp] theorem awayTateNormDatum_radius {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (awayTateNormDatum hb hα₀ hα₁).radius = α := (rfl)

end Datum

variable [IsTopologicalRing A]

/-- The closed unit ball of the {lean}`π`-adic Tate gauge on $`A_0[1/\pi]` is the image of
{lean}`A₀`. -/
theorem tateNorm_le_one_iff_awayTateNormDatum {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x : A} :
    tateNorm (awayTateNormDatum hb hα₀ hα₁) x ≤ 1 ↔ x ∈ (algebraMap A₀ A).range := by
  simpa using tateNorm_le_zpow_iff (awayTateNormDatum hb hα₀ hα₁) (x := x) (n := 0)

/-- When {lean}`A₀` is {lean}`π`-adically separated, {lean}`π` is a nonzerodivisor, and {lean}`A` is
nontrivial, the element {lean}`π` has norm {lean}`α` in the {lean}`π`-adic Tate gauge of radius
{lean}`α`. -/
theorem tateNorm_pseudoUniformizer_awayTateNormDatum (hπ : π ∈ A₀⁰)
    [IsHausdorff (Ideal.span {π}) A₀] [Nontrivial A] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    tateNorm (awayTateNormDatum hb hα₀ hα₁) (algebraMap A₀ A π) = α := by
  have : T2Space A := t2Space_of_hasBasis hb hπ
  simpa [coe_awayTateNormDatum_pseudoUniformizer] using
    tateNorm_pseudoUniformizer_mul (awayTateNormDatum hb hα₀ hα₁) 1

end AwayDatum

section AwayNormedCommRing

variable {A₀ : Type*} [CommRing A₀] (π : A₀) (A : Type*) [CommRing A] [Algebra A₀ A]
  [IsLocalization.Away π A] (hπ : π ∈ A₀⁰) [IsHausdorff (Ideal.span {π}) A₀]

/-- The ultrametric {name}`NormedCommRing` structure on $`A_0[1/\pi]` induced by the {lean}`π`-adic
Tate gauge of radius $`\alpha \in (0, 1)`.

Its underlying {name}`CommRing`, {name}`UniformSpace`, and {name}`TopologicalSpace` structures are
definitionally {lean}`‹CommRing A›`, {lean}`awayUniformSpace π A`, and {lean}`awayTopology π A`,
independent of {lean}`α`. It is not registered as a global instance. -/
abbrev awayNormedCommRing {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : NormedCommRing A :=
  letI : UniformSpace A := awayUniformSpace π A
  haveI : IsTopologicalRing A := isTopologicalRing_awayTopology (π := π)
  haveI : IsUniformAddGroup A := isUniformAddGroup_awayUniformSpace (π := π) (A := A)
  haveI : T2Space A :=
    t2Space_of_hasBasis (hasBasis_nhds_zero_awayTopology (π := π) (A := A)) hπ
  tateNormedCommRing
    (awayTateNormDatum (hasBasis_nhds_zero_awayTopology (π := π) (A := A)) hα₀ hα₁)

variable {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)

theorem commRing_awayNormedCommRing :
    (awayNormedCommRing π A hπ hα₀ hα₁).toCommRing = (inferInstance : CommRing A) := (rfl)

theorem uniformSpace_awayNormedCommRing :
    (awayNormedCommRing π A hπ hα₀ hα₁).toUniformSpace = awayUniformSpace π A := (rfl)

theorem topologicalSpace_awayNormedCommRing :
    (awayNormedCommRing π A hπ hα₀ hα₁).toUniformSpace.toTopologicalSpace =
      awayTopology π A := (rfl)

/-- The sets $`\pi^n A_0` form a neighbourhood basis of zero for {name}`awayNormedCommRing`. -/
theorem hasBasis_nhds_zero_awayNormedCommRing :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (awayNhd π A n : Set A) :=
  hasBasis_nhds_zero_awayTopology (π := π) (A := A)

/-- The norm of {name}`awayNormedCommRing` agrees with the {lean}`π`-adic Tate gauge
{name}`tateNorm`. -/
theorem norm_awayNormedCommRing (x : A) :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖x‖ = tateNorm
      (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁) x := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact norm_tateNormedCommRing
    (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁) x

/-- $`A_0[1/\pi]` is complete for the {lean}`π`-adic Tate gauge of any radius $`\alpha \in (0, 1)`
when {lean}`A₀` is {lean}`π`-adically precomplete. -/
theorem completeSpace_awayNormedCommRing [IsPrecomplete (Ideal.span {π}) A₀] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    CompleteSpace A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact completeSpace_of_hasBasis (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hπ

/-- The {lean}`π`-adic Tate gauge on $`A_0[1/\pi]` is ultrametric. -/
theorem isUltrametricDist_awayNormedCommRing :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    IsUltrametricDist A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact isUltrametricDist_tateNormedCommRing
    (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁)

/-- $`\|1\| = 1` for the {lean}`π`-adic Tate gauge on a nontrivial localisation $`A_0[1/\pi]`. -/
theorem normOneClass_awayNormedCommRing [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    NormOneClass A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact normOneClass_tateNormedCommRing
    (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁)

/-- The chosen pseudo-uniformiser {lean}`π` as a multiplicative pseudo-uniformiser for the
{lean}`π`-adic Tate gauge on $`A_0[1/\pi]`. -/
noncomputable def awayNormedPseudoUniformizer [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    NormedRing.PseudoUniformizer A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact tateNormedPseudoUniformizer
    (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁)

/-- The multiplicative pseudo-uniformiser {name}`awayNormedPseudoUniformizer` has underlying unit
given by the image of {lean}`π`. -/
@[simp]
theorem awayNormedPseudoUniformizer_unit [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    (awayNormedPseudoUniformizer π A hπ hα₀ hα₁).unit =
      (IsLocalization.Away.algebraMap_isUnit π).unit := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [awayNormedPseudoUniformizer, tateNormedPseudoUniformizer_unit]
  exact awayTateNormDatum_pseudoUniformizer
    (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁

/-- A nontrivial localisation $`A_0[1/\pi]` with the {lean}`π`-adic Tate gauge is a normed Tate
ring. -/
theorem isTate_awayNormedCommRing [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    NormedRing.IsTate A := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  exact ⟨⟨awayNormedPseudoUniformizer π A hπ hα₀ hα₁⟩⟩

/-- The closed unit ball of {name}`awayNormedCommRing` is the image of {lean}`A₀`. -/
theorem norm_le_one_iff_awayNormedCommRing {x : A} :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖x‖ ≤ 1 ↔ x ∈ (algebraMap A₀ A).range := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [norm_awayNormedCommRing]
  exact tateNorm_le_one_iff_awayTateNormDatum
    (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁

/-- Multiplication by $`\pi^k` ($`k \in \mathbb{Z}`) scales the norm of {name}`awayNormedCommRing`
by $`\alpha^k`, i.e., $`\|\pi^k \cdot x\| = \alpha^k \cdot \|x\|`. -/
theorem norm_pseudoUniformizer_zpow_mul_awayNormedCommRing (k : ℤ) (x : A) :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖(((IsLocalization.Away.algebraMap_isUnit π).unit ^ k : Aˣ) : A) * x‖ = α ^ k * ‖x‖ := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [norm_awayNormedCommRing, norm_awayNormedCommRing]
  simpa only [awayTateNormDatum_pseudoUniformizer, awayTateNormDatum_radius] using
    tateNorm_zpow_mul
      (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁) k x

/-- Multiplication by {lean}`π` scales the norm of {name}`awayNormedCommRing` by {lean}`α`. -/
theorem norm_pseudoUniformizer_mul_awayNormedCommRing (x : A) :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖algebraMap A₀ A π * x‖ = α * ‖x‖ := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [norm_awayNormedCommRing, norm_awayNormedCommRing]
  simpa only [coe_awayTateNormDatum_pseudoUniformizer, awayTateNormDatum_radius] using
    tateNorm_pseudoUniformizer_mul
      (awayTateNormDatum (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hα₀ hα₁) x

/-- On a nontrivial localisation $`A_0[1/\pi]`, the pseudo-uniformiser {lean}`π` has norm {lean}`α`
in {name}`awayNormedCommRing`. -/
theorem norm_pseudoUniformizer_awayNormedCommRing [Nontrivial A] :
    letI := awayNormedCommRing π A hπ hα₀ hα₁
    ‖algebraMap A₀ A π‖ = α := by
  let := awayNormedCommRing π A hπ hα₀ hα₁
  rw [norm_awayNormedCommRing]
  exact tateNorm_pseudoUniformizer_awayTateNormDatum
    (hasBasis_nhds_zero_awayNormedCommRing π A hπ hα₀ hα₁) hπ hα₀ hα₁

end AwayNormedCommRing

end TauCeti.Huber
