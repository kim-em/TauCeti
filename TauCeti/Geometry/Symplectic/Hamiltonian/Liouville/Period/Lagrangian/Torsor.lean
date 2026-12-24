/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Section
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Restrict
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# The torsor cocycle and the Lagrangian class of a regular Lagrangian torus fibration

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M` and let $`\pi : M \to B` be a
regular Lagrangian torus fibration
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`) with period lattice
$`\Lambda_b \subseteq T^*_b B`. The cotangent space $`T^*_b B` acts transitively on the fibre over
$`b`, with stabilizer $`\Lambda_b`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAction)}`IsLagrangianTorusFibration.fiberAction`),
so the fibre is a torsor over $`T^*_b B / \Lambda_b`. This file builds Duistermaat's Lagrangian
class of $`\pi` from local Lagrangian sections, with no global section of $`\pi`, and proves that it
is the obstruction to a global Lagrangian section, hence to $`\pi` being symplectomorphic over $`B`
to its model $`T\cdot B/\Lambda`.

* *Differences in a fibre.* Two points $`x'`, $`x` of the fibre over $`b` have the difference
  $`x' -_{v} x \in T^*_b B / \Lambda_b`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberVSub)}`IsLagrangianTorusFibration.fiberVSub`):
  the class of the covectors $`\xi` with $`x' = (-\xi) \cdot x`. The sign matches the section map
  $`\Phi_s(\xi) = (-\xi) \cdot s(b)` of a section $`s`. With these differences the fibre is an
  {name}`AddTorsor` over $`T^*_b B / \Lambda_b`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberAddTorsor)}`IsLagrangianTorusFibration.fiberAddTorsor`),
  so Mathlib's torsor laws apply to them.
* *Local Lagrangian sections differ by local closed one-forms.* If $`s` and $`s'` are smooth
  sections of $`\pi` over an open set $`V` which pull $`\sigma` back to zero there, the differences
  $`s'(y) -_{v} s(y)` form a section over $`V` of the sheaf $`Z^1/\Lambda` of closed one-forms
  modulo the period lattice ({name}`TauCeti.closedFormModPresheaf`)
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberVSub_mem_closedFormModSections)}`IsLagrangianTorusFibration.fiberVSub_mem_closedFormModSections`).
  Over $`V`, $`s` is a global section of the restriction of $`\pi`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.restrictPreimage)}`IsLagrangianTorusFibration.restrictPreimage`),
  relative to which $`s'` is locally $`s` moved by a one-form $`a` with
  $`da = s^* \sigma - s'^* \sigma = 0`; a cutoff turns $`a` into a one-form on $`B`
  ({name}`TauCeti.SmoothForm.exists_eventually_mpullback_subtype_val_eq`). Such sections exist over
  a neighbourhood of every point of $`B`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero)}`IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero`).
* *The torsor cocycle.* For local Lagrangian sections $`s_i` over the members $`U_i` of an open
  cover of $`B`, the differences $`t_{ij} = s_j -_{v} s_i` on $`U i \cap U j`, so that
  $`s_j = s_i + t_{ij}` in Duistermaat's notation, form a Čech one-cocycle with values in
  $`Z^1/\Lambda`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.torsorCocycle)}`IsLagrangianTorusFibration.torsorCocycle`).
  Its class in the Čech cohomology of the cover represents the Lagrangian class of $`\pi`. It does
  not depend on the local Lagrangian sections
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.toHomology_torsorCocycle_eq)}`IsLagrangianTorusFibration.toHomology_torsorCocycle_eq`),
  and when $`\pi` has a smooth section $`s_0` and $`s i = \Phi_{s_0} \circ \alpha i` for local
  primitives $`\alpha i` of $`s_0^* \sigma`, it is the primitive cocycle $`[\alpha j - \alpha i]` of
  $`s_0^* \sigma` ({name}`TauCeti.primitiveCocycle`)
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.torsorCocycle_sectionMapGraph_eq_primitiveCocycle)}`IsLagrangianTorusFibration.torsorCocycle_sectionMapGraph_eq_primitiveCocycle`).
* *The obstruction.* $`\pi` has a smooth Lagrangian section exactly when the torsor cochain is a
  coboundary
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain`),
  that is, when the class of the torsor cocycle vanishes
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero`):
  a coboundary $`t = \delta\beta` glues the points at difference $`-\beta_i` from $`s_i`, which are
  smooth and Lagrangian since near every point $`\beta_i` is the class of a closed one-form.
  Equivalently, the class vanishes exactly when $`\pi` is symplectomorphic over $`B` to the period
  torus bundle $`T\cdot B/\Lambda`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero)}`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero`).
* *Sections with a prescribed pullback.* More generally, for a two-form $`\eta` with local
  primitives $`\alpha i` on the $`U_i`, $`\pi` has a smooth section $`s'` with $`s'^* \sigma = \eta`
  exactly when the torsor cochain minus the primitive cochain $`[\alpha j - \alpha i]` is a
  coboundary $`\delta\beta`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_mpullback_eq_iff_exists_d₀₁_eq_torsorCochain_sub_primitiveCochain)}`exists_mpullback_eq_iff_exists_d₀₁_eq_torsorCochain_sub_primitiveCochain`,
  in the namespace
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration)}`IsLagrangianTorusFibration`):
  the points at difference $`-\beta_i - [\alpha_i]` from $`s_i` glue, and near every point they are
  $`s_i` moved by a one-form with differential $`-\eta`, so they pull $`\sigma` back to $`\eta` by
  the pullback formula $`(\Phi_s \circ a)^* \sigma = s^* \sigma - da`. The Lagrangian sections are
  the case $`\eta = 0`, $`\alpha i = 0`.
* *The primitive cocycle of a section.* When $`\pi` has a smooth section $`s_0`, these results
  specialize, through the sections $`\Phi_{s_0} \circ \alpha i`, to the primitive cocycle of
  $`s_0^* \sigma`: on a given cover its class does not depend on $`s_0`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.toHomology_primitiveCocycle_eq_of_section)}`IsLagrangianTorusFibration.toHomology_primitiveCocycle_eq_of_section`),
  and it vanishes exactly when $`\pi` has a smooth Lagrangian section
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero`),
  equivalently when $`\pi` is symplectomorphic over $`B` to $`T\cdot B/\Lambda`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero)}`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero`).
  Since $`Z^1/\Lambda` is a sheaf, the same holds for the class $`[s_0^* \sigma]_\Lambda` of
  $`s_0^* \sigma` in the Čech cohomology $`H^1(B; Z^1/\Lambda)` of $`B`, which does not depend on a
  cover ({name}`TauCeti.primitiveCechClass`;
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_isLagrangianMap_iff_primitiveCechClass_eq_zero)}`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_primitiveCechClass_eq_zero`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.exists_periodTorusBundle_iff_primitiveCechClass_eq_zero)}`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_primitiveCechClass_eq_zero`).

The torsor class is taken in the Čech cohomology of a fixed cover. Its common image in the Čech
cohomology $`H^1(B; Z^1/\Lambda)` of $`B`, independent of the cover, is
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass")}`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.lagrangianClass`
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass`.
The relation with the Chern class through the connecting map
$`H^1(B; Z^1/\Lambda) \to H^2(B; \Lambda)` is in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.ChernClass`;
it uses that two smooth local sections, Lagrangian or not, differ by a section of the sheaf
$`\Omega^1/\Lambda` of smooth sections of $`T\cdot B/\Lambda`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.fiberVSub_mem_formModSections)}`IsLagrangianTorusFibration.fiberVSub_mem_formModSections`).

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Lagrangian class as the obstruction to a Lagrangian section).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3 (the torsor cocycle of local
  Lagrangian sections).
* R. Sjamaar, _Hans Duistermaat's contributions to Poisson geometry_, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open Bundle (TotalSpace)
open CategoryTheory Opposite TopologicalSpace Function Set Filter
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### The difference of two points of a fibre -/

section FiberVSub

variable {b : B}

/-- *The difference of two points of a fibre.* For points {lean}`x'` and {lean}`x` of the fibre of
{lean}`π` over {lean}`b`, the class $`x' -_{v} x` modulo the period lattice $`\Lambda_b` of the
covectors $`\xi` at {lean}`b` with $`x' = (-\xi) \cdot x`, for the action of $`T^*_b B` on the
fibre: the negative of the class sent to {lean}`x'` by the identification
$`T^*_b B / \Lambda_b \simeq_{t} \pi^{-1}(b)`, $`[\alpha] \mapsto \alpha \cdot x`
({name}`IsLagrangianTorusFibration.quotientPeriodLatticeHomeomorph`). With this sign, {lean}`x'` is
the image of $`\xi` under the section map $`\Phi_s` of a section $`s` through {lean}`x`. -/
def fiberVSub (b : B) (x' x : π ⁻¹' {b}) :
    (TangentSpace J b →L[ℝ] ℝ) ⧸ h.periodLatticeFamily hσc b :=
  -(h.quotientPeriodLatticeHomeomorph hσc b x).symm x'

/-- *The fibre over {lean}`b` as a torsor over $`T^*_b B / \Lambda_b`.* The class $`[\xi]` moves a
point $`x` to $`(-\xi) \cdot x`, the image of $`-[\xi]` under the identification
$`T^*_b B / \Lambda_b \simeq_{t} \pi^{-1}(b)`, $`[\alpha] \mapsto \alpha \cdot x`
({name}`IsLagrangianTorusFibration.quotientPeriodLatticeHomeomorph`), and the difference of two
points is {name}`fiberVSub`. The fibre is nonempty since it is connected. Like
{name}`fiberAddAction`, this depends on the hypotheses on {lean}`σ` and {lean}`π`, so it is not an
instance; it makes Mathlib's torsor API available for the differences of points of a fibre. -/
abbrev fiberAddTorsor (b : B) :
    AddTorsor ((TangentSpace J b →L[ℝ] ℝ) ⧸ h.periodLatticeFamily hσc b) (π ⁻¹' {b}) where
  vadd q x := h.quotientPeriodLatticeHomeomorph hσc b x (-q)
  zero_vadd x := by
    -- In `(F →L[ℝ] ℝ) ⧸ Λ_b`, the type of the identification with the fibre.
    change h.quotientPeriodLatticeHomeomorph hσc b x
      (-((0 : F →L[ℝ] ℝ) : (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b)) = x
    rw [← QuotientAddGroup.mk_neg, quotientPeriodLatticeHomeomorph_mk, neg_zero, fiberAction_zero]
  add_vadd q q' x := by
    -- The same statement in `(F →L[ℝ] ℝ) ⧸ Λ_b`, the type of the identification with the fibre.
    have key (ξ ξ' : F →L[ℝ] ℝ) : h.quotientPeriodLatticeHomeomorph hσc b x
          (-((ξ : (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b) + ξ')) =
        h.quotientPeriodLatticeHomeomorph hσc b
          (h.quotientPeriodLatticeHomeomorph hσc b x (-(ξ' : (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b)))
          (-(ξ : (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b)) := by
      simp only [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_neg,
        quotientPeriodLatticeHomeomorph_mk, neg_add, fiberAction_add]
    induction q using QuotientAddGroup.induction_on with | H ξ => ?_
    induction q' using QuotientAddGroup.induction_on with | H ξ' => ?_
    exact key ξ ξ'
  vsub := h.fiberVSub hσc b
  nonempty := (h.isConnected_preimage_singleton b).nonempty.to_subtype
  vsub_vadd' x' x := by
    -- Unfold this structure's own `vadd` field and `vsub := fiberVSub` by definition, with
    -- `Φ_x := quotientPeriodLatticeHomeomorph … x`: the goal is `Φ_x (-(-Φ_x⁻¹ x')) = x'`.
    change h.quotientPeriodLatticeHomeomorph hσc b x
      (-(-(h.quotientPeriodLatticeHomeomorph hσc b x).symm x')) = x'
    rw [neg_neg, Homeomorph.apply_symm_apply]
  vadd_vsub' q x := by
    -- Unfold this structure's own `vadd` field and `vsub := fiberVSub` by definition, with
    -- `Φ_x := quotientPeriodLatticeHomeomorph … x`: the goal is `-Φ_x⁻¹ (Φ_x (-q)) = q`.
    change -(h.quotientPeriodLatticeHomeomorph hσc b x).symm
      (h.quotientPeriodLatticeHomeomorph hσc b x (-q)) = q
    exact (congrArg Neg.neg ((h.quotientPeriodLatticeHomeomorph hσc b x).symm_apply_apply _)).trans
      (neg_neg q)

/-- For {name}`fiberAddTorsor`, the class $`[\xi]` moves a point {lean}`x` of the fibre to
$`(-\xi) \cdot x`. -/
@[simp]
theorem fiberAddTorsor_vadd_mk (ξ : TangentSpace J b →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    (letI := h.fiberAddTorsor hσc b;
      (QuotientAddGroup.mk ξ : (TangentSpace J b →L[ℝ] ℝ) ⧸ h.periodLatticeFamily hσc b) +ᵥ x) =
      h.fiberAction hσc b (-ξ) x := by
  -- The same statement in `(F →L[ℝ] ℝ) ⧸ Λ_b`, the type of the identification with the fibre.
  have key (η : F →L[ℝ] ℝ) : h.quotientPeriodLatticeHomeomorph hσc b x
      (-(η : (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b)) = h.fiberAction hσc b (-η) x := by
    rw [← QuotientAddGroup.mk_neg, quotientPeriodLatticeHomeomorph_mk]
  exact key ξ

/-- The difference of two points for {name}`fiberAddTorsor` is {name}`fiberVSub`. -/
@[simp]
theorem fiberAddTorsor_vsub (x' x : π ⁻¹' {b}) :
    (letI := h.fiberAddTorsor hσc b; x' -ᵥ x) = h.fiberVSub hσc b x' x :=
  rfl

/-- *Chasles's relation for fibre differences*: $`(x'' -_{v} x') + (x' -_{v} x) = x'' -_{v} x`. -/
@[simp]
theorem fiberVSub_add_fiberVSub_cancel (x'' x' x : π ⁻¹' {b}) :
    h.fiberVSub hσc b x'' x' + h.fiberVSub hσc b x' x = h.fiberVSub hσc b x'' x := by
  let _ := h.fiberAddTorsor hσc b
  simp only [← fiberAddTorsor_vsub]
  exact vsub_add_vsub_cancel x'' x' x

/-- Differences of fibre differences can be regrouped:
$`(x_1 -_{v} x_2) - (x_3 -_{v} x_4) = (x_1 -_{v} x_3) - (x_2 -_{v} x_4)`. -/
theorem fiberVSub_sub_fiberVSub_comm (x₁ x₂ x₃ x₄ : π ⁻¹' {b}) :
    h.fiberVSub hσc b x₁ x₂ - h.fiberVSub hσc b x₃ x₄ =
      h.fiberVSub hσc b x₁ x₃ - h.fiberVSub hσc b x₂ x₄ := by
  let _ := h.fiberAddTorsor hσc b
  simp only [← fiberAddTorsor_vsub]
  exact vsub_sub_vsub_comm x₁ x₂ x₃ x₄

/-- *The characterization of the difference*: $`x' -_{v} x` is the class of {lean}`ξ` exactly when
$`x' = (-\xi) \cdot x`. -/
theorem fiberVSub_eq_mk_iff {x' x : π ⁻¹' {b}} {ξ : TangentSpace J b →L[ℝ] ℝ} :
    h.fiberVSub hσc b x' x = QuotientAddGroup.mk ξ ↔ h.fiberAction hσc b (-ξ) x = x' := by
  -- The same statement in `(F →L[ℝ] ℝ) ⧸ Λ_b`, the type of the identification with the fibre.
  have key (η : F →L[ℝ] ℝ) : -(h.quotientPeriodLatticeHomeomorph hσc b x).symm x' =
        (QuotientAddGroup.mk η : (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b) ↔
      h.fiberAction hσc b (-η) x = x' := by
    rw [neg_eq_iff_eq_neg, ← QuotientAddGroup.mk_neg, Homeomorph.symm_apply_eq,
      quotientPeriodLatticeHomeomorph_mk, eq_comm]
  -- `T*_b B` is `F →L[ℝ] ℝ`, and `Λ_b` is the period lattice, by definition.
  exact key ξ

/-- The difference of $`(-\xi) \cdot x` and {lean}`x` is the class of {lean}`ξ`. -/
@[simp]
theorem fiberVSub_fiberAction_neg (ξ : TangentSpace J b →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    h.fiberVSub hσc b (h.fiberAction hσc b (-ξ) x) x = QuotientAddGroup.mk ξ :=
  (h.fiberVSub_eq_mk_iff hσc).2 rfl

/-- Any representative $`\xi` of $`x' -_{v} x` moves {lean}`x` to $`x' = (-\xi) \cdot x`. -/
@[simp]
theorem fiberAction_neg_out_fiberVSub (x' x : π ⁻¹' {b}) :
    h.fiberAction hσc b (-(h.fiberVSub hσc b x' x).out) x = x' :=
  (h.fiberVSub_eq_mk_iff hσc).1 (QuotientAddGroup.out_eq' _).symm

/-- *Moving a section by a one-form moves it by the values of the form*: the difference of
$`\Phi_s(\alpha_b)` and $`s(b)` is the class of $`\alpha_b`. -/
@[simp]
theorem fiberVSub_sectionMapGraph {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (α : SmoothForm J B ℝ 1) (b : B) :
    h.fiberVSub hσc b ⟨h.sectionMapGraph hσc hs₀ α b, h.proj_sectionMapGraph hσc hs₀ α b⟩
        ⟨s₀ b, hs₀ b⟩ =
      QuotientAddGroup.mk (SmoothForm.degreeOneEquiv α b) :=
  (h.fiberVSub_eq_mk_iff hσc).2 (Subtype.ext
    ((h.sectionMapGraph_apply hσc hs₀ α b).trans (h.sectionMap_mk hσc hs₀ b _)).symm)

end FiberVSub

/-! ### Sections over an open subset of the base -/

section Local

variable [BoundarylessManifold J B] {V : Opens B} {s : B → M}

omit [FiniteDimensional ℝ F] [T2Space B] [BoundarylessManifold J B] in
/-- The zero form on {lean}`V` has at $`y \in V` the value at {lean}`y` of the zero form on
{lean}`B`: it is the restriction of the zero form to {lean}`V`. -/
private theorem val_zero_opens {k : ℕ} (y : V) :
    (0 : SmoothForm J V ℝ k).val y = (0 : SmoothForm J B ℝ k).val y := by
  rw [← map_zero (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal),
    SmoothForm.coe_mpullback_subtype_val_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B] in
/-- The restricted section pulls the restriction of {lean}`σ` back as {lean}`s` pulls back
{lean}`σ`. -/
private theorem eval₂_mfderiv_restrictSection (hs : ∀ b ∈ V, π (s b) = b) (b : V)
    (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
          contMDiff_subtypeVal σ) (h.restrictSection hs b)
        (mfderiv J I (h.restrictSection hs) b v) (mfderiv J I (h.restrictSection hs) b w) =
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) := by
  have hcomp : Subtype.val ∘ h.restrictSection hs = s ∘ Subtype.val :=
    funext fun b ↦ h.coe_restrictSection hs b
  rw [SmoothTwoForm.eval₂_mpullback_subtype_val,
    Manifold.mfderiv_apply_of_subtype_val_comp_eq hcomp,
    Manifold.mfderiv_apply_of_subtype_val_comp_eq hcomp, coe_restrictSection]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space B] [BoundarylessManifold J B] in
/-- If {lean}`s` pulls {lean}`σ` back to zero on {lean}`V`, the restricted section pulls the
restriction of {lean}`σ` back to zero. -/
private theorem mpullback_restrictSection_apply_eq_zero (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b)
    (hL : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0) (b : V) :
    (SmoothForm.mpullback (h.restrictSection hs) (h.contMDiff_restrictSection hsm hs)
      (SmoothForm.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
        contMDiff_subtypeVal σ)).val b = 0 := by
  refine SmoothBundleForm.apply_eq_of_eval₂_eq (ψ := 0) fun v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, h.eval₂_mfderiv_restrictSection hs]
  exact (hL b b.property v w).trans (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space B] [BoundarylessManifold J B] in
/-- If {lean}`s` pulls {lean}`σ` back to zero on {lean}`V`, then at a point {lean}`b` of {lean}`V`
the form $`s_V^* \sigma - d\gamma_V`, for the restricted section $`s_V` and the restriction
$`\gamma_V` of a one-form {lean}`γ` on {lean}`B`, evaluates as $`-d\gamma`. -/
private theorem eval₂_mpullback_restrictSection_sub_mextDerivₗ (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b)
    (hL : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0)
    (γ : SmoothForm J B ℝ 1) {b : B} (hb : b ∈ V) (v w : TangentSpace J b) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback (h.restrictSection hs) (h.contMDiff_restrictSection hsm hs)
          (SmoothForm.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
            contMDiff_subtypeVal σ) -
          mextDerivₗ J 1 (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ))
        ⟨b, hb⟩ v w =
      -SmoothBundleForm.eval₂ (mextDerivₗ J 1 γ) b v w := by
  -- The tangent vectors at `⟨b, hb⟩` of `V` are those at `b` of `B`, so the evaluations are
  -- composed as terms rather than rewritten.
  have hP := congrArg (fun φ ↦ φ ![v, w])
    (h.mpullback_restrictSection_apply_eq_zero hsm hs hL ⟨b, hb⟩)
  have hD := (congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ (⟨b, hb⟩ : V) v w)
    (SmoothForm.mextDerivₗ_mpullback (Subtype.val : V → B) contMDiff_subtypeVal 1 γ)).trans
    (SmoothTwoForm.eval₂_mpullback_subtype_val (σ := mextDerivₗ J 1 γ) ⟨b, hb⟩ v w)
  refine (SmoothBundleForm.eval₂_sub _ _ _ _ _).trans ?_
  refine (congrArg (· - _) ((SmoothBundleForm.eval₂_apply _ _ _ _).trans hP)).trans ?_
  refine (congrArg (_ - ·) hD).trans ?_
  exact zero_sub _

include hσc

/-- *Two local sections differ by a local one-form.* If {lean}`s` and {lean}`s'` are smooth sections
of {lean}`π` over an open set {lean}`V`, then near every point {lean}`b` of {lean}`V` the
differences $`s'(y) -_{v} s(y)` are the classes of the values of a smooth one-form $`\gamma` on
{lean}`B`, whose differential there is $`s^* \sigma - s'^* \sigma`, read on {lean}`V`. -/
private theorem exists_eventually_mextDerivₗ_eq_and_fiberVSub_eq_mk {s' : B → M}
    (hsm : ContMDiffOn J I ∞ s V) (hs : ∀ b ∈ V, π (s b) = b) (hs'm : ContMDiffOn J I ∞ s' V)
    (hs' : ∀ b ∈ V, π (s' b) = b) {b : B} (hb : b ∈ V) :
    ∃ γ : SmoothForm J B ℝ 1, ∀ᶠ y : V in 𝓝 ⟨b, hb⟩,
      (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal
          (mextDerivₗ J 1 γ)).val y =
        (SmoothForm.mpullback (h.restrictSection hs) (h.contMDiff_restrictSection hsm hs)
          (SmoothForm.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
            contMDiff_subtypeVal σ)).val y -
        (SmoothForm.mpullback (h.restrictSection hs') (h.contMDiff_restrictSection hs'm hs')
          (SmoothForm.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
            contMDiff_subtypeVal σ)).val y ∧
      h.fiberVSub hσc y ⟨s' y, hs' y y.property⟩ ⟨s y, hs y y.property⟩ =
        QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y) := by
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
    contMDiff_subtypeVal
  -- Over `V`, `s'` is `s` moved by a one-form `a` on `V` with `da = s^* σ - s'^* σ` near `b`.
  obtain ⟨a, ha⟩ := h'.exists_eventually_sectionMapGraph_eq hσc' (h.proj_restrictSection hs)
    (h.contMDiff_restrictSection hsm hs) (h.contMDiff_restrictSection hs'm hs')
    (h.proj_restrictSection hs') ⟨b, hb⟩
  -- Near `b`, `a` is the restriction of a one-form `γ` on `B`.
  obtain ⟨γ, hγ⟩ := SmoothForm.exists_eventually_mpullback_subtype_val_eq a ⟨b, hb⟩
  refine ⟨γ, ?_⟩
  filter_upwards [ha, eventually_eventually_nhds.2 hγ, hγ] with y hy hyγ hyγ'
  refine ⟨?_, ?_⟩
  · -- `dγ = da = s^* σ - s'^* σ` at `y`.
    rw [← SmoothForm.mextDerivₗ_mpullback, mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq hyγ,
      ← mextDerivₗ_apply, hy.2]
  · -- The values of `γ` and `a` at `y` are the same covector.
    have hγa : SmoothForm.degreeOneEquiv γ (y : B) = SmoothForm.degreeOneEquiv a y :=
      ((SmoothForm.degreeOneEquiv_mpullback contMDiff_subtypeVal γ y).trans
        (SmoothForm.degreeOneEquiv γ y).comp_mfderiv_subtype_val).symm.trans
        (SmoothForm.degreeOneEquiv_apply_inj.2 hyγ')
    -- Over `V`, `s' y` is `(-a_y) • s y`; `coe_restrictSection` reads the restricted sections
    -- as `s` and `s'`.
    have hy1 : (h.fiberAction hσc y (-SmoothForm.degreeOneEquiv a y) ⟨s y, hs y y.property⟩ :
        M) = s' y :=
      (congrArg (fun x ↦ (h.fiberAction hσc y (-SmoothForm.degreeOneEquiv a y) x : M))
        (Subtype.ext (h.coe_restrictSection hs y))).symm.trans <|
      (h.coe_fiberAction_restrictPreimage hσc V y _ _).symm.trans <|
        (congrArg Subtype.val ((h'.sectionMap_mk hσc' (h.proj_restrictSection hs) y _).symm.trans
          ((h'.sectionMapGraph_apply hσc' (h.proj_restrictSection hs) a y).symm.trans
            hy.1))).trans (h.coe_restrictSection hs' y)
    refine (h.fiberVSub_eq_mk_iff hσc).2 (Subtype.ext ?_)
    rw [hγa]
    exact hy1

/-- *Two local sections differ by a local one-form.* If {lean}`s` and {lean}`s'` are smooth sections
of {lean}`π` over an open set {lean}`V`, then near every point {lean}`b` of {lean}`V` the
differences $`s'(y) -_{v} s(y)` are the classes of the values of a smooth one-form on {lean}`B`. -/
private theorem exists_eventually_fiberVSub_eq_mk_of_contMDiffOn {s' : B → M}
    (hsm : ContMDiffOn J I ∞ s V) (hs : ∀ b ∈ V, π (s b) = b) (hs'm : ContMDiffOn J I ∞ s' V)
    (hs' : ∀ b ∈ V, π (s' b) = b) {b : B} (hb : b ∈ V) :
    ∃ γ : SmoothForm J B ℝ 1, ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ V,
      h.fiberVSub hσc y ⟨s' y, hs' y hy⟩ ⟨s y, hs y hy⟩ =
        QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y) := by
  obtain ⟨γ, hev⟩ := h.exists_eventually_mextDerivₗ_eq_and_fiberVSub_eq_mk hσc hsm hs hs'm hs' hb
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  exact ⟨γ, hev.mono fun y hy hyV ↦ (hy ⟨y, hyV⟩ rfl).2⟩

/-- *Two local Lagrangian sections differ by a local closed one-form.* If {lean}`s` and {lean}`s'`
are smooth sections of {lean}`π` over an open set {lean}`V` pulling {lean}`σ` back to zero there,
then near every point {lean}`b` of {lean}`V` the differences $`s'(y) -_{v} s(y)` are the classes of
the values of a smooth one-form $`\gamma` on {lean}`B` which is closed near {lean}`b`. -/
private theorem exists_eventually_fiberVSub_eq_mk {s' : B → M} (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b)
    (hL : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0)
    (hs'm : ContMDiffOn J I ∞ s' V) (hs' : ∀ b ∈ V, π (s' b) = b)
    (hL' : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' b) (mfderiv J I s' b v) (mfderiv J I s' b w) = 0)
    {b : B} (hb : b ∈ V) :
    ∃ γ : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 b, (mextDerivₗ J 1 γ).val y = 0) ∧
      ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ V, h.fiberVSub hσc y ⟨s' y, hs' y hy⟩ ⟨s y, hs y hy⟩ =
        QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y) := by
  obtain ⟨γ, hev⟩ := h.exists_eventually_mextDerivₗ_eq_and_fiberVSub_eq_mk hσc hsm hs hs'm hs' hb
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  refine ⟨γ, ?_, hev.mono fun y hy hyV ↦ (hy ⟨y, hyV⟩ rfl).2⟩
  filter_upwards [hev, V.isOpen.mem_nhds hb] with y hy hyV
  -- `dγ = s^* σ - s'^* σ = 0` at `y`, both sections being Lagrangian.
  rw [← SmoothForm.coe_mpullback_subtype_val_apply (x := ⟨y, hyV⟩), (hy ⟨y, hyV⟩ rfl).1,
    h.mpullback_restrictSection_apply_eq_zero hsm hs hL,
    h.mpullback_restrictSection_apply_eq_zero hs'm hs' hL', sub_zero]
  exact val_zero_opens (k := 1 + 1) ⟨y, hyV⟩

omit [BoundarylessManifold J B] in
/-- Over {lean}`V`, moving the restricted section by the restriction of a one-form {lean}`γ` on
{lean}`B` is moving {lean}`s` by {lean}`γ`: if $`g y = (-\gamma_y) \cdot s y` on {lean}`V`, the
section map of the restricted fibration, read in {lean}`M`, is {lean}`g` on {lean}`V`. -/
private theorem comp_sectionMapGraph_restrictPreimage_eq (hs : ∀ b ∈ V, π (s b) = b)
    (γ : SmoothForm J B ℝ 1) {g : B → M} (hg : ∀ y (hy : y ∈ V),
      g y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩) :
    Subtype.val ∘ (h.restrictPreimage V).sectionMapGraph
        (hσc.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
          contMDiff_subtypeVal) (h.proj_restrictSection hs)
        (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ) =
      g ∘ Subtype.val := by
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
    contMDiff_subtypeVal
  set γV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ
  refine funext fun y ↦ ?_
  have hγV : SmoothForm.degreeOneEquiv γV y = SmoothForm.degreeOneEquiv γ (y : B) :=
    (SmoothForm.degreeOneEquiv_mpullback contMDiff_subtypeVal γ y).trans
      (SmoothForm.degreeOneEquiv γ y).comp_mfderiv_subtype_val
  rw [Function.comp_apply, Function.comp_apply, hg y y.property]
  refine (congrArg Subtype.val ((h'.sectionMapGraph_apply hσc' _ γV y).trans
    (h'.sectionMap_mk hσc' (h.proj_restrictSection hs) y _))).trans ?_
  rw [h.coe_fiberAction_restrictPreimage hσc, hγV]
  simp only [coe_restrictSection]
  -- The covector `-γ_y` is negated in `F →L[ℝ] ℝ` on the left, as stated in
  -- `coe_fiberAction_restrictPreimage`, and in `T*_y B` on the right; `T_y B` is `F` by
  -- definition.
  rfl

/-- *Moving a smooth local section by a one-form gives a smooth local section.* Let {lean}`s` be a
smooth section of {lean}`π` over an open set {lean}`V`, and let {lean}`g` be {lean}`s` moved by a
one-form {lean}`γ` on {lean}`B`: $`g y = (-\gamma_y) \cdot s y`. Then {lean}`g` is smooth at every
point of {lean}`V`. -/
private theorem contMDiffAt_of_eq_fiberAction (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b) (γ : SmoothForm J B ℝ 1) {b : B} (hb : b ∈ V) {g : B → M}
    (hg : ∀ y (hy : y ∈ V),
      g y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩) :
    ContMDiffAt J I ∞ g b := by
  -- Over `V`, `g` is the restricted section moved by the restriction of `γ`.
  have h1 := (ContMDiffAt.subtypeVal_comp_iff _ _ (⟨b, hb⟩ : V)).2
    ((h.restrictPreimage V).contMDiff_sectionMapGraph
      (hσc.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
        contMDiff_subtypeVal) (h.proj_restrictSection hs) (h.contMDiff_restrictSection hsm hs)
      (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ) ⟨b, hb⟩)
  rw [h.comp_sectionMapGraph_restrictPreimage_eq hσc hs γ hg] at h1
  exact contMDiffAt_subtype_iff.1 h1

omit [BoundarylessManifold J B] in
/-- A section at difference $`[\gamma_y]` from {lean}`s` near {lean}`b` agrees near {lean}`b` with
{lean}`s` moved by {lean}`γ`. -/
private theorem eventuallyEq_of_eventually_fiberVSub_eq_mk (hs : ∀ b ∈ V, π (s b) = b)
    {s' : B → M} (hs' : ∀ b ∈ V, π (s' b) = b) (γ : SmoothForm J B ℝ 1) {b : B} (hb : b ∈ V)
    {g : B → M} (hg : ∀ y (hy : y ∈ V),
      g y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩)
    (hγ : ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ V, h.fiberVSub hσc y ⟨s' y, hs' y hy⟩ ⟨s y, hs y hy⟩ =
      QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y)) :
    s' =ᶠ[𝓝 b] g := by
  filter_upwards [hγ, V.isOpen.mem_nhds hb] with y hy hyV
  rw [hg y hyV]
  exact (congrArg Subtype.val ((h.fiberVSub_eq_mk_iff hσc).1 (hy hyV))).symm

omit [BoundarylessManifold J B] in
/-- The section {lean}`s` moved by a one-form {lean}`γ` on {lean}`B` over {lean}`V`:
$`(-\gamma_y) \cdot s y` at the points {lean}`y` of {lean}`V`, and {lean}`s y` elsewhere. -/
private def movedSection (hs : ∀ b ∈ V, π (s b) = b) (γ : SmoothForm J B ℝ 1) (y : B) : M :=
  open Classical in
  if hy : y ∈ V then (h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩ : M)
  else s y

omit [BoundarylessManifold J B] in
/-- At a point {lean}`y` of {lean}`V`, the moved section is $`(-\gamma_y) \cdot s y`. -/
private theorem movedSection_of_mem (hs : ∀ b ∈ V, π (s b) = b) (γ : SmoothForm J B ℝ 1) (y : B)
    (hy : y ∈ V) :
    h.movedSection hσc hs γ y =
      h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩ :=
  dite_eq_left hy

/-- *A section at a smooth difference from a smooth local section is smooth.* Let {lean}`s` be a
smooth section of {lean}`π` over an open set {lean}`V`, and {lean}`s'` a section of {lean}`π` whose
differences $`s'(y) -_{v} s(y)` near a point $`b \in V` are the classes of the values of a smooth
one-form {lean}`γ` on {lean}`B`. Then {lean}`s'` is smooth at {lean}`b`: near {lean}`b` it is
{lean}`s` moved by {lean}`γ`. -/
theorem contMDiffAt_of_eventually_fiberVSub_eq_mk (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b) {s' : B → M} (hs' : ∀ b, π (s' b) = b)
    (γ : SmoothForm J B ℝ 1) {b : B} (hb : b ∈ V)
    (hγ : ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ V, h.fiberVSub hσc y ⟨s' y, hs' y⟩ ⟨s y, hs y hy⟩ =
      QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y)) :
    ContMDiffAt J I ∞ s' b :=
  -- Near `b`, `s'` is the section `s` moved by `γ`, over `V`.
  (h.contMDiffAt_of_eq_fiberAction hσc hsm hs γ hb
    (h.movedSection_of_mem hσc hs γ)).congr_of_eventuallyEq
      (h.eventuallyEq_of_eventually_fiberVSub_eq_mk hσc hs (fun y _ ↦ hs' y) γ hb
        (h.movedSection_of_mem hσc hs γ) hγ)

/-- *Moving a local Lagrangian section by a one-form.* Let {lean}`s` be a smooth section of
{lean}`π` over an open set {lean}`V` pulling {lean}`σ` back to zero there, and let {lean}`g` be
{lean}`s` moved by a one-form {lean}`γ` on {lean}`B`: $`g y = (-\gamma_y) \cdot s y`. Then at every
point $`b \in V`, {lean}`g` is smooth and pulls {lean}`σ` back to $`-d\gamma`. -/
private theorem contMDiffAt_and_eval₂_mfderiv_eq_neg (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b)
    (hL : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0)
    (γ : SmoothForm J B ℝ 1) {b : B} (hb : b ∈ V)
    {g : B → M} (hg : ∀ y (hy : y ∈ V),
      g y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩) :
    ContMDiffAt J I ∞ g b ∧ ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (g b) (mfderiv J I g b v) (mfderiv J I g b w) =
        -SmoothBundleForm.eval₂ (mextDerivₗ J 1 γ) b v w := by
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
    contMDiff_subtypeVal
  have hsVm := h.contMDiff_restrictSection hsm hs
  -- Over `V`, `g` is the restricted section moved by the restriction `γV` of `γ`.
  set γV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ
  set m := h'.sectionMapGraph hσc' (h.proj_restrictSection hs) γV
  have hm : Subtype.val ∘ m = g ∘ Subtype.val :=
    h.comp_sectionMapGraph_restrictPreimage_eq hσc hs γ hg
  refine ⟨h.contMDiffAt_of_eq_fiberAction hσc hsm hs γ hb hg, fun v w ↦ ?_⟩
  -- At `b`, `m` pulls back the restriction of `σ` to `sV^* σ - dγV = -dγV`.
  have e1 := (SmoothForm.eval₂_mpullback m (h'.contMDiff_sectionMapGraph hσc' _ hsVm γV)
    (SmoothForm.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
      contMDiff_subtypeVal σ) ⟨b, hb⟩ v w).symm.trans
    (congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ (⟨b, hb⟩ : V) v w)
      (h'.mpullback_sectionMapGraph hσc' (h.proj_restrictSection hs) hsVm γV))
  have key (u : TangentSpace J b) : mfderiv J I g b u = mfderiv J I m ⟨b, hb⟩ u :=
    (Manifold.mfderiv_apply_of_subtype_val_comp_eq (x := ⟨b, hb⟩) hm u).symm
  have hgb : g b = (m ⟨b, hb⟩ : M) := (congrFun hm ⟨b, hb⟩).symm
  rw [key, key, hgb, ← SmoothTwoForm.eval₂_mpullback_subtype_val]
  exact e1.trans (h.eval₂_mpullback_restrictSection_sub_mextDerivₗ hsm hs hL γ hb v w)

end Local

/-! ### The torsor cocycle -/

section Torsor

variable [BoundarylessManifold J B]

include hσc in
/-- *Two local Lagrangian sections differ by a section of $`Z^1/\Lambda`.* If {lean}`s` and
{lean}`s'` are smooth sections of {lean}`π` over an open set {lean}`V` pulling {lean}`σ` back to
zero there, the differences $`s'(y) -_{v} s(y)`, $`y \in V`, are, near every point of {lean}`V`, the
classes of a closed one-form. -/
theorem fiberVSub_mem_closedFormModSections {V : Opens (TopCat.of B)} {s s' : B → M}
    (hsm : ContMDiffOn J I ∞ s V) (hs : ∀ b ∈ V, π (s b) = b)
    (hL : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0)
    (hs'm : ContMDiffOn J I ∞ s' V) (hs' : ∀ b ∈ V, π (s' b) = b)
    (hL' : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' b) (mfderiv J I s' b v) (mfderiv J I s' b w) = 0) :
    (fun y : (V : Set B) ↦ h.fiberVSub hσc y ⟨s' y, hs' y y.property⟩ ⟨s y, hs y y.property⟩) ∈
      closedFormModSections J (h.periodLatticeFamily hσc) (V : Set B) := by
  refine mem_formModSections_iff.2 fun b ↦ ?_
  obtain ⟨γ, hγ, hγs⟩ := h.exists_eventually_fiberVSub_eq_mk hσc (V := V) hsm hs hL hs'm hs' hL'
    b.property
  exact ⟨γ, hγ.mono fun y hy ↦ mem_closedAtForms_iff_mextDerivₗ.2 hy,
    ((continuous_subtypeVal.tendsto b).eventually hγs).mono fun y hy ↦ hy y.property⟩

include hσc in
/-- *Two local sections differ by a section of $`\Omega^1/\Lambda`.* If {lean}`s` and {lean}`s'` are
smooth sections of {lean}`π` over an open set {lean}`V`, the differences $`s'(y) -_{v} s(y)`,
$`y \in V`, are, near every point of {lean}`V`, the classes of a smooth one-form: a smooth section
over {lean}`V` of the torus bundle $`T\cdot B/\Lambda`. -/
theorem fiberVSub_mem_formModSections {V : Opens (TopCat.of B)} {s s' : B → M}
    (hsm : ContMDiffOn J I ∞ s V) (hs : ∀ b ∈ V, π (s b) = b)
    (hs'm : ContMDiffOn J I ∞ s' V) (hs' : ∀ b ∈ V, π (s' b) = b) :
    (fun y : (V : Set B) ↦ h.fiberVSub hσc y ⟨s' y, hs' y y.property⟩ ⟨s y, hs y y.property⟩) ∈
      formModSections J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc) (V : Set B) := by
  refine mem_formModSections_iff.2 fun b ↦ ?_
  obtain ⟨γ, hγs⟩ := h.exists_eventually_fiberVSub_eq_mk_of_contMDiffOn hσc (V := V) hsm hs hs'm
    hs' b.property
  exact ⟨γ, Eventually.of_forall fun _ ↦ AddSubgroup.mem_top _,
    ((continuous_subtypeVal.tendsto b).eventually hγs).mono fun y hy ↦ hy y.property⟩

include hσc in
/-- *A section whose differences to a local Lagrangian section are a one-form plus a section of
$`Z^1/\Lambda` is smooth.* Let {lean}`s` be a smooth section of {lean}`π` over an open set
{lean}`V`, pulling {lean}`σ` back to zero there, {lean}`a` a one-form on {lean}`B`, and {lean}`s'` a
section of {lean}`π` whose differences $`s'(y) -_{v} s(y)`, $`y \in V`, are $`\tau_y + [a_y]` for a
section {lean}`τ` of $`Z^1/\Lambda` over {lean}`V`. Then {lean}`s'` is smooth at every point
{lean}`b` of {lean}`V` and pulls {lean}`σ` back to $`-da` there. -/
private theorem contMDiffAt_and_eval₂_mfderiv_eq_neg_of_fiberVSub
    {V : Opens (TopCat.of B)} {s : B → M} (hsm : ContMDiffOn J I ∞ s V)
    (hs : ∀ b ∈ V, π (s b) = b)
    (hL : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0)
    {s' : B → M} (hs' : ∀ b, π (s' b) = b)
    (τ : (closedFormModPresheaf J (h.periodLatticeFamily hσc)).obj (op V))
    (a : SmoothForm J B ℝ 1)
    (hτ : ∀ y (hy : y ∈ V), h.fiberVSub hσc y ⟨s' y, hs' y⟩ ⟨s y, hs y hy⟩ =
      formModPresheaf.val τ ⟨y, hy⟩ + QuotientAddGroup.mk (SmoothForm.degreeOneEquiv a y))
    {b : B} (hb : b ∈ V) :
    ContMDiffAt J I ∞ s' b ∧ ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' b) (mfderiv J I s' b v) (mfderiv J I s' b w) =
        -SmoothBundleForm.eval₂ (mextDerivₗ J 1 a) b v w := by
  -- Near `b`, `τ` is the class of a one-form `γ`, closed near `b`.
  obtain ⟨γ, hγ, hτγ⟩ := formModPresheaf.exists_eventually_val_eq τ ⟨b, hb⟩
  -- The section `s` moved by `γ + a`, over `V`.
  set g := h.movedSection hσc (V := V) hs (γ + a)
  have hg := h.movedSection_of_mem hσc (V := V) hs (γ + a)
  obtain ⟨hgm, hgL⟩ := h.contMDiffAt_and_eval₂_mfderiv_eq_neg hσc (V := V) hsm hs hL (γ + a) hb hg
  -- Near `b`, `s'` is `g`: both have the difference `[γ_y + a_y]` from `s y`.
  rw [nhds_subtype_eq_comap, eventually_comap] at hτγ
  have hev : s' =ᶠ[𝓝 b] g :=
    h.eventuallyEq_of_eventually_fiberVSub_eq_mk hσc hs (fun y _ ↦ hs' y) (γ + a) hb hg <|
      hτγ.mono fun y hy hyV ↦ by
        rw [hτ y hyV, hy ⟨y, hyV⟩ rfl]
        simp
  refine ⟨hgm.congr_of_eventuallyEq hev, fun v w ↦ ?_⟩
  have key (u : TangentSpace J b) : mfderiv J I s' b u = mfderiv J I g b u := by
    rw [hev.mfderiv_eq]
    -- `EventuallyEq.mfderiv_eq` composes with `tangentSpaceCast`, the identity map.
    rfl
  -- `dγ` vanishes at `b`, so `-d(γ + a) = -da` there.
  rw [key, key, hev.eq_of_nhds, hgL v w, map_add, SmoothBundleForm.eval₂_add,
    SmoothBundleForm.eval₂_apply (mextDerivₗ J 1 γ),
    mem_closedAtForms_iff_mextDerivₗ.1 hγ.self_of_nhds]
  simp

omit [BoundarylessManifold J B] in
/-- *Gluing points at prescribed differences.* Let $`s_i` be sections of {lean}`π` over the members
of a cover $`(U_i)` of {lean}`B`, and $`c_i(y)` classes at the points $`y` of $`U_i` whose
differences on overlaps are those of the sections: $`c_i(y) - c_k(y) = s_k(y) -_{v} s_i(y)`. Then
there is a section $`s'` of {lean}`π` with $`s'(y) -_{v} s_i(y) = c_i(y)` on every $`U_i`. -/
theorem exists_fiberVSub_eq_of_sub_eq_fiberVSub {ι : Type*} {U : ι → Opens (TopCat.of B)}
    {s : ι → B → M} (hU : ∀ b, ∃ i, b ∈ U i) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
    (c : ∀ i, ∀ y ∈ U i, (TangentSpace J y →L[ℝ] ℝ) ⧸ h.periodLatticeFamily hσc y)
    (hc : ∀ i k y (hi : y ∈ U i) (hk : y ∈ U k),
      c i y hi - c k y hk = h.fiberVSub hσc y ⟨s k y, hs k y hk⟩ ⟨s i y, hs i y hi⟩) :
    ∃ (s' : B → M) (hs' : ∀ b, π (s' b) = b), ∀ i y (hy : y ∈ U i),
      h.fiberVSub hσc y ⟨s' y, hs' y⟩ ⟨s i y, hs i y hy⟩ = c i y hy := by
  choose idx hidx using hU
  -- The point at difference `c i y` from `s i y`, for `i` the chosen index.
  refine ⟨fun y ↦ h.fiberAction hσc y (-(c (idx y) y (hidx y)).out)
      ⟨s (idx y) y, hs _ y (hidx y)⟩, fun y ↦ (h.fiberAction hσc y _ _).property,
    fun i y hy ↦ ?_⟩
  let _ := h.fiberAddTorsor hσc y
  rw [← fiberAddTorsor_vsub, ← vsub_add_vsub_cancel _ ⟨s (idx y) y, hs _ y (hidx y)⟩,
    fiberAddTorsor_vsub, fiberAddTorsor_vsub, fiberVSub_fiberAction_neg, QuotientAddGroup.out_eq',
    ← hc i (idx y) y hy (hidx y), add_sub_cancel]

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)

/-- *The torsor cochain* of local Lagrangian sections {lean}`s i` of {lean}`π` over the members
{lean}`U i` of a family of opens: on $`U i \cap U j`, the differences $`s_j -_{v} s_i` modulo the
period lattice, a section of the sheaf $`Z^1/\Lambda` of closed one-forms modulo $`\Lambda`. In
Duistermaat's notation, $`s_j = s_i + t_{ij}`. -/
def torsorCochain (i j : ι) :
    (closedFormModPresheaf J (h.periodLatticeFamily hσc)).obj (op (U i ⊓ U j)) :=
  formModPresheaf.mk _ <| h.fiberVSub_mem_closedFormModSections hσc (V := U i ⊓ U j)
    ((hsm i).mono inf_le_left) (fun b hb ↦ hs i b hb.1) (fun b hb ↦ hL i b hb.1)
    ((hsm j).mono inf_le_right) (fun b hb ↦ hs j b hb.2) (fun b hb ↦ hL j b hb.2)

/-- The torsor cochain at a point {lean}`y` of $`U i \cap U j` is the difference
$`s_j(y) -_{v} s_i(y)`.
-/
@[simp]
theorem torsorCochain_apply (i j : ι) (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    formModPresheaf.val (h.torsorCochain hσc hsm hs hL i j) y =
      h.fiberVSub hσc y ⟨s j y, hs j y y.property.2⟩ ⟨s i y, hs i y y.property.1⟩ :=
  formModPresheaf.val_mk _ _ _

/-- *The torsor cochain is a Čech one-cocycle*: on $`U i \cap U j \cap U k`,
$`(s_k -_{v} s_j) - (s_k -_{v} s_i) + (s_j -_{v} s_i) = 0`. -/
theorem torsorCochain_mem_cocycles₁ :
    h.torsorCochain hσc hsm hs hL ∈
      Topology.CechOne.cocycles₁ (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U := by
  rw [Topology.CechOne.mem_cocycles₁_iff]
  intro i j k
  refine formModPresheaf.ext fun y ↦ ?_
  simp only [formModPresheaf_add_apply, formModPresheaf_sub_apply,
    formModPresheaf_map_apply, torsorCochain_apply, formModPresheaf_zero_apply]
  rw [sub_add_eq_add_sub, fiberVSub_add_fiberVSub_cancel, sub_self]

/-- *The torsor cocycle* of local Lagrangian sections $`s_i` over the members $`U_i`. When the
$`U_i` cover {lean}`B`, its class in the Čech cohomology of the cover represents the Lagrangian
class of {lean}`π`. -/
def torsorCocycle :
    Topology.CechOne.cocycles₁ (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U :=
  ⟨h.torsorCochain hσc hsm hs hL, h.torsorCochain_mem_cocycles₁ hσc hsm hs hL⟩

@[simp]
theorem coe_torsorCocycle :
    (h.torsorCocycle hσc hsm hs hL :
        ∀ i j, (closedFormModPresheaf J (h.periodLatticeFamily hσc)).obj (op (U i ⊓ U j))) =
      h.torsorCochain hσc hsm hs hL :=
  (rfl)

/-- *The torsor cocycle generalizes the primitive cocycle of a section.* Let {lean}`s₀` be a smooth
section of {lean}`π` and $`\alpha i` local primitives of $`s_0^* \sigma` on the $`U_i`, so that the
sections $`\Phi_{s_0} \circ \alpha i` are Lagrangian over the $`U_i`. Their torsor cocycle is the
primitive cocycle $`[\alpha j - \alpha i]` of $`s_0^* \sigma`. -/
theorem torsorCocycle_sectionMapGraph_eq_primitiveCocycle {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i,
      (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s₀ hs₀m σ).val y) :
    h.torsorCocycle hσc (fun i ↦ (h.contMDiff_sectionMapGraph hσc hs₀ hs₀m (α i)).contMDiffOn)
        (fun i b _ ↦ h.proj_sectionMapGraph hσc hs₀ (α i) b)
        (fun i b hb ↦ h.eval₂_mfderiv_sectionMapGraph_eq_zero hσc hs₀ hs₀m (α i) (hα i b hb)) =
      primitiveCocycle (h.periodLatticeFamily hσc) hα := by
  refine Subtype.ext (funext fun i ↦ funext fun j ↦ formModPresheaf.ext fun y ↦ ?_)
  let _ := h.fiberAddTorsor hσc (y : B)
  rw [coe_torsorCocycle, torsorCochain_apply, coe_primitiveCocycle, primitiveCochain_apply,
    ← fiberAddTorsor_vsub, ← vsub_sub_vsub_cancel_right _ _ (⟨s₀ y, hs₀ y⟩ : π ⁻¹' {(y : B)}),
    fiberAddTorsor_vsub, fiberAddTorsor_vsub, fiberVSub_sectionMapGraph,
    fiberVSub_sectionMapGraph, SmoothForm.degreeOneEquiv_sub_apply, QuotientAddGroup.mk_sub]

/-- *Two families of local Lagrangian sections have cohomologous torsor cochains.* For local
Lagrangian sections $`s_i` and $`s'_i` over the same family of opens $`U_i`, the torsor cochain of
the $`s_i` minus that of the $`s'_i` is the coboundary of the differences $`s_i -_{v} s'_i`. -/
theorem exists_d₀₁_eq_torsorCochain_sub_torsorCochain {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b)
    (hL' : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' i b) (mfderiv J I (s' i) b v) (mfderiv J I (s' i) b w) = 0) :
    ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U β =
      h.torsorCochain hσc hsm hs hL - h.torsorCochain hσc hs'm hs' hL' := by
  refine ⟨fun i ↦ formModPresheaf.mk _ (h.fiberVSub_mem_closedFormModSections hσc
    (V := U i) (hs'm i) (hs' i) (hL' i) (hsm i) (hs i) (hL i)), ?_⟩
  refine funext fun i ↦ funext fun j ↦ formModPresheaf.ext fun y ↦ ?_
  simp only [formModPresheaf_d₀₁_apply, formModPresheaf.val_mk, Pi.sub_apply,
    formModPresheaf_sub_apply, torsorCochain_apply]
  exact h.fiberVSub_sub_fiberVSub_comm hσc _ _ _ _

/-- A coboundary {lean}`β` of the torsor cochain minus the primitive cochain of local primitives
$`\alpha i` of {lean}`η` glues the points at difference $`-\beta_i - [\alpha_i]` from the local
Lagrangian sections $`s_i` into a smooth section pulling {lean}`σ` back to {lean}`η`. -/
private theorem exists_mpullback_eq_of_d₀₁_eq_torsorCochain_sub_primitiveCochain
    (hU : ∀ b, ∃ i, b ∈ U i) {η : SmoothForm J B ℝ 2} {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y)
    {β : ∀ i, (closedFormModPresheaf J (h.periodLatticeFamily hσc)).obj (op (U i))}
    (hβ : Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U β =
      h.torsorCochain hσc hsm hs hL - primitiveCochain (h.periodLatticeFamily hσc) U α η hα) :
    ∃ s' : B → M, ∃ hs'm : ContMDiff J I ∞ s', (∀ b, π (s' b) = b) ∧
      SmoothForm.mpullback s' hs'm σ = η := by
  choose idx hidx using hU
  -- Glue the points at difference `-β_i - [α_i]` from `s i`, by the relation
  -- `β_k - β_i = t_ik - [α_k - α_i]`.
  obtain ⟨s', hs', hβs⟩ := h.exists_fiberVSub_eq_of_sub_eq_fiberVSub hσc
    (fun b ↦ ⟨idx b, hidx b⟩) hs
    (fun i y hy ↦ formModPresheaf.val (-β i) ⟨y, hy⟩ +
      QuotientAddGroup.mk (SmoothForm.degreeOneEquiv (-α i) y)) fun i k y hi hk ↦ by
    have hik := congrArg (formModPresheaf.val · (⟨y, Opens.mem_inf.2 ⟨hi, hk⟩⟩ :
      ((U i ⊓ U k : Opens (TopCat.of B)) : Set B))) (congrFun (congrFun hβ i) k)
    simp only [formModPresheaf_d₀₁_apply, Pi.sub_apply, formModPresheaf_sub_apply,
      torsorCochain_apply, primitiveCochain_apply] at hik
    rw [eq_sub_iff_add_eq] at hik
    rw [← hik]
    simp only [formModPresheaf_neg_apply, map_neg, ContMDiffSection.coe_neg, Pi.neg_apply,
      SmoothForm.degreeOneEquiv_sub_apply, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_neg]
    abel
  -- Near every point it is smooth and pulls `σ` back to `η`.
  have hloc (b : B) := h.contMDiffAt_and_eval₂_mfderiv_eq_neg_of_fiberVSub hσc
    (V := U (idx b)) (hsm _) (hs _) (hL _) hs' (-β (idx b)) (-α (idx b)) (hβs _) (hidx b)
  have hs'm : ContMDiff J I ∞ s' := fun b ↦ (hloc b).1
  refine ⟨s', hs'm, hs', SmoothBundleForm.ext_eval₂_iff.2 fun b v w ↦ ?_⟩
  rw [SmoothForm.eval₂_mpullback, (hloc b).2 v w, map_neg, SmoothBundleForm.eval₂_neg, neg_neg,
    SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, hα _ b (hidx b)]

/-- *Sections with a prescribed pullback of {lean}`σ`.* Let $`s_i` be local Lagrangian sections of
{lean}`π` over the members of an open cover $`(U_i)` of {lean}`B`, and $`\alpha i` primitives on the
$`U_i` of a two-form {lean}`η` on {lean}`B`. Then {lean}`π` has a smooth section $`s'` with
$`s'^* \sigma = \eta` exactly when the torsor cochain $`s_j -_{v} s_i` minus the primitive cochain
$`[\alpha j - \alpha i]` is the coboundary of sections $`\beta i` of $`Z^1/\Lambda` over the $`U_i`.
No global section of {lean}`π` is assumed. -/
theorem exists_mpullback_eq_iff_exists_d₀₁_eq_torsorCochain_sub_primitiveCochain
    (hU : ∀ b, ∃ i, b ∈ U i) {η : SmoothForm J B ℝ 2} {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = η.val y) :
    (∃ s' : B → M, ∃ hs'm : ContMDiff J I ∞ s', (∀ b, π (s' b) = b) ∧
        SmoothForm.mpullback s' hs'm σ = η) ↔
      ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U β =
        h.torsorCochain hσc hsm hs hL - primitiveCochain (h.periodLatticeFamily hσc) U α η hα :=
  ⟨fun ⟨_, hs'm, hs', hη⟩ ↦ by
    subst hη
    -- Compare with the sections `Φ_{s'} ∘ α i`, whose torsor cochain is the primitive cochain.
    obtain ⟨β, hβ⟩ := h.exists_d₀₁_eq_torsorCochain_sub_torsorCochain hσc hsm hs hL
      (fun i ↦ (h.contMDiff_sectionMapGraph hσc hs' hs'm (α i)).contMDiffOn)
      (fun i b _ ↦ h.proj_sectionMapGraph hσc hs' (α i) b)
      (fun i b hb ↦ h.eval₂_mfderiv_sectionMapGraph_eq_zero hσc hs' hs'm (α i) (hα i b hb))
    have e := congrArg Subtype.val
      (h.torsorCocycle_sectionMapGraph_eq_primitiveCocycle hσc hs' hs'm hα)
    rw [coe_torsorCocycle, coe_primitiveCocycle] at e
    exact ⟨β, hβ.trans (by rw [e])⟩,
    fun ⟨_, hβ⟩ ↦ h.exists_mpullback_eq_of_d₀₁_eq_torsorCochain_sub_primitiveCochain hσc hsm hs hL
      hU hα hβ⟩

/-- *The torsor cochain is a coboundary exactly when there is a Lagrangian section.* For local
Lagrangian sections $`s_i` of {lean}`π` over the members of an open cover $`(U_i)` of {lean}`B`,
{lean}`π` has a smooth Lagrangian section exactly when their torsor cochain is the coboundary of
sections $`\beta i` of $`Z^1/\Lambda` over the $`U_i`. A coboundary $`t = \delta\beta` glues the
points at difference $`-\beta_i` from $`s_i`; no global section of {lean}`π` is assumed. -/
theorem exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U β =
        h.torsorCochain hσc hsm hs hL := by
  -- This is the case `η = 0` of sections with a prescribed pullback, with primitives `α i = 0`.
  have h0 : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (0 : SmoothForm J B ℝ 1)).val y =
      (0 : SmoothForm J B ℝ 2).val y := fun _ _ _ ↦ by rw [map_zero]
  have key := h.exists_mpullback_eq_iff_exists_d₀₁_eq_torsorCochain_sub_primitiveCochain hσc hsm
    hs hL hU h0
  rw [primitiveCochain_const, sub_zero] at key
  rw [← key]
  refine exists_congr fun s' ↦ ⟨fun ⟨hs'm, hs', hL'⟩ ↦ ⟨hs'm, hs', ?_⟩,
    fun ⟨hs'm, hs', hL'⟩ ↦ ⟨hs'm, hs', ?_⟩⟩
  · exact (isIsotropicMap_iff_mpullback_eq_zero hs'm).1
      ((h.isLagrangianMap_iff_isIsotropicMap hs' (hs'm.mdifferentiable (by simp))).1 hL')
  · exact (h.isLagrangianMap_iff_isIsotropicMap hs' (hs'm.mdifferentiable (by simp))).2
      ((isIsotropicMap_iff_mpullback_eq_zero hs'm).2 hL')

end Torsor

/-! ### The Lagrangian class -/

section Cohomology

variable [BoundarylessManifold J B] {ι : Type u} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)

/-- *The Lagrangian class does not depend on the local Lagrangian sections.* Two families of
local Lagrangian sections $`s_i` and $`s'_i` over the same open cover have torsor cocycles with the
same class in the degree one Čech cohomology of the cover with values in $`Z^1/\Lambda`: their
difference is the coboundary of the differences $`s_i -_{v} s'_i`. -/
theorem toHomology_torsorCocycle_eq {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b)
    (hL' : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' i b) (mfderiv J I (s' i) b v) (mfderiv J I (s' i) b w) = 0) :
    Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (h.torsorCocycle hσc hsm hs hL) =
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (h.torsorCocycle hσc hs'm hs' hL') := by
  rw [Topology.CechOne.toHomology_eq_iff]
  exact h.exists_d₀₁_eq_torsorCochain_sub_torsorCochain hσc hsm hs hL hs'm hs' hL'

/-- *The Lagrangian class is the obstruction to a Lagrangian section.* For local Lagrangian sections
$`s_i` of {lean}`π` over the members of an open cover $`(U_i)` of {lean}`B`, {lean}`π` has a smooth
Lagrangian section exactly when their torsor cocycle has zero class in the degree one Čech
cohomology of the cover with values in $`Z^1/\Lambda`. No global section of {lean}`π` is assumed. -/
theorem exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (h.torsorCocycle hσc hsm hs hL) = 0 := by
  rw [Topology.CechOne.toHomology_eq_zero_iff, coe_torsorCocycle]
  exact h.exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain hσc hsm hs hL hU

/-- *The Lagrangian class vanishes exactly when the fibration is its model $`T\cdot B/\Lambda`.* For
local Lagrangian sections $`s_i` of {lean}`π` over the members of an open cover $`(U_i)` of
{lean}`B`, the class of their torsor cocycle vanishes if and only if there is a diffeomorphism
$`T\cdot B/\Lambda \simeq M` over {lean}`B` from the period torus bundle pulling {lean}`σ` back to
the symplectic form of $`T\cdot B/\Lambda`. -/
theorem exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (h.torsorCocycle hσc hsm hs hL) = 0 := by
  rw [← h.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero hσc hsm hs hL hU,
    h.exists_isLagrangianMap_iff_exists_periodTorusBundle hσc]

end Cohomology

/-! ### The primitive cocycle of a section -/

section PrimitiveCocycle

variable [BoundarylessManifold J B] {s : B → M} (hs : ∀ b, π (s b) = b) (hsm : ContMDiff J I ∞ s)

include hs in
/-- *The Lagrangian class is the obstruction to a Lagrangian section.* Let {lean}`s` be a smooth
section of {lean}`π`, let $`(U_i)` be an open cover of {lean}`B` and let $`\alpha i` be smooth
one-forms with $`d\alpha_i = s^* \sigma` on $`U_i`, so that the sections $`\Phi_s \circ \alpha i` of
{lean}`π` are Lagrangian over $`U_i`. Then {lean}`π` has a smooth Lagrangian section exactly when
the primitive cochain $`[\alpha j - \alpha i]` of $`s^* \sigma`, with values in the sheaf
$`Z^1/\Lambda` of closed one-forms modulo the period lattice, is a coboundary. The primitive cochain
is the torsor cochain of the sections $`\Phi_s \circ \alpha i`. -/
theorem exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain {ι : Type*}
    {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1} (hU : ∀ b, ∃ i, b ∈ U i)
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U β =
        primitiveCochain (h.periodLatticeFamily hσc) U α _ hα := by
  rw [← coe_primitiveCocycle _ hα, ← h.torsorCocycle_sectionMapGraph_eq_primitiveCocycle hσc hs hsm
    hα, coe_torsorCocycle]
  exact h.exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain hσc _ _ _ hU

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1}

include hs in
/-- *The Lagrangian class does not depend on the section.* Let {lean}`s` and {lean}`s'` be smooth
sections of {lean}`π`, and let $`\alpha i` and $`\alpha' i` be local primitives of $`s^* \sigma` and
of $`s'^* \sigma` on the same open cover $`(U_i)`. Their primitive cocycles have the same class in
the degree one Čech cohomology of the cover with values in $`Z^1/\Lambda`: they are the torsor
cocycles of the local Lagrangian sections $`\Phi_s \circ \alpha i` and $`\Phi_s' \circ \alpha' i`.
-/
theorem toHomology_primitiveCocycle_eq_of_section
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y)
    {s' : B → M} (hs'm : ContMDiff J I ∞ s') (hs' : ∀ b, π (s' b) = b)
    {α' : ι → SmoothForm J B ℝ 1}
    (hα' : ∀ i, ∀ y ∈ U i,
      (mextDerivₗ J 1 (α' i)).val y = (SmoothForm.mpullback s' hs'm σ).val y) :
    Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (primitiveCocycle (h.periodLatticeFamily hσc) hα) =
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (primitiveCocycle (h.periodLatticeFamily hσc) hα') := by
  rw [← h.torsorCocycle_sectionMapGraph_eq_primitiveCocycle hσc hs hsm hα,
    ← h.torsorCocycle_sectionMapGraph_eq_primitiveCocycle hσc hs' hs'm hα']
  exact h.toHomology_torsorCocycle_eq hσc _ _ _ _ _ _

include hs in
/-- *The Lagrangian class vanishes exactly when there is a Lagrangian section.* For local primitives
$`\alpha i` of $`s^* \sigma` on an open cover $`(U_i)` of {lean}`B`, the class of the primitive
cocycle $`[\alpha j - \alpha i]` in the degree one Čech cohomology of the cover with values in
$`Z^1/\Lambda` is zero if and only if {lean}`π` has a smooth Lagrangian section. -/
theorem exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i)
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (primitiveCocycle (h.periodLatticeFamily hσc) hα) = 0 := by
  rw [← h.torsorCocycle_sectionMapGraph_eq_primitiveCocycle hσc hs hsm hα]
  exact h.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero hσc _ _ _ hU

include hs in
/-- *The Lagrangian class vanishes exactly when the fibration is its model $`T\cdot B/\Lambda`.* For
local primitives $`\alpha i` of $`s^* \sigma` on an open cover $`(U_i)` of {lean}`B`, the class of
the primitive cocycle vanishes if and only if there is a diffeomorphism $`T\cdot B/\Lambda \simeq M`
over {lean}`B` from the period torus bundle pulling {lean}`σ` back to the symplectic form of
$`T\cdot B/\Lambda`. -/
theorem exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero
    (hU : ∀ b, ∃ i, b ∈ U i)
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y) :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLatticeFamily hσc)) U
        (primitiveCocycle (h.periodLatticeFamily hσc) hα) = 0 := by
  rw [← h.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero hσc hs hsm hU hα,
    h.exists_isLagrangianMap_iff_exists_periodTorusBundle hσc]

include hs in
/-- *The Lagrangian class in $`H^1(B; Z^1/\Lambda)` is the obstruction to a Lagrangian section.* The
class of the closed two-form $`s^* \sigma` in the Čech cohomology of {lean}`B` with values in
$`Z^1/\Lambda`, which does not depend on a cover, vanishes if and only if {lean}`π` has a smooth
Lagrangian section. -/
theorem exists_isLagrangianMap_iff_primitiveCechClass_eq_zero :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      primitiveCechClass (h.periodLatticeFamily hσc) (SmoothForm.mpullback s hsm σ)
        (hσc.mpullback s hsm) = 0 := by
  -- the class vanishes exactly when its representative on a cover with primitives does
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive (hσc.mpullback s hsm)
  exact (h.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero hσc hs hsm
    hU.exists_mem hα).trans (primitiveCechClass_eq_zero_iff hU hα _).symm

include hs in
/-- *The Lagrangian class in $`H^1(B; Z^1/\Lambda)` vanishes exactly when the fibration is its model
$`T\cdot B/\Lambda`.* The class of $`s^* \sigma` in the Čech cohomology of {lean}`B` with values in
$`Z^1/\Lambda` vanishes if and only if there is a diffeomorphism $`T\cdot B/\Lambda \simeq M` over
{lean}`B` from the period torus bundle pulling {lean}`σ` back to the symplectic form of
$`T\cdot B/\Lambda`. -/
theorem exists_periodTorusBundle_iff_primitiveCechClass_eq_zero :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      primitiveCechClass (h.periodLatticeFamily hσc) (SmoothForm.mpullback s hsm σ)
        (hσc.mpullback s hsm) = 0 := by
  -- the class vanishes exactly when its representative on a cover with primitives does
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive (hσc.mpullback s hsm)
  exact (h.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero hσc hs hsm
    hU.exists_mem hα).trans (primitiveCechClass_eq_zero_iff hU hα _).symm

end PrimitiveCocycle

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
