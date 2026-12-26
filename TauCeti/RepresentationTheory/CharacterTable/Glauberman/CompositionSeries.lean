/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.Basic
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence
import TauCeti.GroupTheory.Solvable.Composition.Series
import scripts.DocRoles

set_option doc.verso true

/-!
# Glauberman's correspondence along a composition series

Let a finite solvable group $`S` act on a finite group $`\Gamma` with coprime orders, and let
$`1 = S_0 \trianglelefteq S_1 \trianglelefteq \cdots \trianglelefteq S_m = S` be a composition
series of $`S`. Each factor $`S_{i+1} / S_i` is cyclic of prime order and acts on $`C_{\Gamma}(S_i)`
coprimely, with fixed subgroup $`C_{\Gamma}(S_{i+1})`. Glauberman's construction (Glauberman 1968,
Definition (a), p. 1477) starts from an irreducible character $`\theta` of $`C_{\Gamma}(S)` and
walks down the series: the character $`\theta_i` of $`C_{\Gamma}(S_i)` is the inverse cyclic
correspondent ({name}`TauCeti.cyclicCorrespondentInv`) of $`\theta_{i+1}` for the factor
$`S_{i+1} / S_i` acting on $`C_{\Gamma}(S_i)`, and $`\Lambda(\theta) = \theta_0` is a character of
$`C_{\Gamma}(1) = \Gamma`.

The characters $`\theta_i` live on different subgroups of $`\Gamma`, so we record each of them as a
function on $`\Gamma`, extended by zero off its subgroup; only its restriction to $`C_{\Gamma}(S_i)`
matters.

## Main definitions

* {forward}`TauCeti.glaubermanStep` $`U`, $`T`, $`\mu`: for subgroups $`U \le T` of $`S` with
  $`U` normal in $`T`, the inverse cyclic correspondent, for $`T / U` acting on $`C_{\Gamma}(U)`,
  of the restriction of $`\mu` to $`C_{\Gamma}(T)`.
* {forward}`TauCeti.GroupCompositionSeries.glaubermanStage` $`s`, $`\theta`, $`i`: the character
  $`\theta_i` of $`C_{\Gamma}(S_i)`.
* {forward}`TauCeti.GroupCompositionSeries.glaubermanLift` $`s`, $`\theta`: Glauberman's character
  $`\Lambda(\theta)` of $`\Gamma`.

## Main results

* {forward}`TauCeti.GroupCompositionSeries.glaubermanStage_mem_irreducibleCharacters`: every stage
  $`\theta_i` is an irreducible character of $`C_{\Gamma}(S_i)`.
* {forward}`TauCeti.GroupCompositionSeries.glaubermanLift_mem_irreducibleCharacters`:
  $`\Lambda(\theta)` is an irreducible character of $`\Gamma`.
* {forward}`TauCeti.glaubermanStep_mem_irreducibleCharacters` and
  {forward}`TauCeti.eqOn_of_eqOn_glaubermanStep`: one step takes irreducible characters to
  irreducible characters, injectively.
* {forward}`TauCeti.GroupCompositionSeries.glaubermanStage_apply_of_notMem` and
  {forward}`TauCeti.GroupCompositionSeries.glaubermanStage_eq_of_eqOn`: each stage $`\theta_i`
  vanishes off $`C_{\Gamma}(S_i)`, so stages are determined by their values on $`C_{\Gamma}(S_i)`.
* {forward}`TauCeti.GroupCompositionSeries.glaubermanLift_injOn`: $`\Lambda` is injective on the
  irreducible characters of $`C_{\Gamma}(S)`.

## References

* G. Glauberman, _Correspondences of characters for relatively prime operator groups_,
  Canad. J. Math. 20 (1968), 1465–1488, Definition (a), p. 1477.
* I. M. Isaacs, _Character Theory of Finite Groups_, Chapter 13.
-/

public section

open Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

/-- *One step of Glauberman's composition-series construction.* For subgroups $`U \le T` of
{lean}`S` with {lean}`U` normal in {lean}`T`, the quotient $`T / U` acts on $`C_{\Gamma}(U)` with
fixed subgroup $`C_{\Gamma}(T)`. For a function {lean}`μ` on {lean}`Γ`, this is the inverse cyclic
correspondent, for $`T / U` acting on $`C_{\Gamma}(U)`, of the restriction of {lean}`μ` to
$`C_{\Gamma}(T)`, extended by zero to {lean}`Γ`. When moreover $`U \le T`, $`T / U` is cyclic,
{lean}`T` is finite of order coprime to $`|\Gamma|`, {lean}`Γ` is finite, {lean}`k` is algebraically
closed of characteristic zero and the restriction of {lean}`μ` to $`C_{\Gamma}(T)` is an irreducible
character, its restriction to $`C_{\Gamma}(U)` is an irreducible character of $`C_{\Gamma}(U)`
({forward}`TauCeti.glaubermanStep_mem_irreducibleCharacters`). -/
noncomputable def glaubermanStep (U T : Subgroup S) [(U.subgroupOf T).Normal] (μ : Γ → k) :
    Γ → k :=
  Function.extend (fun x : FixedPoints.subgroup (U.subgroupOf T) Γ ↦ (x : Γ))
    (cyclicCorrespondentInv (T ⧸ U.subgroupOf T)
      fun t ↦ μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ)) 0

/-- On the fixed subgroup of {lean}`U`, viewed as a subgroup of {lean}`T` (this is $`C_{\Gamma}(U)`
when $`U \le T`, by {name}`FixedPoints.subgroup_subgroupOf`), the step is the inverse cyclic
correspondent of the restriction of {lean}`μ`. -/
@[simp]
theorem glaubermanStep_apply_coe (U T : Subgroup S) [(U.subgroupOf T).Normal] (μ : Γ → k)
    (x : FixedPoints.subgroup (U.subgroupOf T) Γ) :
    glaubermanStep U T μ x = cyclicCorrespondentInv (T ⧸ U.subgroupOf T)
      (fun t ↦ μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ)) x :=
  Subtype.val_injective.extend_apply _ _ x

/-- Off the fixed subgroup of {lean}`U`, viewed as a subgroup of {lean}`T`, the step vanishes. -/
@[simp]
theorem glaubermanStep_apply_of_notMem (U T : Subgroup S) [(U.subgroupOf T).Normal] (μ : Γ → k)
    {x : Γ} (hx : x ∉ FixedPoints.subgroup (U.subgroupOf T) Γ) : glaubermanStep U T μ x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- For $`U \le T`, on $`C_{\Gamma}(U)` the step is the inverse cyclic correspondent of the
restriction of {lean}`μ`. -/
theorem glaubermanStep_apply_of_mem_fixedPoints {U T : Subgroup S} [(U.subgroupOf T).Normal]
    (hUT : U ≤ T) (μ : Γ → k) {x : Γ} (hx : x ∈ FixedPoints.subgroup U Γ) :
    glaubermanStep U T μ x = cyclicCorrespondentInv (T ⧸ U.subgroupOf T)
      (fun t ↦ μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ))
      (⟨x, by rwa [FixedPoints.subgroup_subgroupOf hUT]⟩ :
        FixedPoints.subgroup (U.subgroupOf T) Γ) :=
  glaubermanStep_apply_coe U T μ ⟨x, _⟩

/-- For $`U \le T`, the step vanishes off $`C_{\Gamma}(U)`. -/
theorem glaubermanStep_apply_of_notMem_fixedPoints {U T : Subgroup S} [(U.subgroupOf T).Normal]
    (hUT : U ≤ T) (μ : Γ → k) {x : Γ} (hx : x ∉ FixedPoints.subgroup U Γ) :
    glaubermanStep U T μ x = 0 :=
  glaubermanStep_apply_of_notMem U T μ (by rwa [FixedPoints.subgroup_subgroupOf hUT])

/-- The restriction to $`C_{\Gamma}(T)` of {lean}`μ`, read on the fixed points of
{lean}`T ⧸ U.subgroupOf T` in the fixed subgroup of {lean}`U`, viewed as a subgroup of {lean}`T`
(this is $`C_{\Gamma}(U)` when $`U \le T`), is an irreducible character there when it is one of
$`C_{\Gamma}(T)`. -/
theorem _root_.Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters (U T : Subgroup S)
    [(U.subgroupOf T).Normal] {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    (fun t : FixedPoints.subgroup (T ⧸ U.subgroupOf T) (FixedPoints.subgroup (U.subgroupOf T) Γ) ↦
      μ ((t : FixedPoints.subgroup (U.subgroupOf T) Γ) : Γ)) ∈ irreducibleCharacters k _ :=
  by simpa only [Function.comp_def, FixedPoints.coe_subgroupQuotientEquiv] using
    (MulEquiv.comp_mem_irreducibleCharacters_iff
      (FixedPoints.subgroupQuotientEquiv (H := U.subgroupOf T) (α := Γ))).2 hμ

namespace GroupCompositionSeries

variable (s : GroupCompositionSeries S)

/-- *The stages of Glauberman's composition-series construction* (Glauberman 1968, Definition (a),
p. 1477). For a character {lean}`θ` of $`C_{\Gamma}(S)`, the stage at the top of the series is
{lean}`θ`, extended by zero to {lean}`Γ`, and the stage at $`S_i` is
{name}`TauCeti.glaubermanStep` for $`S_i` and $`S_{i+1}` applied to the stage at $`S_{i+1}`. Its
restriction to $`C_{\Gamma}(S_i)` is an irreducible character when {lean}`S` is solvable of order
coprime to $`|\Gamma|` and {lean}`θ` is irreducible
({forward}`TauCeti.GroupCompositionSeries.glaubermanStage_mem_irreducibleCharacters`). -/
noncomputable def glaubermanStage (θ : FixedPoints.subgroup S Γ → k)
    (i : Fin (s.length + 1)) : Γ → k :=
  Fin.reverseInduction (motive := fun _ ↦ Γ → k)
    (Function.extend (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ)) θ 0)
    (fun i μ ↦ glaubermanStep (s i.castSucc) (s i.succ) μ) i

/-- *Glauberman's character $`\Lambda(\theta)` of {lean}`Γ`* attached to a composition series of
{lean}`S` and a character {lean}`θ` of $`C_{\Gamma}(S)`: the bottom stage of the construction, on
$`C_{\Gamma}(1) = \Gamma` (Glauberman 1968, Definition (a), p. 1477). -/
noncomputable def glaubermanLift (θ : FixedPoints.subgroup S Γ → k) : Γ → k :=
  s.glaubermanStage θ 0

/-- The stage at the bottom of the series is Glauberman's character $`\Lambda(\theta)`. -/
theorem glaubermanStage_zero (θ : FixedPoints.subgroup S Γ → k) :
    s.glaubermanStage θ 0 = s.glaubermanLift θ :=
  (rfl)

/-- The stage at the top of the series is {lean}`θ`, extended by zero to {lean}`Γ`. -/
theorem glaubermanStage_last (θ : FixedPoints.subgroup S Γ → k) :
    s.glaubermanStage θ (Fin.last s.length) =
      Function.extend (fun x : FixedPoints.subgroup S Γ ↦ (x : Γ)) θ 0 :=
  Fin.reverseInduction_last

/-- The stage at $`S_i` is the step from $`S_{i+1}` to $`S_i` applied to the stage at $`S_{i+1}`. -/
@[simp]
theorem glaubermanStage_castSucc (θ : FixedPoints.subgroup S Γ → k) (i : Fin s.length) :
    s.glaubermanStage θ i.castSucc =
      glaubermanStep (s i.castSucc) (s i.succ) (s.glaubermanStage θ i.succ) :=
  Fin.reverseInduction_castSucc i

/-- The fixed subgroup of the top of a composition series is $`C_{\Gamma}(S)`. -/
private theorem fixedPoints_subgroup_apply_last :
    FixedPoints.subgroup (s (Fin.last s.length)) Γ = FixedPoints.subgroup S Γ := by
  rw [s.apply_last, FixedPoints.subgroup_top]

/-- The fixed subgroup of the bottom of a composition series is {lean}`Γ`. -/
private theorem fixedPoints_subgroup_apply_zero :
    FixedPoints.subgroup (s 0) Γ = ⊤ := by
  rw [s.apply_zero, FixedPoints.subgroup_bot]

/-- The stage at the top of the series restricts to {lean}`θ` on $`C_{\Gamma}(S)`. -/
@[simp]
theorem glaubermanStage_last_apply (θ : FixedPoints.subgroup S Γ → k)
    (x : FixedPoints.subgroup S Γ) : s.glaubermanStage θ (Fin.last s.length) x = θ x := by
  rw [glaubermanStage_last]
  exact Subtype.val_injective.extend_apply _ _ x

/-- The stage at the top of the series vanishes off $`C_{\Gamma}(S)`. -/
theorem glaubermanStage_last_apply_of_notMem (θ : FixedPoints.subgroup S Γ → k) {x : Γ}
    (hx : x ∉ FixedPoints.subgroup S Γ) : s.glaubermanStage θ (Fin.last s.length) x = 0 := by
  rw [glaubermanStage_last]
  exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- Every stage vanishes off its subgroup: the stage at $`S_i` is zero off $`C_{\Gamma}(S_i)`. -/
theorem glaubermanStage_apply_of_notMem (θ : FixedPoints.subgroup S Γ → k)
    (i : Fin (s.length + 1)) {x : Γ} (hx : x ∉ FixedPoints.subgroup (s i) Γ) :
    s.glaubermanStage θ i x = 0 := by
  induction i using Fin.lastCases with
  | last =>
    rw [s.fixedPoints_subgroup_apply_last] at hx
    exact s.glaubermanStage_last_apply_of_notMem θ hx
  | cast i =>
    rw [glaubermanStage_castSucc]
    exact glaubermanStep_apply_of_notMem_fixedPoints (s.step i).lt.le _ hx

/-- Two stages at $`S_i` are equal as soon as they agree on $`C_{\Gamma}(S_i)`, since both vanish
off it. -/
theorem glaubermanStage_eq_of_eqOn {θ η : FixedPoints.subgroup S Γ → k} {i : Fin (s.length + 1)}
    (h : Set.EqOn (s.glaubermanStage θ i) (s.glaubermanStage η i) (FixedPoints.subgroup (s i) Γ)) :
    s.glaubermanStage θ i = s.glaubermanStage η i := by
  funext x
  by_cases hx : x ∈ FixedPoints.subgroup (s i) Γ
  · exact h hx
  · rw [s.glaubermanStage_apply_of_notMem θ i hx, s.glaubermanStage_apply_of_notMem η i hx]

end GroupCompositionSeries

variable [IsAlgClosed k] [CharZero k] [Finite Γ]

/-- *One step preserves irreducibility.* If $`T / U` is cyclic and {lean}`T` has order coprime to
$`|\Gamma|`, and the restriction of {lean}`μ` to $`C_{\Gamma}(T)` is an irreducible character, then
the restriction of {lean}`glaubermanStep U T μ` to $`C_{\Gamma}(U)` is an irreducible character. -/
theorem glaubermanStep_mem_irreducibleCharacters {U T : Subgroup S} [Finite T]
    [(U.subgroupOf T).Normal]
    [IsCyclic (T ⧸ U.subgroupOf T)] (hUT : U ≤ T) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {μ : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ)) :
    (fun x : FixedPoints.subgroup U Γ ↦ glaubermanStep U T μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup U Γ) := by
  rw [← restrict_mem_irreducibleCharacters_congr (FixedPoints.subgroup_subgroupOf hUT)]
  simp only [glaubermanStep_apply_coe]
  exact (mem_invariantIrreducibleCharacters_iff.1
    (cyclicCorrespondentInv_mem_invariantIrreducibleCharacters
      (FixedPoints.coprime_natCard_quotient hcop)
      (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ))).1

/-- *One step is injective.* Two functions whose restrictions to $`C_{\Gamma}(T)` are irreducible
characters, and whose steps agree on $`C_{\Gamma}(U)`, agree on $`C_{\Gamma}(T)`. -/
theorem eqOn_of_eqOn_glaubermanStep {U T : Subgroup S} [Finite T] [(U.subgroupOf T).Normal]
    [IsCyclic (T ⧸ U.subgroupOf T)] (hUT : U ≤ T) (hcop : (Nat.card Γ).Coprime (Nat.card T))
    {μ ν : Γ → k}
    (hμ : (fun x : FixedPoints.subgroup T Γ ↦ μ x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (hν : (fun x : FixedPoints.subgroup T Γ ↦ ν x) ∈
      irreducibleCharacters k (FixedPoints.subgroup T Γ))
    (h : Set.EqOn (glaubermanStep U T μ) (glaubermanStep U T ν) (FixedPoints.subgroup U Γ)) :
    Set.EqOn μ ν (FixedPoints.subgroup T Γ) := by
  have hcop' := FixedPoints.coprime_natCard_quotient (α := Γ) (H := U.subgroupOf T) hcop
  have heq := (cyclicCorrespondentInv_bijOn hcop').injOn
    (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hμ)
    (Subgroup.restrict_quotientFixedPoints_mem_irreducibleCharacters U T hν) <| funext fun x ↦ by
      rw [← glaubermanStep_apply_coe, ← glaubermanStep_apply_coe]
      exact h (by rw [← FixedPoints.subgroup_subgroupOf hUT]; exact x.property)
  intro x hx
  simpa only [FixedPoints.coe_coe_subgroupQuotientEquiv_symm] using
    congrFun heq ((FixedPoints.subgroupQuotientEquiv (H := U.subgroupOf T) (α := Γ)).symm ⟨x, hx⟩)

namespace GroupCompositionSeries

variable [Finite S] (s : GroupCompositionSeries S) [Group.IsSolvable S]

/-- *Every stage is irreducible.* For {lean}`S` solvable of order coprime to $`|\Gamma|` and an
irreducible character {lean}`θ` of $`C_{\Gamma}(S)`, the stage $`\theta_i` of Glauberman's
construction restricts to an irreducible character of $`C_{\Gamma}(S_i)`. -/
theorem glaubermanStage_mem_irreducibleCharacters (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (i : Fin (s.length + 1)) :
    (fun x : FixedPoints.subgroup (s i) Γ ↦ s.glaubermanStage θ i x) ∈
      irreducibleCharacters k (FixedPoints.subgroup (s i) Γ) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [restrict_mem_irreducibleCharacters_congr s.fixedPoints_subgroup_apply_last]
    simpa only [glaubermanStage_last_apply] using hθ
  | cast i ih =>
    have := s.isCyclic_quotient i
    rw [glaubermanStage_castSucc]
    exact glaubermanStep_mem_irreducibleCharacters (s.step i).lt.le
      (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card) ih

/-- *Glauberman's character $`\Lambda(\theta)` is irreducible* (Glauberman 1968, Definition (a), p.
1477): for {lean}`S` solvable of order coprime to $`|\Gamma|` and an irreducible character {lean}`θ`
of $`C_{\Gamma}(S)`, the character $`\Lambda(\theta)` built along any composition series of
{lean}`S` is an irreducible character of {lean}`Γ`. -/
theorem glaubermanLift_mem_irreducibleCharacters (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ ∈ irreducibleCharacters k Γ := by
  have h := s.glaubermanStage_mem_irreducibleCharacters hcop hθ 0
  rw [restrict_mem_irreducibleCharacters_congr s.fixedPoints_subgroup_apply_zero] at h
  exact (topEquiv (G := Γ)).comp_mem_irreducibleCharacters_iff.1 h

/-- *Glauberman's construction is injective* on the irreducible characters of $`C_{\Gamma}(S)`, for
{lean}`S` solvable of order coprime to $`|\Gamma|` and any composition series of {lean}`S`. -/
theorem glaubermanLift_injOn (hcop : (Nat.card Γ).Coprime (Nat.card S)) :
    Set.InjOn (s.glaubermanLift (k := k) (Γ := Γ))
      (irreducibleCharacters k (FixedPoints.subgroup S Γ)) := by
  intro θ hθ η hη h
  -- The stages of `θ` and `η` agree on `C_Γ(S_i)` for every `i`, by induction up the series.
  have key : ∀ i : Fin (s.length + 1), Set.EqOn (s.glaubermanStage θ i)
      (s.glaubermanStage η i) (FixedPoints.subgroup (s i) Γ) := by
    intro i
    induction i using Fin.induction with
    | zero => exact fun x _ ↦ congrFun h x
    | succ i ih =>
      have := s.isCyclic_quotient i
      rw [glaubermanStage_castSucc, glaubermanStage_castSucc] at ih
      exact eqOn_of_eqOn_glaubermanStep (s.step i).lt.le
        (hcop.coprime_dvd_right (s i.succ).card_subgroup_dvd_card)
        (s.glaubermanStage_mem_irreducibleCharacters hcop hθ i.succ)
        (s.glaubermanStage_mem_irreducibleCharacters hcop hη i.succ) ih
  funext x
  rw [← s.glaubermanStage_last_apply θ x, ← s.glaubermanStage_last_apply η x]
  exact key _ (by rw [s.fixedPoints_subgroup_apply_last]; exact x.property)

end GroupCompositionSeries

end TauCeti
