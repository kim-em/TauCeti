/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Wohlfahrt
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
import TauCeti.NumberTheory.ModularForms.WithCenter
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence closure of a subgroup of $`\operatorname{SL}_2(\mathbb{Z})`

The *congruence closure*
{forward_lean (ns := CongruenceSubgroup.IsCongruenceSubgroup)}`congruenceClosure Γ` of
$`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` is the intersection of all congruence subgroups of
$`\operatorname{SL}(2, \mathbb{Z})` containing $`\Gamma`. It is a {name}`ClosureOperator` on
$`\operatorname{Subgroup}(\operatorname{SL}(2, \mathbb{Z}))` commuting with conjugation and with
adjoining $`-I` ({name}`Subgroup.withCenter`).

When $`\Gamma` has nonzero strict level — in particular, whenever $`\Gamma` has finite index — the
strict form of Wohlfahrt's theorem identifies this intersection in finite terms: every congruence
subgroup containing $`\Gamma` has strict level dividing {name}`Subgroup.strictLevel` of Γ and
therefore contains $`\Gamma(\operatorname{strictLevel}(\Gamma))`, while
$`\Gamma \sqcup \Gamma(\operatorname{strictLevel}(\Gamma))` is itself a congruence subgroup
containing $`\Gamma`. Thus
$`\operatorname{congruenceClosure}(\Gamma) = \Gamma \sqcup \Gamma(\operatorname{strictLevel}(\Gamma))`
({forward}`Subgroup.congruenceClosure_eq_sup_Gamma`), it is the preimage in
$`\operatorname{SL}(2, \mathbb{Z})` of the image of $`\Gamma` in
$`\operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})` at $`N = \operatorname{strictLevel}(\Gamma)` and at
every nonzero multiple of $`\operatorname{strictLevel}(\Gamma)`
({forward}`Subgroup.congruenceClosure_eq_comap_map_intCast_zmod`,
{forward}`Subgroup.congruenceClosure_eq_comap_map_intCast_zmod_of_dvd`), and $`\Gamma` is a
congruence subgroup if and only if
{forward_lean (ns := CongruenceSubgroup.IsCongruenceSubgroup)}`congruenceClosure Γ = Γ`
({forward}`Subgroup.congruenceClosure_eq_self_iff`).

Two extreme cases occur among noncongruence subgroups:
* {forward_lean (ns := CongruenceSubgroup.IsCongruenceSubgroup)}`congruenceClosure Γ = ⊤` holds if
  and only if $`\Gamma` surjects onto $`\operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})` for any
  nonzero multiple $`N` of $`\operatorname{strictLevel}(\Gamma)`
  ({forward}`Subgroup.congruenceClosure_eq_top_iff_of_dvd`,
  {forward}`Subgroup.congruenceClosure_eq_top_iff`), in which case $`\Gamma` surjects onto
  $`\operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})` at every nonzero modulus $`N`
  ({forward}`Subgroup.map_map_intCast_zmod_eq_top_of_congruenceClosure_eq_top`);
* if $`\Gamma \cdot \{\pm I\}` is a congruence subgroup while $`\Gamma` itself is not (a
  noncongruence lift of a projective congruence group), then
  $`\operatorname{congruenceClosure}(\Gamma) = \Gamma \cdot \{\pm I\}`
  ({forward}`Subgroup.congruenceClosure_eq_withCenter_of_not_isCongruenceSubgroup`).

## Main definitions and results

* {forward}`CongruenceSubgroup.congruenceClosure`: the closure operator on
  $`\operatorname{Subgroup}(\operatorname{SL}(2, \mathbb{Z}))` sending $`\Gamma` to the intersection
  of all congruence subgroups containing $`\Gamma`; its Moore closure properties are the
  {name}`ClosureOperator` API ({name}`ClosureOperator.le_closure`, {name}`ClosureOperator.monotone`,
  {name}`ClosureOperator.idempotent`, {name}`ClosureOperator.closure_min`, ...).
* {forward}`CongruenceSubgroup.IsCongruenceSubgroup.congruenceClosure_isClosed`: congruence
  subgroups are closed for {forward}`CongruenceSubgroup.congruenceClosure`.
* {forward}`Subgroup.pointwise_smul_congruenceClosure`,
  {forward}`Subgroup.instNormalCongruenceClosure`, {forward}`Subgroup.congruenceClosure_withCenter`:
  compatibility with conjugation, normality, and adjoining $`\{\pm I\}`.
* {forward}`Subgroup.congruenceClosure_eq_sup_Gamma_of_dvd`,
  {forward}`Subgroup.congruenceClosure_eq_sup_Gamma`:
  $`\operatorname{congruenceClosure}(\Gamma) = \Gamma \sqcup \Gamma(N)` for every nonzero multiple
  $`N` of $`\operatorname{strictLevel}(\Gamma)`, and in particular
  $`\Gamma \sqcup \Gamma(\operatorname{strictLevel}(\Gamma))` when
  $`\operatorname{strictLevel}(\Gamma) \ne 0`.
* {forward}`Subgroup.isCongruenceSubgroup_congruenceClosure`,
  {forward}`Subgroup.instFiniteIndexCongruenceClosure`,
  {forward}`Subgroup.congruenceClosure_eq_self_iff`: for
  $`\operatorname{strictLevel}(\Gamma) \ne 0`, the congruence closure is a congruence subgroup
  (hence of finite index), and equals $`\Gamma` iff $`\Gamma` is congruence.
* {forward}`Subgroup.map_map_intCast_zmod_congruenceClosure`,
  {forward}`Subgroup.congruenceClosure_eq_comap_map_intCast_zmod_of_dvd`,
  {forward}`Subgroup.congruenceClosure_eq_comap_map_intCast_zmod`: $`\Gamma` and
  {forward_lean (ns := CongruenceSubgroup.IsCongruenceSubgroup)}`congruenceClosure Γ` have identical
  images in $`\operatorname{SL}(2, \mathbb{Z}/N\mathbb{Z})` for every nonzero $`N`, and the closure
  is the preimage of that image whenever $`\operatorname{strictLevel}(\Gamma) \mid N`.
* {forward}`Subgroup.map_map_intCast_zmod_eq_top_of_congruenceClosure_eq_top`,
  {forward}`Subgroup.congruenceClosure_eq_top_iff_of_dvd`,
  {forward}`Subgroup.congruenceClosure_eq_top_iff`,
  {forward}`Subgroup.congruenceClosure_eq_withCenter_of_not_isCongruenceSubgroup`,
  {forward}`Subgroup.congruenceClosure_eq_self_or_withCenter`: characterizations of full congruence
  closure and of congruence closures of lifts of projective congruence groups.
* {forward}`Subgroup.congruenceClosure_bot`, {forward}`Subgroup.congruenceClosure_eq_bot_iff`,
  {forward}`CongruenceSubgroup.congruenceClosure_Gamma`,
  {forward}`CongruenceSubgroup.congruenceClosure_Gamma0`,
  {forward}`CongruenceSubgroup.congruenceClosure_Gamma1`,
  {forward}`Subgroup.congruenceClosure_normalClosure_T_pow`: evaluations on $`\bot`, $`\Gamma(N)`,
  $`\Gamma_0(N)`, $`\Gamma_1(N)` and {name}`Subgroup.normalClosure` of $`\{T^N\}` at every
  $`N : \mathbb{N}` ($`0` included).

## References

* K. Wohlfahrt, _An extension of F. Klein's level concept_, Illinois J. Math. 8 (1964), 529–535.
* I. Kiming, M. Schütt and H. A. Verrill, _Lifts of projective congruence groups_,
  J. London Math. Soc. 83 (2011), 96–120, §3.
* G. Berger, _Hecke operators on noncongruence subgroups_, C. R. Acad. Sci. Paris Sér. I 319
  (1994), 915–919.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups Pointwise

namespace CongruenceSubgroup

/-- The *congruence closure* on subgroups of $`\operatorname{SL}(2, \mathbb{Z})`: the closure
operator sending $`\Gamma` to the intersection of all congruence subgroups of
$`\operatorname{SL}(2, \mathbb{Z})` containing $`\Gamma`. -/
def congruenceClosure : ClosureOperator (Subgroup SL(2, ℤ)) :=
  .mk₂ (fun Γ ↦ ⨅ (Δ : Subgroup SL(2, ℤ)) (_ : IsCongruenceSubgroup Δ) (_ : Γ ≤ Δ), Δ)
    (fun _ ↦ le_iInf₂ fun _ _ ↦ le_iInf id)
    (fun _ _ h ↦ le_iInf₂ fun Δ hΔ ↦ le_iInf fun hle ↦ iInf₂_le_of_le Δ hΔ <|
      iInf_le _ (h.trans ((iInf₂_le Δ hΔ).trans (iInf_le _ hle))))

/-- Unfolding lemma for {name}`CongruenceSubgroup.congruenceClosure`. -/
theorem congruenceClosure_def (Γ : Subgroup SL(2, ℤ)) :
    congruenceClosure Γ =
      ⨅ (Δ : Subgroup SL(2, ℤ)) (_ : IsCongruenceSubgroup Δ) (_ : Γ ≤ Δ), Δ := (rfl)

/-- An element of $`\operatorname{SL}(2, \mathbb{Z})` belongs to {lean}`congruenceClosure Γ` if and
only if it belongs to every congruence subgroup containing {lean}`Γ`. -/
theorem mem_congruenceClosure_iff {Γ : Subgroup SL(2, ℤ)} {γ : SL(2, ℤ)} :
    γ ∈ congruenceClosure Γ ↔
      ∀ Δ : Subgroup SL(2, ℤ), IsCongruenceSubgroup Δ → Γ ≤ Δ → γ ∈ Δ := by
  simp [congruenceClosure_def]

/-- A congruence subgroup is closed for {name}`CongruenceSubgroup.congruenceClosure`. -/
theorem IsCongruenceSubgroup.congruenceClosure_isClosed
    {Γ : Subgroup SL(2, ℤ)} (hΓ : IsCongruenceSubgroup Γ) : congruenceClosure.IsClosed Γ :=
  congruenceClosure.isClosed_iff.mpr <| le_antisymm
    (fun _ hγ ↦ mem_congruenceClosure_iff.mp hγ Γ hΓ le_rfl) (congruenceClosure.le_closure Γ)

end CongruenceSubgroup

namespace Subgroup

/-- The strict level of {lean}`congruenceClosure Γ` divides the strict level of {lean}`Γ`. -/
theorem strictLevel_congruenceClosure_dvd (Γ : Subgroup SL(2, ℤ)) :
    (congruenceClosure Γ).strictLevel ∣ Γ.strictLevel :=
  strictLevel_dvd_of_le (congruenceClosure.le_closure Γ)

/-! ### Conjugation, normality, and adjoining $`\{\pm I\}` -/

private lemma pointwise_smul_congruenceClosure_le (g : ConjAct SL(2, ℤ))
    (Γ : Subgroup SL(2, ℤ)) : g • congruenceClosure Γ ≤ congruenceClosure (g • Γ) := by
  rw [congruenceClosure_def (g • Γ)]
  exact le_iInf fun Δ ↦ le_iInf₂ fun hΔ hle ↦
    pointwise_smul_subset_iff.mpr <| ClosureOperator.closure_min
      (pointwise_smul_subset_iff.mp hle) (conj_cong_is_cong g⁻¹ Δ hΔ).congruenceClosure_isClosed

/-- Conjugation in $`\operatorname{SL}(2, \mathbb{Z})` commutes with
{name}`CongruenceSubgroup.congruenceClosure`. -/
theorem pointwise_smul_congruenceClosure (g : ConjAct SL(2, ℤ)) (Γ : Subgroup SL(2, ℤ)) :
    g • congruenceClosure Γ = congruenceClosure (g • Γ) := by
  refine le_antisymm (pointwise_smul_congruenceClosure_le g Γ) ?_
  simpa using (pointwise_smul_le_pointwise_smul_iff (a := g)).mpr
    (pointwise_smul_congruenceClosure_le g⁻¹ (g • Γ))

/-- The congruence closure of a normal subgroup of $`\operatorname{SL}(2, \mathbb{Z})` is normal. -/
instance instNormalCongruenceClosure (Γ : Subgroup SL(2, ℤ)) [Γ.Normal] :
    (congruenceClosure Γ).Normal where
  conj_mem γ hγ g := by
    have hact : ConjAct.toConjAct g • congruenceClosure Γ = congruenceClosure Γ := by
      rw [pointwise_smul_congruenceClosure, Normal.conjAct ‹Γ.Normal›]
    rw [← hact]
    exact smul_mem_pointwise_smul γ (ConjAct.toConjAct g) _ hγ

private lemma mem_congruenceClosure_of_mem_withCenter_of_mem
    {Γ Δ₀ : Subgroup SL(2, ℤ)} (hΔ₀ : IsCongruenceSubgroup Δ₀) (hle₀ : Γ ≤ Δ₀)
    (hneg₀ : (-1 : SL(2, ℤ)) ∉ Δ₀) {x : SL(2, ℤ)}
    (hx : x ∈ congruenceClosure Γ.withCenter) (hx₀ : x ∈ Δ₀) :
    x ∈ congruenceClosure Γ := by
  refine mem_congruenceClosure_iff.mpr fun Δ hΔ hle ↦ ?_
  have hwc : Γ.withCenter ≤ (Δ ⊓ Δ₀).withCenter :=
    withCenter_le_iff.mpr ⟨(le_inf hle hle₀).trans (Δ ⊓ Δ₀).le_withCenter, center_le_withCenter _⟩
  obtain ⟨y, hy, rfl | hxy⟩ := mem_withCenter_iff_exists_eq_or_eq_neg.mp
    (mem_congruenceClosure_iff.mp hx _ (hΔ.inf hΔ₀).withCenter hwc)
  · exact hy.1
  · exact absurd (by simpa [hxy] using mul_mem hx₀ (inv_mem hy.2)) hneg₀

/-- Adjoining $`\{\pm I\}` commutes with {name}`congruenceClosure`, unconditionally on {lean}`Γ`. -/
@[simp]
theorem congruenceClosure_withCenter (Γ : Subgroup SL(2, ℤ)) :
    congruenceClosure Γ.withCenter = (congruenceClosure Γ).withCenter := by
  refine le_antisymm (fun γ hγ ↦ ?_)
    (withCenter_le_iff.mpr
      ⟨congruenceClosure.monotone Γ.le_withCenter,
        Γ.center_le_withCenter.trans (congruenceClosure.le_closure Γ.withCenter)⟩)
  by_cases hneg : (-1 : SL(2, ℤ)) ∈ congruenceClosure Γ
  · exact (congruenceClosure Γ).le_withCenter (mem_congruenceClosure_iff.mpr fun Δ hΔ hle ↦
      mem_congruenceClosure_iff.mp hγ Δ hΔ (withCenter_le_iff.mpr
        ⟨hle, center_le_iff_neg_one_mem.mpr (mem_congruenceClosure_iff.mp hneg Δ hΔ hle)⟩))
  · rw [mem_congruenceClosure_iff] at hneg
    push Not at hneg
    obtain ⟨Δ₀, hΔ₀, hle₀, hneg₀⟩ := hneg
    have hwc₀ : Γ.withCenter ≤ Δ₀.withCenter :=
      withCenter_le_iff.mpr ⟨hle₀.trans Δ₀.le_withCenter, Δ₀.center_le_withCenter⟩
    obtain ⟨δ, hδ, rfl | rfl⟩ := mem_withCenter_iff_exists_eq_or_eq_neg.mp
      (mem_congruenceClosure_iff.mp hγ _ hΔ₀.withCenter hwc₀)
    · exact (congruenceClosure Γ).le_withCenter
        (mem_congruenceClosure_of_mem_withCenter_of_mem hΔ₀ hle₀ hneg₀ hγ hδ)
    · have hneg_mem : (-1 : SL(2, ℤ)) ∈ congruenceClosure Γ.withCenter :=
        congruenceClosure.le_closure Γ.withCenter
          (center_le_iff_neg_one_mem.mp Γ.center_le_withCenter)
      have hδ' : δ ∈ congruenceClosure Γ.withCenter := by simpa using mul_mem hneg_mem hγ
      exact mem_withCenter_iff_exists_eq_or_eq_neg.mpr
        ⟨δ, mem_congruenceClosure_of_mem_withCenter_of_mem hΔ₀ hle₀ hneg₀ hδ' hδ, Or.inr rfl⟩

/-! ### Explicit Wohlfahrt description of the congruence closure -/

/-- *Explicit formula for the congruence closure*: for every nonzero multiple {lean}`N` of
{lean}`Γ.strictLevel`, {lean}`congruenceClosure Γ` equals $`\Gamma \sqcup \Gamma(N)`. -/
theorem congruenceClosure_eq_sup_Gamma_of_dvd {Γ : Subgroup SL(2, ℤ)} {N : ℕ} [NeZero N]
    (hdvd : Γ.strictLevel ∣ N) : congruenceClosure Γ = Γ ⊔ Gamma N := by
  refine le_antisymm
    (ClosureOperator.closure_min le_sup_left (isCongruenceSubgroup_trans _ _ le_sup_right
      (Gamma_is_cong_sub N)).congruenceClosure_isClosed)
    (sup_le (congruenceClosure.le_closure Γ) fun γ hγ ↦
      mem_congruenceClosure_iff.mpr fun Δ hΔ hle ↦ ?_)
  exact hΔ.Gamma_le_iff_strictLevel_dvd.mpr ((strictLevel_dvd_of_le hle).trans hdvd) hγ

/-- When {lean}`Γ` has nonzero strict level (in particular, when {lean}`Γ` has finite index), its
congruence closure is {lean}`Γ ⊔ Γ(Γ.strictLevel)`. -/
theorem congruenceClosure_eq_sup_Gamma (Γ : Subgroup SL(2, ℤ)) [NeZero Γ.strictLevel] :
    congruenceClosure Γ = Γ ⊔ Gamma Γ.strictLevel :=
  congruenceClosure_eq_sup_Gamma_of_dvd dvd_rfl

/-- When {lean}`Γ` has nonzero strict level (in particular, when {lean}`Γ` has finite index),
{lean}`congruenceClosure Γ` is a congruence subgroup. -/
@[simp]
theorem isCongruenceSubgroup_congruenceClosure (Γ : Subgroup SL(2, ℤ)) [NeZero Γ.strictLevel] :
    IsCongruenceSubgroup (congruenceClosure Γ) := by
  rw [congruenceClosure_eq_sup_Gamma]
  exact isCongruenceSubgroup_trans _ _ le_sup_right (Gamma_is_cong_sub Γ.strictLevel)

/-- When {lean}`Γ` has nonzero strict level, {lean}`congruenceClosure Γ` has finite index in
$`\operatorname{SL}(2, \mathbb{Z})`. -/
instance instFiniteIndexCongruenceClosure (Γ : Subgroup SL(2, ℤ)) [NeZero Γ.strictLevel] :
    (congruenceClosure Γ).FiniteIndex :=
  (isCongruenceSubgroup_congruenceClosure Γ).finiteIndex

/-- For {lean}`Γ` of nonzero strict level (in particular, of finite index), {lean}`Γ` equals its
congruence closure if and only if {lean}`Γ` is a congruence subgroup. The hypothesis
{lean}`[NeZero Γ.strictLevel]` is genuine: $`\bot`, $`\Gamma_0(0)` and $`\Gamma_1(0)` equal their
congruence closures while having strict level $`0` and infinite index. -/
theorem congruenceClosure_eq_self_iff (Γ : Subgroup SL(2, ℤ)) [NeZero Γ.strictLevel] :
    congruenceClosure Γ = Γ ↔ IsCongruenceSubgroup Γ :=
  ⟨fun h ↦ h ▸ isCongruenceSubgroup_congruenceClosure Γ,
    fun h ↦ h.congruenceClosure_isClosed.closure_eq⟩

/-- When {lean}`Γ₁` has nonzero strict level, {name}`congruenceClosure` distributes over binary
suprema. -/
theorem congruenceClosure_sup (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) [NeZero Γ₁.strictLevel] :
    congruenceClosure (Γ₁ ⊔ Γ₂) = congruenceClosure Γ₁ ⊔ congruenceClosure Γ₂ :=
  le_antisymm
    (ClosureOperator.closure_min
      (sup_le_sup (congruenceClosure.le_closure Γ₁) (congruenceClosure.le_closure Γ₂))
      (isCongruenceSubgroup_trans _ _ le_sup_left
        (isCongruenceSubgroup_congruenceClosure Γ₁)).congruenceClosure_isClosed)
    (congruenceClosure.closure_sup_closure_le Γ₁ Γ₂)

/-! ### Reduction modulo $`N` -/

/-- Any subgroup $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` and its congruence closure have the
exact same image in {lean}`SL(2, ZMod N)` for every nonzero modulus {lean}`N`. -/
@[simp]
theorem map_map_intCast_zmod_congruenceClosure (Γ : Subgroup SL(2, ℤ)) (N : ℕ) [NeZero N] :
    (congruenceClosure Γ).map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))) =
      Γ.map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))) := by
  refine le_antisymm (map_le_iff_le_comap.mpr ?_) (map_mono (congruenceClosure.le_closure Γ))
  rw [comap_map_eq, ker_map_intCast_zmod]
  exact ClosureOperator.closure_min le_sup_left
    (isCongruenceSubgroup_trans _ _ le_sup_right (Gamma_is_cong_sub N)).congruenceClosure_isClosed

/-- For every nonzero multiple {lean}`N` of {lean}`Γ.strictLevel`, {lean}`congruenceClosure Γ` is
the preimage in $`\operatorname{SL}(2, \mathbb{Z})` of the image of {lean}`Γ` in
{lean}`SL(2, ZMod N)`. -/
theorem congruenceClosure_eq_comap_map_intCast_zmod_of_dvd {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    [NeZero N] (hdvd : Γ.strictLevel ∣ N) :
    congruenceClosure Γ =
      (Γ.map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)))).comap
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))) := by
  rw [comap_map_eq, ker_map_intCast_zmod, congruenceClosure_eq_sup_Gamma_of_dvd hdvd]

/-- When {lean}`Γ` has nonzero strict level, {lean}`congruenceClosure Γ` is the preimage in
$`\operatorname{SL}(2, \mathbb{Z})` of the image of {lean}`Γ` in {lean}`SL(2, ZMod Γ.strictLevel)`.
-/
theorem congruenceClosure_eq_comap_map_intCast_zmod (Γ : Subgroup SL(2, ℤ))
    [NeZero Γ.strictLevel] :
    congruenceClosure Γ =
      (Γ.map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Γ.strictLevel)))).comap
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Γ.strictLevel))) :=
  congruenceClosure_eq_comap_map_intCast_zmod_of_dvd dvd_rfl

/-! ### Extreme behaviours: full congruence closure and noncongruence lifts -/

/-- If {lean}`congruenceClosure Γ = ⊤`, then {lean}`Γ` surjects onto {lean}`SL(2, ZMod N)` at every
nonzero modulus {lean}`N`. -/
theorem map_map_intCast_zmod_eq_top_of_congruenceClosure_eq_top {Γ : Subgroup SL(2, ℤ)}
    (h : congruenceClosure Γ = ⊤) (N : ℕ) [NeZero N] :
    Γ.map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))) = ⊤ := by
  rw [← map_map_intCast_zmod_congruenceClosure, h]
  exact map_top_of_surjective _ map_intCast_zmod_surjective

/-- For every nonzero multiple {lean}`N` of {lean}`Γ.strictLevel`, {lean}`congruenceClosure Γ = ⊤`
holds if and only if {lean}`Γ` surjects onto {lean}`SL(2, ZMod N)`. -/
theorem congruenceClosure_eq_top_iff_of_dvd {Γ : Subgroup SL(2, ℤ)} {N : ℕ} [NeZero N]
    (hdvd : Γ.strictLevel ∣ N) :
    congruenceClosure Γ = ⊤ ↔
      Γ.map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))) = ⊤ :=
  ⟨fun h ↦ map_map_intCast_zmod_eq_top_of_congruenceClosure_eq_top h N, fun h ↦ by
    rw [congruenceClosure_eq_comap_map_intCast_zmod_of_dvd hdvd, h, comap_top]⟩

/-- When {lean}`Γ` has nonzero strict level, its congruence closure is all of
$`\operatorname{SL}(2, \mathbb{Z})` if and only if {lean}`Γ` surjects onto
{lean}`SL(2, ZMod Γ.strictLevel)`. -/
theorem congruenceClosure_eq_top_iff (Γ : Subgroup SL(2, ℤ)) [NeZero Γ.strictLevel] :
    congruenceClosure Γ = ⊤ ↔
      Γ.map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Γ.strictLevel))) = ⊤ :=
  congruenceClosure_eq_top_iff_of_dvd dvd_rfl

/-- *Congruence closure of a noncongruence lift*: if $`\Gamma \cdot \{\pm I\}` is a congruence
subgroup while {lean}`Γ` itself is not, then
$`\operatorname{congruenceClosure}(\Gamma) = \Gamma \cdot \{\pm I\}`. -/
theorem congruenceClosure_eq_withCenter_of_not_isCongruenceSubgroup {Γ : Subgroup SL(2, ℤ)}
    (hwith : IsCongruenceSubgroup Γ.withCenter) (hnot : ¬ IsCongruenceSubgroup Γ) :
    congruenceClosure Γ = Γ.withCenter := by
  have : NeZero Γ.strictLevel :=
    ⟨ne_zero_of_dvd_ne_zero (mul_ne_zero two_ne_zero
      (Γ.geometricLevel_eq_strictLevel_withCenter ▸ hwith.strictLevel_ne_zero))
      Γ.strictLevel_dvd_two_mul_geometricLevel⟩
  have hle : congruenceClosure Γ ≤ Γ.withCenter :=
    ClosureOperator.closure_min Γ.le_withCenter hwith.congruenceClosure_isClosed
  refine le_antisymm hle
    (withCenter_le_iff.mpr ⟨congruenceClosure.le_closure Γ, center_le_iff_neg_one_mem.mpr ?_⟩)
  by_contra hneg
  have heq : congruenceClosure Γ = Γ := by
    have hinf := inf_withCenter_eq_of_le (congruenceClosure.le_closure Γ) fun h ↦ absurd h hneg
    rwa [inf_eq_left.mpr hle] at hinf
  exact hnot (heq ▸ isCongruenceSubgroup_congruenceClosure Γ)

/-- Any lift {lean}`Γ` of a projective congruence group (that is,
{lean}`IsCongruenceSubgroup Γ.withCenter`) has congruence closure equal either to {lean}`Γ` (when
{lean}`Γ` is congruence) or to $`\Gamma \cdot \{\pm I\}` (when {lean}`Γ` is noncongruence). -/
theorem congruenceClosure_eq_self_or_withCenter {Γ : Subgroup SL(2, ℤ)}
    (hwith : IsCongruenceSubgroup Γ.withCenter) :
    congruenceClosure Γ = Γ ∨ congruenceClosure Γ = Γ.withCenter := by
  by_cases h : IsCongruenceSubgroup Γ
  · exact Or.inl h.congruenceClosure_isClosed.closure_eq
  · exact Or.inr (congruenceClosure_eq_withCenter_of_not_isCongruenceSubgroup hwith h)

/-! ### Evaluations on standard subgroups -/

/-- The congruence closure of the trivial subgroup is trivial, because
$`\operatorname{SL}(2, \mathbb{Z})` is residually finite with respect to principal congruence
subgroups ({name}`CongruenceSubgroup.iInf_Gamma_ne_zero_eq_bot`). -/
@[simp]
theorem congruenceClosure_bot : congruenceClosure (⊥ : Subgroup SL(2, ℤ)) = ⊥ := by
  have hle : congruenceClosure (⊥ : Subgroup SL(2, ℤ)) ≤ ⨅ (N : ℕ) (_ : N ≠ 0), Gamma N :=
    le_iInf₂ fun N hN ↦
      have : NeZero N := ⟨hN⟩
      ClosureOperator.closure_min bot_le (Gamma_is_cong_sub N).congruenceClosure_isClosed
  rwa [CongruenceSubgroup.iInf_Gamma_ne_zero_eq_bot, le_bot_iff] at hle

/-- The congruence closure of {lean}`Γ` is trivial if and only if {lean}`Γ` is trivial. -/
@[simp]
theorem congruenceClosure_eq_bot_iff {Γ : Subgroup SL(2, ℤ)} :
    congruenceClosure Γ = ⊥ ↔ Γ = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp (h ▸ congruenceClosure.le_closure Γ), fun h ↦ h ▸ congruenceClosure_bot⟩

/-- The congruence closure of the normal closure of $`T^N` in $`\operatorname{SL}(2, \mathbb{Z})` is
$`\Gamma(N)`, at every $`N : \mathbb{N}` ($`0` included). -/
@[simp]
theorem congruenceClosure_normalClosure_T_pow (N : ℕ) :
    congruenceClosure (normalClosure ({ModularGroup.T ^ N} : Set SL(2, ℤ))) = Gamma N := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hbot : normalClosure ({ModularGroup.T ^ 0} : Set SL(2, ℤ)) = ⊥ :=
      le_bot_iff.mp (normalClosure_le_normal (by simp))
    rw [hbot, congruenceClosure_bot, Gamma_zero_bot]
  · have : NeZero (normalClosure ({ModularGroup.T ^ N} : Set SL(2, ℤ))).strictLevel := by
      rw [strictLevel_normalClosure_T_pow]
      exact ⟨hN⟩
    rw [congruenceClosure_eq_sup_Gamma, strictLevel_normalClosure_T_pow]
    exact sup_eq_right.mpr (normalClosure_T_pow_le_Gamma N)

end Subgroup

namespace CongruenceSubgroup

/-- Unconditional congruence test via {name}`congruenceClosure`: {lean}`Γ` is a congruence subgroup
if and only if it has nonzero strict level and equals its congruence closure. -/
theorem isCongruenceSubgroup_iff_strictLevel_ne_zero_and_congruenceClosure_eq
    {Γ : Subgroup SL(2, ℤ)} :
    IsCongruenceSubgroup Γ ↔ Γ.strictLevel ≠ 0 ∧ congruenceClosure Γ = Γ :=
  ⟨fun h ↦ ⟨h.strictLevel_ne_zero, h.congruenceClosure_isClosed.closure_eq⟩,
    fun ⟨hne, heq⟩ ↦ have : NeZero Γ.strictLevel := ⟨hne⟩;
      (Subgroup.congruenceClosure_eq_self_iff Γ).mp heq⟩

/-- $`\Gamma(N)` equals its congruence closure at every $`N : \mathbb{N}` ($`0` included). -/
@[simp]
theorem congruenceClosure_Gamma (N : ℕ) : congruenceClosure (Gamma N) = Gamma N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Gamma_zero_bot]
  · have : NeZero N := ⟨hN⟩
    exact (Gamma_is_cong_sub N).congruenceClosure_isClosed.closure_eq

/-- $`\Gamma_0(N)` equals its congruence closure at every $`N : \mathbb{N}` ($`0` included). -/
@[simp]
theorem congruenceClosure_Gamma0 (N : ℕ) : congruenceClosure (Gamma0 N) = Gamma0 N := by
  rcases eq_or_ne N 0 with rfl | hN
  · refine le_antisymm ((le_iInf₂ fun M hM ↦ ?_).trans_eq iInf_Gamma0_ne_zero_eq_Gamma0_zero)
      (congruenceClosure.le_closure (Gamma0 0))
    have : NeZero M := ⟨hM⟩
    exact ClosureOperator.closure_min (Gamma0_le_Gamma0_of_dvd (dvd_zero M))
      (Gamma0_is_congruence M).congruenceClosure_isClosed
  · have : NeZero N := ⟨hN⟩
    exact (Gamma0_is_congruence N).congruenceClosure_isClosed.closure_eq

/-- $`\Gamma_1(N)` equals its congruence closure at every $`N : \mathbb{N}` ($`0` included). -/
@[simp]
theorem congruenceClosure_Gamma1 (N : ℕ) : congruenceClosure (Gamma1 N) = Gamma1 N := by
  rcases eq_or_ne N 0 with rfl | hN
  · refine le_antisymm ((le_iInf₂ fun M hM ↦ ?_).trans_eq iInf_Gamma1_ne_zero_eq_Gamma1_zero)
      (congruenceClosure.le_closure (Gamma1 0))
    have : NeZero M := ⟨hM⟩
    exact ClosureOperator.closure_min (Gamma1_le_Gamma1_of_dvd (dvd_zero M))
      (Gamma1_is_congruence M).congruenceClosure_isClosed
  · have : NeZero N := ⟨hN⟩
    exact (Gamma1_is_congruence N).congruenceClosure_isClosed.closure_eq

example : (-1 : SL(2, ℤ)) ∉ congruenceClosure (Gamma 3) := by
  rw [congruenceClosure_Gamma, neg_one_mem_Gamma_iff]
  decide

end CongruenceSubgroup

end
