/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Units
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Invariance
public import TauCeti.NumberTheory.ModularForms.Newforms.Descent.Action

import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The descent slash sum is $`\Gamma_0(N / p)`-invariant

{module}`TauCeti.NumberTheory.ModularForms.Newforms.Descent.Action` shows that, at a prime
$`p \mid N`, right multiplication by $`\gamma \in \Gamma_0(N / p)` permutes the family
$`\operatorname{descendMatrix}(p, N)` up to $`\Gamma_0(N)` — by
{forward_lean (ns := TauCeti)}`descendShift` when $`p^2 \mid N`, by
{forward_lean (ns := TauCeti)}`descendIndexShift` when $`p` exactly divides $`N`. This file draws
the consequence that the descent consumes: if $`f` transforms under $`\Gamma_0(N)` by a scalar, the
sum of the slashes of $`f` along the family transforms under $`\Gamma_0(N / p)` by that scalar; in
particular the sum is $`\Gamma_0(N / p)`-invariant whenever $`f` is $`\Gamma_0(N)`-invariant.

## Main definitions

* {forward}`TauCeti.descendSlash`: $`\sum_v f \mid[k] \operatorname{descendMatrix}(p, N, v)`, the
  descent slash sum.

## Main results

* {forward}`TauCeti.descendSlash_zero`, {forward}`TauCeti.descendSlash_add`,
  {forward}`TauCeti.descendSlash_smul`, {forward}`TauCeti.descendSlash_finsetSum`:
  $`f \mapsto \operatorname{descendSlash}(k, p, N, f)` is linear.
* {forward}`TauCeti.descendSlash_eq_heckeSlashUpperTri`: for $`p^2 \mid N` the descent slash sum is
  the upper-triangular Hecke sum $`\operatorname{heckeSlashUpperTri}(k, p)`, the operator $`U_p` on
  functions.
* {forward}`TauCeti.descendSlash_slash_mapGL_of_mem_Gamma0`: for $`p^2 \mid N` and
  $`\gamma \in \Gamma_0(N / p)`, if $`f \mid[k] \delta = u \cdot f` for every
  $`\delta \in \Gamma_0(N)` with the lower-right entry of $`\gamma` modulo $`N / p`, then
  $`\operatorname{descendSlash}(k, p, N, f) \mid[k] \gamma = u \cdot \operatorname{descendSlash}(k, p, N, f)`,
  for a scalar $`u` from any $`\alpha` acting compatibly on $`\mathbb{C}`.
* {forward}`TauCeti.descendSlash_slash_mapGL_eq_self_of_mem_Gamma0`: its case $`u = 1` — the descent
  sum of a $`\Gamma_0(N)`-invariant function is $`\Gamma_0(N / p)`-invariant.
* {forward}`TauCeti.descendSlash_slash_mapGL_of_nebentypus`: if $`f` transforms under $`\Gamma_0(N)`
  by $`\chi`, and $`\chi` is the pull-back of $`\chi_0` modulo $`N / p`, then
  $`\operatorname{descendSlash}(k, p, N, f)` transforms under $`\Gamma_0(N / p)` by $`\chi_0` — the
  descent lowers the level of the nebentypus.
* {forward}`TauCeti.descendSlash_slash_mapGL_of_mem_Gamma0_of_prime`,
  {forward}`TauCeti.descendSlash_slash_mapGL_eq_self_of_mem_Gamma0_of_prime`,
  {forward}`TauCeti.descendSlash_slash_mapGL_of_nebentypus_of_prime`: the three statements at every
  prime $`p \mid N`, the $`p^2 \mid N` case above and the $`p \parallel N` case (a private lemma,
  with the family permuted by {forward_lean (ns := TauCeti)}`descendIndexShift`) combined.

## Scope

The behaviour at cusps is not claimed; it is
{module -checked}`TauCeti.NumberTheory.ModularForms.Newforms.Descent.Cusps`.

Corresponds to the source's Hecke descent lemma with character in the AINTLIB LeanModularForms
project ([LeanModularForms/StrongMultiplicityOne/HeckeDescent.lean][HeckeDescent], Chris Birkbeck,
commit [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`).

[HeckeDescent]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/HeckeDescent.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup UpperHalfPlane

open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

variable {p N : ℕ}

/-- *The descent slash sum*: {lean}`∑ v, f ∣[k] descendMatrix p N v`, over the whole family. -/
noncomputable def descendSlash (k : ℤ) (p N : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ v : Fin (descendMatrixCount p N), f ∣[k] descendMatrix p N v

/-- The defining equation of {name}`descendSlash`: the sum of the slashes of {lean}`f` along the
family. -/
lemma descendSlash_def (k : ℤ) (p N : ℕ) [NeZero p] (f : ℍ → ℂ) :
    descendSlash k p N f = ∑ v : Fin (descendMatrixCount p N), f ∣[k] descendMatrix p N v :=
  (rfl)

/-- The value of the descent slash sum at a point: the sum of the slashed values. -/
lemma descendSlash_apply (k : ℤ) (p N : ℕ) [NeZero p] (f : ℍ → ℂ) (τ : ℍ) :
    descendSlash k p N f τ
      = ∑ v : Fin (descendMatrixCount p N), (f ∣[k] descendMatrix p N v) τ := by
  rw [descendSlash_def, Finset.sum_apply]

/-- The descent slash sum of a holomorphic function is holomorphic: each slash is. -/
theorem mdifferentiable_descendSlash (k : ℤ) (p N : ℕ) [NeZero p] {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (descendSlash k p N f) := by
  rw [descendSlash_def]
  exact MDifferentiable.sum fun v _ ↦ hf.slash k _

/-- The descent slash sum sends the zero function to zero. -/
@[simp] lemma descendSlash_zero (k : ℤ) (p N : ℕ) [NeZero p] : descendSlash k p N 0 = 0 := by
  rw [descendSlash_def]
  exact Finset.sum_eq_zero fun v _ ↦ SlashAction.zero_slash k (descendMatrix p N v)

/-- The descent slash sum is additive in {lean}`f`, since each slash is. -/
@[simp] lemma descendSlash_add (k : ℤ) (p N : ℕ) [NeZero p] (f g : ℍ → ℂ) :
    descendSlash k p N (f + g) = descendSlash k p N f + descendSlash k p N g := by
  rw [descendSlash_def, descendSlash_def, descendSlash_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ SlashAction.add_slash k (descendMatrix p N v) f g

/-- *Scalars pass through the descent slash sum.* With {name}`descendSlash_add` and
{name}`descendSlash_zero` this is the linearity of
$`f \mapsto \operatorname{descendSlash}(k, p, N, f)`; the scalar generality matches
{name}`ModularForm.smul_slash_of_det_pos`, which applies because every member of the family has
positive determinant ({name}`descendMatrix_det_pos`). -/
@[simp] lemma descendSlash_smul (k : ℤ) (p N : ℕ) [NeZero p] {α : Type*} [DistribSMul α ℂ]
    [IsScalarTower α ℂ ℂ] (c : α) (f : ℍ → ℂ) :
    descendSlash k p N (c • f) = c • descendSlash k p N f := by
  rw [descendSlash_def, descendSlash_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ ↦
    ModularForm.smul_slash_of_det_pos k (descendMatrix_det_pos p N v) f c

/-- *The descent slash sum commutes with a finite sum*, the {name}`Finset.sum` form of
{name}`descendSlash_add` and {name}`descendSlash_zero`. -/
@[simp] lemma descendSlash_finsetSum (k : ℤ) (p N : ℕ) [NeZero p] {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) :
    descendSlash k p N (∑ i ∈ s, f i) = ∑ i ∈ s, descendSlash k p N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, descendSlash_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, descendSlash_add, ih]

/-- *At $`p^2 \mid N` the descent slash sum is the upper-triangular Hecke sum*
$`\sum_{b < p} f \mid[k] \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`: the family then has exactly
its {lean}`p` upper-triangular members. So at $`p^2 \mid N` the descent is the bad-prime operator
$`U_p` on underlying functions. -/
theorem descendSlash_eq_heckeSlashUpperTri (k : ℤ) [NeZero p] (hpsq : p ^ 2 ∣ N) (f : ℍ → ℂ) :
    descendSlash k p N f = heckeSlashUpperTri k p f := by
  rw [descendSlash_def, heckeSlashUpperTri_def]
  exact Fintype.sum_equiv (finCongr (descendMatrixCount_of_sq_dvd hpsq)) _ _ fun v ↦ by
    rw [descendMatrix_of_lt (v.isLt.trans_eq (descendMatrixCount_of_sq_dvd hpsq)),
      ModularForm.rat_slash]
    -- `finCongr _ v` is `⟨v.val, _⟩`, the index `descendMatrix_of_lt` names
    rfl

/-- *The descent slash sum is $`\Gamma_0(N / p)`-equivariant at $`p^2 \mid N`.* If
$`f \mid[k] \delta = u \cdot f` for every $`\delta \in \Gamma_0(N)` with the same lower-right entry
modulo $`N / p` as $`\gamma \in \Gamma_0(N / p)`, then
{lean}`descendSlash k p N f ∣[k] γ = u • descendSlash k p N f`. With $`u = 1` this is the
$`\Gamma_0(N / p)`-invariance of the descent sum of a $`\Gamma_0(N)`-invariant function; with
{lean}`u` a character value it is the nebentypus transport
{forward}`descendSlash_slash_mapGL_of_nebentypus`. The scalar may come from any {lean}`α` acting
compatibly on $`\mathbb{C}`, as in {name}`descendSlash_smul`. -/
theorem descendSlash_slash_mapGL_of_mem_Gamma0 (k : ℤ) [NeZero p] (hpsq : p ^ 2 ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (N / p)) {α : Type*} [DistribSMul α ℂ] [IsScalarTower α ℂ ℂ]
    {f : ℍ → ℂ} {u : α}
    (hf : ∀ δ ∈ Gamma0 N, ((δ 1 1 : ℤ) : ZMod (N / p)) = ((γ 1 1 : ℤ) : ZMod (N / p)) →
      f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) = u • f) :
    descendSlash k p N f ∣[k] (mapGL ℝ γ : GL (Fin 2) ℝ) = u • descendSlash k p N f := by
  rw [descendSlash_def, SlashAction.sum_slash, Finset.smul_sum]
  have key : ∀ v : Fin (descendMatrixCount p N),
      (f ∣[k] descendMatrix p N v) ∣[k] (mapGL ℝ γ : GL (Fin 2) ℝ)
        = u • (f ∣[k] descendMatrix p N (descendShift p N hpsq γ v)) := fun v ↦ by
    obtain ⟨α, hα, hd, hmul⟩ := exists_mem_Gamma0_descendMatrix_mul p N hpsq hγ v
    have hα11 : ((α 1 1 : ℤ) : ZMod (N / p)) = ((γ 1 1 : ℤ) : ZMod (N / p)) := by
      rw [hd]
      push_cast
      rw [Gamma0_mem.mp hγ]
      ring
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul, hf α hα hα11,
      ModularForm.smul_slash_of_det_pos k (descendMatrix_det_pos p N _) f u]
  rw [Finset.sum_congr rfl fun v _ ↦ key v]
  exact Fintype.sum_bijective (descendShift p N hpsq γ)
    (descendShift_bijective hpsq
      (Gamma0_le_Gamma0_of_dvd (Nat.dvd_div_of_mul_dvd (by rwa [← pow_two])) hγ))
    (fun v ↦ u • (f ∣[k] descendMatrix p N (descendShift p N hpsq γ v)))
    (fun v ↦ u • (f ∣[k] descendMatrix p N v)) fun _ ↦ rfl

/-- *The descent slash sum is $`\Gamma_0(N / p)`-invariant at $`p^2 \mid N`*: if {lean}`f` is
invariant under $`\Gamma_0(N)`, then {lean}`descendSlash k p N f` is invariant under the larger
group $`\Gamma_0(N / p)` — the descent lowers the level. The case $`u = 1` of
{name}`descendSlash_slash_mapGL_of_mem_Gamma0`. -/
theorem descendSlash_slash_mapGL_eq_self_of_mem_Gamma0 (k : ℤ) [NeZero p] (hpsq : p ^ 2 ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (N / p)) {f : ℍ → ℂ}
    (hf : ∀ δ ∈ Gamma0 N, f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) = f) :
    descendSlash k p N f ∣[k] (mapGL ℝ γ : GL (Fin 2) ℝ) = descendSlash k p N f := by
  simpa using descendSlash_slash_mapGL_of_mem_Gamma0 k hpsq hγ (u := (1 : ℂ))
    fun δ hδ _ ↦ by rw [hf δ hδ, one_smul]

/-- *The descent sum lowers the level of the nebentypus at $`p^2 \mid N`.* If {lean}`f` transforms
under $`\Gamma_0(N)` by {lean}`χ`, and {lean}`χ` is the pull-back of a character {lean}`χ₀` modulo
$`N / p` (the hypothesis {lean}`hcomp`, in the shape
{name (scope := "TauCeti.NumberTheory.ModularForms.ConductorDichotomy")}`TauCeti.cuspFormOfSmulSlashScaleGL_mem_cuspFormCharSpace`
takes), then {lean}`descendSlash k p N f` transforms under $`\Gamma_0(N / p)` by {lean}`χ₀`. -/
theorem descendSlash_slash_mapGL_of_nebentypus (k : ℤ) [NeZero p] (hpsq : p ^ 2 ∣ N)
    {χ : (ZMod N)ˣ →* ℂˣ} {χ₀ : (ZMod (N / p))ˣ →* ℂˣ}
    (hcomp : χ = χ₀.comp
      (ZMod.unitsMap (Nat.div_dvd_of_dvd ((dvd_pow_self p two_ne_zero).trans hpsq))))
    (γ : ↥(Gamma0 (N / p))) {f : ℍ → ℂ}
    (hf : ∀ δ : ↥(Gamma0 N), f ∣[k] (mapGL ℝ (δ : SL(2, ℤ)) : GL (Fin 2) ℝ)
      = (↑(χ ((Gamma0Map N).toHomUnits δ)) : ℂ) • f) :
    descendSlash k p N f ∣[k] (mapGL ℝ (γ : SL(2, ℤ)) : GL (Fin 2) ℝ)
      = (↑(χ₀ ((Gamma0Map (N / p)).toHomUnits γ)) : ℂ) • descendSlash k p N f := by
  apply descendSlash_slash_mapGL_of_mem_Gamma0 k hpsq γ.property
  intro δ hδ hd
  have hdvd : N / p ∣ N := Nat.div_dvd_of_dvd ((dvd_pow_self p two_ne_zero).trans hpsq)
  have hmap : ZMod.unitsMap hdvd ((Gamma0Map N).toHomUnits ⟨δ, hδ⟩) =
      (Gamma0Map (N / p)).toHomUnits γ := by
    rw [← Gamma0Map_toHomUnits_of_dvd hdvd ⟨δ, hδ⟩ (Gamma0_le_Gamma0_of_dvd hdvd hδ)]
    exact Units.ext hd
  rw [hf ⟨δ, hδ⟩, hcomp, MonoidHom.comp_apply, hmap]

/-- The $`p \parallel N` case of {forward}`descendSlash_slash_mapGL_of_mem_Gamma0_of_prime`, with
the family permuted by {name}`descendIndexShift`
({name}`exists_mem_Gamma0_descendMatrix_mul_of_not_sq_dvd`).
-/
private theorem descendSlash_slash_mapGL_of_mem_Gamma0_of_not_sq_dvd (k : ℤ) (hp : p.Prime)
    (hpN : p ∣ N) (hpsq : ¬ p ^ 2 ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (N / p)) {α : Type*}
    [DistribSMul α ℂ] [IsScalarTower α ℂ ℂ] {f : ℍ → ℂ} {u : α}
    (hf : ∀ δ ∈ Gamma0 N, ((δ 1 1 : ℤ) : ZMod (N / p)) = ((γ 1 1 : ℤ) : ZMod (N / p)) →
      f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) = u • f) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    descendSlash k p N f ∣[k] (mapGL ℝ γ : GL (Fin 2) ℝ) = u • descendSlash k p N f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [descendSlash_def, SlashAction.sum_slash, Finset.smul_sum]
  have key : ∀ v : Fin (descendMatrixCount p N),
      (f ∣[k] descendMatrix p N v) ∣[k] (mapGL ℝ γ : GL (Fin 2) ℝ)
        = u • (f ∣[k] descendMatrix p N (descendIndexShift p N hpsq γ v)) := fun v ↦ by
    obtain ⟨α, hα, hd, hmul⟩ := exists_mem_Gamma0_descendMatrix_mul_of_not_sq_dvd hpN hpsq hγ v
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul, hf α hα hd,
      ModularForm.smul_slash_of_det_pos k (descendMatrix_det_pos p N _) f u]
  rw [Finset.sum_congr rfl fun v _ ↦ key v]
  exact Fintype.sum_bijective (descendIndexShift p N hpsq γ) (descendIndexShift_bijective hpsq γ)
    (fun v ↦ u • (f ∣[k] descendMatrix p N (descendIndexShift p N hpsq γ v)))
    (fun v ↦ u • (f ∣[k] descendMatrix p N v)) fun _ ↦ rfl

/-- *The descent slash sum is $`\Gamma_0(N / p)`-equivariant at every prime $`p \mid N`*: the case
$`p^2 \mid N` is {name}`descendSlash_slash_mapGL_of_mem_Gamma0`; when {lean}`p` exactly divides
{lean}`N` the family is permuted by {name}`descendIndexShift` instead. -/
theorem descendSlash_slash_mapGL_of_mem_Gamma0_of_prime (k : ℤ) (hp : p.Prime) (hpN : p ∣ N)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (N / p)) {α : Type*} [DistribSMul α ℂ] [IsScalarTower α ℂ ℂ]
    {f : ℍ → ℂ} {u : α}
    (hf : ∀ δ ∈ Gamma0 N, ((δ 1 1 : ℤ) : ZMod (N / p)) = ((γ 1 1 : ℤ) : ZMod (N / p)) →
      f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) = u • f) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    descendSlash k p N f ∣[k] (mapGL ℝ γ : GL (Fin 2) ℝ) = u • descendSlash k p N f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hpsq : p ^ 2 ∣ N
  · exact descendSlash_slash_mapGL_of_mem_Gamma0 k hpsq hγ hf
  · exact descendSlash_slash_mapGL_of_mem_Gamma0_of_not_sq_dvd k hp hpN hpsq hγ hf

/-- *The descent slash sum is $`\Gamma_0(N / p)`-invariant at every prime $`p \mid N`*: the case
$`u = 1` of {name}`descendSlash_slash_mapGL_of_mem_Gamma0_of_prime`. -/
theorem descendSlash_slash_mapGL_eq_self_of_mem_Gamma0_of_prime (k : ℤ) (hp : p.Prime)
    (hpN : p ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (N / p)) {f : ℍ → ℂ}
    (hf : ∀ δ ∈ Gamma0 N, f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) = f) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    descendSlash k p N f ∣[k] (mapGL ℝ γ : GL (Fin 2) ℝ) = descendSlash k p N f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa using descendSlash_slash_mapGL_of_mem_Gamma0_of_prime k hp hpN hγ (u := (1 : ℂ))
    fun δ hδ _ ↦ by rw [hf δ hδ, one_smul]

/-- *The descent sum lowers the level of the nebentypus at every prime $`p \mid N`*: the every-prime
form of {name}`descendSlash_slash_mapGL_of_nebentypus`. -/
theorem descendSlash_slash_mapGL_of_nebentypus_of_prime (k : ℤ) (hp : p.Prime) (hpN : p ∣ N)
    {χ : (ZMod N)ˣ →* ℂˣ} {χ₀ : (ZMod (N / p))ˣ →* ℂˣ}
    (hcomp : χ = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN))) (γ : ↥(Gamma0 (N / p)))
    {f : ℍ → ℂ}
    (hf : ∀ δ : ↥(Gamma0 N), f ∣[k] (mapGL ℝ (δ : SL(2, ℤ)) : GL (Fin 2) ℝ)
      = (↑(χ ((Gamma0Map N).toHomUnits δ)) : ℂ) • f) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    descendSlash k p N f ∣[k] (mapGL ℝ (γ : SL(2, ℤ)) : GL (Fin 2) ℝ)
      = (↑(χ₀ ((Gamma0Map (N / p)).toHomUnits γ)) : ℂ) • descendSlash k p N f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply descendSlash_slash_mapGL_of_mem_Gamma0_of_prime k hp hpN γ.property
  intro δ hδ hd
  have hdvd : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have hmap : ZMod.unitsMap hdvd ((Gamma0Map N).toHomUnits ⟨δ, hδ⟩) =
      (Gamma0Map (N / p)).toHomUnits γ := by
    rw [← Gamma0Map_toHomUnits_of_dvd hdvd ⟨δ, hδ⟩ (Gamma0_le_Gamma0_of_dvd hdvd hδ)]
    exact Units.ext hd
  rw [hf ⟨δ, hδ⟩, hcomp, MonoidHom.comp_apply, hmap]

end TauCeti
