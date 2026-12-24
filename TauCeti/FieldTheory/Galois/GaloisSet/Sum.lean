/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Disjoint unions and invariant restrictions of labelled Galois sets

Two labelled Galois sets $`\rho_1` and $`\rho_2` over $`K` (terms of {name}`TauCeti.GaloisSet`),
of sizes $`m` and $`l`, together with a bijection {forward_lean}`Fin m ⊕ Fin l ≃ Fin n`, assemble
into a labelled Galois set {forward (full := TauCeti.GaloisSet.sum)}`GaloisSet.sum` of size $`n`:
its kernel contains the intersection of the two open kernels and is therefore open.

In the opposite direction, a Galois-invariant predicate on {forward_lean}`Fin n` and a labelling of
its support by {forward_lean}`Fin m` cut out a restricted Galois set
{forward (full := TauCeti.GaloisSet.restrict)}`GaloisSet.restrict` of size $`m`. Restricting to an
invariant predicate is transitive precisely when the ambient action is transitive on that predicate
({forward (full := TauCeti.GaloisSet.isTransitive_restrict_iff)}`GaloisSet.isTransitive_restrict_iff`),
and in particular restricting to a single orbit yields a transitive Galois set
({forward (full := TauCeti.GaloisSet.isTransitive_restrict_of_orbit)}`GaloisSet.isTransitive_restrict_of_orbit`).

Combining the two operations along {name}`Equiv.sumCompl` gives
{forward (full := TauCeti.GaloisSet.sumComplEquiv)}`GaloisSet.sumComplEquiv`, identifying the
labelled Galois sets preserving a decidable predicate $`p` with pairs of Galois sets on its support
and complement. Specializing to $`p := (\cdot \in s)` at a chosen base label $`i_0 \in s` and
restricting the first factor to transitive actions gives
{forward (full := TauCeti.GaloisSet.orbitSumEquiv)}`GaloisSet.orbitSumEquiv`.

Only a field structure on $`K` is needed here.

## Main definitions and results

* {forward}`TauCeti.GaloisSet.sum`: disjoint union of two labelled Galois sets along
  {forward_lean}`Fin m ⊕ Fin l ≃ Fin n`.
* {forward}`TauCeti.GaloisSet.orbit_sum_inl`, {forward}`TauCeti.GaloisSet.orbit_sum_inr`,
  {forward}`TauCeti.GaloisSet.stabilizer_sum_inl`, and
  {forward}`TauCeti.GaloisSet.stabilizer_sum_inr`: orbits and point stabilizers in a disjoint union.
* {forward}`TauCeti.GaloisSet.restrict`: restriction of a labelled Galois set to an invariant
  subset, with {forward}`TauCeti.GaloisSet.stabilizer_restrict`,
  {forward}`TauCeti.GaloisSet.orbit_restrict`, and
  {forward}`TauCeti.GaloisSet.isTransitive_restrict_iff`.
* {forward}`TauCeti.GaloisSet.sumComplEquiv`: decomposition of Galois sets preserving a decidable
  predicate into Galois sets on the predicate and its complement.
* {forward}`TauCeti.GaloisSet.orbitSumEquiv`: decomposition of Galois sets with a prescribed orbit
  at $`i_0` into a transitive Galois set and a complementary Galois set.

## References

* M. Bhargava, *Mass formulae for extensions of local fields, and conjectures on the density of
  number field discriminants*, IMRN *2007*, rnm052, §2.
* K. S. Kedlaya, _Mass formulas for local Galois representations_, IMRN *2007*, rnm021.
-/

public section

noncomputable section

namespace TauCeti.GaloisSet

universe u

variable {K : Type u} [Field K] {m l n : ℕ}

/-! ### Disjoint unions of Galois sets -/

/-- The disjoint union of two labelled Galois sets along a bijection {lean}`Fin m ⊕ Fin l ≃ Fin n`,
acting through {lean}`ρ₁` on the left summand and {lean}`ρ₂` on the right summand. -/
def sum (ρ₁ : GaloisSet K m) (ρ₂ : GaloisSet K l) (e : Fin m ⊕ Fin l ≃ Fin n) :
    GaloisSet K n :=
  ⟨e.permCongrHom.toMonoidHom.comp
      ((Equiv.Perm.sumCongrHom (Fin m) (Fin l)).comp (ρ₁.val.prod ρ₂.val)), by
    rw [MonoidHom.ker_comp_of_injective _ _ e.permCongrHom.injective,
      MonoidHom.ker_comp_of_injective _ _ Equiv.Perm.sumCongrHom_injective,
      MonoidHom.ker_prod]
    exact ρ₁.property.inter ρ₂.property⟩

/-- On a label coming from the left summand, {name}`sum` acts through {lean}`ρ₁`. -/
@[simp]
theorem sum_val_apply_inl (ρ₁ : GaloisSet K m) (ρ₂ : GaloisSet K l)
    (e : Fin m ⊕ Fin l ≃ Fin n) (σ : Gal(SeparableClosure K/K)) (i : Fin m) :
    (sum ρ₁ ρ₂ e).val σ (e (Sum.inl i)) = e (Sum.inl (ρ₁.val σ i)) := by
  simp [sum]

/-- On a label coming from the right summand, {name}`sum` acts through {lean}`ρ₂`. -/
@[simp]
theorem sum_val_apply_inr (ρ₁ : GaloisSet K m) (ρ₂ : GaloisSet K l)
    (e : Fin m ⊕ Fin l ≃ Fin n) (σ : Gal(SeparableClosure K/K)) (j : Fin l) :
    (sum ρ₁ ρ₂ e).val σ (e (Sum.inr j)) = e (Sum.inr (ρ₂.val σ j)) := by
  simp [sum]

/-- The orbit in {lean}`sum ρ₁ ρ₂ e` of a left-summand label {lean}`e (Sum.inl i)` is the image
under {lean}`e ∘ Sum.inl` of its orbit in {lean}`ρ₁`. -/
@[simp]
theorem orbit_sum_inl (ρ₁ : GaloisSet K m) (ρ₂ : GaloisSet K l)
    (e : Fin m ⊕ Fin l ≃ Fin n) (i : Fin m) :
    (letI := (sum ρ₁ ρ₂ e).mulAction
    MulAction.orbit Gal(SeparableClosure K/K) (e (Sum.inl i))) =
      (fun j ↦ e (Sum.inl j)) ''
        (letI := ρ₁.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i) := by
  let := (sum ρ₁ ρ₂ e).mulAction
  let := ρ₁.mulAction
  ext k
  simp only [MulAction.mem_orbit_iff, smul_def, Set.mem_image]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨ρ₁.val σ i, ⟨σ, rfl⟩, (sum_val_apply_inl ρ₁ ρ₂ e σ i).symm⟩
  · rintro ⟨j, ⟨σ, rfl⟩, rfl⟩
    exact ⟨σ, sum_val_apply_inl ρ₁ ρ₂ e σ i⟩

/-- The orbit in {lean}`sum ρ₁ ρ₂ e` of a right-summand label {lean}`e (Sum.inr j)` is the image
under {lean}`e ∘ Sum.inr` of its orbit in {lean}`ρ₂`. -/
@[simp]
theorem orbit_sum_inr (ρ₁ : GaloisSet K m) (ρ₂ : GaloisSet K l)
    (e : Fin m ⊕ Fin l ≃ Fin n) (j : Fin l) :
    (letI := (sum ρ₁ ρ₂ e).mulAction
    MulAction.orbit Gal(SeparableClosure K/K) (e (Sum.inr j))) =
      (fun k ↦ e (Sum.inr k)) ''
        (letI := ρ₂.mulAction; MulAction.orbit Gal(SeparableClosure K/K) j) := by
  let := (sum ρ₁ ρ₂ e).mulAction
  let := ρ₂.mulAction
  ext k
  simp only [MulAction.mem_orbit_iff, smul_def, Set.mem_image]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨ρ₂.val σ j, ⟨σ, rfl⟩, (sum_val_apply_inr ρ₁ ρ₂ e σ j).symm⟩
  · rintro ⟨j', ⟨σ, rfl⟩, rfl⟩
    exact ⟨σ, sum_val_apply_inr ρ₁ ρ₂ e σ j⟩

/-- If {lean}`ρ₁` is transitive, the orbit of any left-summand label {lean}`e (Sum.inl i)` in
{lean}`sum ρ₁ ρ₂ e` is precisely the image of the left summand. -/
theorem orbit_sum_inl_of_isTransitive {ρ₁ : GaloisSet K m} (h₁ : ρ₁.IsTransitive)
    (ρ₂ : GaloisSet K l) (e : Fin m ⊕ Fin l ≃ Fin n) (i : Fin m) :
    letI := (sum ρ₁ ρ₂ e).mulAction
    MulAction.orbit Gal(SeparableClosure K/K) (e (Sum.inl i)) =
      Set.range (fun j ↦ e (Sum.inl j)) := by
  let := ρ₁.mulAction
  have : MulAction.IsPretransitive Gal(SeparableClosure K/K) (Fin m) := ρ₁.isTransitive_def.1 h₁
  rw [orbit_sum_inl, MulAction.orbit_eq_univ, Set.image_univ]

/-- If {lean}`ρ₂` is transitive, the orbit of any right-summand label {lean}`e (Sum.inr j)` in
{lean}`sum ρ₁ ρ₂ e` is precisely the image of the right summand. -/
theorem orbit_sum_inr_of_isTransitive (ρ₁ : GaloisSet K m) {ρ₂ : GaloisSet K l}
    (h₂ : ρ₂.IsTransitive) (e : Fin m ⊕ Fin l ≃ Fin n) (j : Fin l) :
    letI := (sum ρ₁ ρ₂ e).mulAction
    MulAction.orbit Gal(SeparableClosure K/K) (e (Sum.inr j)) =
      Set.range (fun k ↦ e (Sum.inr k)) := by
  let := ρ₂.mulAction
  have : MulAction.IsPretransitive Gal(SeparableClosure K/K) (Fin l) := ρ₂.isTransitive_def.1 h₂
  rw [orbit_sum_inr, MulAction.orbit_eq_univ, Set.image_univ]

/-- The stabilizer in {lean}`sum ρ₁ ρ₂ e` of a left-summand label {lean}`e (Sum.inl i)` is its
stabilizer in {lean}`ρ₁`. -/
@[simp]
theorem stabilizer_sum_inl (ρ₁ : GaloisSet K m) (ρ₂ : GaloisSet K l)
    (e : Fin m ⊕ Fin l ≃ Fin n) (i : Fin m) :
    (letI := (sum ρ₁ ρ₂ e).mulAction;
    MulAction.stabilizer Gal(SeparableClosure K/K) (e (Sum.inl i))) =
      (letI := ρ₁.mulAction;
      MulAction.stabilizer Gal(SeparableClosure K/K) i) := by
  let := (sum ρ₁ ρ₂ e).mulAction
  let := ρ₁.mulAction
  ext σ
  simp [MulAction.mem_stabilizer_iff, e.injective.eq_iff]

/-- The stabilizer in {lean}`sum ρ₁ ρ₂ e` of a right-summand label {lean}`e (Sum.inr j)` is its
stabilizer in {lean}`ρ₂`. -/
@[simp]
theorem stabilizer_sum_inr (ρ₁ : GaloisSet K m) (ρ₂ : GaloisSet K l)
    (e : Fin m ⊕ Fin l ≃ Fin n) (j : Fin l) :
    (letI := (sum ρ₁ ρ₂ e).mulAction;
    MulAction.stabilizer Gal(SeparableClosure K/K) (e (Sum.inr j))) =
      (letI := ρ₂.mulAction;
      MulAction.stabilizer Gal(SeparableClosure K/K) j) := by
  let := (sum ρ₁ ρ₂ e).mulAction
  let := ρ₂.mulAction
  ext σ
  simp [MulAction.mem_stabilizer_iff, e.injective.eq_iff]

/-! ### Restriction to an invariant subset -/

/-- Restrict a labelled Galois set to an invariant predicate {lean}`p` on {lean}`Fin n`, transported
to {lean}`Fin m` along a bijection {lean}`e`. -/
def restrict (ρ : GaloisSet K n) {p : Fin n → Prop}
    (hp : ∀ σ i, p (ρ.val σ i) ↔ p i) (e : Fin m ≃ {i : Fin n // p i}) : GaloisSet K m :=
  ⟨e.symm.permCongrHom.toMonoidHom.comp
      { toFun := fun σ ↦ (ρ.val σ).subtypePerm (hp σ)
        map_one' := by
          ext x
          simp
        map_mul' := fun σ τ ↦ by
          ext x
          simp [Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_def] }, by
    refine Subgroup.isOpen_mono (H₁ := ρ.val.ker) (fun σ hσ ↦ ?_) ρ.property
    rw [MonoidHom.mem_ker] at hσ ⊢
    ext i
    simp [hσ]⟩

/-- The permutation of a restricted Galois set transports the subtype permutation along {lean}`e`.
-/
@[simp]
theorem restrict_val_apply (ρ : GaloisSet K n) {p : Fin n → Prop}
    (hp : ∀ σ i, p (ρ.val σ i) ↔ p i) (e : Fin m ≃ {i : Fin n // p i})
    (σ : Gal(SeparableClosure K/K)) (i : Fin m) :
    (ρ.restrict hp e).val σ i = e.symm ⟨ρ.val σ (e i).val, (hp σ (e i).val).2 (e i).property⟩ := by
  simp [restrict]

/-- Embedding a restricted Galois set back into {lean}`Fin n` along {lean}`e` intertwines the
actions. -/
theorem coe_apply_restrict_val_apply (ρ : GaloisSet K n) {p : Fin n → Prop}
    (hp : ∀ σ i, p (ρ.val σ i) ↔ p i) (e : Fin m ≃ {i : Fin n // p i})
    (σ : Gal(SeparableClosure K/K)) (i : Fin m) :
    (e ((ρ.restrict hp e).val σ i) : Fin n) = ρ.val σ (e i) := by
  simp

/-- The stabilizer in {lean}`ρ.restrict hp e` of a label {lean}`i` is the stabilizer in {lean}`ρ` of
{lean}`(e i : Fin n)`.
-/
@[simp]
theorem stabilizer_restrict (ρ : GaloisSet K n) {p : Fin n → Prop}
    (hp : ∀ σ i, p (ρ.val σ i) ↔ p i) (e : Fin m ≃ {i : Fin n // p i}) (i : Fin m) :
    (letI := (ρ.restrict hp e).mulAction;
    MulAction.stabilizer Gal(SeparableClosure K/K) i) =
      (letI := ρ.mulAction;
      MulAction.stabilizer Gal(SeparableClosure K/K) (e i : Fin n)) := by
  let := (ρ.restrict hp e).mulAction
  let := ρ.mulAction
  ext σ
  simp only [MulAction.mem_stabilizer_iff, smul_def, restrict_val_apply, Equiv.symm_apply_eq,
    Subtype.ext_iff]

/-- The orbit in {lean}`ρ.restrict hp e` of a label {lean}`i` is the preimage under
{lean}`Subtype.val ∘ e` of the orbit in {lean}`ρ` of {lean}`(e i : Fin n)`. -/
@[simp]
theorem orbit_restrict (ρ : GaloisSet K n) {p : Fin n → Prop}
    (hp : ∀ σ i, p (ρ.val σ i) ↔ p i) (e : Fin m ≃ {i : Fin n // p i}) (i : Fin m) :
    (letI := (ρ.restrict hp e).mulAction;
    MulAction.orbit Gal(SeparableClosure K/K) i) =
      (fun j : Fin m ↦ (e j : Fin n)) ⁻¹'
        (letI := ρ.mulAction; MulAction.orbit Gal(SeparableClosure K/K) (e i : Fin n)) := by
  let := (ρ.restrict hp e).mulAction
  let := ρ.mulAction
  ext j
  simp only [MulAction.mem_orbit_iff, Set.mem_preimage, smul_def, restrict_val_apply,
    Equiv.symm_apply_eq, Subtype.ext_iff]

/-- A restricted Galois set {lean}`ρ.restrict hp e` is transitive if and only if {lean}`ρ` acts
transitively on the support of {lean}`p`. -/
theorem isTransitive_restrict_iff (ρ : GaloisSet K n) {p : Fin n → Prop}
    (hp : ∀ σ i, p (ρ.val σ i) ↔ p i) (e : Fin m ≃ {i : Fin n // p i}) :
    (ρ.restrict hp e).IsTransitive ↔
      ∀ i j : Fin n, p i → p j → ∃ σ : Gal(SeparableClosure K/K), ρ.val σ i = j := by
  rw [isTransitive_iff]
  constructor
  · intro h i j hi hj
    obtain ⟨σ, hσ⟩ := h (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)
    refine ⟨σ, ?_⟩
    have hσ' := congrArg (fun k ↦ (e k : Fin n)) hσ
    simpa [coe_apply_restrict_val_apply] using hσ'
  · intro h a b
    obtain ⟨σ, hσ⟩ := h (e a).val (e b).val (e a).property (e b).property
    refine ⟨σ, e.injective (Subtype.ext ?_)⟩
    rw [coe_apply_restrict_val_apply, hσ]

/-- Restricting a labelled Galois set to a single orbit yields a transitive Galois set. -/
theorem isTransitive_restrict_of_orbit (ρ : GaloisSet K n) {i₀ : Fin n} {s : Set (Fin n)}
    (hs : letI := ρ.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀ = s)
    (hp : ∀ σ j, ρ.val σ j ∈ s ↔ j ∈ s) (e : Fin m ≃ s) :
    (ρ.restrict hp e).IsTransitive := by
  let := ρ.mulAction
  rw [isTransitive_restrict_iff]
  intro i j hi hj
  have hi' : i ∈ MulAction.orbit Gal(SeparableClosure K/K) i₀ := hs ▸ hi
  have hj' : j ∈ MulAction.orbit Gal(SeparableClosure K/K) i₀ := hs ▸ hj
  exact MulAction.mem_orbit_iff.1
    (MulAction.mem_orbit_trans hj' (MulAction.mem_orbit_symm.1 hi'))

/-! ### Decomposition along an invariant predicate and a chosen orbit -/

/-- Decompose the labelled Galois sets of size {lean}`n` preserving a decidable predicate {lean}`p`
into a Galois set on {lean}`Fin m` (labelling {lean}`{i // p i}` via {lean}`e₁`) and a Galois set on
{lean}`Fin l` (labelling {lean}`{j // ¬ p j}` via {lean}`e₂`). -/
def sumComplEquiv {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin m ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {j : Fin n // ¬ p j}) :
    GaloisSet K m × GaloisSet K l ≃
      {ρ : GaloisSet K n // ∀ σ i, p (ρ.val σ i) ↔ p i} where
  toFun q :=
    let e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)
    ⟨sum q.1 q.2 e, fun σ k ↦ by
      obtain ⟨a | b, rfl⟩ := e.surjective k
      · rw [sum_val_apply_inl]
        simpa [e] using iff_of_true (e₁ (q.1.val σ a)).property (e₁ a).property
      · rw [sum_val_apply_inr]
        simpa [e] using iff_of_false (e₂ (q.2.val σ b)).property (e₂ b).property⟩
  invFun := fun ⟨ρ, hp⟩ ↦ (ρ.restrict hp e₁, ρ.restrict (fun σ j ↦ not_congr (hp σ j)) e₂)
  left_inv := by
    rintro ⟨ρ₁, ρ₂⟩
    set e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)
    refine Prod.ext (ext fun σ a ↦ ?_) (ext fun σ b ↦ ?_)
    · apply e₁.injective
      apply Subtype.ext
      rw [coe_apply_restrict_val_apply]
      have ha : ((e₁ a : {i : Fin n // p i}) : Fin n) = e (Sum.inl a) := by simp [e]
      have ha' : ((e₁ (ρ₁.val σ a) : {i : Fin n // p i}) : Fin n) =
          e (Sum.inl (ρ₁.val σ a)) := by simp [e]
      rw [ha, sum_val_apply_inl, ← ha']
    · apply e₂.injective
      apply Subtype.ext
      rw [coe_apply_restrict_val_apply]
      have hb : ((e₂ b : {j : Fin n // ¬ p j}) : Fin n) = e (Sum.inr b) := by simp [e]
      have hb' : ((e₂ (ρ₂.val σ b) : {j : Fin n // ¬ p j}) : Fin n) =
          e (Sum.inr (ρ₂.val σ b)) := by simp [e]
      rw [hb, sum_val_apply_inr, ← hb']
  right_inv := by
    rintro ⟨ρ, hp⟩
    set e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)
    refine Subtype.ext (ext fun σ k ↦ ?_)
    obtain ⟨a | b, rfl⟩ := e.surjective k
    · rw [sum_val_apply_inl]
      simp [e]
    · rw [sum_val_apply_inr]
      simp [e]

/-- The forward direction of {name}`sumComplEquiv` is {name}`GaloisSet.sum` along
{lean}`Equiv.sumCompl p`. -/
@[simp]
theorem coe_sumComplEquiv_apply {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin m ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {j : Fin n // ¬ p j})
    (q : GaloisSet K m × GaloisSet K l) :
    (sumComplEquiv e₁ e₂ q : GaloisSet K n) =
      sum q.1 q.2 ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl p)) :=
  (rfl)

/-- The first component of {lean}`(sumComplEquiv (K := K) e₁ e₂).symm` restricts along {lean}`e₁`.
-/
@[simp]
theorem fst_sumComplEquiv_symm_apply {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin m ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {j : Fin n // ¬ p j})
    (ρ : {ρ : GaloisSet K n // ∀ σ i, p (ρ.val σ i) ↔ p i}) :
    ((sumComplEquiv e₁ e₂).symm ρ).1 = ρ.val.restrict ρ.property e₁ :=
  (rfl)

/-- The second component of {lean}`(sumComplEquiv (K := K) e₁ e₂).symm` restricts along {lean}`e₂`.
-/
@[simp]
theorem snd_sumComplEquiv_symm_apply {p : Fin n → Prop} [DecidablePred p]
    (e₁ : Fin m ≃ {i : Fin n // p i}) (e₂ : Fin l ≃ {j : Fin n // ¬ p j})
    (ρ : {ρ : GaloisSet K n // ∀ σ i, p (ρ.val σ i) ↔ p i}) :
    ((sumComplEquiv e₁ e₂).symm ρ).2 =
      ρ.val.restrict (fun σ j ↦ not_congr (ρ.property σ j)) e₂ :=
  (rfl)

/-- Any set equal to an orbit of {lean}`ρ` is invariant under the permutations of {lean}`ρ`. -/
theorem val_apply_mem_iff_of_orbit_eq {ρ : GaloisSet K n} {i₀ : Fin n} {s : Set (Fin n)}
    (hs : letI := ρ.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀ = s)
    (σ : Gal(SeparableClosure K/K)) (j : Fin n) :
    ρ.val σ j ∈ s ↔ j ∈ s := by
  let := ρ.mulAction
  rw [← hs, ← smul_def, ← MulAction.orbit_eq_iff, MulAction.orbit_smul, MulAction.orbit_eq_iff]

/-- Along the bijection {lean}`Fin m ⊕ Fin l ≃ Fin n` induced by {lean}`e₁ : Fin m ≃ s` and
{lean}`e₂`, a disjoint union of labelled Galois sets has orbit {lean}`s` at a label $`i_0 \in s`
exactly when its left summand is transitive. -/
theorem isTransitive_iff_orbit_sum_sumCompl_eq {i₀ : Fin n} {s : Set (Fin n)}
    [DecidablePred (· ∈ s)] (hi₀ : i₀ ∈ s) (e₁ : Fin m ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s})
    (ρ₁ : GaloisSet K m) (ρ₂ : GaloisSet K l) :
    ρ₁.IsTransitive ↔
      (letI := (sum ρ₁ ρ₂ ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))).mulAction
      MulAction.orbit Gal(SeparableClosure K/K) i₀ = s) := by
  set e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s))
  let := ρ₁.mulAction
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, e (.inl a₀) = i₀ := ⟨e₁.symm ⟨i₀, hi₀⟩, by simp [e]⟩
  have hrange : (fun a ↦ e (.inl a)) '' Set.univ = s := by
    ext j
    refine ⟨?_, fun hj ↦ ⟨e₁.symm ⟨j, hj⟩, Set.mem_univ _, by simp [e]⟩⟩
    rintro ⟨a, -, rfl⟩
    simp [e]
  rw [← ha₀, orbit_sum_inl, ρ₁.isTransitive_def, MulAction.isPretransitive_iff_orbit_eq_univ a₀,
    ← hrange]
  exact (Set.image_eq_image (e.injective.comp Sum.inl_injective)).symm

/-- Decompose the labelled Galois sets of size {lean}`n` in which a base label {lean}`i₀` has orbit
{lean}`s` into a transitive Galois set on {lean}`Fin m` (labelling {lean}`s` via {lean}`e₁`) and a
Galois set on {lean}`Fin l` (labelling the complement via {lean}`e₂`). -/
def orbitSumEquiv {i₀ : Fin n} {s : Set (Fin n)} [DecidablePred (· ∈ s)]
    (hi₀ : i₀ ∈ s) (e₁ : Fin m ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s}) :
    {ρ₁ : GaloisSet K m // ρ₁.IsTransitive} × GaloisSet K l ≃
      {ρ : GaloisSet K n //
        letI := ρ.mulAction
        MulAction.orbit Gal(SeparableClosure K/K) i₀ = s} :=
  (Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
    ((sumComplEquiv e₁ e₂).subtypeEquiv fun q ↦ by
      rw [coe_sumComplEquiv_apply]
      exact isTransitive_iff_orbit_sum_sumCompl_eq hi₀ e₁ e₂ q.1 q.2)).trans
    (Equiv.subtypeSubtypeEquivSubtype fun {_} horb ↦ val_apply_mem_iff_of_orbit_eq horb)

/-- The forward direction of {name}`orbitSumEquiv` is {name}`GaloisSet.sum` along the induced
bijection {lean}`Fin m ⊕ Fin l ≃ Fin n`. -/
@[simp]
theorem coe_orbitSumEquiv_apply {i₀ : Fin n} {s : Set (Fin n)} [DecidablePred (· ∈ s)]
    (hi₀ : i₀ ∈ s) (e₁ : Fin m ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s})
    (p : {ρ₁ : GaloisSet K m // ρ₁.IsTransitive} × GaloisSet K l) :
    (orbitSumEquiv hi₀ e₁ e₂ p : GaloisSet K n) =
      sum p.1.val p.2 ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s))) := by
  simp [orbitSumEquiv, Equiv.prodSubtypeFstEquivSubtypeProd]

/-- The first component of {lean}`(orbitSumEquiv (K := K) hi₀ e₁ e₂).symm` restricts to {lean}`s`
along {lean}`e₁`. -/
@[simp]
theorem coe_fst_orbitSumEquiv_symm_apply {i₀ : Fin n} {s : Set (Fin n)} [DecidablePred (· ∈ s)]
    (hi₀ : i₀ ∈ s) (e₁ : Fin m ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s})
    (ρ : {ρ : GaloisSet K n //
      letI := ρ.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀ = s}) :
    (((orbitSumEquiv hi₀ e₁ e₂).symm ρ).1 : GaloisSet K m) =
      ρ.val.restrict (val_apply_mem_iff_of_orbit_eq ρ.property) e₁ := by
  simp [orbitSumEquiv, Equiv.prodSubtypeFstEquivSubtypeProd]

/-- The second component of {lean}`(orbitSumEquiv (K := K) hi₀ e₁ e₂).symm` restricts to $`s^c`
along {lean}`e₂`. -/
@[simp]
theorem snd_orbitSumEquiv_symm_apply {i₀ : Fin n} {s : Set (Fin n)} [DecidablePred (· ∈ s)]
    (hi₀ : i₀ ∈ s) (e₁ : Fin m ≃ s) (e₂ : Fin l ≃ {j : Fin n // j ∉ s})
    (ρ : {ρ : GaloisSet K n //
      letI := ρ.mulAction; MulAction.orbit Gal(SeparableClosure K/K) i₀ = s}) :
    ((orbitSumEquiv hi₀ e₁ e₂).symm ρ).2 =
      ρ.val.restrict (fun σ j ↦ not_congr (val_apply_mem_iff_of_orbit_eq ρ.property σ j)) e₂ := by
  simp [orbitSumEquiv, Equiv.prodSubtypeFstEquivSubtypeProd]

end TauCeti.GaloisSet
