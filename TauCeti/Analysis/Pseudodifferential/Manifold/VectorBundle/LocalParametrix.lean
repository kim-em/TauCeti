/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Geometry.Manifold.ContMDiffMap.Support
import TauCeti.Topology.Algebra.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Patching local parametrices of pseudodifferential operators between bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E`, $`F` smooth complex vector bundles over
$`M` with finite-dimensional model fibres $`V` and $`W`, and let $`P : \Gamma(E) \to \Gamma(F)` be a
classical pseudodifferential operator of order $`m`. A parametrix of $`P` is usually built from
local pieces: operators $`Q_j : \Gamma(F) \to \Gamma(E)` that invert $`P` modulo operators of order
$`-\infty` near a piece of $`M`, typically quantizations in a chart of the local inverse-symbol
expansion. This file glues such local parametrices into a global one, following Hörmander (III,
§18.1) and Taylor (Lecture I, §4): for smooth functions $`\varphi_j` with $`\sum_j \varphi_j = 1`
and cutoffs $`\psi_j` equal to $`1` near the supports of the $`\varphi_j`, the *patched operator*

$`Q = \sum_j \psi_j Q_j \varphi_j`, that is $`s \mapsto \sum_j \psi_j \cdot Q_j(\varphi_j \cdot s)`,

is a right parametrix of $`P` as soon as each $`Q_j` is one near the support of $`\psi_j`, in the
sense that $`\psi_j (P Q_j - 1) \varphi_j` has order $`-\infty`. No compactness is needed: the
family is finite, but the $`\varphi_j` need not have compact supports.

*The remainders.* With $`[P, \psi] = s \mapsto P(\psi s) - \psi P s`
({name}`TauCeti.smulCommutator`), the identities $`P \psi_j = \psi_j P + [P, \psi_j]`,
$`\psi_j \varphi_j = \varphi_j` and $`\sum_j \varphi_j = 1` give, exactly,

$`P Q - 1 = \sum_j \psi_j (P Q_j - 1) \varphi_j + \sum_j [P, \psi_j] Q_j \varphi_j`

({forward}`TauCeti.comp_sum_smul_comp_smul_sub_id_eq`). The commutator terms
$`[P, \psi_j] Q_j \varphi_j` have order $`-\infty`
({forward}`TauCeti.smulCommutator_comp_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`):
the function $`1 - \psi_j` vanishes near the support of $`\varphi_j`, and

$`[P, \psi] Q \varphi = (1 - \psi) (P Q) \varphi - P ((1 - \psi) Q \varphi)`,

where both $`(1 - \psi) (P Q) \varphi` and $`(1 - \psi) Q \varphi` have order $`-\infty` by
pseudolocality ({name}`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`), the
operators of order $`-\infty` forming an ideal. So $`P Q - 1` agrees with
$`\sum_j \psi_j (P Q_j - 1) \varphi_j` modulo order $`-\infty`.

*Left parametrices* are patched the other way round, as $`Q' = \sum_j \varphi_j Q_j \psi_j`, with

$`Q' P - 1 = \sum_j \varphi_j (Q_j P - 1) \psi_j - \sum_j \varphi_j Q_j [P, \psi_j]`

({forward}`TauCeti.sum_smul_comp_smul_comp_sub_id_eq`), whose commutator terms again have order
$`-\infty`
({forward}`TauCeti.smul_comp_comp_smulCommutator_mem_sectionSmoothingPseudodifferentialOperators`).
If every $`Q_j` is a two-sided parametrix of $`P` near the support of $`\psi_j`, then $`Q'` is a
left and $`Q` a right parametrix, so by the uniqueness of parametrices $`Q` is a two-sided
parametrix of $`P`
({forward (full := TauCeti.comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem)}`comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem`).
In particular $`P` is then elliptic
({forward}`TauCeti.isSectionClassicalElliptic_of_forall_smul_comp_smul_mem`): ellipticity can be
read off from local parametrices.

## Main results

* {forward}`TauCeti.smulCommutator_comp_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`,
  {forward}`TauCeti.smul_comp_comp_smulCommutator_mem_sectionSmoothingPseudodifferentialOperators`:
  the commutator remainders $`[P, \psi] Q \varphi` and $`\varphi Q [P, \psi]` have order $`-\infty`
  when $`\psi = 1` near the support of $`\varphi`.
* {forward}`TauCeti.comp_sum_smul_comp_smul_sub_id_eq`,
  {forward}`TauCeti.sum_smul_comp_smul_comp_sub_id_eq`: the exact remainders of the patched
  operators $`\sum_j \psi_j Q_j \varphi_j` and $`\sum_j \varphi_j Q_j \psi_j`.
* {forward (full := TauCeti.comp_sum_smul_comp_smul_sub_id_mem_sectionSmoothingPseudodifferentialOperators)}`comp_sum_smul_comp_smul_sub_id_mem_sectionSmoothingPseudodifferentialOperators`,
  {forward (full := TauCeti.sum_smul_comp_smul_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators)}`sum_smul_comp_smul_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators`:
  local right (left) parametrices patch to a global right (left) parametrix.
* {forward (full := TauCeti.comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem)}`comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem`:
  local two-sided parametrices patch to a global two-sided parametrix.
* {forward}`TauCeti.isSectionClassicalElliptic_of_forall_smul_comp_smul_mem`: an operator with local
  two-sided parametrices of the opposite order is elliptic.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1 (parametrices of
  elliptic operators, and operators between vector bundles).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §4,
  (4.1)–(4.6).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### The commutator remainders -/

section Commutator

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {φ ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

omit [FiniteDimensional ℂ W] in
/-- *The commutator remainder of a right patching has order $`-\infty`.* Let
$`P : \Gamma(E) \to \Gamma(F)` and $`Q : \Gamma(G) \to \Gamma(E)` be classical pseudodifferential
operators between bundles, and let {lean}`ψ` equal $`1` near the support of {lean}`φ`. Then
$`[P, \psi] Q \varphi`, that is $`s \mapsto P(\psi Q(\varphi s)) - \psi P(Q(\varphi s))`, has order
$`-\infty`. -/
theorem smulCommutator_comp_comp_smul_mem_sectionSmoothingPseudodifferentialOperators
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    smulCommutator ℂ ψ P ∘ₗ Q ∘ₗ (φ • LinearMap.id) ∈
      sectionSmoothingPseudodifferentialOperators := by
  -- Writing `ψ = 1 - (1 - ψ)`, `[P, ψ] Q φ = (1 - ψ) (P Q) φ - P ((1 - ψ) Q φ)`, and `1 - ψ`
  -- vanishes near the support of `φ`.
  have h : smulCommutator ℂ ψ P ∘ₗ Q ∘ₗ (φ • LinearMap.id) =
      (1 - ψ) • ((P ∘ₗ Q) ∘ₗ (φ • LinearMap.id)) -
        P ∘ₗ ((1 - ψ) • (Q ∘ₗ (φ • LinearMap.id))) := by
    refine LinearMap.ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, smulCommutator_apply_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_smul, one_smul, map_sub]
    abel
  have hdisj : Disjoint (tsupport ⇑(1 - ψ)) (tsupport φ) :=
    (disjoint_tsupport_iff_eventuallyEq.2 (hψ.mono fun x hx ↦ by simp [hx])).symm
  rw [h]
  exact sub_mem
    (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators
      (comp_mem_sectionClassicalPseudodifferentialOperators hP hQ) hdisj)
    (comp_mem_sectionSmoothingPseudodifferentialOperators_of_right hP
      (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hQ hdisj))

omit [FiniteDimensional ℂ V] in
/-- *The commutator remainder of a left patching has order $`-\infty`.* Let
$`P : \Gamma(E) \to \Gamma(F)` and $`Q : \Gamma(F) \to \Gamma(G)` be classical pseudodifferential
operators between bundles, and let {lean}`ψ` equal $`1` near the support of {lean}`φ`. Then
$`\varphi Q [P, \psi]`, that is $`s \mapsto \varphi Q(P(\psi s)) - \varphi Q(\psi P s)`, has order
$`-\infty`. -/
theorem smul_comp_comp_smulCommutator_mem_sectionSmoothingPseudodifferentialOperators
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) :
    (φ • Q) ∘ₗ smulCommutator ℂ ψ P ∈ sectionSmoothingPseudodifferentialOperators := by
  -- Writing `ψ = 1 - (1 - ψ)`, `φ Q [P, ψ] = (φ Q (1 - ψ)) P - φ (Q P) (1 - ψ)`, and `1 - ψ`
  -- vanishes near the support of `φ`.
  have h : (φ • Q) ∘ₗ smulCommutator ℂ ψ P =
      (φ • (Q ∘ₗ ((1 - ψ) • LinearMap.id))) ∘ₗ P -
        φ • ((Q ∘ₗ P) ∘ₗ ((1 - ψ) • LinearMap.id)) := by
    refine LinearMap.ext fun s ↦ ?_
    simp only [LinearMap.comp_apply, smulCommutator_apply_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_smul, one_smul, map_sub, smul_sub]
    abel
  have hdisj : Disjoint (tsupport φ) (tsupport ⇑(1 - ψ)) :=
    disjoint_tsupport_iff_eventuallyEq.2 (hψ.mono fun x hx ↦ by simp [hx])
  rw [h]
  exact sub_mem
    (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left
      (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hQ hdisj) hP)
    (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators
      (comp_mem_sectionClassicalPseudodifferentialOperators hQ hP) hdisj)

end Commutator

/-! ### Patching local parametrices -/

section Patching

variable {ι : Type*} {s : Finset ι} {φ ψ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {Q : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- *The remainder of a right patching.* If the smooth functions $`\varphi_j` add up to $`1` and
$`\psi_j \varphi_j = \varphi_j`, then the patched operator $`Q = \sum_j \psi_j Q_j \varphi_j`
satisfies

$`P Q - 1 = \sum_j \psi_j (P Q_j - 1) \varphi_j + \sum_j [P, \psi_j] Q_j \varphi_j`. -/
theorem comp_sum_smul_comp_smul_sub_id_eq (hφ : ∑ j ∈ s, φ j = 1)
    (hψφ : ∀ j ∈ s, ψ j * φ j = φ j) :
    P ∘ₗ (∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id))) - LinearMap.id =
      ∑ j ∈ s, ψ j • ((P ∘ₗ Q j - LinearMap.id) ∘ₗ (φ j • LinearMap.id)) +
        ∑ j ∈ s, smulCommutator ℂ (ψ j) P ∘ₗ Q j ∘ₗ (φ j • LinearMap.id) := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
    map_sum, LinearMap.id_apply, LinearMap.smul_apply, smulCommutator_apply_apply]
  -- Split `u = ∑ⱼ φⱼ u` and compare the sums term by term.
  conv_lhs => arg 2; rw [← one_smul (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u, ← hφ,
    Finset.sum_smul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [smul_sub, smul_smul, hψφ j hj]
  abel

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- *The remainder of a left patching.* If the smooth functions $`\varphi_j` add up to $`1` and
$`\psi_j \varphi_j = \varphi_j`, then the patched operator $`Q' = \sum_j \varphi_j Q_j \psi_j`
satisfies

$`Q' P - 1 = \sum_j \varphi_j (Q_j P - 1) \psi_j - \sum_j \varphi_j Q_j [P, \psi_j]`. -/
theorem sum_smul_comp_smul_comp_sub_id_eq (hφ : ∑ j ∈ s, φ j = 1)
    (hψφ : ∀ j ∈ s, ψ j * φ j = φ j) :
    (∑ j ∈ s, φ j • (Q j ∘ₗ (ψ j • LinearMap.id))) ∘ₗ P - LinearMap.id =
      ∑ j ∈ s, φ j • ((Q j ∘ₗ P - LinearMap.id) ∘ₗ (ψ j • LinearMap.id)) -
        ∑ j ∈ s, (φ j • Q j) ∘ₗ smulCommutator ℂ (ψ j) P := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.id_apply,
    LinearMap.smul_apply, smulCommutator_apply_apply]
  -- Split `u = ∑ⱼ φⱼ u` and compare the sums term by term.
  conv_lhs => arg 2; rw [← one_smul (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u, ← hφ,
    Finset.sum_smul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [map_sub, smul_sub, smul_smul, mul_comm (φ j) (ψ j), hψφ j hj]
  abel

omit [FiniteDimensional ℂ W] in
/-- *Patching local right parametrices.* Let $`P : \Gamma(E) \to \Gamma(F)` be a classical
pseudodifferential operator between bundles, $`\varphi_j` smooth functions adding up to $`1`,
$`\psi_j` smooth functions equal to $`1` near the supports of the $`\varphi_j`, and
$`Q_j : \Gamma(F) \to \Gamma(E)` classical pseudodifferential operators that are right parametrices
of {lean}`P` near the supports of the $`\psi_j`: $`\psi_j (P Q_j - 1) \varphi_j` has order
$`-\infty`. Then the patched operator $`Q = \sum_j \psi_j Q_j \varphi_j` is a right parametrix of
{lean}`P`: $`P Q - 1` has order $`-\infty`. -/
theorem comp_sum_smul_comp_smul_sub_id_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators m')
    (hφ : ∑ j ∈ s, φ j = 1) (hψ : ∀ j ∈ s, ∀ᶠ x in 𝓝ˢ (tsupport (φ j)), ψ j x = 1)
    (hPQ : ∀ j ∈ s, ψ j • ((P ∘ₗ Q j - LinearMap.id) ∘ₗ (φ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators) :
    P ∘ₗ (∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id))) - LinearMap.id ∈
      sectionSmoothingPseudodifferentialOperators := by
  rw [comp_sum_smul_comp_smul_sub_id_eq hφ fun j hj ↦
    ContMDiffMap.mul_eq_right_of_eqOn_one fun x hx ↦
      (hψ j hj).self_of_nhdsSet x (subset_tsupport _ hx)]
  exact add_mem (Submodule.sum_mem _ hPQ) (Submodule.sum_mem _ fun j hj ↦
    smulCommutator_comp_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP (hQ j hj)
      (hψ j hj))

omit [FiniteDimensional ℂ V] in
/-- *Patching local left parametrices.* Let $`P : \Gamma(E) \to \Gamma(F)` be a classical
pseudodifferential operator between bundles, $`\varphi_j` smooth functions adding up to $`1`,
$`\psi_j` smooth functions equal to $`1` near the supports of the $`\varphi_j`, and
$`Q_j : \Gamma(F) \to \Gamma(E)` classical pseudodifferential operators that are left parametrices
of {lean}`P` near the supports of the $`\psi_j`: $`\varphi_j (Q_j P - 1) \psi_j` has order
$`-\infty`. Then the patched operator $`Q' = \sum_j \varphi_j Q_j \psi_j` is a left parametrix of
{lean}`P`: $`Q' P - 1` has order $`-\infty`. -/
theorem sum_smul_comp_smul_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators m')
    (hφ : ∑ j ∈ s, φ j = 1) (hψ : ∀ j ∈ s, ∀ᶠ x in 𝓝ˢ (tsupport (φ j)), ψ j x = 1)
    (hQP : ∀ j ∈ s, φ j • ((Q j ∘ₗ P - LinearMap.id) ∘ₗ (ψ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators) :
    (∑ j ∈ s, φ j • (Q j ∘ₗ (ψ j • LinearMap.id))) ∘ₗ P - LinearMap.id ∈
      sectionSmoothingPseudodifferentialOperators := by
  rw [sum_smul_comp_smul_comp_sub_id_eq hφ fun j hj ↦
    ContMDiffMap.mul_eq_right_of_eqOn_one fun x hx ↦
      (hψ j hj).self_of_nhdsSet x (subset_tsupport _ hx)]
  exact sub_mem (Submodule.sum_mem _ hQP) (Submodule.sum_mem _ fun j hj ↦
    smul_comp_comp_smulCommutator_mem_sectionSmoothingPseudodifferentialOperators hP (hQ j hj)
      (hψ j hj))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *Patched operators are classical.* A patched operator $`\sum_j \psi_j Q_j \varphi_j` of
classical pseudodifferential operators $`Q_j : \Gamma(F) \to \Gamma(E)` of order {lean}`m'` is a
classical pseudodifferential operator of order {lean}`m'`. -/
theorem sum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators m') :
    ∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id)) ∈ sectionClassicalPseudodifferentialOperators m' :=
  Submodule.sum_mem _ fun j hj ↦ smul_mem_sectionClassicalPseudodifferentialOperators
    (comp_smul_mem_sectionClassicalPseudodifferentialOperators (hQ j hj) (φ j)) (ψ j)

/-- *Patching local parametrices.* Let $`P : \Gamma(E) \to \Gamma(F)` be a classical
pseudodifferential operator between bundles, $`\varphi_j` smooth functions adding up to $`1`,
$`\psi_j` smooth functions equal to $`1` near the supports of the $`\varphi_j`, and
$`Q_j : \Gamma(F) \to \Gamma(E)` classical pseudodifferential operators that are two-sided
parametrices of {lean}`P` near the supports of the $`\psi_j`: $`\psi_j (P Q_j - 1) \varphi_j` and
$`\varphi_j (Q_j P - 1) \psi_j` have order $`-\infty`. Then the patched operator
$`Q = \sum_j \psi_j Q_j \varphi_j` is a two-sided parametrix of {lean}`P`: $`P Q - 1` and $`Q P - 1`
have order $`-\infty`. -/
theorem comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators m')
    (hφ : ∑ j ∈ s, φ j = 1) (hψ : ∀ j ∈ s, ∀ᶠ x in 𝓝ˢ (tsupport (φ j)), ψ j x = 1)
    (hPQ : ∀ j ∈ s, ψ j • ((P ∘ₗ Q j - LinearMap.id) ∘ₗ (φ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators)
    (hQP : ∀ j ∈ s, φ j • ((Q j ∘ₗ P - LinearMap.id) ∘ₗ (ψ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators) :
    P ∘ₗ (∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id))) - LinearMap.id ∈
        sectionSmoothingPseudodifferentialOperators ∧
      (∑ j ∈ s, ψ j • (Q j ∘ₗ (φ j • LinearMap.id))) ∘ₗ P - LinearMap.id ∈
        sectionSmoothingPseudodifferentialOperators := by
  -- `∑ⱼ φⱼ Qⱼ ψⱼ` is a left parametrix, so the right parametrix `∑ⱼ ψⱼ Qⱼ φⱼ` is two-sided.
  have hR := comp_sum_smul_comp_smul_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP hQ
    hφ hψ hPQ
  exact ⟨hR, right_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators
    (sum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators hQ)
    (sum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators hQ)
    (sum_smul_comp_smul_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP hQ hφ hψ
      hQP) hR hP⟩

/-- *Local parametrices detect ellipticity.* Let $`P : \Gamma(E) \to \Gamma(F)` be a classical
pseudodifferential operator of order {lean}`m` between bundles, $`\varphi_j` smooth functions adding
up to $`1` and $`\psi_j` smooth functions equal to $`1` near the supports of the $`\varphi_j`. If
there are classical pseudodifferential operators $`Q_j : \Gamma(F) \to \Gamma(E)` of order $`-m`
with $`\psi_j (P Q_j - 1) \varphi_j` and $`\varphi_j (Q_j P - 1) \psi_j` of order $`-\infty`, then
{lean}`P` is elliptic. -/
theorem isSectionClassicalElliptic_of_forall_smul_comp_smul_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ j ∈ s, Q j ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hφ : ∑ j ∈ s, φ j = 1) (hψ : ∀ j ∈ s, ∀ᶠ x in 𝓝ˢ (tsupport (φ j)), ψ j x = 1)
    (hPQ : ∀ j ∈ s, ψ j • ((P ∘ₗ Q j - LinearMap.id) ∘ₗ (φ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators)
    (hQP : ∀ j ∈ s, φ j • ((Q j ∘ₗ P - LinearMap.id) ∘ₗ (ψ j • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators) :
    IsSectionClassicalElliptic m P := by
  obtain ⟨hR, hL⟩ :=
    comp_sum_smul_comp_smul_sub_id_mem_and_sum_smul_comp_smul_comp_sub_id_mem hP hQ hφ hψ hPQ hQP
  exact isSectionClassicalElliptic_iff.2 fun x ↦ IsSectionClassicalEllipticAt.of_comp_sub_id_mem
    (sum_smul_comp_smul_mem_sectionClassicalPseudodifferentialOperators hQ) hP (neg_add_cancel m)
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hL (-1))
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hR (-1)) x

end Patching

end TauCeti
