/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.FilteredAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The filtered algebra of classical pseudodifferential operators on a vector bundle

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E` a smooth complex vector bundle over $`M`
with finite-dimensional fibres. Write $`\Psi^m(E)` for the classical pseudodifferential operators of
order $`m` from the smooth sections of $`E` to themselves
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`). Between different bundles,
composition $`\Psi^{m'}(F, G) \circ \Psi^m(E, F) \subseteq \Psi^{m' + m}(E, G)` and the inclusions
$`\Psi^{m - 1}(E, F) \subseteq \Psi^m(E, F)` make the classical operators a filtered category
({name}`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`,
{name}`TauCeti.sectionClassicalPseudodifferentialOperators_le`). This file packages the
endomorphisms of one bundle as a filtered algebra, as
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.FilteredAlgebra")}`TauCeti.instIsRingFiltrationClassicalPseudodifferentialOperators`
does for the complex-valued functions (Melrose, _Introduction to Microlocal Analysis_, §5.3).

* *Grading and filtration.* The family $`m \mapsto \Psi^m(E)` is a graded monoid indexed by
  $`\mathbb{R}` ({forward}`TauCeti.instGradedMonoidSectionClassicalPseudodifferentialOperators`),
  and $`k \mapsto \Psi^k(E)` over $`k \in \mathbb{Z}` is a ring filtration of the endomorphisms of
  the smooth sections of $`E`
  ({forward}`TauCeti.instIsRingFiltrationSectionClassicalPseudodifferentialOperators`). Its union is
  the subalgebra $`\Psi^{\mathbb{Z}}(E)` of the operators of integer order
  ({forward}`TauCeti.sectionClassicalPseudodifferentialAlgebra`).
* *The full symbol quotient.* The operators of order $`-\infty`
  ({name}`TauCeti.sectionSmoothingPseudodifferentialOperators`) form a two-sided ideal of
  $`\Psi^{\mathbb{Z}}(E)` ({forward}`TauCeti.sectionSmoothingPseudodifferentialTwoSidedIdeal`), with
  quotient the full symbol algebra $`\Psi^{\mathbb{Z}}(E) / \Psi^{-\infty}(E)`
  ({forward}`TauCeti.SectionClassicalFullSymbolAlgebra`). Two operators have the same class
  ({forward}`TauCeti.sectionClassicalFullSymbol`) exactly when they differ by an operator of order
  $`-\infty` ({forward}`TauCeti.sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff`), and
  then they have the same principal symbol
  ({forward}`TauCeti.sectionClassicalPrincipalSymbol_eq_of_sectionClassicalFullSymbol_eq`). On a
  σ-compact manifold every elliptic operator of integer order is a unit of the full symbol algebra
  ({forward}`TauCeti.IsSectionClassicalElliptic.isUnit_sectionClassicalFullSymbol`).

## References

* R. Melrose, _Introduction to Microlocal Analysis_, §5.3, Propositions 5.1 and 5.2 (the
  filtered algebra of pseudodifferential operators on a manifold and its principal symbol
  sequence).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1
  (pseudodifferential operators between sections of vector bundles and their parametrices).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-! ### The grading by real orders and the filtration by integer orders -/

/-- *The classical pseudodifferential operators on a bundle are graded by their real orders*:
the identity has order $`0` and the composition of operators of orders $`m` and $`m'` has order
$`m + m'`. -/
instance instGradedMonoidSectionClassicalPseudodifferentialOperators :
    SetLike.GradedMonoid (sectionClassicalPseudodifferentialOperators (n := n) (M := M)
      (V := V) (E := E) (W := V) (F := E)) where
  one_mem := by
    rw [Module.End.one_eq_id]
    exact id_mem_sectionClassicalPseudodifferentialOperators
  mul_mem _ _ _ _ hP hQ := by
    rw [Module.End.mul_eq_comp]
    exact comp_mem_sectionClassicalPseudodifferentialOperators hP hQ

/-- The classical pseudodifferential operators of integer orders on a bundle form a graded monoid
indexed by $`\mathbb{Z}`. -/
instance instGradedMonoidSectionClassicalPseudodifferentialOperatorsInt :
    SetLike.GradedMonoid fun k : ℤ ↦ sectionClassicalPseudodifferentialOperators (n := n)
      (M := M) (V := V) (E := E) (W := V) (F := E) k where
  one_mem := by
    rw [Int.cast_zero]
    exact SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ hP hQ := by
    rw [Int.cast_add]
    exact SetLike.GradedMul.mul_mem hP hQ

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] in
/-- The classical pseudodifferential operators of integer order on a bundle increase with the
order. -/
theorem monotone_sectionClassicalPseudodifferentialOperators_int :
    Monotone fun k : ℤ ↦ sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V)
      (E := E) (W := V) (F := E) k :=
  monotone_int_of_le_succ fun k ↦
    sectionClassicalPseudodifferentialOperators_le 1 (by push_cast; ring)

/-- *The filtered algebra of classical pseudodifferential operators on a bundle.* The classical
pseudodifferential operators $`\Psi^k(E)` of integer order $`k` form a ring filtration of the
endomorphisms of the smooth sections of {lean}`E`, the part below $`\Psi^k(E)` being
$`\Psi^{k - 1}(E)`. -/
instance instIsRingFiltrationSectionClassicalPseudodifferentialOperators :
    IsRingFiltration (fun k : ℤ ↦ sectionClassicalPseudodifferentialOperators (n := n) (M := M)
        (V := V) (E := E) (W := V) (F := E) k)
      fun k ↦ sectionClassicalPseudodifferentialOperators ((k - 1 : ℤ) : ℝ) :=
  IsRingFiltration.mk_int _ monotone_sectionClassicalPseudodifferentialOperators_int

/-! ### The algebra of operators of integer order -/

variable (n M V E) in
/-- The *algebra $`\Psi^{\mathbb{Z}}(E)` of classical pseudodifferential operators of integer order*
on the smooth sections of a bundle {lean}`E`: the operators which are classical pseudodifferential
operators of some integer order. It is the union of the ring filtration
{name}`TauCeti.instIsRingFiltrationSectionClassicalPseudodifferentialOperators`. -/
def sectionClassicalPseudodifferentialAlgebra :
    Subalgebra ℂ (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) where
  carrier := {P | ∃ k : ℤ, P ∈ sectionClassicalPseudodifferentialOperators (k : ℝ)}
  mul_mem' := fun ⟨k, hP⟩ ⟨l, hQ⟩ ↦
    ⟨k + l, SetLike.GradedMul.mul_mem (A := fun k : ℤ ↦
      sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := V)
        (F := E) k) hP hQ⟩
  add_mem' := fun ⟨k, hP⟩ ⟨l, hQ⟩ ↦
    ⟨max k l, add_mem
      (monotone_sectionClassicalPseudodifferentialOperators_int (le_max_left k l) hP)
      (monotone_sectionClassicalPseudodifferentialOperators_int (le_max_right k l) hQ)⟩
  algebraMap_mem' c := ⟨0, by
    rw [Int.cast_zero, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded _)⟩

@[simp]
theorem mem_sectionClassicalPseudodifferentialAlgebra_iff
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} :
    P ∈ sectionClassicalPseudodifferentialAlgebra n M V E ↔
      ∃ k : ℤ, P ∈ sectionClassicalPseudodifferentialOperators (k : ℝ) :=
  Iff.rfl

/-- A classical pseudodifferential operator of integer order on a bundle lies in
$`\Psi^{\mathbb{Z}}(E)`. -/
theorem mem_sectionClassicalPseudodifferentialAlgebra_of_mem {k : ℤ}
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators (k : ℝ)) :
    P ∈ sectionClassicalPseudodifferentialAlgebra n M V E :=
  ⟨k, hP⟩

/-- The underlying submodule of $`\Psi^{\mathbb{Z}}(E)` is the union
$`\bigcup_{k \in \mathbb{Z}} \Psi^k(E)` of the filtration. -/
theorem toSubmodule_sectionClassicalPseudodifferentialAlgebra :
    Subalgebra.toSubmodule (sectionClassicalPseudodifferentialAlgebra n M V E) =
      ⨆ k : ℤ, sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E)
        (W := V) (F := E) k := by
  ext P
  rw [Subalgebra.mem_toSubmodule, mem_sectionClassicalPseudodifferentialAlgebra_iff,
    Submodule.mem_iSup_of_directed _
      monotone_sectionClassicalPseudodifferentialOperators_int.directed_le]

/-- The operators of order $`-\infty` on a bundle have every integer order, so they lie in
$`\Psi^{\mathbb{Z}}(E)`. -/
theorem
    mem_sectionClassicalPseudodifferentialAlgebra_of_mem_sectionSmoothingPseudodifferentialOperators
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    P ∈ sectionClassicalPseudodifferentialAlgebra n M V E :=
  ⟨0, sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    _ hP⟩

/-! ### The full symbol algebra -/

variable (n M V E) in
/-- The *operators of order $`-\infty` on a bundle form a two-sided ideal* of the algebra
$`\Psi^{\mathbb{Z}}(E)` of classical pseudodifferential operators of integer order: they absorb
composition on either side
({name}`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_left`,
{name}`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_right`). -/
def sectionSmoothingPseudodifferentialTwoSidedIdeal :
    TwoSidedIdeal (sectionClassicalPseudodifferentialAlgebra n M V E) :=
  TwoSidedIdeal.mk'
    {P | (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionSmoothingPseudodifferentialOperators}
    (zero_mem _) (fun hP hQ ↦ add_mem hP hQ) (fun hP ↦ neg_mem hP)
    (fun {P _} hQ ↦ by
      obtain ⟨k, hP⟩ := P.property
      exact comp_mem_sectionSmoothingPseudodifferentialOperators_of_right hP hQ)
    (fun {_ Q} hP ↦ by
      obtain ⟨k, hQ⟩ := Q.property
      exact comp_mem_sectionSmoothingPseudodifferentialOperators_of_left hP hQ)

@[simp]
theorem mem_sectionSmoothingPseudodifferentialTwoSidedIdeal_iff
    {P : sectionClassicalPseudodifferentialAlgebra n M V E} :
    P ∈ sectionSmoothingPseudodifferentialTwoSidedIdeal n M V E ↔
      (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionSmoothingPseudodifferentialOperators :=
  TwoSidedIdeal.mem_mk' ..

variable (n M V E) in
/-- The *full symbol algebra* $`\Psi^{\mathbb{Z}}(E) / \Psi^{-\infty}(E)` of a bundle {lean}`E`: the
classical pseudodifferential operators of integer order on the smooth sections of {lean}`E` modulo
the operators of order $`-\infty`. -/
abbrev SectionClassicalFullSymbolAlgebra : Type _ :=
  (sectionSmoothingPseudodifferentialTwoSidedIdeal n M V E).ringCon.Quotient

variable (n M V E) in
/-- The *full symbol* of a classical pseudodifferential operator of integer order on a bundle: its
class modulo the operators of order $`-\infty`, as an algebra map from $`\Psi^{\mathbb{Z}}(E)` onto
{name}`TauCeti.SectionClassicalFullSymbolAlgebra`. -/
def sectionClassicalFullSymbol :
    sectionClassicalPseudodifferentialAlgebra n M V E →ₐ[ℂ]
      SectionClassicalFullSymbolAlgebra n M V E :=
  (sectionSmoothingPseudodifferentialTwoSidedIdeal n M V E).ringCon.mkₐ ℂ

theorem sectionClassicalFullSymbol_surjective :
    Function.Surjective (sectionClassicalFullSymbol n M V E) :=
  RingCon.mkₐ_surjective _

/-- *Two operators on a bundle have the same full symbol exactly when they differ by an operator
of order $`-\infty`.* -/
theorem sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff
    {P Q : sectionClassicalPseudodifferentialAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P = sectionClassicalFullSymbol n M V E Q ↔
      (P - Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionSmoothingPseudodifferentialOperators := by
  rw [sectionClassicalFullSymbol, RingCon.mkₐ_apply, RingCon.mkₐ_apply, RingCon.eq,
    TwoSidedIdeal.rel_iff, mem_sectionSmoothingPseudodifferentialTwoSidedIdeal_iff,
    Subalgebra.coe_sub]

/-- *The full symbol of an operator on a bundle vanishes exactly when it has order $`-\infty`.* -/
theorem sectionClassicalFullSymbol_eq_zero_iff
    {P : sectionClassicalPseudodifferentialAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P = 0 ↔
      (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
        sectionSmoothingPseudodifferentialOperators := by
  rw [← map_zero (sectionClassicalFullSymbol n M V E),
    sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff, ZeroMemClass.coe_zero,
    sub_zero]

/-- *The full symbol of an operator on a bundle is $`1` exactly when the operator differs from the
identity by an operator of order $`-\infty`.* -/
@[simp]
theorem sectionClassicalFullSymbol_eq_one_iff
    {P : sectionClassicalPseudodifferentialAlgebra n M V E} :
    sectionClassicalFullSymbol n M V E P = 1 ↔
      (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) - LinearMap.id ∈
        sectionSmoothingPseudodifferentialOperators := by
  rw [← map_one (sectionClassicalFullSymbol n M V E),
    sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff, Subalgebra.coe_one,
    Module.End.one_eq_id]

/-- *The principal symbol only depends on the full symbol.* If two classical pseudodifferential
operators of order {lean}`m` on a bundle have the same full symbol, they have the same principal
symbol of order {lean}`m`. -/
theorem sectionClassicalPrincipalSymbol_eq_of_sectionClassicalFullSymbol_eq {m : ℝ}
    {P Q : sectionClassicalPseudodifferentialAlgebra n M V E}
    (hP : (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators m)
    (hQ : (Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators m)
    (hPQ : sectionClassicalFullSymbol n M V E P = sectionClassicalFullSymbol n M V E Q) :
    sectionClassicalPrincipalSymbol m P.val = sectionClassicalPrincipalSymbol m Q.val := by
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (m - 1) (sectionClassicalFullSymbol_eq_sectionClassicalFullSymbol_iff.1 hPQ)
  ext x ξ : 2
  rw [← sub_eq_zero, ← sectionClassicalPrincipalSymbol_sub hP hQ,
    sectionClassicalPrincipalSymbol_eq_zero_of_mem_sub_one hR]

/-- *Elliptic operators on a bundle are units of the full symbol algebra.* On a σ-compact manifold,
an elliptic classical pseudodifferential operator {lean}`P` of integer order {lean}`k` on the smooth
sections of {lean}`E` has a parametrix $`Q` of order $`-k`, inverting {lean}`P` modulo operators of
order $`-\infty`
({name}`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators`),
so the full symbol of {lean}`P` is invertible, with inverse the full symbol of $`Q`. -/
theorem IsSectionClassicalElliptic.isUnit_sectionClassicalFullSymbol [SigmaCompactSpace M]
    {k : ℤ} {P : sectionClassicalPseudodifferentialAlgebra n M V E}
    (hP : (P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators (k : ℝ))
    (hPe : IsSectionClassicalElliptic (k : ℝ) P.val) :
    IsUnit (sectionClassicalFullSymbol n M V E P) := by
  obtain ⟨Q, hQ, hPQ, hQP⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hQ' : Q ∈ sectionClassicalPseudodifferentialAlgebra n M V E :=
    ⟨-k, by rwa [Int.cast_neg]⟩
  refine isUnit_iff_exists.2 ⟨sectionClassicalFullSymbol n M V E ⟨Q, hQ'⟩, ?_, ?_⟩ <;>
    rw [← map_mul, sectionClassicalFullSymbol_eq_one_iff, Subalgebra.coe_mul,
      Module.End.mul_eq_comp]
  exacts [hPQ, hQP]

end TauCeti
