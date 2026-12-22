/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.DirectSum.Internal
import scripts.DocRoles

set_option doc.verso true

/-!
# Homogeneous generators of decomposed modules

Let $`M` be a module over a semiring $`B` with a decomposition $`\mathcal{M}` of $`M` into additive
subobjects, for instance submodules over some other semiring, or plain additive submonoids. No base
semiring is involved, and the first two results need no compatibility between the action of $`B` and
$`\mathcal{M}`:

* the homogeneous elements span $`M` over $`B`
  ({forward}`TauCeti.GradedModule.span_setOf_exists_mem_piece_eq_top`);
* if $`M` is finitely generated over $`B`, it is spanned over $`B` by finitely many homogeneous
  elements, recorded together with their degrees
  ({forward}`TauCeti.GradedModule.exists_finset_homogeneous_span`).

The last two results take a $`\mathbb{Z}`-indexed decomposition $`\mathcal{M}` and a decomposition
$`\mathcal{B}` of $`B` into additive subobjects, compatible with the action in the sense that a
scalar of degree $`i` sends $`\mathcal{M} j` into $`\mathcal{M} (j + i)` (for a degree map $`e` on
the index type of $`\mathcal{B}`, into $`\mathcal{M} (j + e(i))`):

* for an $`\mathbb{N}`-indexed $`\mathcal{B}`, any $`m \in \mathcal{M} d` in the $`B`-span of
  homogeneous elements $`G` is a sum over the elements of $`G` of degree $`\le d` with coefficients
  of degree $`\operatorname{toNat}(d - p_1)`
  ({forward}`TauCeti.GradedModule.exists_eq_sum_filter_decompose_smul`);
* if $`M` is finitely generated over $`B` and every scalar of negative degree vanishes, then the
  pieces $`\mathcal{M} d` vanish for all $`d` below some integer $`d_0`
  ({forward}`TauCeti.GradedModule.exists_forall_lt_forall_mem_piece_eq_zero`). This covers both an
  $`\mathbb{N}`-indexed $`\mathcal{B}`, with $`e` the cast to $`\mathbb{Z}`, and a
  $`\mathbb{Z}`-indexed $`\mathcal{B}` concentrated in nonnegative degrees, with $`e` the identity.

Finally, for $`\mathbb{N}`-indexed decompositions $`\mathcal{A}` of $`A` and $`\mathcal{M}` of $`M`
into submodules over a base semiring, compatible in the sense of the class
{name}`SetLike.GradedSMul` for $`\mathcal{A}` and $`\mathcal{M}`, if $`A` is generated in degree one
($`\mathcal{A}(n + 1) \le \mathcal{A}(1) \cdot \mathcal{A}(n)`) and $`M` is finitely generated over
$`A`, then $`M` is eventually generated in degree one:
$`\mathcal{M} (k + 1) = \mathcal{A} 1 \cdot \mathcal{M} k` for all large $`k`
({forward}`TauCeti.GradedModule.exists_forall_ge_piece_add_one_eq_smul`). For the Rees algebra this
is
{name (scope := "TauCeti.RingTheory.ReesAlgebra.GradedModule")}`reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul`.
-/

public section

open DirectSum

namespace TauCeti.GradedModule

/-- The homogeneous elements of a decomposition {lean}`ℳ` of {lean}`M` into additive subobjects span
{lean}`M` over any semiring acting on {lean}`M`. No compatibility between that action and the
decomposition is needed. -/
theorem span_setOf_exists_mem_piece_eq_top {M ι σ : Type*} (S : Type*) [Semiring S]
    [AddCommMonoid M] [Module S M] [DecidableEq ι] [SetLike σ M] [AddSubmonoidClass σ M]
    (ℳ : ι → σ) [Decomposition ℳ] : Submodule.span S {x : M | ∃ i, x ∈ ℳ i} = ⊤ := by
  classical
  refine top_unique fun x _ ↦ ?_
  rw [← sum_support_decompose ℳ x]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, (decompose ℳ x i).property⟩

/-- A module that is finitely generated over a semiring {lean}`B` and decomposed into additive
subobjects {lean}`ℳ` is spanned over {lean}`B` by finitely many homogeneous elements, recorded
together with their degrees. No compatibility between the action of {lean}`B` and the decomposition
is needed. This is the module analogue of Mathlib's
{name (scope := "Mathlib.RingTheory.GradedAlgebra.FiniteType")}`GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous`
and of its semiring variant
{name (scope := "TauCeti.RingTheory.GradedAlgebra.FiniteType")}`TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero`.
-/
theorem exists_finset_homogeneous_span {B M ι σM : Type*} [DecidableEq ι] [Semiring B]
    [AddCommMonoid M] [Module B M] [Module.Finite B M] [SetLike σM M] [AddSubmonoidClass σM M]
    (ℳ : ι → σM) [Decomposition ℳ] :
    ∃ G : Finset (ι × M), (∀ p ∈ G, p.2 ∈ ℳ p.1) ∧
      Submodule.span B (Set.range fun p : G ↦ p.val.2) = ⊤ := by
  classical
  have hspan := span_setOf_exists_mem_piece_eq_top B ℳ
  obtain ⟨s, hs, hs_span⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).mp (hspan ▸ Module.Finite.fg_top)
  choose deg hdeg using fun x : s ↦ hs x.property
  refine ⟨s.attach.image fun x ↦ (deg x, x.val), ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_attach, true_and]
    rintro _ ⟨x, rfl⟩
    exact hdeg x
  rw [← hspan, hs_span]
  congr 1
  ext
  simp

/-- Let {lean}`ℬ` be an $`\mathbb{N}`-indexed decomposition of {lean}`B` and {lean}`ℳ` a
$`\mathbb{Z}`-indexed decomposition of the {lean}`B`-module {lean}`M`, both into additive
subobjects, such that a scalar of degree $`i` sends $`\mathcal{M} j` into $`\mathcal{M} (j + i)`.
Then any {lean}`m ∈ ℳ d` in the {lean}`B`-span of homogeneous elements {lean}`G` decomposes as a sum
over those elements of degree $`\le d` with coefficients of degree $`\operatorname{toNat}(d - p_1)`.
-/
theorem exists_eq_sum_filter_decompose_smul {B M σB σM : Type*} [Semiring B] [SetLike σB B]
    [AddSubmonoidClass σB B] (ℬ : ℕ → σB) [Decomposition ℬ]
    [AddCommMonoid M] [Module B M] [SetLike σM M] [AddSubmonoidClass σM M] (ℳ : ℤ → σM)
    [Decomposition ℳ]
    (hgraded : ∀ (i : ℕ) (j : ℤ) (b : B), b ∈ ℬ i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + i))
    {G : Finset (ℤ × M)} (hGmem : ∀ p ∈ G, p.2 ∈ ℳ p.1)
    {d : ℤ} {m : M} (hm : m ∈ ℳ d)
    (hm_span : m ∈ Submodule.span B (Set.range fun p : G ↦ p.val.2)) :
    ∃ c : G → B, m = ∑ p ∈ Finset.univ.filter (fun p : G ↦ p.val.1 ≤ d),
      (decompose ℬ (c p) (d - p.val.1).toNat : B) • p.val.2 := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hm_span
  refine ⟨c, ?_⟩
  conv_lhs => rw [← decompose_of_mem_same ℳ hm, coe_decompose_sum]
  -- Terms of degree above `d` contribute nothing to the degree-`d` component.
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun p hp ↦ ?_)
  · exact decompose_map_eq_zero_of_lt ℬ ℳ ((smulAddHom B M).flip p.val.2)
      (fun i b hb ↦ hgraded i _ b hb _ (hGmem p.val p.property)) (by simpa using hp) (c p)
  · exact decompose_map_of_le ℬ ℳ ((smulAddHom B M).flip p.val.2)
      (fun i b hb ↦ hgraded i _ b hb _ (hGmem p.val p.property)) (Finset.mem_filter.mp hp).2
      (c p)

/-- *Vanishing in sufficiently negative degrees.* Let {lean}`ℬ` be a decomposition of {lean}`B` into
additive subobjects, with a degree map {lean}`e` to $`\mathbb{Z}` under which every scalar of
negative degree vanishes, and let {lean}`ℳ` be a $`\mathbb{Z}`-indexed decomposition of the finitely
generated {lean}`B`-module {lean}`M` into additive subobjects such that a scalar in $`\mathcal{B} i`
sends $`\mathcal{M} j` into $`\mathcal{M} (j + e(i))`. Then $`\mathcal{M} d` vanishes for all $`d`
below some integer $`d_0`. -/
theorem exists_forall_lt_forall_mem_piece_eq_zero {ιB B M σB σM : Type*} [DecidableEq ιB]
    [Semiring B] [SetLike σB B] [AddSubmonoidClass σB B] (ℬ : ιB → σB) [Decomposition ℬ]
    [AddCommMonoid M] [Module B M] [Module.Finite B M] [SetLike σM M] [AddSubmonoidClass σM M]
    (ℳ : ℤ → σM) [Decomposition ℳ] (e : ιB → ℤ) (he : ∀ i, e i < 0 → ∀ b ∈ ℬ i, b = 0)
    (hgraded : ∀ (i : ιB) (j : ℤ) (b : B), b ∈ ℬ i → ∀ m ∈ ℳ j, b • m ∈ ℳ (j + e i)) :
    ∃ d₀ : ℤ, ∀ d < d₀, ∀ m ∈ ℳ d, m = 0 := by
  classical
  obtain ⟨G, hGmem, hGspan⟩ := exists_finset_homogeneous_span (B := B) ℳ
  obtain ⟨d₀, hd₀⟩ := (G.image Prod.fst).exists_ge
  refine ⟨d₀, fun d hd m hm ↦ ?_⟩
  have hm_span : m ∈ Submodule.span B (Set.range fun p : G ↦ p.val.2) :=
    hGspan ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hm_span
  rw [← decompose_of_mem_same ℳ hm, coe_decompose_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  -- The degree-`d` component of `c p • p.2` only sees the components of `c p` of degree
  -- `d - p.1 < 0`, which vanish.
  refine (decompose_map_eq_sum ℬ ℳ ((smulAddHom B M).flip p.val.2) (fun i ↦ p.val.1 + e i)
    (fun i b hb ↦ hgraded i _ b hb _ (hGmem p.val p.property)) (c p) d).trans
    (Finset.sum_eq_zero fun i hi ↦ ?_)
  have hp := hd₀ _ (Finset.mem_image_of_mem Prod.fst p.property)
  have hi := (Finset.mem_filter.mp hi).2
  rw [he i (by omega) _ (decompose ℬ (c p) i).property, map_zero]

section DegreeOne

variable {R A M : Type*} [Semiring R] [Semiring A] [Module R A] [IsScalarTower R A A]
  {𝒜 : ℕ → Submodule R A} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  {ℳ : ℕ → Submodule R M} [SetLike.GradedSMul 𝒜 ℳ]

/-- Over a scalar grading {lean}`𝒜` generated in degree one, a scalar of degree $`n + 1` sends
{lean}`ℳ j` into {lean}`𝒜 1 • ℳ (j + n)`. -/
private theorem smul_mem_piece_one_smul (h𝒜 : ∀ n, 𝒜 (n + 1) ≤ 𝒜 1 * 𝒜 n) {n j : ℕ} {b : A}
    (hb : b ∈ 𝒜 (n + 1)) {m : M} (hm : m ∈ ℳ j) : b • m ∈ 𝒜 1 • ℳ (j + n) := by
  refine Submodule.mul_induction_on (h𝒜 n hb) (fun a ha c hc ↦ ?_) fun x y hx hy ↦ ?_
  · rw [mul_smul]
    exact Submodule.smul_mem_smul ha (add_comm n j ▸ SetLike.GradedSMul.smul_mem hc hm)
  · rw [add_smul]
    exact add_mem hx hy

variable (𝒜 ℳ) in
/-- *Eventual generation in degree one.* Let {lean}`𝒜` be an $`\mathbb{N}`-indexed decomposition of
{lean}`A` into {lean}`R`-submodules that is generated in degree one,
$`\mathcal{A}(n + 1) \le \mathcal{A}(1) \cdot \mathcal{A}(n)`, and let {lean}`ℳ` be an
$`\mathbb{N}`-indexed decomposition into {lean}`R`-submodules of a finitely generated
{lean}`A`-module {lean}`M`, so that a scalar of degree $`i` sends $`\mathcal{M} j` into
$`\mathcal{M} (i + j)` ({lean}`SetLike.GradedSMul 𝒜 ℳ`). Then there is $`d` such that
$`\mathcal{M} (k + 1) = \mathcal{A} 1 \cdot \mathcal{M} k` for all $`k \ge d`. -/
theorem exists_forall_ge_piece_add_one_eq_smul [Decomposition 𝒜] [Decomposition ℳ]
    [Module.Finite A M] (h𝒜 : ∀ n, 𝒜 (n + 1) ≤ 𝒜 1 * 𝒜 n) :
    ∃ d, ∀ k ≥ d, ℳ (k + 1) = 𝒜 1 • ℳ k := by
  classical
  obtain ⟨G, hGmem, hGspan⟩ := exists_finset_homogeneous_span (B := A) ℳ
  obtain ⟨d, hd⟩ := (G.image Prod.fst).exists_le
  refine ⟨d, fun k hk ↦ le_antisymm (fun m hm ↦ ?_)
    (Submodule.smul_le.mpr fun b hb x hx ↦ add_comm 1 k ▸ SetLike.GradedSMul.smul_mem hb hx)⟩
  -- Expand `m` in the homogeneous generators and keep its component of degree `k + 1`.
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
    (hGspan ▸ Submodule.mem_top : m ∈ Submodule.span A _)
  rw [← decompose_of_mem_same ℳ hm, coe_decompose_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  have hp : p.val.1 ≤ d := hd _ (Finset.mem_image_of_mem Prod.fst p.property)
  have hsum := decompose_map_eq_sum 𝒜 ℳ ((smulAddHom A M).flip p.val.2)
    (· + p.val.1) (fun i b hb ↦ SetLike.GradedSMul.smul_mem hb (hGmem p.val p.property)) (c p)
    (k + 1)
  simp only [AddMonoidHom.flip_apply, smulAddHom_apply] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  -- The coefficient of the generator has degree `k + 1 - deg p ≥ 1`.
  have hik : i + p.val.1 = k + 1 := (Finset.mem_filter.mp hi).2
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hnk : p.val.1 + n = k := by omega
  simpa [hnk] using smul_mem_piece_one_smul h𝒜 (decompose 𝒜 (c p) (n + 1)).property
    (hGmem p.val p.property)

end DegreeOne

end TauCeti.GradedModule
