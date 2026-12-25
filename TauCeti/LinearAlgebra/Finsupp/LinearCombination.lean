/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear combinations in submodules, independent families and Noetherian modules

This file complements Mathlib's description of the span of a family by linear combinations: coercion
from a submodule commutes with linear combinations, membership in the span of a _linearly
independent_ family is witnessed by a unique finitely supported combination, and in a _Noetherian_
module every sequence has a term that is a linear combination of its predecessors. A linear map
sending each vector of a finite family to the corresponding standard basis vector of $`\iota \to R`
is a left inverse of the linear combination map of that family, hence surjective. The linear map on
finitely supported functions with matrix coefficients $`f`, sending $`i` to the finitely supported
function $`f(i)` on a finite type, has the entries of $`f` as its coefficients (in particular the
diagonal map sending $`i` to $`m i \cdot i` multiplies the coefficient of $`i` by $`m(i)`), and so
have the bilinear map sending $`i`, $`j` to $`f(i, j)` and the trilinear map sending $`i`, $`j`,
$`k` to $`f(i, j, k)`. A sum of members of a family along a list is the linear combination whose
coefficients count the letters of the list, and every element of the additive subsemigroup generated
by the members of a family is a combination of the family with nonnegative coefficients. A linear
combination whose coefficients are supported in a finset $`s` is a sum indexed by the elements of
$`s`, and the coefficient at $`j` of a linear combination of finitely supported functions $`f(i)` is
a sum over any finset containing the indices $`i` with $`f i j \ne 0`. Applying a ring homomorphism
to every coefficient of finitely supported vectors commutes with linear combinations of such
vectors, and a semilinear map sends a linear combination to the combination of the images with the
twisted coefficients. A submodule contains every linear combination of its members, over any scalars
acting through its own, and a linear combination of functions is evaluated pointwise, so that a
submodule of functions containing the families $`x \mapsto F(x)(v(x, i))` contains those of their
linear combinations. A combination with coefficients in $`R` is the combination over an $`R`-algebra
$`A` with the coefficients moved along {name}`algebraMap` from $`R` to $`A`, so every element of the
$`R`-span of a family is such a combination.

## Main statements

* {forward}`LinearIndependent.mem_span_range_iff_existsUnique`: membership in the span of a
  linearly independent family is equivalent to having unique finitely supported coordinates.
* {forward}`Finsupp.linearCombination_congr`: a linear combination depends only on the vectors
  indexed by the support of its coefficients.
* {forward}`Finsupp.linearCombination_filter_ne_zero`: the filter that removes the indices $`i` with
  $`v(i) = 0` does not change a linear combination of $`v`.
* {forward}`Finsupp.linearCombination_single_apply_eq_mul`: the diagonal map sending $`i` to
  $`m i \cdot i` multiplies the coefficient of each $`i` by $`m(i)`.
* {forward}`Finsupp.linearCombination_single_one_eq_mapDomain`: substituting
  $`\operatorname{single}(f(i), 1)` for each basis vector {forward_lean (ns := Finsupp)}`single i 1`
  is the relabelling {name}`Finsupp.mapDomain` along $`f`.
* {forward}`Submodule.linearCombination_mem`: an $`S`-submodule contains every $`R`-linear
  combination of its members, when $`R` acts on the module through $`S`.
* {forward}`Finsupp.linearCombination_pi_apply`: a linear combination of functions, evaluated at
  $`y`, is the linear combination of their values at $`y`.
* {forward}`Submodule.pi_linearCombination_mem`: a submodule of functions containing the families
  $`x \mapsto F(x)(v(x, i))` contains $`x \mapsto F(x)(\sum_i l_i \cdot v(x, i))`.
* {forward}`List.sum_map_eq_linearCombination`: {name}`List.sum` of {name}`List.map` $`v` applied to
  $`l` is the linear combination of $`v` with the letter counts of $`l` as coefficients.
* {forward}`Finsupp.linearCombination_eq_sum_coe_of_support_subset`: if $`a` is supported in $`s`,
  then $`\operatorname{linearCombination}(R, v, a) = \sum_{i : s} a(i) \cdot v(i)`.
* {forward}`Finsupp.linearCombination_apply_eq_sum_of_forall_ne_zero`: the coefficient at $`j` of
  $`\operatorname{linearCombination}(R, f, c)` is $`\sum_{i \in s} c(i) \cdot f(i, j)` for any $`s`
  containing the $`i` with $`f i j \ne 0`.
* {forward}`AddSubsemigroup.exists_nonneg_linearCombination_eq_of_mem_closure_range`: every element
  of the additive subsemigroup generated by the members of $`v` is a combination of $`v` with
  nonnegative coefficients.
* {forward}`TauCeti.exists_sum_smul_eq_of_isNoetherian`: in a Noetherian module some term of a
  sequence is a linear combination of its predecessors.
* {forward}`TauCeti.leftInverse_fintypeLinearCombination`: a linear map $`M \to (\iota \to R)`
  sending each $`x(i)` to the $`i`-th standard basis vector is a left inverse of
  {name}`Fintype.linearCombination` over $`R` for the family $`x`.
* {forward}`TauCeti.single_sub_single_mem_ker_fintypeLinearCombination`: the difference of two
  single-coordinate vectors with exchanged coefficients lies in the kernel of the scalar linear
  combination.
* {forward}`Finsupp.linearCombination_equivFunOnFinite_symm_apply` and
  {forward}`Finsupp.linearCombination_equivFunOnFinite_symm_eq_zero_iff`: the coefficients of the
  linear map on free modules over a finite basis with a given matrix, and its vanishing exactly when
  every matrix entry vanishes.
* {forward}`Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_apply` and
  {forward}`Finsupp.linearCombination_linearCombination_equivFunOnFinite_symm_eq_zero_iff`: the same
  for the bilinear map on free modules with a given three-index matrix.
* {forward}`Finsupp.linearCombination_linearCombination_linearCombination_equivFunOnFinite_symm_apply`
  and
  {forward}`Finsupp.linearCombination_linearCombination_linearCombination_equivFunOnFinite_symm_eq_zero_iff`:
  the same for the trilinear map on free modules with a given four-index matrix.
* {forward}`Fintype.linearCombination_intCast`: an additive map sends an integer linear combination
  to the linear combination of the images with the integer coefficients cast to the scalar ring.
* {forward}`Fintype.linearCombination_comp_equiv`,
  {forward}`Fintype.bijective_linearCombination_comp_equiv_iff`,
  {forward}`Fintype.comp_mem_ker_linearCombination_iff`, and
  {forward}`Fintype.kerLinearCombinationCompEquiv`: reindexing a family along an equivalence
  reindexes the coefficients of its linear combinations, preserves the bijectivity of the linear
  combination map, and induces an equivalence on kernels.
* {forward}`Finsupp.mapRange_linearCombination`: applying a ring homomorphism $`f` coefficientwise
  sends $`\sum_i g_i \cdot v_i` to $`\sum_i f(g_i) \cdot (f \circ v_i)`, for finitely supported
  vectors $`v_i`.
* {forward}`Finsupp.apply_linearCombinationₛₗ`: a $`\sigma`-semilinear map $`f` sends
  $`\sum_i l_i \cdot v_i` to $`\sum_i \sigma(l_i) \cdot f(v_i)`.
* {forward}`Finsupp.linearCombination_mapRange_algebraMap`:
  $`\sum_i \operatorname{algebraMap}(R, A)(\theta_i) \cdot v_i = \sum_i \theta_i \cdot v_i`.
* {forward}`Finsupp.exists_linearCombination_mapRange_algebraMap_eq`: an element of the $`R`-span of
  $`v` is $`\sum_i \operatorname{algebraMap}(R, A)(\theta_i) \cdot v_i` for some finitely supported
  $`\theta`.
* {forward}`Finsupp.linearCombination_add` and {forward}`Finsupp.linearCombination_sub`: a linear
  combination is additive in the family of vectors.
-/

public section

section

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Coercing a linear combination in a submodule gives the corresponding combination in the
ambient module. -/
@[simp, norm_cast]
theorem _root_.Submodule.coe_linearCombination {p : Submodule R M} (v : ι → p) (a : ι →₀ R) :
    (Finsupp.linearCombination R v a : M) =
      Finsupp.linearCombination R (fun i ↦ (v i : M)) a := by
  simpa only [Submodule.subtype_apply, Function.comp_def] using
    Finsupp.apply_linearCombination R p.subtype v a

/-- An element lies in the span of a linearly independent family exactly when it has a unique
finitely supported expression in that family. -/
theorem _root_.LinearIndependent.mem_span_range_iff_existsUnique {v : ι → M}
    (h : LinearIndependent R v) (x : M) :
    x ∈ Submodule.span R (Set.range v) ↔
      ∃! a : ι →₀ R, a.sum (fun i r => r • v i) = x := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    apply h.finsuppLinearCombination_injective
    simpa only [Finsupp.linearCombination_apply] using hb.trans ha.symm
  · exact ExistsUnique.exists

/-- A linear combination depends only on the vectors indexed by the support of its
coefficients. -/
theorem Finsupp.linearCombination_congr {v v' : ι → M} {l : ι →₀ R}
    (h : ∀ i ∈ l.support, v i = v' i) :
    Finsupp.linearCombination R v l = Finsupp.linearCombination R v' l := by
  simp only [Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun i hi ↦ by rw [h i hi]

/-- The entries of {lean}`l` at the indices $`i` with $`v(i) = 0` add $`l i \cdot 0 = 0` to the
linear combination, so the filter that removes them does not change it. -/
theorem Finsupp.linearCombination_filter_ne_zero {v : ι → M} [DecidablePred fun i ↦ v i ≠ 0]
    (l : ι →₀ R) :
    Finsupp.linearCombination R v (l.filter fun i ↦ v i ≠ 0) =
      Finsupp.linearCombination R v l := by
  have h : l.filter (fun i ↦ v i ≠ 0) ∈ Finsupp.supported R R (l.support : Set ι) := by
    rw [Finsupp.mem_supported, Finsupp.support_filter]
    exact Finset.coe_subset.2 (Finset.filter_subset _ _)
  rw [Finsupp.linearCombination_apply_of_mem_supported R h,
    Finsupp.linearCombination_apply_of_mem_supported R (Finsupp.mem_supported_support R l)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : v i = 0
  · rw [hi, smul_zero, smul_zero]
  · rw [Finsupp.filter_apply_pos (fun i ↦ v i ≠ 0) l hi]

/-- Substituting the basis vector of $`f(i)` for the basis vector of each $`i` relabels a vector of
coefficients along {lean}`f`. -/
theorem Finsupp.linearCombination_single_one_eq_mapDomain {ι' : Type*} (f : ι → ι')
    (l : ι →₀ R) :
    Finsupp.linearCombination R (fun i ↦ Finsupp.single (f i) (1 : R)) l =
      Finsupp.mapDomain f l := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add l l' hl hl' => rw [map_add, hl, hl', Finsupp.mapDomain_add]
  | single i a => simp [Finsupp.mapDomain_single]

/-- The sum of a family along a list is the linear combination of the family whose coefficients
are the letter counts of the list. -/
theorem _root_.List.sum_map_eq_linearCombination (l : List ι) (v : ι → M) :
    (l.map v).sum =
      Finsupp.linearCombination R v (l.map fun j => Finsupp.single j (1 : R)).sum := by
  induction l with
  | nil => simp
  | cons j l ih => simp [ih]

/-- A linear combination whose coefficients are supported in a finset {lean}`s` is the sum over the
elements of {lean}`s`, indexed by the subtype. -/
theorem _root_.Finsupp.linearCombination_eq_sum_coe_of_support_subset {v : ι → M} {a : ι →₀ R}
    {s : Finset ι} (h : a.support ⊆ s) :
    Finsupp.linearCombination R v a = ∑ i : s, a i • v i := by
  rw [Finset.sum_coe_sort s (fun i ↦ a i • v i)]
  exact Finsupp.linearCombination_apply_of_mem_supported R
    ((Finsupp.mem_supported R a).2 (Finset.coe_subset.2 h))

/-- A submodule over {lean}`S` contains every {lean}`R`-linear combination of vectors lying in it on
the support of the coefficients, for scalars {lean}`R` acting on {lean}`M` through {lean}`S`. -/
theorem _root_.Submodule.linearCombination_mem_of_forall_mem_support {S : Type*} [Semiring S]
    [Module S M] [SMul R S] [IsScalarTower R S M] (p : Submodule S M) {v : ι → M} {l : ι →₀ R}
    (hv : ∀ i ∈ l.support, v i ∈ p) : Finsupp.linearCombination R v l ∈ p :=
  p.finsuppSum_mem _ _ _ fun i hi ↦ p.smul_of_tower_mem _ (hv i (Finsupp.mem_support_iff.2 hi))

/-- A submodule over {lean}`S` contains every {lean}`R`-linear combination of its members, for
scalars {lean}`R` acting on {lean}`M` through {lean}`S`. -/
theorem _root_.Submodule.linearCombination_mem {S : Type*} [Semiring S] [Module S M] [SMul R S]
    [IsScalarTower R S M] (p : Submodule S M) {v : ι → M} (hv : ∀ i, v i ∈ p) (l : ι →₀ R) :
    Finsupp.linearCombination R v l ∈ p :=
  p.linearCombination_mem_of_forall_mem_support fun i _ ↦ hv i

/-- A linear combination of functions, evaluated at a point {lean}`y`, is the linear combination of
their values at {lean}`y`; the functions may be dependent, with values at {lean}`y` in a module
{lean}`N y`. -/
@[simp]
theorem _root_.Finsupp.linearCombination_pi_apply {Y : Type*} {N : Y → Type*}
    [∀ y, AddCommMonoid (N y)] [∀ y, Module R (N y)] (v : ι → ∀ y, N y) (l : ι →₀ R) (y : Y) :
    Finsupp.linearCombination R v l y = Finsupp.linearCombination R (fun i ↦ v i y) l :=
  Finsupp.apply_linearCombination R (LinearMap.proj (φ := N) y) v l

/-- A submodule of functions $`Y \to N` that contains the families $`x \mapsto F(x)(v(x, i))`, for
linear maps $`F x : M \to N`, contains the family $`x \mapsto F(x)(\sum_i l_i \cdot v(x, i))` of
every {lean}`R`-linear combination. -/
theorem _root_.Submodule.pi_linearCombination_mem {Y N S : Type*} [AddCommMonoid N] [Module R N]
    [Semiring S] [Module S (Y → N)] [SMul R S] [IsScalarTower R S (Y → N)]
    (p : Submodule S (Y → N)) (F : Y → M →ₗ[R] N) {v : Y → ι → M}
    (hv : ∀ i, (fun x ↦ F x (v x i)) ∈ p) (l : ι →₀ R) :
    (fun x ↦ F x (Finsupp.linearCombination R (v x) l)) ∈ p := by
  have h : (fun x ↦ F x (Finsupp.linearCombination R (v x) l)) =
      Finsupp.linearCombination R (fun i x ↦ F x (v x i)) l := funext fun x ↦ by
    rw [Finsupp.linearCombination_pi_apply]
    exact Finsupp.apply_linearCombination R (F x) (v x) l
  rw [h]
  exact p.linearCombination_mem hv l

end

/-- Every element of the additive subsemigroup generated by the members of a family is a linear
combination of the family with nonnegative coefficients, over any semiring {lean}`R` of scalars
whose preorder has $`0 \le 1` and monotone addition (for instance $`\mathbb{N}`, $`\mathbb{Z}` or
$`\mathbb{R}`). -/
theorem AddSubsemigroup.exists_nonneg_linearCombination_eq_of_mem_closure_range
    {ι : Type*} (R : Type*) {M : Type*} [Semiring R] [Preorder R] [AddLeftMono R]
    [ZeroLEOneClass R] [AddCommMonoid M] [Module R M] {v : ι → M} {x : M}
    (hx : x ∈ closure (Set.range v)) :
    ∃ n : ι →₀ R, (∀ j, 0 ≤ n j) ∧ Finsupp.linearCombination R v n = x := by
  classical
  induction hx using closure_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨Finsupp.single j 1, fun k => ?_, by rw [Finsupp.linearCombination_single, one_smul]⟩
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  | add _ _ _ _ hx hy =>
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨n', hn', rfl⟩ := hy
    exact ⟨n + n', fun k => add_nonneg (hn k) (hn' k), map_add _ _ _⟩

namespace TauCeti

variable (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- *In a Noetherian module some term of a sequence is a linear combination of its predecessors.*
The spans of the initial segments of {lean}`v` form an increasing chain of submodules, which must
stabilize; at the first repetition $`v(n)` already lies in the span of the earlier terms.
-/
theorem exists_sum_smul_eq_of_isNoetherian [IsNoetherian R M] (v : ℕ → M) :
    ∃ (n : ℕ) (c : Fin n → R), ∑ i : Fin n, c i • v i = v n := by
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherian R M›
    ⟨fun m => Submodule.span R (v '' Set.Iio m),
      fun i j hij => Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hij))⟩
  have hstep : Submodule.span R (v '' Set.Iio n) = Submodule.span R (v '' Set.Iio (n + 1)) :=
    hn (n + 1) (Nat.le_succ n)
  have hmem : v n ∈ Submodule.span R (Set.range fun i : Fin n => v i) := by
    rw [Set.range_comp', Fin.range_val, hstep]
    exact Submodule.subset_span ⟨n, n.lt_add_one, rfl⟩
  exact ⟨n, (Submodule.mem_span_range_iff_exists_fun _).mp hmem⟩

/-- A linear map $`\varphi : M \to (\iota \to R)` with $`\varphi(x(i)) = e_i` for every $`i` is a
left inverse of the linear combination map {lean}`fun v : ι → R => ∑ i, v i • x i`; in particular it
is surjective. -/
theorem leftInverse_fintypeLinearCombination {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [AddCommMonoid M] [Module R M] {x : ι → M} {φ : M →ₗ[R] ι → R}
    (hφ : ∀ i, φ (x i) = Pi.single i 1) :
    Function.LeftInverse φ (Fintype.linearCombination R x) := fun v ↦ by
  ext j
  simp [Fintype.linearCombination_apply, hφ, Pi.single_apply]

/-- The vector with {lean}`a k` at {lean}`j`, minus the vector with {lean}`a j` at {lean}`k`, lies
in the kernel of the scalar linear combination with coefficients {lean}`a`. -/
theorem single_sub_single_mem_ker_fintypeLinearCombination {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] {a : ι → R} (j k : ι) :
    Pi.single j (a k) - Pi.single k (a j) ∈ LinearMap.ker (Fintype.linearCombination R a) := by
  simp only [LinearMap.mem_ker, map_sub, Fintype.linearCombination_apply_single, smul_eq_mul,
    mul_comm (a k) (a j), sub_self]

end TauCeti

namespace Finsupp

variable {ι κ R : Type*} [Semiring R] [Finite κ]

/-- The coefficient of {lean}`j` in the image of a chain {lean}`c` under the {lean}`R`-linear map on
free modules with matrix coefficients {lean}`f`, which sends the basis vector $`i` to
$`\sum_j f(i, j) \cdot j`. -/
theorem linearCombination_equivFunOnFinite_symm_apply (f : ι → κ → R) (c : ι →₀ R) (j : κ) :
    Finsupp.linearCombination R (fun i => Finsupp.equivFunOnFinite.symm (f i)) c j =
      c.sum fun i a => a * f i j := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum_apply]

/-- The matrix coefficients of the {lean}`R`-linear map on free modules with matrix coefficients
{lean}`f` are the entries of {lean}`f`. -/
theorem linearCombination_equivFunOnFinite_symm_single_apply (f : ι → κ → R) (i : ι) (j : κ)
    (a : R) :
    Finsupp.linearCombination R (fun i => Finsupp.equivFunOnFinite.symm (f i))
      (Finsupp.single i a) j = a * f i j := by
  simp

/-- The {lean}`R`-linear map on free modules with matrix coefficients {lean}`f` vanishes exactly
when all of its coefficients vanish. -/
theorem linearCombination_equivFunOnFinite_symm_eq_zero_iff {f : ι → κ → R} :
    Finsupp.linearCombination R (fun i => Finsupp.equivFunOnFinite.symm (f i)) = 0 ↔
      ∀ i j, f i j = 0 := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · simpa using DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single i 1)) j
  · ext i j
    simp [h]

end Finsupp

namespace Finsupp

variable {ι R : Type*} [Semiring R]

/-- The diagonal {lean}`R`-linear map on finitely supported functions sending the basis vector
{lean}`i` to $`m i \cdot i` multiplies the coefficient of each {lean}`i` by {lean}`m i`. -/
theorem linearCombination_single_apply_eq_mul (m : ι → R) (c : ι →₀ R) (i : ι) :
    linearCombination R (fun j => single j (m j)) c i = c i * m i := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, add_apply, hc, hd, add_apply, add_mul]
  | single j a =>
    classical
    rw [linearCombination_single, smul_single, smul_eq_mul, single_apply, single_apply]
    split_ifs with h <;> simp [h]

/-- The diagonal map multiplying the coefficient of each $`i` by a regular element $`m(i)` is
injective. -/
theorem linearCombination_single_injective {m : ι → R} (hm : ∀ i, IsRightRegular (m i)) :
    Function.Injective (linearCombination R fun j => single j (m j)) :=
  fun c d h => ext fun i => hm i <| by
    simp only [← linearCombination_single_apply_eq_mul, h]

end Finsupp

namespace Finsupp

variable {ι R : Type*} [CommSemiring R]

/-- The image of the diagonal map multiplying the coefficient of each $`i` by $`m(i)` consists of
the finitely supported functions whose coefficient of each $`i` is divisible by $`m(i)`. -/
theorem mem_range_linearCombination_single_iff {m : ι → R} {d : ι →₀ R} :
    d ∈ LinearMap.range (linearCombination R fun j => single j (m j)) ↔ ∀ i, m i ∣ d i := by
  refine ⟨fun ⟨c, hc⟩ i => ⟨c i, by rw [← hc, linearCombination_single_apply_eq_mul, mul_comm]⟩,
    fun h => ?_⟩
  choose c hc using h
  refine ⟨d.sum fun i _ => single i (c i), ?_⟩
  rw [map_finsuppSum]
  refine (sum_congr fun i _ => ?_).trans d.sum_single
  rw [linearCombination_single, smul_single, smul_eq_mul, mul_comm, ← hc]

end Finsupp

namespace Finsupp

variable {ι κ μ R : Type*} [CommSemiring R] [Finite μ]

/-- The matrix coefficients of the {lean}`R`-bilinear map on free modules with matrix coefficients
{lean}`f`, which sends the pair of basis vectors {lean}`i`, {lean}`j` to
$`\sum_k f(i, j, k) \cdot k`, are the entries of {lean}`f`. -/
theorem linearCombination_linearCombination_equivFunOnFinite_symm_single_single_apply
    (f : ι → κ → μ → R) (i : ι) (j : κ) (k : μ) (a b : R) :
    linearCombination R (fun i => linearCombination R fun j => equivFunOnFinite.symm (f i j))
      (single i a) (single j b) k = a * b * f i j k := by
  simp [mul_assoc]

/-- The coefficient of {lean}`k` in the image of a pair of chains {lean}`c`, {lean}`d` under the
{lean}`R`-bilinear map on free modules with matrix coefficients {lean}`f`. -/
theorem linearCombination_linearCombination_equivFunOnFinite_symm_apply (f : ι → κ → μ → R)
    (c : ι →₀ R) (d : κ →₀ R) (k : μ) :
    linearCombination R (fun i => linearCombination R fun j => equivFunOnFinite.symm (f i j)) c d
      k = c.sum fun i a => d.sum fun j b => a * b * f i j k := by
  simp [linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_assoc]

/-- The {lean}`R`-bilinear map on free modules with matrix coefficients {lean}`f` vanishes exactly
when all of its coefficients vanish. -/
theorem linearCombination_linearCombination_equivFunOnFinite_symm_eq_zero_iff
    {f : ι → κ → μ → R} :
    linearCombination R (fun i => linearCombination R fun j => equivFunOnFinite.symm (f i j)) = 0 ↔
      ∀ i j k, f i j k = 0 := by
  refine ⟨fun h i j k => ?_, fun h => ?_⟩
  · simpa using DFunLike.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h
      (single i 1)) (single j 1)) k
  · ext i j k
    simp [h]

end Finsupp

namespace Finsupp

variable {ι κ μ ν R : Type*} [CommSemiring R] [Finite ν]

/-- The coefficient of {lean}`l` in the image of a triple of chains {lean}`c`, {lean}`d`, {lean}`e`
under the {lean}`R`-trilinear map on free modules with matrix coefficients {lean}`f`, which sends
the triple of basis vectors $`i`, $`j`, $`k` to $`\sum_l f(i, j, k, l) \cdot l`. -/
theorem linearCombination_linearCombination_linearCombination_equivFunOnFinite_symm_apply
    (f : ι → κ → μ → ν → R) (c : ι →₀ R) (d : κ →₀ R) (e : μ →₀ R) (l : ν) :
    linearCombination R (fun i => linearCombination R fun j => linearCombination R fun k =>
      equivFunOnFinite.symm (f i j k)) c d e l =
        c.sum fun i a => d.sum fun j b => e.sum fun k c' => a * b * c' * f i j k l := by
  simp [linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_assoc]

/-- The {lean}`R`-trilinear map on free modules with matrix coefficients {lean}`f` vanishes exactly
when all of its coefficients vanish. -/
theorem linearCombination_linearCombination_linearCombination_equivFunOnFinite_symm_eq_zero_iff
    {f : ι → κ → μ → ν → R} :
    linearCombination R (fun i => linearCombination R fun j => linearCombination R fun k =>
      equivFunOnFinite.symm (f i j k)) = 0 ↔ ∀ i j k l, f i j k l = 0 := by
  refine ⟨fun h i j k l => ?_, fun h => ?_⟩
  · simpa using DFunLike.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      h (single i 1)) (single j 1)) (single k 1)) l
  · ext i j k l
    simp [h]

end Finsupp

/-- An additive map {lean}`f : N →+ M` into a module over a ring {lean}`R` sends the integer linear
combination {lean}`∑ j, k j • u j` to the {lean}`R`-linear combination of the images $`f(u(j))` with
the coefficients $`k(j)` cast to {lean}`R`. -/
theorem Fintype.linearCombination_intCast {ι R N M : Type*} [Fintype ι] [Ring R] [AddCommGroup N]
    [AddCommGroup M] [Module R M] (f : N →+ M) (u : ι → N) (k : ι → ℤ) :
    Fintype.linearCombination R (fun j ↦ f (u j)) (fun j ↦ (k j : R)) =
      f (Fintype.linearCombination ℤ u k) := by
  simp [Fintype.linearCombination_apply, map_sum, Int.cast_smul_eq_zsmul]

section Reindex

variable {ι κ R M : Type*} [Fintype ι] [Fintype κ] [Semiring R] [AddCommMonoid M] [Module R M]

/-- Group a linear combination of a reindexed family by the fibers of the index map. -/
theorem Fintype.linearCombination_comp_eq_sum_fiber {R N ι κ : Type*} [Semiring R]
    [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (v : ι → N) (j : κ → ι) (x : κ → R) :
    Fintype.linearCombination R (v ∘ j) x =
      Fintype.linearCombination R v (fun c ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), x i) := by
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
    ← Finset.sum_fiberwise Finset.univ j (fun i ↦ x i • (v ∘ j) i)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.comp_apply, (Finset.mem_filter.mp hi).2]

/-- Summing coefficients over fibers preserves and reflects membership in the kernel. -/
theorem Fintype.sum_fiber_mem_ker_linearCombination_iff {R N ι κ : Type*} [Semiring R]
    [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (v : ι → N) (j : κ → ι) (x : κ → R) :
    (fun c ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), x i) ∈
        LinearMap.ker (Fintype.linearCombination R v) ↔
      x ∈ LinearMap.ker (Fintype.linearCombination R (v ∘ j)) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Fintype.linearCombination_comp_eq_sum_fiber]

/-- Reindexing a family {lean}`v` along an equivalence $`e : \kappa \simeq \iota` reindexes the
coefficients of its linear combinations along {lean}`e.symm`. -/
theorem Fintype.linearCombination_comp_equiv (e : κ ≃ ι) (v : ι → M) :
    Fintype.linearCombination R (v ∘ e) =
      Fintype.linearCombination R v ∘ₗ (LinearEquiv.funCongrLeft R R e.symm).toLinearMap := by
  ext c
  simp only [Fintype.linearCombination_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.funCongrLeft_apply]
  exact Fintype.sum_equiv e _ _ fun k ↦ by simp

/-- Reindexing a family along an equivalence does not change whether its linear combination map
is bijective, that is, whether it is a basis. -/
theorem Fintype.bijective_linearCombination_comp_equiv_iff (e : κ ≃ ι) {v : ι → M} :
    Function.Bijective (Fintype.linearCombination R (v ∘ e)) ↔
      Function.Bijective (Fintype.linearCombination R v) := by
  rw [Fintype.linearCombination_comp_equiv, LinearMap.coe_comp]
  exact Function.Bijective.of_comp_iff _ (LinearEquiv.funCongrLeft R R e.symm).bijective

/-- Membership in {lean}`LinearMap.ker (Fintype.linearCombination R v)` is invariant under
precomposition by an equivalence of index types. -/
-- Normalize reindexing before `LinearMap.mem_ker` turns membership into an equation.
@[simp high]
theorem Fintype.comp_mem_ker_linearCombination_iff (e : κ ≃ ι) (v : ι → M) (x : ι → R) :
    x ∘ e ∈ LinearMap.ker (Fintype.linearCombination R (v ∘ e)) ↔
      x ∈ LinearMap.ker (Fintype.linearCombination R v) := by
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Function.comp_apply]
  rw [Equiv.sum_comp e (fun i ↦ x i • v i)]

/-- Reindexing a finite family {lean}`v` along an equivalence $`e : \kappa \simeq \iota` induces a
linear equivalence between the kernels of the corresponding linear combination maps. -/
def Fintype.kerLinearCombinationCompEquiv (R : Type*) [Semiring R] {ι κ M : Type*} [Fintype ι]
    [Fintype κ] [AddCommMonoid M] [Module R M] (e : κ ≃ ι) (v : ι → M) :
    LinearMap.ker (Fintype.linearCombination R (v ∘ e)) ≃ₗ[R]
      LinearMap.ker (Fintype.linearCombination R v) :=
  (LinearEquiv.funCongrLeft R R e.symm).ofSubmodules _ _ (by
    ext x
    rw [Submodule.mem_map_equiv]
    simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, Equiv.symm_symm]
    exact Fintype.comp_mem_ker_linearCombination_iff e v x)

@[simp]
theorem Fintype.coe_kerLinearCombinationCompEquiv_apply (e : κ ≃ ι) (v : ι → M)
    (x : LinearMap.ker (Fintype.linearCombination R (v ∘ e))) :
    (Fintype.kerLinearCombinationCompEquiv R e v x : ι → R) = x.val ∘ e.symm := by
  ext i
  simp [kerLinearCombinationCompEquiv, LinearEquiv.ofSubmodules_apply]

@[simp]
theorem Fintype.coe_kerLinearCombinationCompEquiv_symm_apply (e : κ ≃ ι) (v : ι → M)
    (y : LinearMap.ker (Fintype.linearCombination R v)) :
    ((Fintype.kerLinearCombinationCompEquiv R e v).symm y : κ → R) = y.val ∘ e := by
  ext i
  simp [kerLinearCombinationCompEquiv]

end Reindex

namespace Finsupp

variable {ι κ A B F : Type*} [Semiring A] [Semiring B] [FunLike F A B] [RingHomClass F A B]

/-- Applying a ring homomorphism to every coefficient commutes with linear combinations of finitely
supported vectors: the image of $`\sum_i g_i \cdot v_i` is $`\sum_i f(g_i) \cdot (f \circ v_i)`. -/
theorem mapRange_linearCombination (f : F) (v : ι → κ →₀ A) (g : ι →₀ A) :
    mapRange f (map_zero f) (linearCombination A v g) =
      linearCombination B (fun i ↦ mapRange f (map_zero f) (v i)) (mapRange f (map_zero f) g) := by
  rw [linearCombination_apply, linearCombination_apply,
    sum_mapRange_index fun i ↦ zero_smul B (mapRange f (map_zero f) (v i))]
  exact (map_finsuppSum (mapRange.addMonoidHom (f : A →+ B)) _ _).trans
    (sum_congr fun i _ ↦ mapRange_smul' _ _ _ (map_mul f _))

end Finsupp

/-- The coefficient at {lean}`j` of the linear combination $`\sum_i c_i \cdot f(i)` of finitely
supported functions is $`\sum_i c_i \cdot f(i, j)`, summed over any finset containing the indices
$`i` with $`f i j \ne 0`. -/
theorem Finsupp.linearCombination_apply_eq_sum_of_forall_ne_zero {ι κ R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {f : ι → κ →₀ M} (c : ι →₀ R) (j : κ) {s : Finset ι}
    (hs : ∀ i, f i j ≠ 0 → i ∈ s) :
    linearCombination R f c j = ∑ i ∈ s, c i • f i j := by
  classical
  rw [linearCombination_apply, sum, sum_apply]
  simp only [smul_apply]
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := s)) fun i _ hi => by
      rw [notMem_support_iff.1 hi, zero_smul],
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := c.support)) fun i _ hi => by
      rw [not_ne_iff.1 (mt (hs i) hi), smul_zero]]

/-- A semilinear map {lean}`f : M →ₛₗ[σ] N` sends the linear combination $`\sum_i l_i \cdot v_i` to
the linear combination $`\sum_i \sigma(l_i) \cdot f(v_i)`. This is the semilinear version of
{name}`Finsupp.apply_linearCombination`. -/
theorem Finsupp.apply_linearCombinationₛₗ {ι R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] {σ : R →+* S}
    (f : M →ₛₗ[σ] N) (v : ι → M) (l : ι →₀ R) :
    f (linearCombination R v l) = linearCombination S (f ∘ v) (l.mapRange σ (map_zero σ)) := by
  simp [linearCombination_apply, sum_mapRange_index, map_finsuppSum]

/-- A linear combination with coefficients in {lean}`R` is the linear combination over an
{lean}`R`-algebra {lean}`A` with the coefficients moved along {lean}`algebraMap R A`. -/
@[simp]
theorem Finsupp.linearCombination_mapRange_algebraMap {α R A M : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (v : α → M) (θ : α →₀ R) :
    linearCombination A v (θ.mapRange (algebraMap R A) (map_zero _)) = linearCombination R v θ := by
  simp only [linearCombination_apply, sum_mapRange_index, zero_smul, implies_true, algebraMap_smul]

/-- An element of the {lean}`R`-span of a family is a linear combination of the family over an
{lean}`R`-algebra {lean}`A`, with coefficients moved along {lean}`algebraMap R A`. -/
theorem Finsupp.exists_linearCombination_mapRange_algebraMap_eq {α R A M : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M]
    [IsScalarTower R A M] {v : α → M} {x : M} (hx : x ∈ Submodule.span R (Set.range v)) :
    ∃ θ : α →₀ R, linearCombination A v (θ.mapRange (algebraMap R A) (map_zero _)) = x := by
  obtain ⟨θ, rfl⟩ := mem_span_range_iff_exists_finsupp.mp hx
  exact ⟨θ, by rw [linearCombination_mapRange_algebraMap, linearCombination_apply]⟩

/-- A linear combination is additive in the family of vectors. -/
theorem Finsupp.linearCombination_add {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (v w : ι → M) :
    linearCombination R (v + w) = linearCombination R v + linearCombination R w := by
  simpa only [bilinearCombination_apply] using map_add (bilinearCombination R ℕ) v w

/-- A linear combination of a difference of families is the difference of the linear
combinations. -/
theorem Finsupp.linearCombination_sub {ι R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (v w : ι → M) :
    linearCombination R (v - w) = linearCombination R v - linearCombination R w := by
  simpa only [bilinearCombination_apply] using map_sub (bilinearCombination R ℤ) v w
