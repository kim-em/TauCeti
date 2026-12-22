/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Automorphism
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import TauCeti.Algebra.Octonion.Stabilizer
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import scripts.DocRoles

set_option doc.verso true

/-!
# Null subspaces of the split octonions

{forward}`TauCeti.Octonion.IsNullSubspace` describes submodules of the trace-zero octonions whose
ordered pairwise products vanish. The quadratic identity {name}`TauCeti.Octonion.mul_self` implies
that every element of such a submodule has norm zero
({forward}`TauCeti.Octonion.IsNullSubspace.norm_eq_zero`), and a line is null exactly when it is
spanned by a trace-zero octonion of norm zero
({forward}`TauCeti.Octonion.isNullSubspace_span_singleton_iff`). Automorphisms of the split
octonions carry null subspaces to null subspaces
({forward}`TauCeti.Octonion.isNullSubspace_map_iff_of_mem_automorphismGroup`), so that the null
lines and the null planes are unions of orbits of the group $`G_2` of automorphisms. Over a field
each of them is a single orbit, and so are the incident pairs of a null line and a null plane
({forward}`TauCeti.Octonion.IsNullSubspace.exists_map_eq_of_finrank_eq` and
{forward}`TauCeti.Octonion.IsNullSubspace.exists_map_eq_and_map_eq_of_le`).

Over every field $`K`, a null subspace has dimension at most two
({forward}`TauCeti.Octonion.IsNullSubspace.finrank_le_two`), and the bound is attained, by the span
of the upper vector matrix of $`e_0` and the lower vector matrix of $`e_1`. Write an imaginary
octonion as $`\langle a, -a, v, w\rangle`. For two elements $`x`, $`y` of a null subspace $`W` with
$`a(x) = a(y) = 0`, the lower and upper vector entries of $`x \cdot y = 0` read
$`v(x) \times v(y) = 0` and $`w(x) \times w(y) = 0`. So on the hyperplane
$`W_0 = \{x \in W \mid a(x) = 0\}` both vector entries take values in subspaces of $`K^3` on which
the cross product vanishes, which are at most lines; this bounds the dimension of $`W_0` by two. If
$`a(x)` vanishes on all of $`W` this is the claim. Otherwise some $`x \in W` has $`a(x) \neq 0`, and
for $`y \in W_0` with $`v(y) = 0` the lower vector entry of $`x \cdot y = 0` reads
$`-a(x) \cdot w(y) = 0`, so $`y = 0`; then $`y \mapsto v(y)` is injective on $`W_0`, which has
dimension at most one, and $`W` at most two.

## Main results

* {forward}`TauCeti.Octonion.isNullSubspace_span_iff`: the span of a set is null exactly when the
  set consists of imaginary octonions whose ordered pairwise products vanish.
* {forward}`TauCeti.Octonion.isNullSubspace_span_singleton_iff`: null lines are the lines spanned by
  trace-zero octonions of norm zero.
* {forward}`TauCeti.Octonion.isNullSubspace_map_iff_of_mem_automorphismGroup`: automorphisms
  preserve nullity.
* {forward}`TauCeti.Octonion.IsNullSubspace.finrank_le_two`: over a field, a null subspace has
  dimension at most two.
* {forward}`TauCeti.Octonion.isNullSubspace_span_upper_lower` and
  {forward}`TauCeti.Octonion.finrank_span_upper_lower`: the span of the upper vector matrix of
  $`e_0` and the lower vector matrix of $`e_1` is null, with {name}`Module.finrank` two over a
  semiring satisfying the strong rank condition.
* {forward}`TauCeti.Octonion.exists_isNullSubspace_finrank_eq_two`: over a nontrivial commutative
  ring, the Zorn model contains a null subspace of {name}`Module.finrank` two.
* {forward}`TauCeti.Octonion.exists_map_eq_upper_of_norm_eq_zero` and
  {forward}`TauCeti.Octonion.orbit_upper`: over a field, the nonzero octonions of trace zero and
  norm zero form the orbit of the upper vector matrix of $`e_0` under
  $`\operatorname{Aut}(\mathbb{O})`.
* {forward}`TauCeti.Octonion.IsNullSubspace.exists_map_eq_of_finrank_eq`: over a field, two null
  subspaces of the same dimension are conjugate under $`\operatorname{Aut}(\mathbb{O})`.
* {forward}`TauCeti.Octonion.IsNullSubspace.exists_map_eq_and_map_eq_of_le`: over a field, two null
  flags $`W_1 \le W_2` and $`W_1' \le W_2'` with $`\dim W_1 = \dim W_1'` and $`\dim W_2 = \dim W_2'`
  are conjugate under a single automorphism.

## References

* W. T. Gan and G. Savin, _Howe duality and dichotomy for exceptional theta correspondences_,
  arXiv:2102.00372, §2.4, for null subspaces, their conjugacy under $`G_2`, and the two maximal
  parabolic subgroups of $`G_2` they determine.
-/

public section

namespace TauCeti.Octonion

open Matrix

variable {R : Type*} [CommRing R]

/-- A submodule {lean}`W` is null if it lies in the imaginary octonions and $`x \cdot y = 0` for
every ordered pair of elements of {lean}`W`. See [Gan–Savin, §2.4](https://arxiv.org/abs/2102.00372)
for the field case. -/
structure IsNullSubspace (W : Submodule R (Octonion R)) : Prop where
  /-- A null subspace lies in {lean}`imaginary R`. -/
  le_imaginary : W ≤ imaginary R
  /-- The product $`x \cdot y` vanishes for any two elements of a null subspace. -/
  mul_eq_zero : ∀ ⦃x y : Octonion R⦄, x ∈ W → y ∈ W → x * y = 0

-- Not a simp lemma: simplification should preserve IsNullSubspace as a predicate.
/-- A submodule is null exactly when it is imaginary and all ordered pairwise products vanish. -/
theorem isNullSubspace_iff {W : Submodule R (Octonion R)} :
    IsNullSubspace W ↔ W ≤ imaginary R ∧ ∀ ⦃x y : Octonion R⦄, x ∈ W → y ∈ W → x * y = 0 := by
  constructor
  · intro hW
    exact ⟨hW.le_imaginary, hW.mul_eq_zero⟩
  · rintro ⟨hle, hmul⟩
    exact ⟨hle, hmul⟩

/-- The zero submodule is a null subspace of the split octonions. -/
@[simp]
theorem isNullSubspace_bot : IsNullSubspace (⊥ : Submodule R (Octonion R)) where
  le_imaginary := bot_le
  mul_eq_zero := by
    intro x y hx _
    rw [(Submodule.mem_bot R).mp hx, zero_mul]

/-- A submodule of a null subspace is null. -/
theorem IsNullSubspace.mono {W W' : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    (hle : W' ≤ W) : IsNullSubspace W' where
  le_imaginary := hle.trans hW.le_imaginary
  mul_eq_zero := by
    intro x y hx hy
    exact hW.mul_eq_zero (hle hx) (hle hy)

/-- Every element {lean}`x` of a null subspace has {lean}`norm x = 0`. -/
theorem IsNullSubspace.norm_eq_zero {W : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    {x : Octonion R} (hx : x ∈ W) : norm x = 0 := by
  have htrace : trace x = 0 := mem_imaginary.mp (hW.le_imaginary hx)
  exact (mul_self_eq_zero_iff_norm_eq_zero_of_trace_eq_zero htrace).mp (hW.mul_eq_zero hx hx)

/-! ### Spans -/

/-- The span of a set {lean}`s` of octonions is null exactly when {lean}`s` consists of imaginary
octonions whose ordered pairwise products vanish. -/
theorem isNullSubspace_span_iff {s : Set (Octonion R)} :
    IsNullSubspace (Submodule.span R s) ↔
      s ⊆ imaginary R ∧ ∀ ⦃x y : Octonion R⦄, x ∈ s → y ∈ s → x * y = 0 := by
  refine ⟨fun h => ⟨Submodule.subset_span.trans h.le_imaginary, fun x y hx hy =>
    h.mul_eq_zero (Submodule.subset_span hx) (Submodule.subset_span hy)⟩,
    fun ⟨hs, hmul⟩ => ⟨Submodule.span_le.2 hs, ?_⟩⟩
  -- The product is bilinear, so it vanishes on the span once it vanishes on `s`, one argument at
  -- a time.
  have hleft {x : Octonion R} (hx : x ∈ s) : Submodule.span R s ≤ LinearMap.ker (.mulLeft R x) :=
    Submodule.span_le.2 fun y hy => hmul hx hy
  have hright {y : Octonion R} (hy : y ∈ Submodule.span R s) :
      Submodule.span R s ≤ LinearMap.ker (.mulRight R y) :=
    Submodule.span_le.2 fun x hx => hleft hx hy
  exact fun x y hx hy => hright hy hx

/-- *Null lines.* The line spanned by an octonion {lean}`x` is null exactly when {lean}`x` has trace
zero and norm zero. -/
theorem isNullSubspace_span_singleton_iff {x : Octonion R} :
    IsNullSubspace (R ∙ x) ↔ trace x = 0 ∧ norm x = 0 := by
  rw [isNullSubspace_span_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_imaginary]
  refine and_congr_right fun htrace => ?_
  rw [← mul_self_eq_zero_iff_norm_eq_zero_of_trace_eq_zero htrace]
  exact ⟨fun h => h rfl rfl, by rintro h _ _ rfl rfl; exact h⟩

/-! ### Automorphisms -/

/-- *The image of a null subspace under an automorphism of $`\mathbb{O}` is null.* -/
theorem IsNullSubspace.map_of_mem_automorphismGroup {W : Submodule R (Octonion R)}
    (hW : IsNullSubspace W) {g : Octonion R ≃ₗ[R] Octonion R}
    (hg : g ∈ automorphismGroup R (Octonion R)) :
    IsNullSubspace (W.map (g : Octonion R →ₗ[R] Octonion R)) where
  le_imaginary := map_imaginary_of_mem_automorphismGroup hg ▸ Submodule.map_mono hW.le_imaginary
  mul_eq_zero := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    rw [← map_mul_of_mem_automorphismGroup hg, hW.mul_eq_zero hx hy, map_zero]

/-- *Automorphisms of $`\mathbb{O}` preserve nullity*: the image of a submodule under an
automorphism is null exactly when the submodule is. -/
theorem isNullSubspace_map_iff_of_mem_automorphismGroup {W : Submodule R (Octonion R)}
    {g : Octonion R ≃ₗ[R] Octonion R} (hg : g ∈ automorphismGroup R (Octonion R)) :
    IsNullSubspace (W.map (g : Octonion R →ₗ[R] Octonion R)) ↔ IsNullSubspace W := by
  refine ⟨fun h => ?_, fun h => h.map_of_mem_automorphismGroup hg⟩
  -- The inverse of `g` in the group of linear automorphisms is `g.symm`.
  convert h.map_of_mem_automorphismGroup (inv_mem hg)
  exact ((Submodule.map_symm_eq_iff g).2 rfl).symm

/-! ### The dimension bound -/

/-- On a null subspace the remaining diagonal entry is {lean}`x.b = -x.a`. -/
private theorem IsNullSubspace.b_eq_neg_a {W : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    {x : Octonion R} (hx : x ∈ W) : x.b = -x.a := by
  have := mem_imaginary.1 (hW.le_imaginary hx)
  rw [trace_apply] at this
  exact eq_neg_of_add_eq_zero_right this

/-- For two elements {lean}`x`, {lean}`y` of a null subspace with vanishing diagonal, the lower
vector entry of $`x \cdot y` is the cross product {lean}`x.v ⨯₃ y.v`. -/
private theorem IsNullSubspace.cross_v_eq_zero {W : Submodule R (Octonion R)}
    (hW : IsNullSubspace W) {x y : Octonion R} (hx : x ∈ W) (hy : y ∈ W) (hxa : x.a = 0)
    (hya : y.a = 0) : x.v ⨯₃ y.v = 0 := by
  have := congrArg Octonion.w (hW.mul_eq_zero hx hy)
  simpa [hya, hW.b_eq_neg_a hx, hxa] using this

/-- For two elements {lean}`x`, {lean}`y` of a null subspace with vanishing diagonal, the upper
vector entry of $`y \cdot x` is the cross product {lean}`x.w ⨯₃ y.w`. -/
private theorem IsNullSubspace.cross_w_eq_zero {W : Submodule R (Octonion R)}
    (hW : IsNullSubspace W) {x y : Octonion R} (hx : x ∈ W) (hy : y ∈ W) (hxa : x.a = 0)
    (hya : y.a = 0) : x.w ⨯₃ y.w = 0 := by
  have := congrArg Octonion.v (hW.mul_eq_zero hy hx)
  simpa [hya, hW.b_eq_neg_a hx, hxa] using this

/-- An element {lean}`y` of a null subspace with {lean}`y.a = 0`, {lean}`y.v = 0` and
{lean}`y.w = 0` vanishes: its remaining entry is {lean}`y.b = -y.a`. -/
private theorem IsNullSubspace.eq_zero_of_a_v_w_eq_zero {W : Submodule R (Octonion R)}
    (hW : IsNullSubspace W) {y : Octonion R} (hy : y ∈ W) (hya : y.a = 0) (hyv : y.v = 0)
    (hyw : y.w = 0) : y = 0 :=
  Octonion.ext hya (by rw [hW.b_eq_neg_a hy, hya, neg_zero, zero_b]) hyv hyw

section Field

variable {K : Type*} [Field K]

/-- If a null subspace contains an element {lean}`x` with {lean}`x.a ≠ 0`, then its elements
{lean}`y` with {lean}`y.a = 0` and {lean}`y.v = 0` vanish: the lower vector entry of $`x \cdot y` is
{lean}`-x.a • y.w`. -/
private theorem IsNullSubspace.eq_zero_of_v_eq_zero {W : Submodule K (Octonion K)}
    (hW : IsNullSubspace W) {x y : Octonion K} (hx : x ∈ W) (hxa : x.a ≠ 0) (hy : y ∈ W)
    (hya : y.a = 0) (hyv : y.v = 0) : y = 0 := by
  have hyw : y.w = 0 := by
    have := congrArg Octonion.w (hW.mul_eq_zero hx hy)
    simpa [hya, hyv, hW.b_eq_neg_a hx, hxa] using this
  exact hW.eq_zero_of_a_v_w_eq_zero hy hya hyv hyw

/-- *A null subspace of the split octonions has dimension at most two*, over every field. -/
theorem IsNullSubspace.finrank_le_two {W : Submodule K (Octonion K)} (hW : IsNullSubspace W) :
    Module.finrank K W ≤ 2 := by
  -- On `W` the coordinates `x.a`, `x.v`, `x.w` determine `x`, because `x.b = -x.a`.
  -- `W₀` is the hyperplane `x.a = 0` of `W`, and `W₀₀` its subspace where also `x.v = 0`.
  set W₀ := W ⊓ LinearMap.ker (aₗ K)
  set W₀₀ := W₀ ⊓ LinearMap.ker (vₗ K)
  have hW₀ {x : Octonion K} : x ∈ W₀ ↔ x ∈ W ∧ x.a = 0 := by
    rw [Submodule.mem_inf, LinearMap.mem_ker, aₗ_apply]
  have hW₀₀ {x : Octonion K} : x ∈ W₀₀ ↔ (x ∈ W ∧ x.a = 0) ∧ x.v = 0 := by
    rw [Submodule.mem_inf, hW₀, LinearMap.mem_ker, vₗ_apply]
  -- Both vector entries take values in subspaces of `K³` on which the cross product vanishes.
  have hv : Module.finrank K (W₀.map (vₗ K)) ≤ 1 := by
    refine finrank_le_one_of_crossProduct_eq_zero ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [vₗ_apply, vₗ_apply]
    exact hW.cross_v_eq_zero (hW₀.1 hx).1 (hW₀.1 hy).1 (hW₀.1 hx).2 (hW₀.1 hy).2
  have hw : Module.finrank K (W₀₀.map (wₗ K)) ≤ 1 := by
    refine finrank_le_one_of_crossProduct_eq_zero ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [wₗ_apply, wₗ_apply]
    exact hW.cross_w_eq_zero (hW₀₀.1 hx).1.1 (hW₀₀.1 hy).1.1 (hW₀₀.1 hx).1.2 (hW₀₀.1 hy).1.2
  -- An element of `W₀₀` with `x.w = 0` vanishes.
  have hker : W₀₀ ⊓ LinearMap.ker (wₗ K) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    rw [Submodule.mem_inf, hW₀₀, LinearMap.mem_ker, wₗ_apply] at hx
    obtain ⟨⟨⟨hxW, hxa⟩, hxv⟩, hxw⟩ := hx
    exact hW.eq_zero_of_a_v_w_eq_zero hxW hxa hxv hxw
  -- Rank-nullity for the three coordinate maps; `(e :)` elaborates each instance of the lemma
  -- before comparing it with the stated type; unifying them directly exceeds the heartbeat limit.
  have h₁ : Module.finrank K (W.map (aₗ K)) + Module.finrank K W₀ = Module.finrank K W :=
    ((aₗ K).finrank_map_add_finrank_inf_ker W :)
  have h₂ : Module.finrank K (W₀.map (vₗ K)) + Module.finrank K W₀₀ = Module.finrank K W₀ :=
    ((vₗ K).finrank_map_add_finrank_inf_ker W₀ :)
  have h₃ := (wₗ K).finrank_map_add_finrank_inf_ker W₀₀
  rw [hker, finrank_bot] at h₃
  have ha : Module.finrank K (W.map (aₗ K)) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self K).le
  by_cases hA : ∀ x ∈ W, x.a = 0
  · -- If `x.a` vanishes on `W`, then `W = W₀`.
    have : W.map (aₗ K) = ⊥ :=
      (Submodule.eq_bot_iff _).2 (by rintro _ ⟨x, hx, rfl⟩; exact (aₗ_apply x).trans (hA x hx))
    rw [this, finrank_bot] at h₁
    omega
  · -- Otherwise `W₀₀ = 0`.
    push Not at hA
    obtain ⟨x, hxW, hxa⟩ := hA
    have : W₀₀ = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy =>
      hW.eq_zero_of_v_eq_zero hxW hxa (hW₀₀.1 hy).1.1 (hW₀₀.1 hy).1.2 (hW₀₀.1 hy).2
    rw [this, finrank_bot] at h₂
    omega

end Field

/-! ### Examples -/

/-- The line through the upper vector matrix of `e₀` is null. -/
example : IsNullSubspace (R ∙ (⟨0, 0, Pi.single 0 1, 0⟩ : Octonion R)) := by
  rw [isNullSubspace_span_singleton_iff]
  simp [norm_def]

/-- The upper vector matrix of $`e_0` and the lower vector matrix of $`e_1` span a null subspace. -/
theorem isNullSubspace_span_upper_lower :
    IsNullSubspace (Submodule.span R
      {⟨0, 0, Pi.single 0 1, 0⟩, (⟨0, 0, 0, Pi.single 1 1⟩ : Octonion R)}) := by
  refine isNullSubspace_span_iff.2 ⟨?_, ?_⟩
  · simp [Set.insert_subset_iff]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [Octonion.ext_iff, cross_self]

/-- The upper vector matrix of $`e_0` and the lower vector matrix of $`e_1` span a submodule
of {name}`Module.finrank` two over a semiring satisfying the strong rank condition. -/
theorem finrank_span_upper_lower {S : Type*} [Semiring S] [StrongRankCondition S] :
    Module.finrank S (Submodule.span S
      {⟨0, 0, Pi.single 0 1, 0⟩, (⟨0, 0, 0, Pi.single 1 1⟩ : Octonion S)}) = 2 := by
  let x : Octonion S := ⟨0, 0, Pi.single 0 1, 0⟩
  let y : Octonion S := ⟨0, 0, 0, Pi.single 1 1⟩
  have hind : LinearIndependent S ![x, y] := by
    refine LinearIndependent.pair_iffₛ.2 fun s t s' t' hst => ?_
    have hv := congrArg (fun z : Octonion S => z.v 0) hst
    have hw := congrArg (fun z : Octonion S => z.w 1) hst
    exact ⟨by simpa [x, y] using hv, by simpa [x, y] using hw⟩
  exact (range_cons_cons_empty x y ![]).symm ▸
    (finrank_span_eq_card hind).trans (Fintype.card_fin 2)

/-- The split octonions over any nontrivial commutative ring have a null subspace of
{name}`Module.finrank` two. In particular, over a field the bound
{name}`IsNullSubspace.finrank_le_two` is attained. -/
theorem exists_isNullSubspace_finrank_eq_two [Nontrivial R] :
    ∃ W : Submodule R (Octonion R), IsNullSubspace W ∧ Module.finrank R W = 2 :=
  ⟨_, isNullSubspace_span_upper_lower, finrank_span_upper_lower⟩

/-- The line through `1` is not null, over every nontrivial ring: `1` has norm `1`. In
characteristic `2` it does lie in the imaginary octonions. -/
example [Nontrivial R] : ¬IsNullSubspace (R ∙ (1 : Octonion R)) := by
  rw [isNullSubspace_span_singleton_iff, norm_one]
  exact fun h => one_ne_zero h.2

/-- The diagonal idempotent `⟨1, 0, 0, 0⟩` has norm zero, but its line is not null, because its
trace is `1`. -/
example [Nontrivial R] :
    norm (⟨1, 0, 0, 0⟩ : Octonion R) = 0 ∧ ¬IsNullSubspace (R ∙ (⟨1, 0, 0, 0⟩ : Octonion R)) := by
  refine ⟨by simp [norm_def], ?_⟩
  rw [isNullSubspace_span_singleton_iff]
  simp

/-! ### Orbits of null vectors, null subspaces and null flags

Over a field, $`\operatorname{Aut}(\mathbb{O})` acts transitively on the nonzero null vectors: an
upper vector automorphism makes the diagonal of such a vector vanish, a second one (or the pinned
involution {name}`TauCeti.Octonion.graphAut`) clears its lower vector entry, and the long-root
$`\operatorname{SL}_3` moves the remaining upper vector matrix to $`\langle0, 0, e_0, 0\rangle`. An
imaginary octonion annihilated by $`\langle0, 0, e_0, 0\rangle` lies in the span of
$`\langle0, 0, e_0, 0\rangle` and the lower vector matrices $`\langle0, 0, 0, t\rangle` with
$`t(0) = 0`, so a null plane through $`\langle0, 0, e_0, 0\rangle` is the span of
$`\langle0, 0, e_0, 0\rangle` and one such $`\langle0, 0, 0, t\rangle`; an element of the long-root
$`\operatorname{SL}_3` fixing $`e_0` moves it to the standard null plane spanned by
$`\langle0, 0, e_0, 0\rangle` and $`\langle0, 0, 0, e_1\rangle`. -/

section Orbit

variable {K : Type*} [Field K]

/-- An octonion {lean}`x` with vanishing diagonal, nonzero upper entry and {lean}`x.v ⬝ᵥ x.w = 0` is
moved by an upper vector automorphism to its upper vector matrix
{lean}`(⟨0, 0, x.v, 0⟩ : Octonion K)`: for $`v(x)_i \neq 0` and
$`u = -v(x)_i^{-1} \cdot (e_i \times w(x))` one has $`u \cdot w(x) = 0` and
$`u \times v(x) = -w(x)`. -/
private theorem exists_map_eq_upper_of_a_eq_zero {x : Octonion K} (ha : x.a = 0) (hb : x.b = 0)
    (hv : x.v ≠ 0) (hvw : x.v ⬝ᵥ x.w = 0) :
    ∃ g : automorphismGroup K (Octonion K),
      (g : Octonion K ≃ₗ[K] Octonion K) x = ⟨0, 0, x.v, 0⟩ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  set u : Fin 3 → K := -(x.v i)⁻¹ • (Pi.single i 1 ⨯₃ x.w)
  have huw : u ⬝ᵥ x.w = 0 := by
    rw [smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]
  have hux : u ⨯₃ x.v = -x.w := by
    -- `(eᵢ ⨯₃ x.w) ⨯₃ x.v = (x.v ⬝ᵥ x.w) • eᵢ - x.v i • x.w`, whose first term vanishes.
    simp [u, cross_cross_eq_smul_sub_smul, dotProduct_comm x.w, hvw, smul_smul, inv_mul_cancel₀ hi]
  refine ⟨upperAut u, ?_⟩
  ext <;> simp [ha, hb, huw, hux]

/-- An upper vector matrix $`\langle0, 0, v, 0\rangle` with $`v \ne 0` is moved to
$`\langle0, 0, e_0, 0\rangle` by the long-root $`\operatorname{SL}_3`. -/
private theorem exists_map_upper_eq_upper {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ g : automorphismGroup K (Octonion K),
      (g : Octonion K ≃ₗ[K] Octonion K) ⟨0, 0, v, 0⟩ = ⟨0, 0, Pi.single 0 1, 0⟩ := by
  obtain ⟨A, hA⟩ := exists_specialLinearGroup_smul_eq_of_ne_zero (n := Fin 3)
    (w := Pi.single 0 1) (by simp) hv (Pi.single_ne_zero_iff.2 one_ne_zero)
  rw [SpecialLinearGroup.smul_def, smul_eq_mulVec] at hA
  refine ⟨specialLinearAut A, ?_⟩
  ext : 1 <;> simp [hA]

/-- An octonion $`x \ne 0` with vanishing diagonal and {lean}`x.v ⬝ᵥ x.w = 0` is moved to
$`\langle0, 0, e_0, 0\rangle`. When {lean}`x.v = 0`, the pinned involution first moves
{lean}`x = ⟨0, 0, 0, x.w⟩` to an upper vector matrix. -/
private theorem exists_map_eq_upper_of_diag_eq_zero {x : Octonion K} (ha : x.a = 0) (hb : x.b = 0)
    (hvw : x.v ⬝ᵥ x.w = 0) (hx : x ≠ 0) :
    ∃ g : automorphismGroup K (Octonion K),
      (g : Octonion K ≃ₗ[K] Octonion K) x = ⟨0, 0, Pi.single 0 1, 0⟩ := by
  by_cases hv : x.v = 0
  · set w : Fin 3 → K := -((typeAGraphConjugator 2 K : Matrix (Fin 3) (Fin 3) K) *ᵥ x.w)
    have hw : w ≠ 0 := by
      refine neg_ne_zero.2 fun h => hx (Octonion.ext ha hb hv (funext fun i => ?_))
      rw [coe_typeAGraphConjugator_two_mulVec] at h
      fin_cases i
      exacts [by simpa using congrFun h 2, by simpa using congrFun h 1, by simpa using congrFun h 0]
    obtain ⟨g, hg⟩ := exists_map_upper_eq_upper hw
    refine ⟨g * graphAut, ?_⟩
    rw [Subgroup.coe_mul, mul_apply_eq_comp, ← hg]
    congr 1
    ext <;> simp [ha, hb, hv, w]
  · obtain ⟨g, hg⟩ := exists_map_eq_upper_of_a_eq_zero ha hb hv hvw
    obtain ⟨h, hh⟩ := exists_map_upper_eq_upper hv
    exact ⟨h * g, by rw [Subgroup.coe_mul, mul_apply_eq_comp, hg, hh]⟩

/-- *Nonzero null vectors are conjugate to $`\langle0, 0, e_0, 0\rangle`*: over a field, every
nonzero octonion of trace zero and norm zero is moved to the upper vector matrix of $`e_0` by an
automorphism. -/
theorem exists_map_eq_upper_of_norm_eq_zero {x : Octonion K} (ht : trace x = 0)
    (hn : norm x = 0) (hx : x ≠ 0) :
    ∃ g : automorphismGroup K (Octonion K),
      (g : Octonion K ≃ₗ[K] Octonion K) x = ⟨0, 0, Pi.single 0 1, 0⟩ := by
  -- First make the diagonal entry `a` vanish, by an upper vector automorphism if `x.w ≠ 0`.
  obtain ⟨g, hga⟩ : ∃ g : automorphismGroup K (Octonion K),
      ((g : Octonion K ≃ₗ[K] Octonion K) x).a = 0 := by
    have hb : x.b = -x.a := eq_neg_of_add_eq_zero_right (by simpa using ht)
    by_cases hw : x.w = 0
    · refine ⟨1, ?_⟩
      have : x.a * x.a = 0 := by
        rw [norm_def, hb, hw, dotProduct_zero] at hn
        linear_combination -hn
      simpa using mul_self_eq_zero.1 this
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
      refine ⟨upperAut ((x.a / x.w j) • Pi.single j 1), ?_⟩
      simp [div_mul_cancel₀ _ hj]
  set y := (g : Octonion K ≃ₗ[K] Octonion K) x
  have hyt : trace y = 0 := by rw [trace_map_of_mem_automorphismGroup g.property, ht]
  have hyn : norm y = 0 := by rw [norm_map_of_mem_automorphismGroup g.property, hn]
  have hyb : y.b = 0 := by simpa [hga] using hyt
  have hyvw : y.v ⬝ᵥ y.w = 0 := by simpa [norm_def, hga] using hyn
  obtain ⟨h, hh⟩ := exists_map_eq_upper_of_diag_eq_zero hga hyb hyvw
    ((LinearEquiv.map_ne_zero_iff _).2 hx)
  exact ⟨h * g, by rw [Subgroup.coe_mul, mul_apply_eq_comp, hh]⟩

/-- *The nonzero null vectors form one orbit*: over a field, the orbit of
$`\langle0, 0, e_0, 0\rangle` under $`\operatorname{Aut}(\mathbb{O})` is the set of nonzero
octonions of trace zero and norm zero. -/
theorem orbit_upper :
    MulAction.orbit (automorphismGroup K (Octonion K)) (⟨0, 0, Pi.single 0 1, 0⟩ : Octonion K) =
      {x | trace x = 0 ∧ norm x = 0 ∧ x ≠ 0} := by
  ext x
  refine ⟨?_, fun ⟨ht, hn, hx⟩ => ?_⟩
  · rw [MulAction.mem_orbit_iff]
    rintro ⟨g, rfl⟩
    rw [Subgroup.smul_def, LinearEquiv.smul_def]
    refine ⟨?_, ?_, ?_⟩
    · simp [trace_map_of_mem_automorphismGroup g.property]
    · simp [norm_map_of_mem_automorphismGroup g.property, norm_def]
    · rw [Ne, LinearEquiv.map_eq_zero_iff]
      simp [Octonion.ext_iff]
  · obtain ⟨g, hg⟩ := exists_map_eq_upper_of_norm_eq_zero ht hn hx
    exact MulAction.mem_orbit_symm.1 (MulAction.mem_orbit_iff.2
      ⟨g, by rw [Subgroup.smul_def, LinearEquiv.smul_def, hg]⟩)

/-- An imaginary octonion {lean}`y` annihilated on the left by $`\langle0, 0, e_0, 0\rangle` is the
sum of a multiple of $`\langle0, 0, e_0, 0\rangle` and a lower vector matrix
{lean}`(⟨0, 0, 0, y.w⟩ : Octonion K)` with {lean}`y.w 0 = 0`. -/
private theorem eq_smul_upper_add_lower_of_upper_mul_eq_zero {y : Octonion K}
    (ht : trace y = 0) (hy : (⟨0, 0, Pi.single 0 1, 0⟩ : Octonion K) * y = 0) :
    y = y.v 0 • (⟨0, 0, Pi.single 0 1, 0⟩ : Octonion K) + ⟨0, 0, 0, y.w⟩ ∧ y.w 0 = 0 := by
  have ha : y.w 0 = 0 := by simpa using congrArg Octonion.a hy
  have hv : y.b = 0 := by simpa using congrFun (congrArg Octonion.v hy) 0
  have hw₁ : y.v 2 = 0 := by simpa [cross_apply] using congrFun (congrArg Octonion.w hy) 1
  have hw₂ : y.v 1 = 0 := by simpa [cross_apply] using congrFun (congrArg Octonion.w hy) 2
  have hya : y.a = 0 := by simpa [hv] using ht
  refine ⟨?_, ha⟩
  ext i
  · simp [hya]
  · simp [hv]
  · fin_cases i <;> simp [hw₁, hw₂]
  · simp

/-- A lower vector matrix $`\langle0, 0, 0, t\rangle` with $`t \ne 0` and {lean}`t 0 = 0` is moved
to $`\langle0, 0, 0, e_1\rangle` by an element of the long-root $`\operatorname{SL}_3` fixing
$`\langle0, 0, e_0, 0\rangle`: one whose first column is $`e_0` and whose second row is {lean}`t`,
since the long-root $`\operatorname{SL}_3` acts on lower vector entries through $`(A^T)^{-1}`. -/
private theorem exists_map_lower_eq_lower {t : Fin 3 → K} (ht : t ≠ 0) (ht₀ : t 0 = 0) :
    ∃ g : automorphismGroup K (Octonion K),
      (g : Octonion K ≃ₗ[K] Octonion K) ⟨0, 0, Pi.single 0 1, 0⟩ = ⟨0, 0, Pi.single 0 1, 0⟩ ∧
      (g : Octonion K ≃ₗ[K] Octonion K) ⟨0, 0, 0, t⟩ = ⟨0, 0, 0, Pi.single 1 1⟩ := by
  obtain ⟨A, hA₀, hA₁⟩ : ∃ A : SpecialLinearGroup (Fin 3) K,
      (A : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧
        (A : Matrix (Fin 3) (Fin 3) K)ᵀ *ᵥ Pi.single 1 1 = t := by
    by_cases ht₁ : t 1 = 0
    · have ht₂ : t 2 ≠ 0 := fun ht₂ =>
        ht (funext fun i => by fin_cases i <;> simp [ht₀, ht₁, ht₂])
      refine ⟨⟨!![1, 0, 0; 0, 0, t 2; 0, -(t 2)⁻¹, 0], by simp [det_fin_three, ht₂]⟩, ?_, ?_⟩ <;>
        ext i <;> fin_cases i <;> simp [ht₀, ht₁]
    · refine ⟨⟨!![1, 0, 0; 0, t 1, t 2; 0, 0, (t 1)⁻¹], by simp [det_fin_three, ht₁]⟩, ?_, ?_⟩ <;>
        ext i <;> fin_cases i <;> simp [ht₀]
  -- `(adj A)ᵀ` inverts `Aᵀ`, which sends `e₁` to the second row `t` of `A`.
  have hw : (A : Matrix (Fin 3) (Fin 3) K).adjugateᵀ *ᵥ t = Pi.single 1 1 := by
    rw [← hA₁, mulVec_mulVec, ← transpose_mul, mul_adjugate]
    simp [-mulVec_single]
  refine ⟨specialLinearAut A, ?_, ?_⟩ <;> ext : 1 <;> simp [hA₀, hw]

/-- A null plane through $`\langle0, 0, e_0, 0\rangle` is moved onto the span of
$`\langle0, 0, e_0, 0\rangle` and $`\langle0, 0, 0, e_1\rangle` by an automorphism fixing
$`\langle0, 0, e_0, 0\rangle`. -/
private theorem exists_map_eq_span_upper_lower_of_upper_mem {P : Submodule K (Octonion K)}
    (hP : IsNullSubspace P) (h2 : Module.finrank K P = 2)
    (hu : (⟨0, 0, Pi.single 0 1, 0⟩ : Octonion K) ∈ P) :
    ∃ g : automorphismGroup K (Octonion K),
      (g : Octonion K ≃ₗ[K] Octonion K) ⟨0, 0, Pi.single 0 1, 0⟩ = ⟨0, 0, Pi.single 0 1, 0⟩ ∧
      P.map (g : Octonion K →ₗ[K] Octonion K) =
        Submodule.span K {⟨0, 0, Pi.single 0 1, 0⟩, ⟨0, 0, 0, Pi.single 1 1⟩} := by
  set u : Octonion K := ⟨0, 0, Pi.single 0 1, 0⟩
  -- `P` is not the line through `u`, so it contains some `y` off that line.
  have hlt : K ∙ u < P := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).2 hu) fun h => ?_
    have := finrank_span_singleton (K := K) (show u ≠ 0 by simp [u, Octonion.ext_iff])
    rw [h, h2] at this
    exact absurd this (by norm_num)
  obtain ⟨y, hyP, hyu⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨hy, hy₀⟩ := eq_smul_upper_add_lower_of_upper_mul_eq_zero
    (mem_imaginary.1 (hP.le_imaginary hyP)) (hP.mul_eq_zero hu hyP)
  have hwP : (⟨0, 0, 0, y.w⟩ : Octonion K) ∈ P := by
    rw [eq_sub_of_add_eq' hy.symm]
    exact P.sub_mem hyP (P.smul_mem _ hu)
  have hw : y.w ≠ 0 := by
    intro hw
    rw [hy, hw, mk_zero, add_zero] at hyu
    exact hyu (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
  obtain ⟨g, hgu, hgw⟩ := exists_map_lower_eq_lower hw hy₀
  refine ⟨g, hgu, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨u, hu, hgu⟩, ⟨_, hwP, hgw⟩⟩
  · rw [finrank_span_upper_lower, LinearEquiv.finrank_map_eq, h2]

/-- Mapping a submodule along a product of automorphisms maps it along each factor in turn. -/
private theorem map_coe_mul (h g : automorphismGroup K (Octonion K))
    (W : Submodule K (Octonion K)) :
    W.map ((h * g : automorphismGroup K (Octonion K)) : Octonion K →ₗ[K] Octonion K) =
      (W.map (g : Octonion K →ₗ[K] Octonion K)).map (h : Octonion K →ₗ[K] Octonion K) := by
  rw [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp,
    Submodule.map_comp]

/-- Two submodules moved onto the same submodule {lean}`S` are conjugate. -/
private theorem map_inv_mul_eq {W W' S : Submodule K (Octonion K)}
    {g g' : automorphismGroup K (Octonion K)} (h : W.map (g : Octonion K →ₗ[K] Octonion K) = S)
    (h' : W'.map (g' : Octonion K →ₗ[K] Octonion K) = S) :
    W.map ((g'⁻¹ * g : automorphismGroup K (Octonion K)) : Octonion K →ₗ[K] Octonion K) = W' := by
  rw [map_coe_mul, h, ← h', ← map_coe_mul, inv_mul_cancel]
  exact Submodule.map_id W'

/-- A null line is moved onto the line through $`\langle0, 0, e_0, 0\rangle`. -/
private theorem IsNullSubspace.exists_map_eq_span_upper {L : Submodule K (Octonion K)}
    (hL : IsNullSubspace L) (h1 : Module.finrank K L = 1) :
    ∃ g : automorphismGroup K (Octonion K),
      L.map (g : Octonion K →ₗ[K] Octonion K) = K ∙ ⟨0, 0, Pi.single 0 1, 0⟩ := by
  obtain ⟨x, hxL, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L)
    (fun h => by rw [h, finrank_bot] at h1; exact zero_ne_one h1)
  obtain ⟨g, hg⟩ := exists_map_eq_upper_of_norm_eq_zero (mem_imaginary.1 (hL.le_imaginary hxL))
    (hL.norm_eq_zero hxL) hx
  refine ⟨g, ?_⟩
  rw [eq_span_singleton_of_mem_of_finrank_eq_one h1 hxL hx, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_toLinearMap, hg]

/-- A null line inside a null plane is moved, together with the plane, onto the standard flag. -/
private theorem IsNullSubspace.exists_map_eq_span_upper_and_map_eq_span_upper_lower
    {L P : Submodule K (Octonion K)} (hP : IsNullSubspace P) (hLP : L ≤ P)
    (h1 : Module.finrank K L = 1) (h2 : Module.finrank K P = 2) :
    ∃ g : automorphismGroup K (Octonion K),
      L.map (g : Octonion K →ₗ[K] Octonion K) = K ∙ ⟨0, 0, Pi.single 0 1, 0⟩ ∧
      P.map (g : Octonion K →ₗ[K] Octonion K) =
        Submodule.span K {⟨0, 0, Pi.single 0 1, 0⟩, ⟨0, 0, 0, Pi.single 1 1⟩} := by
  obtain ⟨g, hg⟩ := (hP.mono hLP).exists_map_eq_span_upper h1
  have hu : (⟨0, 0, Pi.single 0 1, 0⟩ : Octonion K) ∈ P.map (g : Octonion K →ₗ[K] Octonion K) :=
    Submodule.map_mono hLP (hg ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨h, hhu, hh⟩ := exists_map_eq_span_upper_lower_of_upper_mem
    (hP.map_of_mem_automorphismGroup g.property) (by rw [LinearEquiv.finrank_map_eq, h2]) hu
  refine ⟨h * g, ?_, ?_⟩
  · rw [map_coe_mul, hg, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
      hhu]
  · rw [map_coe_mul, hh]

/-- A null plane is moved onto the span of $`\langle0, 0, e_0, 0\rangle` and
$`\langle0, 0, 0, e_1\rangle`. -/
private theorem IsNullSubspace.exists_map_eq_span_upper_lower {P : Submodule K (Octonion K)}
    (hP : IsNullSubspace P) (h2 : Module.finrank K P = 2) :
    ∃ g : automorphismGroup K (Octonion K), P.map (g : Octonion K →ₗ[K] Octonion K) =
      Submodule.span K {⟨0, 0, Pi.single 0 1, 0⟩, ⟨0, 0, 0, Pi.single 1 1⟩} := by
  obtain ⟨x, hxP, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := P)
    (fun h => by rw [h, finrank_bot] at h2; exact absurd h2 (by norm_num))
  obtain ⟨g, -, hg⟩ := hP.exists_map_eq_span_upper_and_map_eq_span_upper_lower
    ((Submodule.span_singleton_le_iff_mem _ _).2 hxP) (finrank_span_singleton hx) h2
  exact ⟨g, hg⟩

/-- *Null subspaces of the same dimension are conjugate*: over a field, two null subspaces of the
split octonions of equal dimension are carried to each other by an automorphism. Thus the null
lines form a single orbit of $`\operatorname{Aut}(\mathbb{O})`, and so do the null planes. -/
theorem IsNullSubspace.exists_map_eq_of_finrank_eq {W W' : Submodule K (Octonion K)}
    (hW : IsNullSubspace W) (hW' : IsNullSubspace W')
    (h : Module.finrank K W = Module.finrank K W') :
    ∃ g : automorphismGroup K (Octonion K), W.map (g : Octonion K →ₗ[K] Octonion K) = W' := by
  have hle := hW.finrank_le_two
  interval_cases hn : Module.finrank K W
  · rw [Submodule.finrank_eq_zero.1 hn, Submodule.finrank_eq_zero.1 h.symm]
    exact ⟨1, Submodule.map_bot _⟩
  · obtain ⟨g, hg⟩ := hW.exists_map_eq_span_upper hn
    obtain ⟨g', hg'⟩ := hW'.exists_map_eq_span_upper h.symm
    exact ⟨_, map_inv_mul_eq hg hg'⟩
  · obtain ⟨g, hg⟩ := hW.exists_map_eq_span_upper_lower hn
    obtain ⟨g', hg'⟩ := hW'.exists_map_eq_span_upper_lower h.symm
    exact ⟨_, map_inv_mul_eq hg hg'⟩

/-- *Null flags of the same type are conjugate*: over a field, if $`W_1 \le W_2` and
$`W_1' \le W_2'` are null subspaces of the split octonions with $`\dim W_1 = \dim W_1'` and
$`\dim W_2 = \dim W_2'`, a single automorphism carries {lean}`W₁` to {lean}`W₁'` and {lean}`W₂` to
{lean}`W₂'`. In particular the incident pairs of a null line and a null plane form a single orbit of
$`\operatorname{Aut}(\mathbb{O})`. -/
theorem IsNullSubspace.exists_map_eq_and_map_eq_of_le {W₁ W₂ W₁' W₂' : Submodule K (Octonion K)}
    (hW₂ : IsNullSubspace W₂) (hW₂' : IsNullSubspace W₂') (h : W₁ ≤ W₂) (h' : W₁' ≤ W₂')
    (h₁ : Module.finrank K W₁ = Module.finrank K W₁')
    (h₂ : Module.finrank K W₂ = Module.finrank K W₂') :
    ∃ g : automorphismGroup K (Octonion K), W₁.map (g : Octonion K →ₗ[K] Octonion K) = W₁' ∧
      W₂.map (g : Octonion K →ₗ[K] Octonion K) = W₂' := by
  obtain ⟨g, hg⟩ := hW₂.exists_map_eq_of_finrank_eq hW₂' h₂
  by_cases heq : Module.finrank K W₁ = Module.finrank K W₂
  · -- Then `W₁ = W₂` and `W₁' = W₂'`.
    rw [Submodule.eq_of_le_of_finrank_eq h heq,
      Submodule.eq_of_le_of_finrank_eq h' (h₁ ▸ h₂ ▸ heq)]
    exact ⟨g, hg, hg⟩
  by_cases h0 : Module.finrank K W₁ = 0
  · -- Then `W₁ = W₁' = 0`.
    rw [Submodule.finrank_eq_zero.1 h0, Submodule.finrank_eq_zero.1 (h₁.symm.trans h0)]
    exact ⟨g, Submodule.map_bot _, hg⟩
  -- Otherwise `W₁ ≤ W₂` is a line in a plane.
  have hle := Submodule.finrank_mono h
  have hle₂ := hW₂.finrank_le_two
  obtain ⟨k, hk, hk'⟩ := hW₂.exists_map_eq_span_upper_and_map_eq_span_upper_lower h
    (by omega) (by omega)
  obtain ⟨k₁, hk₁, hk₁'⟩ := hW₂'.exists_map_eq_span_upper_and_map_eq_span_upper_lower h'
    (by omega) (by omega)
  exact ⟨_, map_inv_mul_eq hk hk₁, map_inv_mul_eq hk' hk₁'⟩

end Orbit

end TauCeti.Octonion
