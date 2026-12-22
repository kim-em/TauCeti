/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.RootPairing
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.BaseChange
import TauCeti.Algebra.Lie.InvariantForm.RankOne
import TauCeti.Algebra.Lie.Orthogonal.CrossProduct.Spectrum
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.LinearAlgebra.Complex.Conjugation
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import scripts.DocRoles

set_option doc.verso true

/-!
# The real roots of a compact Lie algebra form a reduced root pairing

Let $`B` be a symmetric positive definite invariant form on a finite-dimensional real Lie algebra
$`L`, the Lie algebra of a compact Lie group for instance, and let $`t` be a subspace of $`L` that
contains every element commuting with it, such as a maximal commutative subspace. A *root pair* of
$`t` with root $`\alpha \in t^*` is a pair $`x, y` that every $`H \in t` rotates by the angle
$`\alpha(H)`: $`[H, x] = \alpha(H) y` and $`[H, y] = -\alpha(H) x`. These are the bases $`v, J v` of
the real root planes $`E` with rotation $`J`, {name}`TauCeti.IsRootPlane`. This file proves that
*twice a root is never a root*: if $`x \ne 0, y` is a root pair with root $`\alpha \ne 0`, every
root pair $`u, w` with root $`2 \alpha` has $`u = 0`
({forward}`LinearMap.BilinForm.eq_zero_of_lie_eq_two_smul_smul`). Hence a root plane of
$`2 \alpha` is zero ({forward}`TauCeti.IsRootPlane.eq_bot_of_two_smul`), and for a
root-plane decomposition $`L = t + E_1 + \cdots + E_r` with nonzero planes and nonzero roots the
double $`2 \gamma` of a real root $`\gamma = \pm\alpha_i` is not a real root
({forward}`TauCeti.IsRootPlaneDecomposition.two_smul_notMem`). The root pairing of the real roots
({name}`TauCeti.IsRootPlaneDecomposition.rootPairing`), already known to be crystallographic, is
therefore *reduced* ({forward}`TauCeti.IsRootPlaneDecomposition.isReduced_rootPairing`), by the
criterion {name}`RootPairing.isReduced_of_forall_isIndivisible`; so are its coroots, by Mathlib's
{name}`RootPairing.instFlipIsReduced`. This is the hypothesis under which the chamber, Weyl-group
and length theorems for finite crystallographic reduced root pairings, such as
{name (scope := "TauCeti.LinearAlgebra.RootSystem.FundamentalDomain")}`TauCeti.stabilizer_eq_closure_wallReflections`
and
{name (scope := "TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep")}`TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_add_length_of_mem_openDominantChamber`,
apply to the real roots of a compact Lie algebra.

The proof complexifies the rank-one subalgebra of the root pair $`x, y`. It is a copy of
$`\operatorname{so}(3)` ({name}`LinearMap.BilinForm.exists_soThree_triple_of_lie_eq_smul`) whose
third basis vector is the element $`K` of $`t` with $`\alpha(K) = 1`, so in $`\mathbb{C} \otimes L`
it gives an $`\mathfrak{sl}_2` triple $`(2 i K, e, f)` on which every $`H \in t` acts by the scalars
$`-i \alpha(H)` and $`i \alpha(H)`
({forward}`LinearMap.BilinForm.exists_isSl2Triple_of_lie_eq_smul`). So raising and lowering shift
these *torus weights* by $`\mp i \alpha`, and $`h = 2 i K` acts on a vector of torus weight
$`\lambda` by $`2 i \lambda(K)`.

* The vector $`u + i w` has torus weight $`-2 i \alpha`, so it is an $`h`-eigenvector of eigenvalue
  $`4`. Raising it $`k` times gives a primitive vector $`m` of $`h`-weight $`4 + 2 k`
  ({name}`IsSl2Triple.exists_hasPrimitiveVectorWith_pow_toEnd_e`), of torus weight
  $`-(2 + k) i \alpha`.
* Lowering $`m` by $`k + 2` steps gives a vector $`X = f^{k + 2} m` of torus weight zero. As $`t`
  contains every element commuting with it, $`X` lies in $`\mathbb{C} \otimes t`
  ({forward}`TauCeti.exists_mem_eq_one_tmul_add_I_tmul_of_forall_lie_eq_zero`), and $`e` moves
  $`\mathbb{C} \otimes t` into the line of $`e`, so $`[e, [e, X]] = 0`.
* On the other hand, raising $`X` back by $`k + 2` steps gives a nonzero multiple of $`m`
  ({name}`TauCeti.pow_toEnd_e_pow_toEnd_f_self`), because the weight $`4 + 2 k` exceeds $`k + 1`.
  This contradiction shows $`u = 0`.

In the language of complex root spaces: an $`\mathfrak{sl}_2`-string through the root $`2 \alpha`
would reach the zero weight space $`\mathbb{C} \otimes t` in a representation of highest weight at
least $`4`, while the rank-one $`\mathfrak{sl}_2` moves $`\mathbb{C} \otimes t` only inside its
adjoint representation, of highest weight $`2`.

## Main results

* {forward}`LinearMap.BilinForm.exists_isSl2Triple_of_lie_eq_smul`: the complexified rank-one
  $`\mathfrak{sl}_2` triple of a root pair, with the torus weights of $`e` and $`f`.
* {forward}`TauCeti.exists_mem_eq_one_tmul_add_I_tmul_of_forall_lie_eq_zero`: a vector of
  $`\mathbb{C} \otimes L` of torus weight zero lies in $`\mathbb{C} \otimes t`.
* {forward}`LinearMap.BilinForm.eq_zero_of_lie_eq_two_smul_smul`: no nonzero root pair has root
  $`2 \alpha`.
* {forward}`TauCeti.IsRootPlane.eq_bot_of_two_smul`: a root plane of $`2 \alpha` is zero.
* {forward}`TauCeti.IsRootPlaneDecomposition.two_smul_notMem`: twice a real root is not a real root.
* {forward}`TauCeti.IsRootPlaneDecomposition.isReduced_rootPairing`: the root pairing of the real
  roots is reduced.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, §2 (the roots of a compact Lie group form a reduced
  root system).
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, Graduate Texts in
  Mathematics 9, Springer, 1972, §8.4 (the $`\mathfrak{sl}_2` argument excluding twice a root).
-/

public section

open Complex TensorProduct Module LieModule Set
open scoped Pointwise

namespace TauCeti

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- *Vectors of torus weight zero in the complexification.* Let {lean}`t` be a subspace of a real
Lie algebra {lean}`L` containing every element commuting with it. A vector {lean}`X` of
$`\mathbb{C} \otimes L` commuting with every $`1 \otimes H`, $`H \in t`, is
$`1 \otimes X_1 + i \otimes X_2` for some $`X_1, X_2 \in t`. -/
theorem exists_mem_eq_one_tmul_add_I_tmul_of_forall_lie_eq_zero {t : Submodule ℝ L}
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) {X : ℂ ⊗[ℝ] L}
    (hX : ∀ H : t, ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : L), X⁆ = 0) :
    ∃ X₁ ∈ t, ∃ X₂ ∈ t, X = (1 : ℂ) ⊗ₜ[ℝ] X₁ + I ⊗ₜ[ℝ] X₂ := by
  obtain ⟨X₁, X₂, rfl⟩ := exists_one_tmul_add_I_tmul X
  have h0 (H : t) := hX H
  simp only [lie_add (L := ℂ ⊗[ℝ] L) (M := ℂ ⊗[ℝ] L), LieAlgebra.ExtendScalars.bracket_tmul,
    one_mul] at h0
  refine ⟨X₁, ht X₁ fun H ↦ ?_, X₂, ht X₂ fun H ↦ ?_, rfl⟩
  · simpa using congrArg (realPart L) (h0 H)
  · simpa using congrArg (imaginaryPart L) (h0 H)

/-- *The torus weight of a complexified root pair.* If every $`H \in t` rotates the pair $`u, w` of
a real Lie algebra {lean}`L` by the angle $`\beta(H)`, $`[H, u] = \beta(H) w` and
$`[H, w] = -\beta(H) u`, then every $`1 \otimes H` acts on the vector $`1 \otimes u + i \otimes w`
of $`\mathbb{C} \otimes L` by the scalar $`-i \beta(H)`. -/
theorem lie_one_tmul_add_I_tmul_eq_smul {t : Submodule ℝ L} {β : Dual ℝ t} {u w : L}
    (hu : ∀ H : t, ⁅(H : L), u⁆ = β H • w) (hw : ∀ H : t, ⁅(H : L), w⁆ = -(β H • u)) (H : t) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : L), (1 : ℂ) ⊗ₜ[ℝ] u + I ⊗ₜ[ℝ] w⁆ =
      (-(I * β H)) • ((1 : ℂ) ⊗ₜ[ℝ] u + I ⊗ₜ[ℝ] w) := by
  have hr (r : ℝ) (z : L) : (1 : ℂ) ⊗ₜ[ℝ] (r • z) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] z) := by
    rw [tmul_smul, ← algebraMap_smul ℂ r, Complex.coe_algebraMap]
  simp only [tmul_eq_smul_one_tmul I, lie_add (L := ℂ ⊗[ℝ] L) (M := ℂ ⊗[ℝ] L),
    lie_smul (L := ℂ ⊗[ℝ] L), LieAlgebra.ExtendScalars.bracket_tmul, mul_one, hu, hw, tmul_neg, hr]
  match_scalars
  · linear_combination (β H : ℂ) * I_sq
  · ring

end TauCeti

namespace LinearMap.BilinForm

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- *The complexified rank-one $`\mathfrak{sl}_2` triple of a root pair.* Let {lean}`B` be a
symmetric positive definite invariant form on a real Lie algebra {lean}`L`, and {lean}`t` a
subspace. If $`x \ne 0, y` is a root pair of {lean}`t` with root $`\alpha \ne 0` and
{lean}`⁅x, y⁆ ∈ t`, then there are $`K \in t` with $`\alpha(K) = 1` and an $`\mathfrak{sl}_2` triple
$`(2 i K, e, f)` in $`\mathbb{C} \otimes L` such that every $`H \in t` acts on $`e` and on $`f` by
the scalars $`-i \alpha(H)` and $`i \alpha(H)`. Here $`e` and $`f` are $`i a_0 \mp a_1` for the
multiples $`a_0, a_1` of $`x, y` spanning, with $`K`, the rank-one copy of $`\operatorname{so}(3)`.
-/
theorem exists_isSl2Triple_of_lie_eq_smul (B : LinearMap.BilinForm ℝ L) (hBs : B.IsSymm)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) {t : Submodule ℝ L} {α : Dual ℝ t}
    (hα : α ≠ 0) {x y : L} (hx0 : x ≠ 0) (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y)
    (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x)) (hxy : ⁅x, y⁆ ∈ t) :
    ∃ (K : t) (e f : ℂ ⊗[ℝ] L), α K = 1 ∧
      IsSl2Triple ((2 * I) • ((1 : ℂ) ⊗ₜ[ℝ] (K : L))) e f ∧
      (∀ H : t, ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : L), e⁆ = (-(I * α H)) • e) ∧
      ∀ H : t, ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : L), f⁆ = (I * α H) • f := by
  obtain ⟨a, c, -, h₀, h₁, h₂, ha0, ha1, ha2, hαa⟩ :=
    B.exists_soThree_triple_of_lie_eq_smul hBs hBp hB hα hx0 hx hy hxy
  -- The third basis vector `a 2` is the element `K` of `t` with `α K = 1`.
  let K : t := (c * c) • ⟨⁅x, y⁆, hxy⟩
  have hKa : (K : L) = a 2 := by rw [ha2, Submodule.coe_smul]
  have hαK : α K = 1 := by rw [map_smul, smul_eq_mul, hαa]
  have ha0' (H : t) : ⁅(H : L), a 0⁆ = α H • a 1 := by
    rw [ha0, ha1, lie_smul, hx, smul_comm]
  have ha1' (H : t) : ⁅(H : L), a 1⁆ = -(α H • a 0) := by
    rw [ha0, ha1, lie_smul, hy, smul_neg, smul_comm]
  let A : Fin 3 → ℂ ⊗[ℝ] L := fun i ↦ (1 : ℂ) ⊗ₜ a i
  have hA (i j : Fin 3) : ⁅A i, A j⁆ = (1 : ℂ) ⊗ₜ ⁅a i, a j⁆ := by
    simp [A, LieAlgebra.ExtendScalars.bracket_tmul]
  have hA2 : A 2 ≠ 0 := by
    intro h0
    have h0' := congrArg (TauCeti.realPart L) h0
    simp only [A, TauCeti.realPart_tmul, one_re, one_smul, map_zero] at h0'
    have : K = 0 := Subtype.ext (hKa.trans h0')
    simp [this] at hαK
  -- `e = i (1 ⊗ a₀ + i ⊗ a₁)` and `f = i (1 ⊗ a₀ + i ⊗ (-a₁))` come from the root pairs `a₀, a₁`
  -- of `α` and `a₀, -a₁` of `-α`.
  have he : I • A 0 - A 1 = I • ((1 : ℂ) ⊗ₜ[ℝ] a 0 + I ⊗ₜ[ℝ] a 1) := by
    rw [smul_add, smul_tmul' I I, smul_eq_mul, I_mul_I, neg_tmul, ← sub_eq_add_neg]
  have hf : I • A 0 + A 1 = I • ((1 : ℂ) ⊗ₜ[ℝ] a 0 + I ⊗ₜ[ℝ] (-a 1)) := by
    rw [smul_add, smul_tmul' I I, smul_eq_mul, I_mul_I, neg_tmul, tmul_neg, neg_neg]
  refine ⟨K, I • A 0 - A 1, I • A 0 + A 1, hαK, ?_, fun H ↦ ?_, fun H ↦ ?_⟩
  · rw [hKa]
    exact TauCeti.isSl2Triple_two_mul_I_smul (by rw [hA, h₀]) (by rw [hA, h₁]) (by rw [hA, h₂]) hA2
  · rw [he, lie_smul (L := ℂ ⊗[ℝ] L), TauCeti.lie_one_tmul_add_I_tmul_eq_smul ha0' ha1', smul_comm]
  · rw [hf, lie_smul (L := ℂ ⊗[ℝ] L), TauCeti.lie_one_tmul_add_I_tmul_eq_smul (β := -α)
      (fun H ↦ by simp [ha0']) (fun H ↦ by simp [ha1']), smul_comm]
    simp

/-- *Twice a root is not a root.* Let {lean}`B` be a symmetric positive definite invariant form on a
finite-dimensional real Lie algebra {lean}`L`, and {lean}`t` a subspace containing every element
commuting with it. If $`x \ne 0, y` is a root pair of {lean}`t` with root $`\alpha \ne 0`,
$`[H, x] = \alpha(H) y` and $`[H, y] = -\alpha(H) x`, then every root pair $`u, w` with root
$`2 \alpha` has $`u = 0`. -/
theorem eq_zero_of_lie_eq_two_smul_smul [FiniteDimensional ℝ L] (B : LinearMap.BilinForm ℝ L)
    (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) {t : Submodule ℝ L}
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) {α : Dual ℝ t} (hα : α ≠ 0) {x y : L}
    (hx0 : x ≠ 0) (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x))
    {u w : L} (hu : ∀ H : t, ⁅(H : L), u⁆ = ((2 : ℝ) • α) H • w)
    (hw : ∀ H : t, ⁅(H : L), w⁆ = -(((2 : ℝ) • α) H • u)) : u = 0 := by
  by_contra hu0
  obtain ⟨K, e, f, hαK, tr, he, hf⟩ :=
    B.exists_isSl2Triple_of_lie_eq_smul hBs hBp hB hα hx0 hx hy
      (TauCeti.lie_mem_of_lie_eq_smul ht hx hy)
  -- The root pair `u, w` gives `v₀ = u + i w`, of torus weight `-2 i α`, so `h v₀ = 4 v₀`.
  set v₀ : ℂ ⊗[ℝ] L := (1 : ℂ) ⊗ₜ u + I ⊗ₜ w with hv₀
  have hWv (H : t) : ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : L), v₀⁆ = (-(2 * I * α H)) • v₀ := by
    rw [hv₀, TauCeti.lie_one_tmul_add_I_tmul_eq_smul hu hw, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    push_cast
    ring
  have hv0 : v₀ ≠ 0 := fun h0 ↦ hu0 (by simpa [hv₀] using congrArg (TauCeti.realPart L) h0)
  have hhv : ⁅(2 * I) • ((1 : ℂ) ⊗ₜ[ℝ] (K : L)), v₀⁆ = (4 : ℂ) • v₀ := by
    rw [smul_lie (L := ℂ ⊗[ℝ] L) (M := ℂ ⊗[ℝ] L), hWv K, hαK, smul_smul]
    congr 1
    push_cast
    linear_combination (-4 : ℂ) * I_sq
  -- Raise `v₀` to a primitive vector `m` of `h`-weight `4 + 2 k` and torus weight
  -- `-(2 + k) i α`, then lower `m` by `k + 2` steps to a vector `X` of torus weight zero.
  obtain ⟨k, P⟩ := tr.exists_hasPrimitiveVectorWith_pow_toEnd_e hhv hv0
  set m := (toEnd ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L) e ^ k) v₀
  set X := (toEnd ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L) f ^ (k + 2)) m
  have hX0 (H : t) : ⁅(1 : ℂ) ⊗ₜ[ℝ] (H : L), X⁆ = 0 := by
    rw [TauCeti.lie_pow_toEnd_eq_smul (TauCeti.lie_pow_toEnd_eq_smul (hWv H) (he H) k) (hf H)]
    convert zero_smul ℂ X using 2
    push_cast
    ring
  -- In the `𝔰𝔩₂` string of `m`, raising `X` by `k + 2` steps gives a nonzero multiple of `m`.
  have hee : (toEnd ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L) e ^ (k + 2)) X ≠ 0 := by
    rw [TauCeti.pow_toEnd_e_pow_toEnd_f_self P]
    refine smul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hi ↦ mul_ne_zero ?_ ?_) P.ne_zero
    · exact_mod_cast i.succ_ne_zero
    · have := Finset.mem_range.1 hi
      rw [sub_ne_zero]
      norm_cast
      omega
  -- But `X` lies in `ℂ ⊗ t`, which `e` moves into the line of `e`, so already `e (e X) = 0`.
  apply hee
  obtain ⟨X₁, hX₁, X₂, hX₂, hX12⟩ :=
    TauCeti.exists_mem_eq_one_tmul_add_I_tmul_of_forall_lie_eq_zero ht hX0
  have heZ (Z : t) : ⁅e, (1 : ℂ) ⊗ₜ[ℝ] (Z : L)⁆ = (I * α Z) • e := by
    rw [← lie_skew (L := ℂ ⊗[ℝ] L), he Z, neg_smul, neg_neg]
  have hlin : ⁅e, X⁆ = (I * α ⟨X₁, hX₁⟩ + I * (I * α ⟨X₂, hX₂⟩)) • e := by
    rw [hX12, tmul_eq_smul_one_tmul I, lie_add (L := ℂ ⊗[ℝ] L) (M := ℂ ⊗[ℝ] L),
      lie_smul (L := ℂ ⊗[ℝ] L), heZ ⟨X₁, hX₁⟩, heZ ⟨X₂, hX₂⟩, smul_smul, add_smul]
  have hee2 : ⁅e, ⁅e, X⁆⁆ = 0 := by simp [hlin, lie_smul (L := ℂ ⊗[ℝ] L)]
  simp [pow_add, pow_two, hee2]

end LinearMap.BilinForm

namespace TauCeti.IsRootPlane

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : Dual ℝ t} {E E' : Submodule ℝ L}
  {J : Module.End ℝ E} {J' : Module.End ℝ E'}

/-- *A root plane of twice a root is zero.* For a symmetric positive definite invariant form and a
subspace {lean}`t` containing every element commuting with it, if {lean}`E` is a nonzero root plane
of {lean}`t` with nonzero root {lean}`α`, then every root plane of {lean}`t` with root $`2 \alpha`
is zero. -/
theorem eq_bot_of_two_smul (h' : IsRootPlane B t ((2 : ℝ) • α) E' J') (h : IsRootPlane B t α E J)
    (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L)
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) (hα : α ≠ 0) (hE : E ≠ ⊥) : E' = ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  rw [Submodule.eq_bot_iff]
  intro u hu
  refine B.eq_zero_of_lie_eq_two_smul_smul hBs hBp hB ht hα (x := v) (y := J ⟨v, hv⟩)
    (by simpa using hv0) (fun H ↦ h.lie_apply H ⟨v, hv⟩) (fun H ↦ ?_)
    (fun H ↦ h'.lie_apply H ⟨u, hu⟩) (fun H ↦ ?_)
  · rw [h.lie_apply, h.apply_apply, Submodule.coe_neg, smul_neg]
  · rw [h'.lie_apply, h'.apply_apply, Submodule.coe_neg, smul_neg]

end TauCeti.IsRootPlane

namespace TauCeti.IsRootPlaneDecomposition

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L}
  {J : ∀ i, Module.End ℝ (E i)} [Finite ι]
  (hD : IsRootPlaneDecomposition B t α E J) (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef)
  (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥) (hα : ∀ i, α i ≠ 0)

include hD hBs hBp hB hE hα in
/-- *Twice a real root is not a real root.* For a symmetric positive definite invariant form and a
root-plane decomposition $`L = t + E_1 + \cdots + E_r` with nonzero planes and nonzero roots, the
double $`2 \gamma` of a real root $`\gamma = \pm\alpha_i` is not a real root. -/
theorem two_smul_notMem {γ : Dual ℝ t} (hγ : γ ∈ range α ∪ -range α) :
    (2 : ℝ) • γ ∉ range α ∪ -range α := by
  intro h2
  obtain ⟨Eγ, Jγ, hEγ, hEγ0⟩ := hD.exists_isRootPlane_of_mem hE hγ
  obtain ⟨E', J', hE', hE'0⟩ := hD.exists_isRootPlane_of_mem hE h2
  have hγ0 : γ ≠ 0 := by
    simpa using (hD.rootPairing hBs hBp hB hE hα).ne_zero ⟨γ, hγ⟩
  exact hE'0 (hE'.eq_bot_of_two_smul hEγ hBs hBp hB (fun _ hz ↦ hD.mem_of_forall_lie_eq_zero hα hz)
    hγ0 hEγ0)

/-- *The root pairing of a compact Lie algebra is reduced*: the only real roots proportional to a
real root $`\gamma` are $`\pm\gamma`. With
{name}`TauCeti.IsRootPlaneDecomposition.isCrystallographic_rootPairing`, the real roots form a
finite crystallographic reduced root pairing, and so, by {name}`RootPairing.instFlipIsReduced`, do
their coroots. -/
instance isReduced_rootPairing : (hD.rootPairing hBs hBp hB hE hα).IsReduced :=
  RootPairing.isReduced_of_forall_isIndivisible _ fun δ ↦
    RootPairing.isIndivisible_iff.mpr fun γ h ↦
      hD.two_smul_notMem hBs hBp hB hE hα γ.property (by
        rw [← rootPairing_root hD hBs hBp hB hE hα γ, ← h, rootPairing_root]
        exact δ.property)

end TauCeti.IsRootPlaneDecomposition
