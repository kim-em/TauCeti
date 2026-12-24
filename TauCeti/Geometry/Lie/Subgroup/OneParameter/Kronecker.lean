/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.OneParameter
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.TangentLattice
public import Mathlib.NumberTheory.Real.Irrational

import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.NumberTheory.Real.Irrational
import scripts.DocRoles

set_option doc.verso true

/-!
# Dense one-parameter subgroups of tori

Let $`G` be a compact connected commutative Lie group, a torus, with Lie algebra
$`\mathfrak{g} = T_1G`. The kernel $`\Lambda` of the exponential
$`\operatorname{mulInvariantExp} : \mathfrak{g} \to G` is a full lattice in $`\mathfrak{g}`, and a
$`\mathbb{Z}`-basis $`b` of $`\Lambda` gives real coordinates $`x = (x_i)` on $`\mathfrak{g}` in
which $`\Lambda = \mathbb{Z}^{\iota}` and $`G \simeq (\mathbb{R} / \mathbb{Z})^{\iota}`. This file
decides when the closed one-parameter subgroup $`T_{\xi}`, the closure of
$`\{\exp(t \xi) \mid t \in \mathbb{R}\}` ({name}`TauCeti.Lie.closedOneParameterSubgroup`), is the
whole torus.

In circle coordinates the one-parameter subgroup of $`\xi` is the line $`t \mapsto t x` in
$`(\mathbb{R} / \mathbb{Z})^{\iota}`, so by Kronecker's theorem
({name}`TauCeti.AddCircle.denseRange_coe_add_mul_iff`)

$`T_{\xi} = G \iff (\forall k : \iota \to \mathbb{Z},\ \sum_i k_i x_i = 0 \to k = 0)`

({forward}`TauCeti.Lie.closedOneParameterSubgroup_eq_top_iff`): the one-parameter subgroup is dense
exactly when the coordinates of $`\xi` satisfy no nontrivial integer linear relation. A resonance
$`k` makes the circle character $`y \mapsto \sum_i k_i y_i` trivial on every $`\exp(t(\xi))`, so
$`T_{\xi}` lies in a proper closed subgroup.

For a two-dimensional torus, {forward_lean}`ι = Fin 2`, this says that $`T_{\xi} = G` exactly when
the slope $`x_1 / x_0` of $`\xi` is irrational
({forward}`TauCeti.Lie.closedOneParameterSubgroup_eq_top_iff_irrational`). The degenerate direction
$`x_0 = 0` is included, with slope $`0`, and so is $`\xi = 0`, which generates the trivial subgroup
({name}`TauCeti.Lie.closedOneParameterSubgroup_zero`). Combined with
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical")}`TauCeti.SmoothTwoForm.IsMomentMap.criticalPoints_eq_fixedPoints_of_eq_top`,
a moment-map component $`\mu^{\xi}` of a Hamiltonian action of such a torus has critical set the
fixed-point set of the whole torus whenever the coordinates of $`\xi` are nonresonant, in particular
for a direction of irrational slope in a two-torus.

The density statement {name}`TauCeti.Lie.dense_setOf_closedOneParameterSubgroup_eq_top` says that
such $`\xi` are generic; the criterion here identifies them.

## Main results

* {forward}`TauCeti.Lie.closedOneParameterSubgroup_eq_top_iff`: in a torus with lattice basis $`b`,
  $`T_{\xi} = G` exactly when the $`b`-coordinates of $`\xi` are nonresonant.
* {forward}`TauCeti.Lie.closedOneParameterSubgroup_eq_top_iff_irrational`: in a two-dimensional
  torus, $`T_{\xi} = G` exactly when the slope of $`\xi` is irrational.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter I, § 4, Theorem (4.13) (Kronecker's theorem).
* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15, § 2
  (the critical set of $`\mu^{\xi}` is the fixed-point set of the closure of
  $`\exp(\mathbb{R}(\xi))`).
-/

public section

noncomputable section

namespace TauCeti.Lie

open Set
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [IsMulCommutative G] [CompactSpace G] [PreconnectedSpace G]
  {ι : Type*} [Fintype ι]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- In the circle coordinates of a lattice basis {lean}`b`, the curve $`t \mapsto \exp(t v)` is the
line $`t \mapsto t x` through the coordinates $`x` of {lean}`v`, so it is dense exactly when $`x` is
nonresonant. -/
private theorem denseRange_mulInvariantExpAddMonoidHom_smul_iff
    (b : Module.Basis ι ℤ (mulInvariantExpAddMonoidHom I G).ker.toIntSubmodule) (v : E) :
    DenseRange (fun t : ℝ ↦ mulInvariantExpAddMonoidHom I G (t • v)) ↔
      ∀ k : ι → ℤ, ∑ i, (k i : ℝ) * (b.ofZLatticeBasis ℝ _).repr v i = 0 → k = 0 := by
  let Φ : Additive G ≃ₜ UnitAddTorus ι :=
    .ofClass ((mulInvariantExpQuotientKerContinuousAddEquiv (I := I) (G := G)).symm.trans
      b.quotientLatticeEquiv)
  have hΦ : (fun t i ↦ (((b.ofZLatticeBasis ℝ _).repr v i * t : ℝ) : UnitAddCircle)) =
      Φ ∘ fun t : ℝ ↦ mulInvariantExpAddMonoidHom I G (t • v) := by
    funext t i
    rw [Function.comp_apply, Homeomorph.coe_ofClass, ContinuousAddEquiv.trans_apply,
      mulInvariantExpAddMonoidHom_apply, mulInvariantExpQuotientKerContinuousAddEquiv_symm_apply,
      Module.Basis.quotientLatticeEquiv_apply_mk, map_smul]
    simp [mul_comm]
  rw [← AddCircle.denseRange_coe_add_mul_iff one_ne_zero 0]
  simp only [Pi.zero_apply, zero_add]
  rw [hΦ, DenseRange, DenseRange, range_comp, Φ.isDenseEmbedding.dense_image]

/-- *Kronecker's criterion for dense one-parameter subgroups.* Let {lean}`G` be a compact connected
commutative Lie group and {lean}`b` a $`\mathbb{Z}`-basis of the kernel of {name}`mulInvariantExp`.
The one-parameter subgroup generated by {lean}`ξ` is dense in {lean}`G`, $`T_{\xi} = G`, exactly
when the coordinates of {lean}`ξ` in the basis {lean}`b` satisfy no nontrivial integer linear
relation. -/
theorem closedOneParameterSubgroup_eq_top_iff
    (b : Module.Basis ι ℤ (mulInvariantExpAddMonoidHom I G).ker.toIntSubmodule)
    (ξ : GroupLieAlgebra I G) :
    closedOneParameterSubgroup ξ = ⊤ ↔
      ∀ k : ι → ℤ, ∑ i, (k i : ℝ) * (b.ofZLatticeBasis ℝ _).repr ξ i = 0 → k = 0 := by
  refine Iff.trans ?_ (denseRange_mulInvariantExpAddMonoidHom_smul_iff b ξ)
  rw [← SetLike.coe_set_eq,
    coe_closedOneParameterSubgroup, Subgroup.coe_top, ← dense_iff_closure_eq, DenseRange]
  -- `mulInvariantExpAddMonoidHom` is `mulInvariantExp` with values in `Additive G`, which is `G`
  -- with the same topology.
  exact iff_of_eq (congrArg Dense (congrArg range
    (funext fun _ ↦ (mulInvariantExpAddMonoidHom_apply _).symm)))

/-- *Dense one-parameter subgroups of a two-torus.* In a two-dimensional compact connected
commutative Lie group, with $`\mathbb{Z}`-basis {lean}`b` of the kernel of {name}`mulInvariantExp`,
the one-parameter subgroup generated by {lean}`ξ` is dense exactly when the slope $`x_1 / x_0` of
the coordinates $`x` of {lean}`ξ` is irrational. This includes the degenerate case $`x_0 = 0`, where
the slope is $`0` and {lean}`ξ` generates a closed circle subgroup or, for $`\xi = 0`, the trivial
subgroup. -/
theorem closedOneParameterSubgroup_eq_top_iff_irrational
    (b : Module.Basis (Fin 2) ℤ (mulInvariantExpAddMonoidHom I G).ker.toIntSubmodule)
    (ξ : GroupLieAlgebra I G) :
    closedOneParameterSubgroup ξ = ⊤ ↔
      Irrational ((b.ofZLatticeBasis ℝ _).repr ξ 1 / (b.ofZLatticeBasis ℝ _).repr ξ 0) := by
  rw [closedOneParameterSubgroup_eq_top_iff b]
  simp only [Fin.sum_univ_two]
  set x := (b.ofZLatticeBasis ℝ _).repr ξ
  constructor
  · -- A rational slope `q` gives the resonance `(q.num, -q.den)`.
    rintro h ⟨q, hq⟩
    by_cases hx : x 0 = 0
    · have := h ![1, 0] (by simp [hx])
      simpa using congrFun this 0
    · have hx1 : x 1 = q * x 0 := by rw [hq, div_mul_cancel₀ _ hx]
      have := h ![q.num, -q.den] (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_natCast,
          hx1, ← mul_assoc, neg_mul, Rat.cast_def]
        field_simp
        ring)
      simpa using congrFun this 1
  · -- Dividing a relation `k 0 x 0 + k 1 x 1 = 0` by `x 0` gives one for the slope.
    intro h k hk
    have hx0 : x 0 ≠ 0 := fun hx0 ↦ by simp [hx0] at h
    have hk' := (h.intCast_add_mul_eq_zero_iff (a := k 0) (b := k 1)).1 <| by
      field_simp
      linear_combination hk
    ext i
    fin_cases i <;> simp [hk'.1, hk'.2]

end TauCeti.Lie
