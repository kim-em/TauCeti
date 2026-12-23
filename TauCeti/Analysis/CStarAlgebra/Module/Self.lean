/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Analysis.CStarAlgebra.Module.AdjointPair
import scripts.DocRoles

set_option doc.verso true

/-!
# A C⋆-algebra as a right Hilbert module over itself

Right Hilbert $`A`-modules are represented with Mathlib's class as
$`\operatorname{CStarModule}(A^{mop}, E)`: the right action is
$`x a = \operatorname{MulOpposite.op}(a) \bullet x` and the usual $`A`-valued inner product is
$`\operatorname{MulOpposite.unop}(\langle x, y\rangle_{A^{mop}})`. This file equips the
C⋆-algebra $`A` itself with this structure, with right action given by multiplication on the right
({name}`MulOpposite.smul_eq_mul_unop`) and inner product
$`\langle a, b\rangle_A = \operatorname{star}(a) \cdot b`. The module norm is the C⋆-norm of $`A`,
by the C⋆-identity. It is the basic example of a full right Hilbert module.

This is not Mathlib's self-module $`\operatorname{CStarModule}(A, A)`, whose inner product
$`\langle\langle a, b\rangle\rangle_A = b \cdot \operatorname{star}(a)` is adapted to the left
action of $`A` by multiplication on the left. The right self-module is the left self-module of
$`A^{mop}` transported along {forward_lean}`(MulOpposite.op : A → Aᵐᵒᵖ)`;
{forward}`CStarModule.inner_op_op` records this compatibility.

## Main declarations

* {forward}`CStarModule.instMulOpposite`: the instance $`\operatorname{CStarModule}(A^{mop}, A)`.
* {forward}`CStarModule.unop_inner_mulOpposite`: the inner product formula
  $`\langle a, b\rangle_A = \operatorname{star}(a) \cdot b`.
* {forward}`CStarModule.dense_range_unop_inner_mulOpposite`: the inner products
  $`\langle a, b\rangle_A` are dense in $`A`. Consequently their closed linear span is all of $`A`
  ({forward}`CStarModule.topologicalClosure_span_range_unop_inner_mulOpposite`): $`A` is full as a
  right Hilbert module over itself.
* {forward}`CStarModule.isAdjointPair_mulLeft`,
  {forward}`CStarModule.isAdjointPair_mulLeft_of_isSelfAdjoint`: left multiplication by $`a` has
  adjoint left multiplication by $`\operatorname{star}(a)` on the right self-module.

## References

* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2.
* E. Christopher Lance, _Hilbert C⋆-Modules: A Toolkit for Operator Algebraists_, Chapter 1.
-/

public section

open MulOpposite Filter Topology

namespace CStarModule

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A C⋆-algebra {lean}`A` is a right Hilbert {lean}`A`-module over itself, with right action
{lean}`∀ a b : A, MulOpposite.op b • a = a * b` and {lean}`A`-valued inner product
$`\langle a, b\rangle_A = \operatorname{star}(a) \cdot b`. Its module norm is the C⋆-norm of
{lean}`A`. -/
instance instMulOpposite : CStarModule Aᵐᵒᵖ A where
  inner x y := op (star x * y)
  inner_add_right := by simp [mul_add]
  inner_self_nonneg := op_nonneg.mpr (star_mul_self_nonneg _)
  inner_self := by simp
  inner_smul_right := by simp [smul_eq_mul_unop, mul_assoc]
  inner_smul_right_complex := by simp [mul_smul_comm]
  star_inner _ _ := by simp
  norm_eq_sqrt_norm_inner_self x := by
    simp only [MulOpposite.norm_op, CStarRing.norm_star_mul_self,
      Real.sqrt_mul_self (norm_nonneg x)]

/-- The $`A^{mop}`-valued inner product of the right self-module. -/
lemma inner_mulOpposite (x y : A) : inner Aᵐᵒᵖ x y = op (star x * y) := (rfl)

/-- The {lean}`A`-valued inner product of the right self-module is
$`\langle x, y\rangle_A = \operatorname{star}(x) \cdot y`. -/
@[simp]
lemma unop_inner_mulOpposite (x y : A) : unop (inner Aᵐᵒᵖ x y) = star x * y := (rfl)

open scoped WithCStarModule in
/-- The right self-module of {lean}`A` is the left self-module of $`A^{mop}` (Mathlib's
{lean}`CStarModule Aᵐᵒᵖ Aᵐᵒᵖ`, with inner product
$`\langle\langle u, v\rangle\rangle = v \cdot \operatorname{star}(u)`) transported along
{name}`MulOpposite.op`. -/
lemma inner_op_op (x y : A) : inner Aᵐᵒᵖ (op x) (op y) = inner Aᵐᵒᵖ x y := by
  simp [inner_mulOpposite, WithCStarModule.inner_def]

/-- The inner products $`\langle x, y\rangle_A = \operatorname{star}(x) \cdot y` of the right
self-module form a dense subset of {lean}`A`. -/
theorem dense_range_unop_inner_mulOpposite :
    Dense (Set.range fun p : A × A ↦ unop (inner Aᵐᵒᵖ p.1 p.2)) := by
  -- Along an increasing approximate unit `e`, `⟨e, y⟩_A = e * y` tends to `y`.
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  refine fun y ↦ mem_closure_of_tendsto (hl.tendsto_mul_right y) ?_
  filter_upwards [hl.eventually_star_eq] with e he
  exact ⟨(e, y), by simp [he]⟩

/-- The right self-module of {lean}`A` is full: the closed complex linear span of its inner products
$`\langle x, y\rangle_A` is all of {lean}`A`. -/
theorem topologicalClosure_span_range_unop_inner_mulOpposite :
    (Submodule.span ℂ (Set.range fun p : A × A ↦ unop (inner Aᵐᵒᵖ p.1 p.2))).topologicalClosure
      = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp <|
    dense_range_unop_inner_mulOpposite.mono Submodule.subset_span

/-- Left multiplication by $`a : A` and {lean}`star a` form an adjoint pair on the right self-module
{lean}`CStarModule Aᵐᵒᵖ A`. -/
theorem isAdjointPair_mulLeft (a : A) :
    LinearMap.IsAdjointPair (innerₛₗ (A := Aᵐᵒᵖ) (E := A)).flip
      (innerₛₗ (A := Aᵐᵒᵖ) (E := A)).flip (fun x ↦ a * x) (fun x ↦ star a * x) :=
  isAdjointPair_inner_iff.mpr fun x y ↦ unop_injective <| by
    simp only [unop_inner_mulOpposite, star_mul, mul_assoc]

/-- Left multiplication by a self-adjoint element $`p : A` is self-adjoint on the right self-module
{lean}`CStarModule Aᵐᵒᵖ A`. -/
theorem isAdjointPair_mulLeft_of_isSelfAdjoint {p : A} (hp : IsSelfAdjoint p) :
    LinearMap.IsAdjointPair (innerₛₗ (A := Aᵐᵒᵖ) (E := A)).flip
      (innerₛₗ (A := Aᵐᵒᵖ) (E := A)).flip (fun x ↦ p * x) (fun x ↦ p * x) := by
  simpa only [hp.star_eq] using isAdjointPair_mulLeft p

end CStarModule
