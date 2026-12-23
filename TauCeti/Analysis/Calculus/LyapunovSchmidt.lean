/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Const
public import TauCeti.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SchurComplement
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivative of a Lyapunov–Schmidt reduced section is a Schur complement

Let $`S : P \times E \to F` be a map whose unknowns are split into _slow_ parameters $`p \in P` and
_fast_ variables $`x \in E`, and whose target is split by two continuous linear maps, a _fast_
projection $`\Pi_f` from $`F` to $`Y` and a _slow_ projection $`\Pi_s` from $`F` to $`W`. Suppose
that at a point $`(p_0, x_0)` the fast block $`A = \Pi_f \circ \partial_x S(p_0, x_0) : E \to Y` is
invertible. Then the fast equation $`\Pi_f S (p, x) = \Pi_f S (p_0, x_0)` is solved near
$`(p_0, x_0)` by a _fast graph_ $`x = x(p)`, and what remains is the equation of the *reduced
section*

$`p \mapsto \Pi_s S (p, x(p)) : P \to W`.

When $`\Pi_f S (p_0, x_0) = 0` and $`y \mapsto (\Pi_f y, \Pi_s y)` is injective, the zeros of $`S`
near $`(p_0, x_0)` are exactly the points $`(p, x(p))` at the zeros of the reduced section
({forward}`TauCeti.eventually_apply_eq_zero_iff_of_injective_prod`). This file computes the
derivatives of the fast graph and of the reduced section, and compares the nondegeneracy of the full
and of the reduced problem.

With $`S' = DS(p_0, x_0)` written in the blocks

$`A = \Pi_f \circ S' \circ \operatorname{inr}`, $`B = \Pi_f \circ S' \circ \operatorname{inl}`,
$`C = \Pi_s \circ S' \circ \operatorname{inr}`, $`D = \Pi_s \circ S' \circ \operatorname{inl}`,

* *the fast graph* has derivative $`x' = -A^{-1} B` at $`p_0`
  ({forward}`HasFDerivAt.eq_neg_comp_of_eventually_apply_eq`), for every fast graph differentiable
  at $`p_0`, however it was constructed;
* *the reduced section* has derivative the Schur complement $`D - C A^{-1} B`
  ({name}`ContinuousLinearEquiv.schurComplement`) at $`p_0`
  ({forward}`HasFDerivAt.hasFDerivAt_schurComplement_of_eventually_apply_eq`, and
  {forward}`HasStrictFDerivAt.hasStrictFDerivAt_schurComplement_of_eventually_apply_eq` for strict
  derivatives);
* *existence*: when $`P`, $`E` and $`Y` are complete and $`S` is strictly differentiable at
  $`(p_0, x_0)`, the implicit function theorem
  ({name}`HasStrictFDerivAt.implicitFunctionOfProdDomain`) supplies a strictly differentiable fast
  graph through $`x_0`, unique near $`(p_0, x_0)`, whose reduced section is strictly differentiable
  with this Schur complement as derivative
  ({forward}`HasStrictFDerivAt.exists_hasStrictFDerivAt_schurComplement`).

The linearization of the full problem, read through the splitting $`y \mapsto (\Pi_f y, \Pi_s y)`
and with the fast variables first, is the block operator
$`\begin{pmatrix} A & B \\ C & D \end{pmatrix}`
({name}`ContinuousLinearMap.coprod_prod_coprod_eq_prod_comp_comp_prodComm`, in
{module}`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SchurComplement` and, for the Fredholm
property and the index, {module -checked}`TauCeti.Analysis.Fredholm.SchurComplement`). So when the
splitting is a continuous linear equivalence, $`S'` is invertible, surjective, or Fredholm exactly
when the derivative $`D - C A^{-1} B` of the reduced section is
({name}`ContinuousLinearMap.isInvertible_iff_isInvertible_schurComplement`,
{name}`ContinuousLinearMap.surjective_iff_surjective_schurComplement`,
{name (scope := "TauCeti.Analysis.Fredholm.SchurComplement")}`ContinuousLinearMap.isFredholm_iff_isFredholm_schurComplement`),
and, when the Schur complement is Fredholm, the two have the same index
({name (scope := "TauCeti.Analysis.Fredholm.SchurComplement")}`ContinuousLinearMap.index_eq_index_schurComplement`).
$`S'` is injective exactly when the Schur complement is as soon as the splitting is injective
({name}`ContinuousLinearMap.injective_iff_injective_schurComplement`). In particular a zero
$`(p_0, x(p_0))` of $`S` at which $`DS` is invertible is a nondegenerate zero of the reduced
section, and conversely
({forward}`HasFDerivAt.isInvertible_iff_isInvertible_fderiv_of_eventually_apply_eq`).

*Moving projections.* The splitting of the target often moves with the slow parameter: the
projection onto the complement of the range of a family of operators $`L(p)` depends on $`p`
({name (scope := "TauCeti.Analysis.Calculus.LeftInverseAlong")}`HasFDerivAt.id_sub_comp_leftInverseAlong`).
So let $`\Pi_f(p)` and $`\Pi_s(p)` depend on $`p`, with derivatives $`\Pi_f'` and $`\Pi_s'` at
$`p_0`, and let the fast graph solve $`\Pi_f(p) S (p, x(p)) = \Pi_f(p_0) S (p_0, x(p_0))`. At a
point where $`S_0 = S (p_0, x(p_0))` is not zero, for instance when the equation is solved only up
to a nonzero obstruction term, the derivatives of the projections contribute through $`S_0`. The
results above hold with the slow blocks shifted,

$`B = \Pi_f(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_f'(v) S_0)`,
$`D = \Pi_s(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_s'(v) S_0)`,

and $`A`, $`C` read at $`p_0`:

* *the fast graph* has derivative $`-A^{-1} B`
  ({forward}`HasFDerivAt.eq_neg_comp_add_flip_of_eventually_apply_apply_eq`);
* *the reduced section* $`p \mapsto \Pi_s(p) S (p, x(p))` has derivative the Schur complement
  $`D - C A^{-1} B` of the shifted blocks
  ({forward}`HasFDerivAt.hasFDerivAt_schurComplement_add_flip_of_eventually_apply_apply_eq`, and
  {forward}`HasStrictFDerivAt.hasStrictFDerivAt_schurComplement_add_flip_of_eventually_apply_apply_eq`
  for strict derivatives);
* *existence*: for strictly differentiable $`S`, $`\Pi_f` and $`\Pi_s`, the implicit function
  theorem supplies a strictly differentiable fast graph with these derivatives
  ({forward}`HasStrictFDerivAt.exists_hasStrictFDerivAt_schurComplement_add_flip`);
* *the zeros*: when $`\Pi_f(p_0) S_0 = 0` and $`y \mapsto (\Pi_f(p) y, \Pi_s(p) y)` is injective for
  $`p` near $`p_0`, the zeros of $`S` near $`(p_0, x(p_0))` are the points $`(p, x(p))` at the zeros
  of the reduced section
  ({forward}`TauCeti.eventually_apply_eq_zero_iff_of_eventually_injective_prod`);
* *nondegeneracy*: at a zero of $`S` the shifts vanish, so $`DS` is invertible exactly when the
  derivative of the reduced section is
  ({forward}`HasFDerivAt.isInvertible_iff_isInvertible_fderiv_of_eventually_apply_apply_eq`).

These are proved from the fixed-projection results applied to the split map
$`v \mapsto (\Pi_f(v_1)(S(v)), \Pi_s(v_1)(S(v))) : P \times E \to Y \times W`, with the fixed
projections {name (full := ContinuousLinearMap.fst)}`fst` and
{name (full := ContinuousLinearMap.snd)}`snd`: its derivative at $`(p_0, x(p_0))` has the blocks
$`A`, $`C` and the shifted $`B`, $`D`.

This is the situation of a gluing construction. The fast variables are the infinite-dimensional
corrections, solved for by a contraction whose solution is the fast graph, and the slow parameters
are finitely many moduli. The reduced section then carries the remaining finite-dimensional
obstruction equation, whose zeros are counted. The nondegeneracy of its zeros is read off from its
derivative, the Schur complement of the linearized operator, without solving the fast equation
again. The linear algebra, with the fast block inverted and the Schur complement as slow block, is
{module}`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SchurComplement`; the normal form of a
map at a point where its derivative is Fredholm, with splittings by its kernel and range, is
{name (scope := "TauCeti.Analysis.Fredholm.NormalForm.Basic")}`ContinuousLinearMap.FredholmPackage.normalFormOpenPartialHomeomorph`.

## References

* S. N. Chow and J. K. Hale, _Methods of Bifurcation Theory_, Springer, 1982, Chapter 2.
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

/-! ### The reduction of the zeros -/

section Reduction

variable {R P E F Y W : Type*} [Semiring R] [TopologicalSpace P] [TopologicalSpace E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module R Y]
  [TopologicalSpace W] [AddCommMonoid W] [Module R W]
  {S : P × E → F} {x : P → E}

namespace TauCeti

/-- *The Lyapunov–Schmidt reduction of the zeros, with moving projections.* Let $`\Pi_f p` and
$`\Pi_s p` be projections depending on the slow parameter $`p`, and let $`x : P \to E` describe the
solutions of the fast equation $`\Pi_f(p) S (p, y) = 0` near a point {lean}`u`: near {lean}`u`,
$`\Pi_f(v_1) S(v) = 0` exactly when $`x(v_1) = v_2`. If $`y \mapsto (\Pi_f(p) y, \Pi_s(p) y)` is
injective for the parameters $`p` near {lean}`u`, then near {lean}`u` the zeros of {lean}`S` are
exactly the points $`(p, x(p))` at which the reduced section $`p \mapsto \Pi_s(p) S(p, x(p))`
vanishes. -/
theorem eventually_apply_eq_zero_iff_of_eventually_injective_prod {πf : P → F →L[R] Y}
    {πs : P → F →L[R] W} {u : P × E}
    (hΘ : ∀ᶠ v in 𝓝 u, Function.Injective ((πf v.1).prod (πs v.1)))
    (hx : ∀ᶠ v in 𝓝 u, πf v.1 (S v) = 0 ↔ x v.1 = v.2) :
    ∀ᶠ v in 𝓝 u, S v = 0 ↔ x v.1 = v.2 ∧ πs v.1 (S (v.1, x v.1)) = 0 := by
  filter_upwards [hΘ, hx] with v hΘv hv
  have hS : S v = 0 ↔ πf v.1 (S v) = 0 ∧ πs v.1 (S v) = 0 := by
    rw [← hΘv.eq_iff' (map_zero _)]
    simp
  constructor
  · intro h0
    have hxv := hv.1 (hS.1 h0).1
    rw [hxv]
    exact ⟨rfl, (hS.1 h0).2⟩
  · rintro ⟨hxv, h0⟩
    rw [hxv] at h0
    exact hS.2 ⟨hv.2 hxv, h0⟩

/-- *The Lyapunov–Schmidt reduction of the zeros.* Let $`x : P \to E` describe the solutions of the
fast equation $`\Pi_f S v = 0` near a point {lean}`u`: near {lean}`u`, $`\Pi_f S v = 0` exactly when
$`x(v_1) = v_2`. If $`y \mapsto (\Pi_f y, \Pi_s y)` is injective, then near {lean}`u` the zeros of
{lean}`S` are exactly the points $`(p, x(p))` at which the reduced section
$`p \mapsto \Pi_s S(p, x(p))` vanishes. -/
theorem eventually_apply_eq_zero_iff_of_injective_prod {πf : F →L[R] Y} {πs : F →L[R] W}
    {u : P × E} (hΘ : Function.Injective (πf.prod πs))
    (hx : ∀ᶠ v in 𝓝 u, πf (S v) = 0 ↔ x v.1 = v.2) :
    ∀ᶠ v in 𝓝 u, S v = 0 ↔ x v.1 = v.2 ∧ πs (S (v.1, x v.1)) = 0 :=
  eventually_apply_eq_zero_iff_of_eventually_injective_prod (πf := fun _ ↦ πf)
    (πs := fun _ ↦ πs) (.of_forall fun _ ↦ hΘ) hx

end TauCeti

end Reduction

/-! ### The fast graph and the reduced section -/

section Calculus

variable {𝕜 P E F Y W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {S : P × E → F} {S' : P × E →L[𝕜] F} {πf : F →L[𝕜] Y} {πs : F →L[𝕜] W} {A : E ≃L[𝕜] Y}
  {x : P → E} {x' : P →L[𝕜] E} {p₀ : P}

/-- *The derivative of a fast graph.* Let $`S : P \times E \to F` have derivative {lean}`S'` at
{lean}`(p₀, x p₀)`, with invertible fast block $`\Pi_f \circ S' \circ \operatorname{inr} = A`. If
{lean}`x` solves the fast equation $`\Pi_f S(p, x(p)) = \Pi_f S(p_0, x(p_0))` for $`p` near
{lean}`p₀` and has derivative {lean}`x'` at {lean}`p₀`, then
$`x' = -A^{-1} \circ \Pi_f \circ S' \circ \operatorname{inl}`. -/
theorem HasFDerivAt.eq_neg_comp_of_eventually_apply_eq (hS : HasFDerivAt S S' (p₀, x p₀))
    (hx : HasFDerivAt x x' p₀) (hA : πf ∘L S' ∘L inr 𝕜 P E = A)
    (h : ∀ᶠ p in 𝓝 p₀, πf (S (p, x p)) = πf (S (p₀, x p₀))) :
    x' = -((A.symm : Y →L[𝕜] E) ∘L πf ∘L S' ∘L inl 𝕜 P E) := by
  have h0 : (πf ∘L S') ∘L (ContinuousLinearMap.id 𝕜 P).prod x' = 0 :=
    ((πf.hasFDerivAt.comp _ hS).comp_graph hx).unique
      ((hasFDerivAt_const _ p₀).congr_of_eventuallyEq h)
  ext v
  have hv : πf (S' (v, x' v)) = 0 := by simpa using congr($h0 v)
  have hsplit : S' (v, x' v) = S' (v, 0) + S' (0, x' v) := by rw [← map_add]; simp
  have hAv : πf (S' (0, x' v)) = A (x' v) := by simpa using congr($hA (x' v))
  rw [hsplit, map_add, hAv] at hv
  have hx'v : x' v = -A.symm (πf (S' (v, 0))) := by
    simpa [eq_neg_iff_add_eq_zero, add_comm] using congr(A.symm $hv)
  rw [hx'v]
  simp

/-- The derivative $`D - C A^{-1} B` of the reduced section, applied to $`v`, is
$`\Pi_s S' (v, x' v)`, for the derivative $`x' = -A^{-1} B` of the fast graph. -/
private theorem comp_comp_prod_eq_schurComplement (hS : HasFDerivAt S S' (p₀, x p₀))
    (hx : HasFDerivAt x x' p₀) (hA : πf ∘L S' ∘L inr 𝕜 P E = A)
    (h : ∀ᶠ p in 𝓝 p₀, πf (S (p, x p)) = πf (S (p₀, x p₀))) :
    (πs ∘L S') ∘L (ContinuousLinearMap.id 𝕜 P).prod x' =
      A.schurComplement (πf ∘L S' ∘L inl 𝕜 P E) (πs ∘L S' ∘L inr 𝕜 P E)
        (πs ∘L S' ∘L inl 𝕜 P E) := by
  rw [hS.eq_neg_comp_of_eventually_apply_eq hx hA h]
  ext v
  have hsplit (y : E) : (v, -y) = (v, 0) - (0, y) := by simp
  simp only [comp_apply, ContinuousLinearMap.prod_apply, id_apply, neg_apply,
    ContinuousLinearEquiv.schurComplement_apply, inl_apply, inr_apply]
  rw [hsplit, map_sub, map_sub, ContinuousLinearEquiv.coe_coe]

/-- *The derivative of a reduced section is a Schur complement.* Let $`S : P \times E \to F` have
derivative {lean}`S'` at {lean}`(p₀, x p₀)`, with invertible fast block
$`A = \Pi_f \circ S' \circ \operatorname{inr}`. If {lean}`x` solves the fast equation
$`\Pi_f S(p, x(p)) = \Pi_f S(p_0, x(p_0))` for $`p` near {lean}`p₀` and is differentiable at
{lean}`p₀`, then the reduced section $`p \mapsto \Pi_s S(p, x(p))` has at {lean}`p₀` the derivative
$`D - C A^{-1} B`, with $`B = \Pi_f \circ S' \circ \operatorname{inl}`,
$`C = \Pi_s \circ S' \circ \operatorname{inr}` and $`D = \Pi_s \circ S' \circ \operatorname{inl}`.
-/
theorem HasFDerivAt.hasFDerivAt_schurComplement_of_eventually_apply_eq
    (hS : HasFDerivAt S S' (p₀, x p₀)) (hx : DifferentiableAt 𝕜 x p₀)
    (hA : πf ∘L S' ∘L inr 𝕜 P E = A)
    (h : ∀ᶠ p in 𝓝 p₀, πf (S (p, x p)) = πf (S (p₀, x p₀))) :
    HasFDerivAt (fun p ↦ πs (S (p, x p)))
      (A.schurComplement (πf ∘L S' ∘L inl 𝕜 P E) (πs ∘L S' ∘L inr 𝕜 P E)
        (πs ∘L S' ∘L inl 𝕜 P E)) p₀ := by
  rw [← comp_comp_prod_eq_schurComplement hS hx.hasFDerivAt hA h]
  exact (πs.hasFDerivAt.comp _ hS).comp_graph hx.hasFDerivAt

/-- *The strict derivative of a reduced section is a Schur complement.* If $`S : P \times E \to F`
has strict derivative {lean}`S'` at {lean}`(p₀, x p₀)`, with invertible fast block
$`A = \Pi_f \circ S' \circ \operatorname{inr}`, and the fast graph {lean}`x`, solving
$`\Pi_f S(p, x(p)) = \Pi_f S(p_0, x(p_0))` for $`p` near {lean}`p₀`, has a strict derivative at
{lean}`p₀`, then the reduced section $`p \mapsto \Pi_s S(p, x(p))` has at {lean}`p₀` the strict
derivative $`D - C A^{-1} B`, with $`B = \Pi_f \circ S' \circ \operatorname{inl}`,
$`C = \Pi_s \circ S' \circ \operatorname{inr}` and $`D = \Pi_s \circ S' \circ \operatorname{inl}`.
-/
theorem HasStrictFDerivAt.hasStrictFDerivAt_schurComplement_of_eventually_apply_eq
    (hS : HasStrictFDerivAt S S' (p₀, x p₀)) (hx : HasStrictFDerivAt x x' p₀)
    (hA : πf ∘L S' ∘L inr 𝕜 P E = A)
    (h : ∀ᶠ p in 𝓝 p₀, πf (S (p, x p)) = πf (S (p₀, x p₀))) :
    HasStrictFDerivAt (fun p ↦ πs (S (p, x p)))
      (A.schurComplement (πf ∘L S' ∘L inl 𝕜 P E) (πs ∘L S' ∘L inr 𝕜 P E)
        (πs ∘L S' ∘L inl 𝕜 P E)) p₀ := by
  rw [← comp_comp_prod_eq_schurComplement hS.hasFDerivAt hx.hasFDerivAt hA h]
  exact (πs.hasStrictFDerivAt.comp _ hS).comp p₀ (hasStrictFDerivAt_id p₀ |>.prodMk hx)

/-- At a point {lean}`(p₀, x p₀)` on a fast graph {lean}`x` differentiable at {lean}`p₀`, with
invertible fast block $`\Pi_f \circ S' \circ \operatorname{inr} = A` and an invertible splitting
$`y \mapsto (\Pi_f y, \Pi_s y)`, the derivative {lean}`S'` of $`S : P \times E \to F` is invertible
exactly when the derivative of the reduced section $`p \mapsto \Pi_s S(p, x(p))` is. -/
theorem HasFDerivAt.isInvertible_iff_isInvertible_fderiv_of_eventually_apply_eq
    (hS : HasFDerivAt S S' (p₀, x p₀)) (hx : DifferentiableAt 𝕜 x p₀)
    (hA : πf ∘L S' ∘L inr 𝕜 P E = A) (hΘ : (πf.prod πs).IsInvertible)
    (h : ∀ᶠ p in 𝓝 p₀, πf (S (p, x p)) = πf (S (p₀, x p₀))) :
    S'.IsInvertible ↔ (fderiv 𝕜 (fun p ↦ πs (S (p, x p))) p₀).IsInvertible := by
  rw [(hS.hasFDerivAt_schurComplement_of_eventually_apply_eq hx hA h).fderiv,
    isInvertible_iff_isInvertible_schurComplement hA hΘ]

variable [CompleteSpace P] [CompleteSpace E] [CompleteSpace Y]

/-- *Existence of the fast graph.* Let {lean}`P`, {lean}`E` and {lean}`Y` be complete, and let
$`S : P \times E \to F` have strict derivative {lean}`S'` at $`(p_0, x_0)`, with invertible fast
block $`A = \Pi_f \circ S' \circ \operatorname{inr}`. Then there is a fast graph $`x : P \to E`
through {lean}`x₀`: near $`(p_0, x_0)`, $`\Pi_f S (p, y) = \Pi_f S (p_0, x_0)` exactly when
$`y = x(p)`. It has strict derivative $`-A^{-1} \circ \Pi_f \circ S' \circ \operatorname{inl}` at
{lean}`p₀`, and the reduced section $`p \mapsto \Pi_s S(p, x(p))` has strict derivative
$`D - C A^{-1} B` at {lean}`p₀`, with $`B = \Pi_f \circ S' \circ \operatorname{inl}`,
$`C = \Pi_s \circ S' \circ \operatorname{inr}` and $`D = \Pi_s \circ S' \circ \operatorname{inl}`.
-/
theorem HasStrictFDerivAt.exists_hasStrictFDerivAt_schurComplement {x₀ : E}
    (hS : HasStrictFDerivAt S S' (p₀, x₀)) (hA : πf ∘L S' ∘L inr 𝕜 P E = A) :
    ∃ x : P → E, x p₀ = x₀ ∧
      (∀ᶠ v in 𝓝 (p₀, x₀), πf (S v) = πf (S (p₀, x₀)) ↔ x v.1 = v.2) ∧
      HasStrictFDerivAt x (-((A.symm : Y →L[𝕜] E) ∘L πf ∘L S' ∘L inl 𝕜 P E)) p₀ ∧
      HasStrictFDerivAt (fun p ↦ πs (S (p, x p)))
        (A.schurComplement (πf ∘L S' ∘L inl 𝕜 P E) (πs ∘L S' ∘L inr 𝕜 P E)
          (πs ∘L S' ∘L inl 𝕜 P E)) p₀ := by
  have hf : HasStrictFDerivAt (fun v ↦ πf (S v)) (πf ∘L S') (p₀, x₀) :=
    πf.hasStrictFDerivAt.comp (p₀, x₀) hS
  have hA' : πf ∘L S' ∘L inr 𝕜 P E = (πf ∘L S') ∘L inr 𝕜 P E := (comp_assoc _ _ _).symm
  have hinv : ((πf ∘L S') ∘L inr 𝕜 P E).IsInvertible := by
    rw [← hA', hA]
    exact isInvertible_equiv
  set x := hf.implicitFunctionOfProdDomain hinv
  have hiff := hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hx₀ : x p₀ = x₀ := (hiff.self_of_nhds).1 rfl
  have hx : HasStrictFDerivAt x (-((A.symm : Y →L[𝕜] E) ∘L πf ∘L S' ∘L inl 𝕜 P E)) p₀ := by
    have := hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
    rwa [← hA', hA, inverse_equiv, comp_assoc] at this
  have hlevel : ∀ᶠ p in 𝓝 p₀, πf (S (p, x p)) = πf (S (p₀, x p₀)) := by
    rw [hx₀]
    exact hf.eventually_apply_implicitFunctionOfProdDomain hinv
  rw [← hx₀] at hS
  exact ⟨x, hx₀, hiff, hx, hS.hasStrictFDerivAt_schurComplement_of_eventually_apply_eq hx hA hlevel⟩

end Calculus

/-! ### Moving projections -/

section MovingProjections

variable {𝕜 P E F Y W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {S : P × E → F} {S' : P × E →L[𝕜] F} {πf : P → F →L[𝕜] Y} {πf' : P →L[𝕜] F →L[𝕜] Y}
  {πs : P → F →L[𝕜] W} {πs' : P →L[𝕜] F →L[𝕜] W} {A : E ≃L[𝕜] Y}
  {x : P → E} {x' : P →L[𝕜] E} {p₀ : P}

/-- The four blocks of the derivative of the split map
$`v \mapsto (\Pi_f(v_1)(S(v)), \Pi_s(v_1)(S(v)))`, read through the fixed projections {name}`fst`
and {name}`snd`: the projections' derivatives enter only the blocks of the slow variables, applied
to the value {lean}`S u`. -/
private theorem blocks_prod (u : P × E) :
    fst 𝕜 Y W ∘L (πf u.1 ∘L S' + πf'.flip (S u) ∘L fst 𝕜 P E).prod
        (πs u.1 ∘L S' + πs'.flip (S u) ∘L fst 𝕜 P E) ∘L inr 𝕜 P E = πf u.1 ∘L S' ∘L inr 𝕜 P E ∧
    fst 𝕜 Y W ∘L (πf u.1 ∘L S' + πf'.flip (S u) ∘L fst 𝕜 P E).prod
        (πs u.1 ∘L S' + πs'.flip (S u) ∘L fst 𝕜 P E) ∘L inl 𝕜 P E =
      πf u.1 ∘L S' ∘L inl 𝕜 P E + πf'.flip (S u) ∧
    snd 𝕜 Y W ∘L (πf u.1 ∘L S' + πf'.flip (S u) ∘L fst 𝕜 P E).prod
        (πs u.1 ∘L S' + πs'.flip (S u) ∘L fst 𝕜 P E) ∘L inr 𝕜 P E = πs u.1 ∘L S' ∘L inr 𝕜 P E ∧
    snd 𝕜 Y W ∘L (πf u.1 ∘L S' + πf'.flip (S u) ∘L fst 𝕜 P E).prod
        (πs u.1 ∘L S' + πs'.flip (S u) ∘L fst 𝕜 P E) ∘L inl 𝕜 P E =
      πs u.1 ∘L S' ∘L inl 𝕜 P E + πs'.flip (S u) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- *The derivative of a fast graph, with a moving fast projection.* Let $`S : P \times E \to F`
have derivative {lean}`S'` at {lean}`(p₀, x p₀)`, let the fast projection $`\Pi_f` depend on the
slow parameter with derivative $`\Pi_f'` at {lean}`p₀`, and let the fast block
$`\Pi_f(p_0) \circ S' \circ \operatorname{inr} = A` be invertible. If {lean}`x` solves the fast
equation $`\Pi_f(p) S(p, x(p)) = \Pi_f(p_0) S(p_0, x(p_0))` for $`p` near {lean}`p₀` and has
derivative {lean}`x'` at {lean}`p₀`, then
$`x' = -A^{-1} \circ (\Pi_f(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_f'(v) S(p_0, x(p_0))))`.
The second term vanishes at a zero of {lean}`S`. -/
theorem HasFDerivAt.eq_neg_comp_add_flip_of_eventually_apply_apply_eq
    (hS : HasFDerivAt S S' (p₀, x p₀)) (hπf : HasFDerivAt πf πf' p₀)
    (hx : HasFDerivAt x x' p₀) (hA : πf p₀ ∘L S' ∘L inr 𝕜 P E = A)
    (h : ∀ᶠ p in 𝓝 p₀, πf p (S (p, x p)) = πf p₀ (S (p₀, x p₀))) :
    x' = -((A.symm : Y →L[𝕜] E) ∘L
      (πf p₀ ∘L S' ∘L inl 𝕜 P E + πf'.flip (S (p₀, x p₀)))) := by
  -- Apply the fixed-projection result to `v ↦ (Π_f(v.1) (S v), Π_f(v.1) (S v))`, split by `fst`;
  -- its second component is never used.
  obtain ⟨hAr, hB, -, -⟩ := blocks_prod (πf := πf) (πf' := πf') (πs := πf) (πs' := πf') (S := S)
    (S' := S') (p₀, x p₀)
  rw [← hB]
  exact ((hπf.clm_comp_fst_apply hS).prodMk (hπf.clm_comp_fst_apply hS))
    |>.eq_neg_comp_of_eventually_apply_eq (πf := fst 𝕜 Y Y) hx (hAr.trans hA) (by simpa using h)

/-- *The derivative of a reduced section with moving projections.* Let $`S : P \times E \to F` have
derivative {lean}`S'` at {lean}`(p₀, x p₀)`, let the projections $`\Pi_f` and $`\Pi_s` depend on the
slow parameter with derivatives $`\Pi_f'` and $`\Pi_s'` at {lean}`p₀`, and let the fast block
$`A = \Pi_f(p_0) \circ S' \circ \operatorname{inr}` be invertible. If {lean}`x` solves the fast
equation $`\Pi_f(p) S(p, x(p)) = \Pi_f(p_0) S(p_0, x(p_0))` for $`p` near {lean}`p₀` and is
differentiable at {lean}`p₀`, then the reduced section $`p \mapsto \Pi_s(p) S(p, x(p))` has at
{lean}`p₀` the derivative $`D - C A^{-1} B`, the Schur complement of the blocks
$`B = \Pi_f(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_f'(v) S_0)`,
$`C = \Pi_s(p_0) \circ S' \circ \operatorname{inr}` and
$`D = \Pi_s(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_s'(v) S_0)`, with
$`S_0 = S(p_0, x(p_0))`.
-/
theorem HasFDerivAt.hasFDerivAt_schurComplement_add_flip_of_eventually_apply_apply_eq
    (hS : HasFDerivAt S S' (p₀, x p₀)) (hπf : HasFDerivAt πf πf' p₀)
    (hπs : HasFDerivAt πs πs' p₀) (hx : DifferentiableAt 𝕜 x p₀)
    (hA : πf p₀ ∘L S' ∘L inr 𝕜 P E = A)
    (h : ∀ᶠ p in 𝓝 p₀, πf p (S (p, x p)) = πf p₀ (S (p₀, x p₀))) :
    HasFDerivAt (fun p ↦ πs p (S (p, x p)))
      (A.schurComplement (πf p₀ ∘L S' ∘L inl 𝕜 P E + πf'.flip (S (p₀, x p₀)))
        (πs p₀ ∘L S' ∘L inr 𝕜 P E) (πs p₀ ∘L S' ∘L inl 𝕜 P E + πs'.flip (S (p₀, x p₀)))) p₀ := by
  -- Apply the fixed-projection result to `v ↦ (Π_f(v.1) (S v), Π_s(v.1) (S v))`, split by `fst`
  -- and `snd`.
  obtain ⟨hAr, hB, hC, hD⟩ := blocks_prod (πf := πf) (πf' := πf') (πs := πs) (πs' := πs') (S := S)
    (S' := S') (p₀, x p₀)
  have hR := ((hπf.clm_comp_fst_apply hS).prodMk (hπs.clm_comp_fst_apply hS))
    |>.hasFDerivAt_schurComplement_of_eventually_apply_eq (πf := fst 𝕜 Y W) (πs := snd 𝕜 Y W) hx
      (hAr.trans hA) (by simpa using h)
  rw [hB, hC, hD] at hR
  simpa only [coe_snd'] using hR

/-- *The strict derivative of a reduced section with moving projections.* If $`S : P \times E \to F`
has strict derivative {lean}`S'` at {lean}`(p₀, x p₀)`, the projections $`\Pi_f` and $`\Pi_s` depend
on the slow parameter with derivative $`\Pi_f'` and strict derivative $`\Pi_s'` at {lean}`p₀`, the
fast block $`A = \Pi_f(p_0) \circ S' \circ \operatorname{inr}` is invertible, and the fast graph
{lean}`x`, solving $`\Pi_f(p) S(p, x(p)) = \Pi_f(p_0) S(p_0, x(p_0))` for $`p` near {lean}`p₀`, has
a strict derivative at {lean}`p₀`, then the reduced section $`p \mapsto \Pi_s(p) S(p, x(p))` has at
{lean}`p₀` the strict derivative $`D - C A^{-1} B`, with
$`B = \Pi_f(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_f'(v) S_0)`,
$`C = \Pi_s(p_0) \circ S' \circ \operatorname{inr}` and
$`D = \Pi_s(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_s'(v) S_0)`, where
$`S_0 = S(p_0, x(p_0))`. -/
theorem HasStrictFDerivAt.hasStrictFDerivAt_schurComplement_add_flip_of_eventually_apply_apply_eq
    (hS : HasStrictFDerivAt S S' (p₀, x p₀)) (hπf : HasFDerivAt πf πf' p₀)
    (hπs : HasStrictFDerivAt πs πs' p₀) (hx : HasStrictFDerivAt x x' p₀)
    (hA : πf p₀ ∘L S' ∘L inr 𝕜 P E = A)
    (h : ∀ᶠ p in 𝓝 p₀, πf p (S (p, x p)) = πf p₀ (S (p₀, x p₀))) :
    HasStrictFDerivAt (fun p ↦ πs p (S (p, x p)))
      (A.schurComplement (πf p₀ ∘L S' ∘L inl 𝕜 P E + πf'.flip (S (p₀, x p₀)))
        (πs p₀ ∘L S' ∘L inr 𝕜 P E) (πs p₀ ∘L S' ∘L inl 𝕜 P E + πs'.flip (S (p₀, x p₀)))) p₀ := by
  -- Compute the derivative through the split map `v ↦ (Π_f(v.1) (S v), Π_s(v.1) (S v))`, split
  -- by `fst` and `snd`, which needs only an ordinary derivative of `Π_f`.
  obtain ⟨hAr, hB, hC, hD⟩ := blocks_prod (πf := πf) (πf' := πf') (πs := πs) (πs' := πs') (S := S)
    (S' := S') (p₀, x p₀)
  have hR := comp_comp_prod_eq_schurComplement (πf := fst 𝕜 Y W) (πs := snd 𝕜 Y W)
    ((hπf.clm_comp_fst_apply hS.hasFDerivAt).prodMk (hπs.hasFDerivAt.clm_comp_fst_apply
      hS.hasFDerivAt)) hx.hasFDerivAt (hAr.trans hA) (by simpa using h)
  rw [hB, hC, hD, snd_comp_prod] at hR
  rw [← hR]
  exact (hπs.clm_comp_fst_apply hS).comp p₀ ((hasStrictFDerivAt_id p₀).prodMk hx)

/-- At a zero {lean}`(p₀, x p₀)` of {lean}`S` on a fast graph {lean}`x` differentiable at
{lean}`p₀`, with moving projections $`\Pi_f`, $`\Pi_s` differentiable at {lean}`p₀`, invertible fast
block $`\Pi_f(p_0) \circ S' \circ \operatorname{inr} = A` and an invertible splitting
$`y \mapsto (\Pi_f(p_0) y, \Pi_s(p_0) y)`, the derivative {lean}`S'` of $`S : P \times E \to F` is
invertible exactly when the derivative of the reduced section $`p \mapsto \Pi_s(p) S(p, x(p))` is:
at a zero of {lean}`S` the derivatives of the projections do not contribute. -/
theorem HasFDerivAt.isInvertible_iff_isInvertible_fderiv_of_eventually_apply_apply_eq
    (hS : HasFDerivAt S S' (p₀, x p₀)) (hπf : HasFDerivAt πf πf' p₀)
    (hπs : HasFDerivAt πs πs' p₀) (hx : DifferentiableAt 𝕜 x p₀)
    (hA : πf p₀ ∘L S' ∘L inr 𝕜 P E = A) (hΘ : ((πf p₀).prod (πs p₀)).IsInvertible)
    (h0 : S (p₀, x p₀) = 0)
    (h : ∀ᶠ p in 𝓝 p₀, πf p (S (p, x p)) = πf p₀ (S (p₀, x p₀))) :
    S'.IsInvertible ↔ (fderiv 𝕜 (fun p ↦ πs p (S (p, x p))) p₀).IsInvertible := by
  rw [(hS.hasFDerivAt_schurComplement_add_flip_of_eventually_apply_apply_eq hπf hπs hx hA h).fderiv,
    h0, map_zero, map_zero, add_zero, add_zero, isInvertible_iff_isInvertible_schurComplement hA hΘ]

variable [CompleteSpace P] [CompleteSpace E] [CompleteSpace Y]

/-- *Existence of the fast graph, with moving projections.* Let {lean}`P`, {lean}`E` and {lean}`Y`
be complete, let $`S : P \times E \to F` have strict derivative {lean}`S'` at $`(p_0, x_0)`, let the
projections $`\Pi_f` and $`\Pi_s` depend on the slow parameter with strict derivatives $`\Pi_f'` and
$`\Pi_s'` at {lean}`p₀`, and let the fast block $`A = \Pi_f(p_0) \circ S' \circ \operatorname{inr}`
be invertible. Then there is a fast graph $`x : P \to E` through {lean}`x₀`: near $`(p_0, x_0)`,
$`\Pi_f(p) S (p, y) = \Pi_f(p_0) S (p_0, x_0)` exactly when $`y = x(p)`. It has strict derivative
$`-A^{-1} \circ B` at {lean}`p₀`, and the reduced section $`p \mapsto \Pi_s(p) S(p, x(p))` has
strict derivative $`D - C A^{-1} B` at {lean}`p₀`, with
$`B = \Pi_f(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_f'(v) S(p_0, x_0))`,
$`C = \Pi_s(p_0) \circ S' \circ \operatorname{inr}` and
$`D = \Pi_s(p_0) \circ S' \circ \operatorname{inl} + (v \mapsto \Pi_s'(v) S(p_0, x_0))`. -/
theorem HasStrictFDerivAt.exists_hasStrictFDerivAt_schurComplement_add_flip {x₀ : E}
    (hS : HasStrictFDerivAt S S' (p₀, x₀)) (hπf : HasStrictFDerivAt πf πf' p₀)
    (hπs : HasStrictFDerivAt πs πs' p₀) (hA : πf p₀ ∘L S' ∘L inr 𝕜 P E = A) :
    ∃ x : P → E, x p₀ = x₀ ∧
      (∀ᶠ v in 𝓝 (p₀, x₀), πf v.1 (S v) = πf p₀ (S (p₀, x₀)) ↔ x v.1 = v.2) ∧
      HasStrictFDerivAt x
        (-((A.symm : Y →L[𝕜] E) ∘L (πf p₀ ∘L S' ∘L inl 𝕜 P E + πf'.flip (S (p₀, x₀))))) p₀ ∧
      HasStrictFDerivAt (fun p ↦ πs p (S (p, x p)))
        (A.schurComplement (πf p₀ ∘L S' ∘L inl 𝕜 P E + πf'.flip (S (p₀, x₀)))
          (πs p₀ ∘L S' ∘L inr 𝕜 P E) (πs p₀ ∘L S' ∘L inl 𝕜 P E + πs'.flip (S (p₀, x₀)))) p₀ := by
  -- Apply the fixed-projection result to `v ↦ (Π_f(v.1) (S v), Π_s(v.1) (S v))`, split by `fst`
  -- and `snd`.
  obtain ⟨hAr, hB, hC, hD⟩ := blocks_prod (πf := πf) (πf' := πf') (πs := πs) (πs' := πs') (S := S)
    (S' := S') (p₀, x₀)
  obtain ⟨x, hx₀, hiff, hx, hR⟩ :=
    ((hπf.clm_comp_fst_apply hS).prodMk (hπs.clm_comp_fst_apply hS))
      |>.exists_hasStrictFDerivAt_schurComplement (πf := fst 𝕜 Y W) (πs := snd 𝕜 Y W)
        (hAr.trans hA)
  rw [hB] at hx
  rw [hB, hC, hD] at hR
  exact ⟨x, hx₀, by simpa only [coe_fst'] using hiff, hx, by simpa only [coe_snd'] using hR⟩

end MovingProjections
