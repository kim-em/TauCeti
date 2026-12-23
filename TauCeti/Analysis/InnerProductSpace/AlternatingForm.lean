/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# Alternating forms on a real inner product space

The fibres of the bundle of differential $`k`-forms are the continuous alternating maps
$`V^k \to \mathbb{R}` on a tangent space $`V`. On a finite-dimensional real inner product space they
are identified with the exterior power $`\bigwedge^k V`: an element $`x` gives the form
$`v \mapsto \langle x, v_1 \land \cdots \land v_k\rangle`. This is
{forward}`TauCeti.alternatingFormEquiv`. On a wedge of vectors it is the wedge of the covectors
$`\langle u_j, \cdot\rangle` in the determinant normalization,
$`(u_1 \land \cdots \land u_k)(v_1, \ldots, v_k) = \det \langle u_j, v_i\rangle`.

The identification carries the exterior product to the wedge product of forms,
{name}`ContinuousAlternatingMap.wedge`, normalized by $`1 / (k!\, l!)` as in Lee's *Introduction to
Smooth Manifolds*. It carries the contraction by $`\langle u, \cdot\rangle` to the interior product
{name}`ContinuousAlternatingMap.curryLeft` by $`u`. Transporting the inner product of
$`\bigwedge^k V`, given on wedges by Gram determinants, defines the pointwise inner product of
$`k`-forms, {forward}`TauCeti.alternatingFormInner`. For an orthonormal basis $`(e_i)` it is
$`\langle\alpha, \beta\rangle = \sum_{i_1 < \cdots < i_k} \alpha(e_{i_1}, \ldots, e_{i_k}) \beta(e_{i_1}, \ldots, e_{i_k})`,
so the increasing wedges of the dual coframe are orthonormal. For an arbitrary basis $`b`, with dual
basis $`b^*` for the inner product, a form is represented by
$`\sum \alpha(b_{i_1}, \ldots, b_{i_k})\, b^*_{i_1} \land \cdots \land b^*_{i_k}`
({forward}`Module.Basis.alternatingFormEquiv_symm_eq_sum`).

## Main definitions

* {forward}`TauCeti.alternatingFormEquiv`: the $`\mathbb{R}`-linear equivalence between
  $`\bigwedge^k V` and the continuous alternating $`k`-forms on $`V`.
* {forward}`TauCeti.alternatingFormInner`: the Gram inner product of alternating $`k`-forms.
* {forward}`TauCeti.wedgeCovector`: exterior multiplication
  $`\alpha \mapsto \langle u, \cdot\rangle \land \alpha` of forms by a covector.
* {forward}`TauCeti.wedgeCovectorₗ`: the same exterior multiplication as a linear map of the
  covector $`u \mapsto \varepsilon_u`.

## Main results

* {forward}`TauCeti.alternatingFormEquiv_wedge`: the identification carries $`x \land y` to the
  wedge of forms.
* {forward}`TauCeti.alternatingFormEquiv_koszulDifferential`: it carries the contraction by
  $`\langle u, \cdot\rangle` to the interior product by $`u`.
* {forward}`TauCeti.ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti`: the covector
  $`\langle u, \cdot\rangle` is the form of $`u`.
* {forward}`TauCeti.alternatingFormEquiv_wedgeLeft_apply`: it carries exterior multiplication by
  $`u` to the wedge with the covector $`\langle u, \cdot\rangle`.
* {forward}`TauCeti.ofSubsingleton_innerSL_wedge_apply`: the wedge with the covector
  $`\langle u, \cdot\rangle` is the exterior multiplication {forward}`TauCeti.wedgeCovector` by
  $`u`, up to the order of the degrees $`1 + k` and $`k + 1`.
* {forward}`TauCeti.curryLeftFlipL_wedgeCovector_add`: the anticommutation relation
  $`\iota_u(\langle w, \cdot\rangle \land \alpha) + \langle w, \cdot\rangle \land \iota_u \alpha = \langle u, w\rangle \alpha`
  of the interior product and exterior multiplication, with its degree-zero and top-degree forms
  {forward}`TauCeti.curryLeftFlipL_wedgeCovector_zero` and
  {forward}`TauCeti.wedgeCovector_curryLeftFlipL_of_eq_finrank`.
* {forward}`TauCeti.sum_wedgeCovector_curryLeft_sub_sum_curryLeft_wedgeCovector`: for a symmetric
  $`A`,
  $`\sum_i (\varepsilon_{e_i} \iota_{A e_i} - \iota_{e_i} \varepsilon_{A e_i}) = \sum_{i,j} \langle A e_i, e_j\rangle [\varepsilon_{e_i}, \iota_{e_j}]`
  in an orthonormal frame.
* {forward}`TauCeti.wedgeCovector_zero_apply`, {forward}`TauCeti.wedgeCovector_one_apply`: exterior
  multiplication by $`\langle u, \cdot\rangle` evaluated on functions and on one-forms.
* {forward}`TauCeti.wedgeCovector_apply_eq_sum`: exterior multiplication by
  $`\langle u, \cdot\rangle` evaluated on vectors in every degree, as an alternating sum.
* {forward}`TauCeti.alternatingFormEquiv_symm_alternatizeUncurryFin`: the alternation of a linear
  map to $`k`-forms is $`\sum_i e^i \land f(e_i)` in an orthonormal frame.
* {forward}`TauCeti.alternatingFormEquiv_ιMulti_twoVectorContraction`: on two-forms, the interior
  product by $`u` is the covector of the contraction $`u \lrcorner x`.
* {forward}`ContinuousLinearMap.eq_compContinuousLinearMap_alternatingFormEquiv`: a two-form
  represented through a linear map $`e` by a two-vector $`a` is the pullback along $`e` of the form
  of $`a`.
* {forward}`LinearIsometry.alternatingFormEquiv_map`: musical identification commutes with
  isometries.
* {forward}`ContinuousAlternatingMap.abs_alternatingFormInner_le_sqrt_mul_sqrt`: the Cauchy–Schwarz
  inequality
  $`|\langle\alpha, \beta\rangle| \le \sqrt{\langle}\alpha, \alpha\rangle \sqrt{\langle}\beta, \beta\rangle`
  for the inner product of forms.
* {forward}`TauCeti.alternatingFormInner_eq_sum`: the inner product of forms in an orthonormal
  basis.
* {forward}`TauCeti.alternatingFormInner_alternatizeUncurryFin`: alternation is adjoint to the
  interior product,
  $`\langle \operatorname{Alt} f, \beta\rangle = \sum_i \langle f(e_i), \iota_{e_i} \beta\rangle`.
* {forward}`ContinuousAlternatingMap.sum_apply_vecCons_eq_zero_of_symm`: the trace
  $`\sum_i \alpha(A e_i, e_i, w)` of a symmetric endomorphism $`A` against an alternating form
  vanishes.
* {forward}`Module.Basis.alternatingFormEquiv_symm_eq_sum`: the element of $`\bigwedge^k V`
  representing a form, in an arbitrary basis.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14.
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1.
-/

public section

noncomputable section

open Module exteriorPower Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti

variable (V) in
/-- The identification of the exterior power $`\bigwedge^k V` of a finite-dimensional real inner
product space with the continuous alternating {lean}`k`-forms on {lean}`V`: $`x` is sent to the form
$`v \mapsto \langle x, v_1 \land \cdots \land v_k\rangle`. -/
def alternatingFormEquiv (k : ℕ) : ⋀[ℝ]^k V ≃ₗ[ℝ] V [⋀^Fin k]→L[ℝ] ℝ :=
  (LinearEquiv.ofBijective (innerₗ (⋀[ℝ]^k V)) bijective_innerₗ).trans
    (alternatingMapLinearEquiv.symm.trans AlternatingMap.toContinuousAlternatingMap)

/-- The form of $`x \in \bigwedge^k V` evaluates on $`(v_1, \ldots, v_k)` as
$`\langle x, v_1 \land \cdots \land v_k\rangle`. -/
@[simp]
theorem alternatingFormEquiv_apply {k : ℕ} (x : ⋀[ℝ]^k V) (v : Fin k → V) :
    alternatingFormEquiv V k x v = ⟪x, ιMulti ℝ k v⟫ := by
  simp [alternatingFormEquiv]

/-- The element of $`\bigwedge^k V` representing a form {lean}`α` pairs with
$`v_1 \land \cdots \land v_k` to {lean}`α v`. -/
@[simp]
theorem inner_alternatingFormEquiv_symm_ιMulti {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin k → V) : ⟪(alternatingFormEquiv V k).symm α, ιMulti ℝ k v⟫ = α v := by
  rw [← alternatingFormEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The form of a wedge of vectors $`u_1 \land \cdots \land u_k` is the wedge of the covectors
$`\langle u_j, \cdot\rangle` in the determinant normalization: its value on $`(v_1, \ldots, v_k)` is
$`\det \langle u_j, v_i\rangle`. -/
theorem alternatingFormEquiv_ιMulti_apply {k : ℕ} (u v : Fin k → V) :
    alternatingFormEquiv V k (ιMulti ℝ k u) v = (Matrix.of fun i j ↦ ⟪u j, v i⟫).det := by
  rw [alternatingFormEquiv_apply, inner_ιMulti_ιMulti]

/-- The form of a wedge of vectors $`u_1 \land \cdots \land u_k` vanishes on every frame {lean}`v`
having a vector $`v_i` orthogonal to every $`u_j`. -/
theorem alternatingFormEquiv_ιMulti_apply_eq_zero_of_forall_inner_eq_zero {k : ℕ} (u v : Fin k → V)
    {i : Fin k} (h : ∀ j, ⟪u j, v i⟫ = 0) : alternatingFormEquiv V k (ιMulti ℝ k u) v = 0 := by
  rw [alternatingFormEquiv_ιMulti_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h]

/-- The form of a wedge of vectors is the alternatization of the product of the covectors
$`\langle u_j, \cdot\rangle`. -/
private theorem alternatingFormEquiv_ιMulti_toAlternatingMap {k : ℕ} (u : Fin k → V) :
    (alternatingFormEquiv V k (ιMulti ℝ k u)).toAlternatingMap =
      ((MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap
        fun i ↦ innerₗ V (u i)).alternatization := by
  ext v
  simp [inner_ιMulti_ιMulti, Matrix.det_apply, MultilinearMap.alternatization_apply]

/-- The wedge-product formula on wedges of vectors: both sides are alternatizations of products of
covectors, by {name}`ContinuousAlternatingMap.pairedWedge_toAlternatingMap_of_eq_alternatization`.
-/
private theorem alternatingFormEquiv_ιMulti_append {k l : ℕ} (u : Fin k → V) (w : Fin l → V) :
    alternatingFormEquiv V (k + l) (ιMulti ℝ (k + l) (Fin.append u w)) =
      (alternatingFormEquiv V k (ιMulti ℝ k u)).wedge
        (alternatingFormEquiv V l (ιMulti ℝ l w)) := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_toAlternatingMap_of_eq_alternatization _ _
      (alternatingFormEquiv_ιMulti_toAlternatingMap u)
      (alternatingFormEquiv_ιMulti_toAlternatingMap w),
    alternatingFormEquiv_ιMulti_toAlternatingMap]
  -- The product of the covectors of `u` and of `w`, read on `Fin (k + l)`, is the product of the
  -- covectors of the concatenation.
  congr 1
  ext v
  simp [Fin.prod_univ_add]

/-- *The exterior product is the wedge product of forms*: the form of $`x \land y` is the wedge of
the forms of $`x \in \bigwedge^k V` and $`y \in \bigwedge^l V`, with the normalization of
{name}`ContinuousAlternatingMap.wedge`. -/
theorem alternatingFormEquiv_wedge {k l : ℕ} (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^l V) :
    alternatingFormEquiv V (k + l) (exteriorPower.wedge ℝ V k l x y) =
      (alternatingFormEquiv V k x).wedge (alternatingFormEquiv V l y) := by
  -- Both sides are bilinear in `(x, y)`, so it suffices to compare them on wedges of vectors.
  let B : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^l V →ₗ[ℝ] V [⋀^Fin (k + l)]→L[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ (alternatingFormEquiv V k x).wedge (alternatingFormEquiv V l y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have key :
      (exteriorPower.wedge ℝ V k l).compr₂ (alternatingFormEquiv V (k + l)).toLinearMap = B := by
    refine exteriorPower.linearMap_ext (R := ℝ) (M := V) (n := k)
      (AlternatingMap.ext fun u ↦ exteriorPower.linearMap_ext (R := ℝ) (M := V) (n := l)
        (AlternatingMap.ext fun w ↦ ?_))
    simp [B, alternatingFormEquiv_ιMulti_append]
  exact LinearMap.congr_fun₂ key x y

/-- *Contraction is the interior product*: the form of the contraction $`\iota_u x` of
$`x \in \bigwedge^{k+1} V` by $`\langle u, \cdot\rangle` is the interior product of the form of
{lean}`x` by {lean}`u`. -/
theorem alternatingFormEquiv_koszulDifferential (u : V) {k : ℕ} (x : ⋀[ℝ]^(k + 1) V) :
    alternatingFormEquiv V k (koszulDifferential (innerₗ V u) k x) =
      (alternatingFormEquiv V (k + 1) x).curryLeft u := by
  ext v
  rw [alternatingFormEquiv_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    alternatingFormEquiv_apply, real_inner_comm, ← inner_wedgeLeft_eq_inner_koszulDifferential,
    real_inner_comm, ExteriorAlgebra.wedgeLeft_ιMulti]
  -- `Matrix.vecCons`, used by `curryLeft`, is by definition `Fin.cons`.
  rfl

/-- Elements of exterior powers of propositionally equal degrees which agree in the exterior
algebra have forms which agree after reindexing their arguments. -/
private theorem alternatingFormEquiv_apply_comp_cast {a b : ℕ} (h : a = b) (x : ⋀[ℝ]^a V)
    (y : ⋀[ℝ]^b V) (hxy : (x : ExteriorAlgebra ℝ V) = y) (v : Fin b → V) :
    alternatingFormEquiv V a x (v ∘ Fin.cast h) = alternatingFormEquiv V b y v := by
  subst h
  obtain rfl : x = y := Subtype.ext hxy
  simp

/-- *A covector is the form of a one-vector*: the covector $`\langle u, \cdot\rangle` is the
one-form of $`u \in \bigwedge^1 V`. -/
theorem ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti (u : V) :
    ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u) =
      alternatingFormEquiv V 1 (ιMulti ℝ 1 ![u]) := by
  ext v
  simp [inner_ιMulti_ιMulti]

/-- *Exterior multiplication is the wedge with a covector*: the form of $`u \land x` for
$`x \in \bigwedge^k V` is the wedge $`\langle u, \cdot\rangle \land \alpha` of the covector of
{lean}`u` with the form $`\alpha` of {lean}`x`, whose degree $`1 + k` is identified with $`k + 1` by
{name}`Fin.cast`. -/
theorem alternatingFormEquiv_wedgeLeft_apply (u : V) {k : ℕ} (x : ⋀[ℝ]^k V)
    (v : Fin (k + 1) → V) :
    alternatingFormEquiv V (k + 1) (ExteriorAlgebra.wedgeLeft u k x) v =
      (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u)).wedge
        (alternatingFormEquiv V k x) (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  rw [ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti, ← alternatingFormEquiv_wedge,
    alternatingFormEquiv_apply_comp_cast]
  simp [ExteriorAlgebra.ιMulti_apply]

/-- *The interior product of a two-form*: the interior product by {lean}`u` of the form of
$`x \in \bigwedge^2 V` is the covector of the contraction $`u \lrcorner x`. -/
theorem alternatingFormEquiv_ιMulti_twoVectorContraction (x : ⋀[ℝ]^2 V) (u : V) :
    alternatingFormEquiv V 1 (ιMulti ℝ 1 ![twoVectorContraction x u]) =
      (alternatingFormEquiv V 2 x).curryLeft u := by
  ext v
  have hv : Matrix.vecCons u v = ![u, v 0] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  simp [inner_ιMulti_ιMulti, hv]

/-- The form of $`u \land w` is the wedge $`\langle u, \cdot\rangle \land \langle w, \cdot\rangle`
of the covectors of {lean}`u` and {lean}`w`. -/
theorem alternatingFormEquiv_ιMulti_pair (u w : V) :
    alternatingFormEquiv V 2 (ιMulti ℝ 2 ![u, w]) =
      (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u)).wedge
        (alternatingFormEquiv V 1 (ιMulti ℝ 1 ![w])) := by
  ext v
  have h := alternatingFormEquiv_wedgeLeft_apply u (ιMulti ℝ 1 ![w]) v
  rw [ExteriorAlgebra.wedgeLeft_ιMulti] at h
  simpa using h

/-- *A two-form represented in a frame.* A two-form {lean}`α` on a real normed space {lean}`T`,
represented through the continuous linear map $`e : T \to V` by the two-vector {lean}`a`, in the
sense that $`\alpha(u, v) = \langle a, e(u) \land e(v)\rangle`, is the pullback along {lean}`e` of
the form of {lean}`a`: a two-form is determined by its values on pairs, and {lean}`e` carries a pair
$`v` to the pair $`e \circ v`. -/
theorem _root_.ContinuousLinearMap.eq_compContinuousLinearMap_alternatingFormEquiv {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] (e : T →L[ℝ] V) (a : ⋀[ℝ]^2 V)
    (α : T [⋀^Fin 2]→L[ℝ] ℝ)
    (ha : ∀ u v, ⟪a, ιMulti ℝ 2 ![e u, e v]⟫ = α ![u, v]) :
    α = (alternatingFormEquiv V 2 a).compContinuousLinearMap e := by
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply_vecCons_two,
    alternatingFormEquiv_apply]
  exact (ha _ _).symm

/-! ### Exterior multiplication and the interior product on forms -/

section WedgeCovector

open _root_.ContinuousAlternatingMap (curryLeftFlipL curryLeftFlipL_apply_apply)

/-- *Exterior multiplication by a covector*: the map
$`\alpha \mapsto \langle u, \cdot\rangle \land \alpha` from {lean}`k`-forms to $`(k + 1)`-forms,
read through the identification of forms with the exterior powers as exterior multiplication by
{lean}`u` ({name}`TauCeti.alternatingFormEquiv_wedgeLeft_apply`). -/
def wedgeCovector (u : V) (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((alternatingFormEquiv V (k + 1)).toLinearMap ∘ₗ
    ExteriorAlgebra.wedgeLeft u k ∘ₗ (alternatingFormEquiv V k).symm.toLinearMap)

/-- Unfolding {name}`TauCeti.wedgeCovector` through the identification of forms with the exterior
powers. -/
theorem wedgeCovector_apply (u : V) (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeCovector u k α = alternatingFormEquiv V (k + 1)
      (ExteriorAlgebra.wedgeLeft u k ((alternatingFormEquiv V k).symm α)) :=
  (rfl)

/-- Exterior multiplication by $`\langle u, \cdot\rangle` on the form of {lean}`x` is the form of
$`u \land x`. -/
@[simp]
theorem wedgeCovector_alternatingFormEquiv (u : V) (k : ℕ) (x : ⋀[ℝ]^k V) :
    wedgeCovector u k (alternatingFormEquiv V k x) =
      alternatingFormEquiv V (k + 1) (ExteriorAlgebra.wedgeLeft u k x) := by
  rw [wedgeCovector_apply, LinearEquiv.symm_apply_apply]

/-- *Exterior multiplication as a linear map of the covector*: the map $`u \mapsto \varepsilon_u`,
where $`\varepsilon_u` (the map {name}`TauCeti.wedgeCovector` applied to $`u` and {lean}`k`) is
exterior multiplication by $`\langle u, \cdot\rangle` on {lean}`k`-forms.
-/
def wedgeCovectorₗ (k : ℕ) :
    V →ₗ[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] V [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    ((alternatingFormEquiv V k).arrowCongr (alternatingFormEquiv V (k + 1))).toLinearMap ∘ₗ
      ExteriorAlgebra.wedgeLeftₗ ℝ V k

@[simp]
theorem wedgeCovectorₗ_apply (k : ℕ) (u : V) : wedgeCovectorₗ k u = wedgeCovector u k := by
  ext α : 1
  simp only [wedgeCovectorₗ, LinearMap.comp_apply, ExteriorAlgebra.wedgeLeftₗ_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.coe_toContinuousLinearMap', LinearEquiv.arrowCongr_apply,
    wedgeCovector_apply]

/-- Exterior multiplication by a covector is additive in the covector:
$`\varepsilon_{u + w} = \varepsilon_u + \varepsilon_w`. -/
@[simp]
theorem wedgeCovector_add (u w : V) (k : ℕ) :
    wedgeCovector (u + w) k = wedgeCovector u k + wedgeCovector w k := by
  simpa only [wedgeCovectorₗ_apply] using (wedgeCovectorₗ k).map_add u w

/-- Exterior multiplication by a covector is homogeneous in the covector:
$`\varepsilon_{c u} = c \varepsilon_u`. -/
@[simp]
theorem wedgeCovector_smul (c : ℝ) (u : V) (k : ℕ) :
    wedgeCovector (c • u) k = c • wedgeCovector u k := by
  simpa only [wedgeCovectorₗ_apply] using (wedgeCovectorₗ k).map_smul c u

/-- Exterior multiplication by the zero covector vanishes: $`\varepsilon_0 = 0`. -/
@[simp]
theorem wedgeCovector_zero (k : ℕ) : wedgeCovector (0 : V) k = 0 := by
  simpa only [wedgeCovectorₗ_apply] using (wedgeCovectorₗ (V := V) k).map_zero

/-- Exterior multiplication by a covector is odd in the covector:
$`\varepsilon_{-u} = -\varepsilon_u`. -/
@[simp]
theorem wedgeCovector_neg (u : V) (k : ℕ) : wedgeCovector (-u) k = -wedgeCovector u k := by
  simpa only [wedgeCovectorₗ_apply] using map_neg (wedgeCovectorₗ k) u

/-- Exterior multiplication by a covector is subtractive in the covector:
$`\varepsilon_{u - w} = \varepsilon_u - \varepsilon_w`. -/
@[simp]
theorem wedgeCovector_sub (u w : V) (k : ℕ) :
    wedgeCovector (u - w) k = wedgeCovector u k - wedgeCovector w k := by
  simpa only [wedgeCovectorₗ_apply] using map_sub (wedgeCovectorₗ k) u w

/-- *Exterior multiplication by a covector in an orthonormal frame*:
$`\varepsilon_u = \sum_i \langle e_i, u\rangle \varepsilon_{e_i}`. -/
theorem wedgeCovector_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (u : V)
    (k : ℕ) : wedgeCovector u k = ∑ i, ⟪b i, u⟫ • wedgeCovector (b i) k := by
  simpa only [map_sum, map_smul, wedgeCovectorₗ_apply] using
    congrArg (wedgeCovectorₗ k) (b.sum_repr' u).symm

/-- The interior product by {lean}`u` of the form of {lean}`x` is the form of the contraction of
{lean}`x` by $`\langle u, \cdot\rangle`. -/
theorem curryLeftFlipL_alternatingFormEquiv (u : V) (k : ℕ) (x : ⋀[ℝ]^(k + 1) V) :
    curryLeftFlipL (n := k) u (alternatingFormEquiv V (k + 1) x) =
      alternatingFormEquiv V k (koszulDifferential (innerₗ V u) k x) := by
  rw [curryLeftFlipL_apply_apply, alternatingFormEquiv_koszulDifferential]

/-- *The anticommutation relation*
$`\iota_u(\langle w, \cdot\rangle \land \alpha) + \langle w, \cdot\rangle \land \iota_u \alpha = \langle u, w\rangle \alpha`
of the interior product and exterior multiplication on forms of positive degree. -/
theorem curryLeftFlipL_wedgeCovector_add (u w : V) (k : ℕ) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    curryLeftFlipL (n := k + 1) u (wedgeCovector w (k + 1) α) +
      wedgeCovector w k (curryLeftFlipL (n := k) u α) = ⟪u, w⟫ • α := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V (k + 1)).surjective α
  have h := LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add (innerₗ V u) w k) a
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    innerₗ_apply_apply] at h
  rw [wedgeCovector_alternatingFormEquiv, curryLeftFlipL_alternatingFormEquiv,
    curryLeftFlipL_alternatingFormEquiv, wedgeCovector_alternatingFormEquiv, ← map_add, ← map_smul]
  exact congrArg _ ((add_comm _ _).trans h)

/-- *The anticommutation relation on functions*:
$`\iota_u(\langle w, \cdot\rangle \land \alpha) = \langle u, w\rangle \alpha` for $`0`-forms. -/
theorem curryLeftFlipL_wedgeCovector_zero (u w : V) (α : V [⋀^Fin 0]→L[ℝ] ℝ) :
    curryLeftFlipL (n := 0) u (wedgeCovector w 0 α) = ⟪u, w⟫ • α := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V 0).surjective α
  have h := LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero (innerₗ V u) w) a
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    innerₗ_apply_apply] at h
  rw [wedgeCovector_alternatingFormEquiv, curryLeftFlipL_alternatingFormEquiv, h, map_smul]

/-- Exterior multiplication by $`\langle u, \cdot\rangle` on a function:
$`(\langle u, \cdot\rangle \land c)(v) = \langle v, u\rangle c`. -/
@[simp]
theorem wedgeCovector_zero_apply (u v : V) (c : V [⋀^Fin 0]→L[ℝ] ℝ) :
    wedgeCovector u 0 c ![v] = ⟪v, u⟫ * c ![] := by
  have h := congrArg (fun β ↦ β ![]) (curryLeftFlipL_wedgeCovector_zero v u c)
  simp only [smul_apply, curryLeftFlipL_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul] at h
  exact h

/-- Exterior multiplication by $`\langle u, \cdot\rangle` on a one-form:
$`(\langle u, \cdot\rangle \land \alpha)(a, b) = \langle a, u\rangle \alpha(b) - \langle b, u\rangle \alpha(a)`.
-/
@[simp]
theorem wedgeCovector_one_apply (u : V) (α : V [⋀^Fin 1]→L[ℝ] ℝ) (a b : V) :
    wedgeCovector u 1 α ![a, b] = ⟪a, u⟫ * α ![b] - ⟪b, u⟫ * α ![a] := by
  have h := congrArg (fun β ↦ β ![b]) (curryLeftFlipL_wedgeCovector_add a u 0 α)
  have h₀ := congrArg (fun β ↦ β ![]) (curryLeftFlipL_wedgeCovector_zero b u
    (curryLeftFlipL (n := 0) a α))
  simp only [add_apply, smul_apply, curryLeftFlipL_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul] at h h₀
  linarith

/-- *The anticommutation relation in the top degree*:
$`\langle w, \cdot\rangle \land \iota_u \alpha = \langle u, w\rangle \alpha` for forms of degree
$`k + 1 = \dim V`, since there are no nonzero forms of degree above the dimension. -/
theorem wedgeCovector_curryLeftFlipL_of_eq_finrank (u w : V) {k : ℕ}
    (hk : k + 1 = finrank ℝ V) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    wedgeCovector w k (curryLeftFlipL (n := k) u α) = ⟪u, w⟫ • α := by
  rw [← curryLeftFlipL_wedgeCovector_add,
    (wedgeCovector w (k + 1) α).eq_zero_of_finrank_lt (by rw [Fintype.card_fin]; omega),
    map_zero, zero_add]

/-- *A symmetric sum of interior and exterior products in an orthonormal frame*: for a map {lean}`A`
with {lean}`∀ u w, ⟪A u, w⟫ = ⟪A w, u⟫`, the operator
$`\sum_i (\varepsilon_{e_i} \iota_{A e_i} - \iota_{e_i} \varepsilon_{A e_i})` on $`(k + 1)`-forms is
$`\sum_{i,j} \langle A e_i, e_j\rangle [\varepsilon_{e_i}, \iota_{e_j}]`, where $`\varepsilon_u` is
exterior multiplication by $`\langle u, \cdot\rangle` and
$`[\varepsilon_{e_i}, \iota_{e_j}] a = \varepsilon_{e_i} \iota_{e_j} a - \iota_{e_j} \varepsilon_{e_i} a`.
-/
theorem sum_wedgeCovector_curryLeft_sub_sum_curryLeft_wedgeCovector {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (A : V → V) (hA : ∀ u w, ⟪A u, w⟫ = ⟪A w, u⟫) {k : ℕ}
    (a : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    ∑ i, wedgeCovector (b i) k (a.curryLeft (A (b i))) -
        ∑ i, (wedgeCovector (A (b i)) (k + 1) a).curryLeft (b i) =
      ∑ i, ∑ j, ⟪A (b i), b j⟫ •
        (wedgeCovector (b i) k (a.curryLeft (b j)) -
          (wedgeCovector (b i) (k + 1) a).curryLeft (b j)) := by
  have h₁ (i : ι) : wedgeCovector (b i) k (a.curryLeft (A (b i))) =
      ∑ j, ⟪A (b i), b j⟫ • wedgeCovector (b i) k (a.curryLeft (b j)) := by
    conv_lhs => rw [← b.sum_repr' (A (b i))]
    simp only [← curryLeftFlipL_apply_apply, map_sum, map_smul, real_inner_comm (A (b i))]
  have h₂ (i : ι) : (wedgeCovector (A (b i)) (k + 1) a).curryLeft (b i) =
      ∑ j, ⟪A (b j), b i⟫ • (wedgeCovector (b j) (k + 1) a).curryLeft (b i) := by
    rw [wedgeCovector_eq_sum b (A (b i))]
    simp only [← curryLeftFlipL_apply_apply, sum_apply, smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, hA]
  simp only [h₁, h₂, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm
    (f := fun i j ↦ ⟪A (b j), b i⟫ • (wedgeCovector (b j) (k + 1) a).curryLeft (b i))]

/-- *Alternation in an orthonormal frame*: the alternation
$`f \mapsto \sum_j (-1)^j f(v_j)(\hat{v}_j)` of a linear map {lean}`f` from {lean}`V` to
{lean}`k`-forms is $`\sum_i e^i \land f(e_i)`, read on the elements of the exterior powers
representing the forms. -/
theorem alternatingFormEquiv_symm_alternatizeUncurryFin {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {k : ℕ} (f : V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) :
    (alternatingFormEquiv V (k + 1)).symm (ContinuousAlternatingMap.alternatizeUncurryFin f) =
      ∑ i, ExteriorAlgebra.wedgeLeft (b i) k ((alternatingFormEquiv V k).symm (f (b i))) := by
  rw [LinearEquiv.symm_apply_eq]
  ext v
  -- Each summand pairs `eᵢ ∧ aᵢ` with `v₀ ∧ ⋯ ∧ vₖ`, which contracts `⟪eᵢ, ·⟫` into one `vⱼ`.
  have h (i : ι) : alternatingFormEquiv V (k + 1)
      (ExteriorAlgebra.wedgeLeft (b i) k ((alternatingFormEquiv V k).symm (f (b i)))) v =
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * (⟪b i, v j⟫ * f (b i) (j.removeNth v)) := by
    rw [alternatingFormEquiv_apply, inner_wedgeLeft_eq_inner_koszulDifferential,
      koszulDifferential_ιMulti, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, ← alternatingFormEquiv_apply, LinearEquiv.apply_symm_apply,
      innerₗ_apply_apply]
    ring
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum,
    sum_apply, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- Summing over the frame reassembles `vⱼ = ∑ᵢ ⟪eᵢ, vⱼ⟫ eᵢ`.
  conv_lhs => rw [← b.sum_repr' (v j)]
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Finset.mul_sum]

/-- *Exterior multiplication as an alternation*: the alternation of
$`v \mapsto \langle u, v\rangle \alpha` is the exterior product
$`\langle u, \cdot\rangle \land \alpha = \varepsilon_u \alpha`. -/
theorem alternatizeUncurryFin_innerSL_smulRight (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.alternatizeUncurryFin ((innerSL ℝ u).smulRight α) =
      wedgeCovector u k α := by
  set b := stdOrthonormalBasis ℝ V
  apply (alternatingFormEquiv V (k + 1)).symm.injective
  rw [alternatingFormEquiv_symm_alternatizeUncurryFin b, wedgeCovector_eq_sum b,
    sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm,
    smul_apply, map_smul, map_smul, map_smul, wedgeCovector_apply,
    LinearEquiv.symm_apply_apply]

/-- *Exterior multiplication by a covector on vectors*:
$`(\langle u, \cdot\rangle \land \beta)(w_0, \ldots, w_k) = \sum_j (-1)^j \langle u, w_j\rangle \beta(w_0, \ldots, \hat{w}_j, \ldots, w_k)`.
-/
theorem wedgeCovector_apply_eq_sum (u : V) {k : ℕ} (β : V [⋀^Fin k]→L[ℝ] ℝ)
    (w : Fin (k + 1) → V) :
    wedgeCovector u k β w =
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * (⟪u, w j⟫ * β (j.removeNth w)) := by
  rw [← alternatizeUncurryFin_innerSL_smulRight,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [zsmul_eq_mul]

/-- *The wedge of a covector with a form* is exterior multiplication by the covector:
$`\langle u, \cdot\rangle \land \alpha = \varepsilon_u \alpha`, read in degree $`1 + k` rather than
$`k + 1`. -/
theorem ofSubsingleton_innerSL_wedge_apply (u : V) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin (1 + k) → V) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u)).wedge α v =
      wedgeCovector u k α (v ∘ Fin.cast (Nat.add_comm k 1)) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [wedgeCovector_alternatingFormEquiv, alternatingFormEquiv_wedgeLeft_apply]
  simp [Function.comp_def, Fin.cast_cast]

end WedgeCovector

variable (V) in
/-- The pointwise inner product of alternating {lean}`k`-forms, transported from the inner product
of $`\bigwedge^k V` along {name}`TauCeti.alternatingFormEquiv`. On wedges of covectors it is the
Gram determinant, and in an orthonormal basis it is computed by
{forward}`TauCeti.alternatingFormInner_eq_sum`. -/
def alternatingFormInner (k : ℕ) : LinearMap.BilinForm ℝ (V [⋀^Fin k]→L[ℝ] ℝ) :=
  (innerₗ (⋀[ℝ]^k V)).compl₁₂ (alternatingFormEquiv V k).symm.toLinearMap
    (alternatingFormEquiv V k).symm.toLinearMap

/-- The inner product of two forms is the inner product of the elements of $`\bigwedge^k V`
representing them. -/
theorem alternatingFormInner_apply {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k α β =
      ⟪(alternatingFormEquiv V k).symm α, (alternatingFormEquiv V k).symm β⟫ := by
  simp [alternatingFormInner]

/-- The identification between $`\bigwedge^k V` and the continuous alternating $`k`-forms on $`V`
(an $`\mathbb{R}`-linear equivalence) is an isometry for the inner product of forms. -/
@[simp]
theorem alternatingFormInner_alternatingFormEquiv {k : ℕ} (x y : ⋀[ℝ]^k V) :
    alternatingFormInner V k (alternatingFormEquiv V k x) (alternatingFormEquiv V k y) =
      ⟪x, y⟫ := by
  simp [alternatingFormInner_apply]

/-- The inner product of forms is symmetric. -/
theorem alternatingFormInner_comm {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k α β = alternatingFormInner V k β α := by
  rw [alternatingFormInner_apply, alternatingFormInner_apply, real_inner_comm]

/-- The inner product of forms scales by the square of a common scalar:
$`\langle c \cdot \alpha, c \cdot \beta\rangle = c^2 \langle\alpha, \beta\rangle`. -/
theorem alternatingFormInner_smul_smul {k : ℕ} (c : ℝ) (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (c • α) (c • β) = c ^ 2 * alternatingFormInner V k α β := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The inner product of forms is positive semidefinite. -/
theorem alternatingFormInner_self_nonneg {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    0 ≤ alternatingFormInner V k α α := by
  rw [alternatingFormInner_apply]
  exact real_inner_self_nonneg

/-- The inner product of forms is definite. -/
@[simp]
theorem alternatingFormInner_self_eq_zero {k : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℝ} :
    alternatingFormInner V k α α = 0 ↔ α = 0 := by
  rw [alternatingFormInner_apply, inner_self_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- The Hilbert norm $`\sqrt{\langle}\alpha, \alpha\rangle` of a form is the norm of the element of
$`\bigwedge^k V` representing it. -/
theorem _root_.ContinuousAlternatingMap.sqrt_alternatingFormInner_self {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    √(alternatingFormInner V k α α) = ‖(alternatingFormEquiv V k).symm α‖ := by
  rw [alternatingFormInner_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- *Cauchy–Schwarz for forms*:
$`|\langle\alpha, \beta\rangle| \le \sqrt{\langle}\alpha, \alpha\rangle \sqrt{\langle}\beta, \beta\rangle`.
-/
theorem _root_.ContinuousAlternatingMap.abs_alternatingFormInner_le_sqrt_mul_sqrt {k : ℕ}
    (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    |alternatingFormInner V k α β| ≤
      √(alternatingFormInner V k α α) * √(alternatingFormInner V k β β) := by
  rw [alternatingFormInner_apply, ContinuousAlternatingMap.sqrt_alternatingFormInner_self,
    ContinuousAlternatingMap.sqrt_alternatingFormInner_self]
  exact abs_real_inner_le_norm _ _

/-- *The inner product of forms in an orthonormal basis*: if $`(e_i)` is an orthonormal basis of
{lean}`V` indexed by a linear order, then
$`\langle\alpha, \beta\rangle = \sum \alpha(e_{i_1}, \ldots, e_{i_k}) \beta(e_{i_1}, \ldots, e_{i_k})`,
the sum running over the increasing {lean}`k`-tuples $`i_1 < \cdots < i_k`. Equivalently, the
increasing wedges of the dual coframe are orthonormal. -/
theorem alternatingFormInner_eq_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ V) {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k α β =
      ∑ s : powersetCard ι k, α (b ∘ powersetCard.ofFinEmbEquiv.symm s) *
        β (b ∘ powersetCard.ofFinEmbEquiv.symm s) := by
  rw [alternatingFormInner_apply, ← (b.exteriorPower k).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : b.exteriorPower k s = ιMulti ℝ k (b ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, basis_apply,
      ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [hs, real_inner_comm ((alternatingFormEquiv V k).symm β),
    inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]

/-- *The inner product of $`0`-forms* is the product of their values: a $`0`-form is a constant,
evaluated on the empty tuple {lean}`v`. -/
theorem alternatingFormInner_zero_apply (α β : V [⋀^Fin 0]→L[ℝ] ℝ) (v : Fin 0 → V) :
    alternatingFormInner V 0 α β = α v * β v := by
  rw [alternatingFormInner_eq_sum (stdOrthonormalBasis ℝ V)]
  simp only [Subsingleton.elim _ v, Finset.sum_const, Finset.card_univ]
  simp

/-- *The inner product with a covector* evaluates the other one-form:
$`\langle \langle\!\langle u, \cdot\rangle\!\rangle, \alpha\rangle = \alpha(u)`. -/
theorem alternatingFormInner_ofSubsingleton_innerSL (u : V) (α : V [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner V 1
      (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u)) α = α ![u] := by
  rw [ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti, alternatingFormInner_apply,
    LinearEquiv.symm_apply_apply, real_inner_comm, inner_alternatingFormEquiv_symm_ιMulti]

/-- *Alternation is adjoint to the interior product*: for a linear map {lean}`f` from {lean}`V` to
{lean}`k`-forms and a $`(k + 1)`-form {lean}`β`,
$`\langle \operatorname{Alt} f, \beta\rangle = \sum_i \langle f(e_i), \iota_{e_i} \beta\rangle` in
every orthonormal basis $`(e_i)`, where $`\operatorname{Alt} f` is
{lean}`ContinuousAlternatingMap.alternatizeUncurryFin f`. -/
theorem alternatingFormInner_alternatizeUncurryFin {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {k : ℕ} (f : V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ)
    (β : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    alternatingFormInner V (k + 1) (ContinuousAlternatingMap.alternatizeUncurryFin f) β =
      ∑ i, alternatingFormInner V k (f (b i))
        (ContinuousAlternatingMap.curryLeftFlipL (n := k) (b i) β) := by
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V (k + 1)).surjective β
  rw [alternatingFormInner_apply, alternatingFormEquiv_symm_alternatizeUncurryFin b,
    LinearEquiv.symm_apply_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_wedgeLeft_eq_inner_koszulDifferential, curryLeftFlipL_alternatingFormEquiv,
    alternatingFormInner_apply, LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ V] in
/-- *The trace of a symmetric endomorphism against an alternating form vanishes*: if {lean}`A` is
symmetric, then $`\sum_i \alpha(A e_i, e_i, w) = 0` for an alternating form {lean}`α` and an
orthonormal basis $`(e_i)`. -/
theorem _root_.ContinuousAlternatingMap.sum_apply_vecCons_eq_zero_of_symm {k : ℕ}
    (α : V [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) (A : V → V) (hA : ∀ u w, ⟪A u, w⟫ = ⟪A w, u⟫)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (w : Fin k → V) :
    ∑ i, α (Matrix.vecCons (A (b i)) (Matrix.vecCons (b i) w)) = 0 := by
  have h (i : ι) : α (Matrix.vecCons (A (b i)) (Matrix.vecCons (b i) w)) =
      ∑ j, ⟪A (b i), b j⟫ * α (Matrix.vecCons (b j) (Matrix.vecCons (b i) w)) := by
    conv_lhs => rw [← b.sum_repr' (A (b i)), ← ContinuousAlternatingMap.curryLeft_apply_apply]
    simp [map_sum, map_smul, real_inner_comm]
  simp only [h]
  refine Finset.sum_sum_eq_zero_of_diag _ (fun i _ ↦ ?_) fun i _ j _ _ ↦ ?_
  · rw [α.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) Fin.zero_ne_one, mul_zero]
  · rw [hA, α.apply_vecCons_vecCons_swap]
    ring

end TauCeti

namespace LinearIsometry

open TauCeti

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The musical identification of exterior powers with alternating forms commutes with
linear isometric embeddings: pulling back the form of the image recovers the original form. -/
@[simp]
theorem alternatingFormEquiv_map (e : V →ₗᵢ[ℝ] W) {k : ℕ} (a : ⋀[ℝ]^k V) :
    (alternatingFormEquiv W k (exteriorPower.map k e.toLinearMap a)).compContinuousLinearMap
        e.toContinuousLinearMap =
      alternatingFormEquiv V k a := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, alternatingFormEquiv_apply]
  simpa [exteriorPower.map_apply_ιMulti] using
    exteriorPower.inner_map_map e a (ιMulti ℝ k v)

end LinearIsometry

namespace Module.Basis

open TauCeti

variable {ι : Type*} [LinearOrder ι]

/-- The wedges of the dual basis $`b^*` and the coordinates of $`\bigwedge^k V` in the basis induced
by {lean}`b`: $`\langle b^*_{i_1} \land \cdots \land b^*_{i_k}, w_1 \land \cdots \land w_k\rangle`
is the coordinate of $`w_1 \land \cdots \land w_k` at $`\{i_1 < \cdots < i_k\}`. -/
theorem inner_ιMulti_dualBasis [Finite ι] (b : Basis ι ℝ V) {k : ℕ} (s : powersetCard ι k)
    (w : Fin k → V) :
    ⟪ιMulti ℝ k (LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b ∘
        powersetCard.ofFinEmbEquiv.symm s), ιMulti ℝ k w⟫ =
      (b.exteriorPower k).repr (ιMulti ℝ k w) s := by
  have := Fintype.ofFinite ι
  rw [inner_ιMulti_ιMulti, basis_repr_apply, ιMultiDual_apply_ιMulti]
  congr 1
  ext i j
  simp [inner_dualBasis_left]

/-- *A form in an arbitrary basis*: the element of $`\bigwedge^k V` representing a form {lean}`α` is
$`\sum \alpha(b_{i_1}, \ldots, b_{i_k})\, b^*_{i_1} \land \cdots \land b^*_{i_k}`, the sum running
over the increasing {lean}`k`-tuples $`i_1 < \cdots < i_k`, where $`b^*` is the dual basis of
{lean}`b` for the inner product. -/
theorem alternatingFormEquiv_symm_eq_sum [Fintype ι] (b : Basis ι ℝ V) {k : ℕ}
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (alternatingFormEquiv V k).symm α = ∑ s : powersetCard ι k,
      α (b ∘ powersetCard.ofFinEmbEquiv.symm s) •
        ιMulti ℝ k (LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b ∘
          powersetCard.ofFinEmbEquiv.symm s) := by
  classical
  -- Both sides have the same inner product with each basis vector `b_{t₁} ∧ ⋯ ∧ b_{tₖ}`.
  refine InnerProductSpace.ext_inner_left_basis (b.exteriorPower k) fun t ↦ ?_
  have ht : b.exteriorPower k t = ιMulti ℝ k (b ∘ powersetCard.ofFinEmbEquiv.symm t) := by
    rw [basis_apply, ιMulti_family]
  simp only [inner_sum, real_inner_smul_right]
  simp_rw [real_inner_comm _ (b.exteriorPower k t)]
  conv_rhs => enter [2, s]; rw [ht, inner_ιMulti_dualBasis, ← ht, Basis.repr_self,
    Finsupp.single_apply]
  rw [ht, inner_alternatingFormEquiv_symm_ιMulti]
  simp

end Module.Basis
