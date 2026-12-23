/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Basic
public import TauCeti.RingTheory.KoszulComplex.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import scripts.DocRoles

set_option doc.verso true

/-!
# Wedge, contraction and the Hodge star

On a finite-dimensional real inner product space $`V`, exterior multiplication
$`\varepsilon_u : x \mapsto u \land x` by a vector $`u` and the contraction $`\iota_u` by the
functional $`\langle u, \cdot \rangle` are adjoint for the inner product of the exterior powers:
$`\langle u \land x, y \rangle = \langle x, \iota_u y \rangle`. Here $`\varepsilon_u` is
{name}`TauCeti.ExteriorAlgebra.wedgeLeft` applied to $`u` and $`\iota_u` is the Koszul differential
{name}`TauCeti.koszulDifferential` applied to {name}`innerₗ` of $`V` and $`u`, the contraction
$`\bigwedge^{k+1} V \to \bigwedge^k V`. Together with the Koszul homotopy identity
{name}`TauCeti.wedgeLeft_comp_koszulDifferential_add`, read with
$`\varphi = \langle u, \cdot \rangle`, this says that
$`\varepsilon_u \varepsilon_u^* + \varepsilon_u^* \varepsilon_u = \|u\|^2`.

On an oriented space the Hodge star intertwines the two operations up to sign: for
$`x \in \bigwedge^k V`, $`\iota_u(\star x) = (-1)^k \star(u \land x)`, and for
$`x \in \bigwedge^{k+1} V`, $`\star(\iota_u x) = (-1)^k u \land \star x`. Consequently the
contraction is conjugate to exterior multiplication by the Hodge star: on $`p`-forms of an
$`m`-dimensional space, $`\iota_u = (-1)^{m(p+1)} \star \varepsilon_u \star`. These are the
pointwise identities behind the principal symbols of the exterior derivative $`d`, its formal
adjoint $`d^*` and the Hodge Laplacian $`d d^* + d^* d`: up to the factor $`i`, the symbol of $`d`
is $`\varepsilon_{\xi}`, that of $`d^*` is the adjoint contraction $`\iota_{\xi}`, and the formula
$`d^* = (-1)^{m(p+1)+1} \star d \star` on $`p`-forms has the identity above as its symbol.

In dimension four, on self-dual two-vectors, $`\iota_u \beta = \star(u \land \beta)`. For a
self-dual two-form $`\omega` with covariant derivative $`\nabla\omega` in an orthonormal frame
$`e_k`, $`d\omega = \sum_k e_k \land \nabla_{e_k} \omega` and
$`d^*\omega = -\sum_k \iota_{e_k} \nabla_{e_k} \omega`, so this is the pointwise reason why a closed
self-dual two-form is coclosed.

## Main results

* {forward}`TauCeti.inner_wedgeLeft_eq_inner_koszulDifferential`:
  $`\langle u \land x, y \rangle = \langle x, \iota_u y \rangle` in every degree, and
  {forward}`TauCeti.adjoint_wedgeLeft`: the adjoint of $`\varepsilon_u` is $`\iota_u`.
* {forward}`TauCeti.toContinuousLinearMap_wedgeLeft_comp_wedgeLeft`:
  $`\varepsilon_u \varepsilon_u = 0` as bounded operators.
* {forward}`TauCeti.hodgeLaplacian_wedgeLeft`:
  $`\varepsilon_u \varepsilon_u^* + \varepsilon_u^* \varepsilon_u = \|u\|^2` in positive degrees,
  and {forward}`TauCeti.adjoint_wedgeLeft_comp_wedgeLeft_zero`:
  $`\varepsilon_u^* \varepsilon_u = \|u\|^2` on scalars, as identities of bounded operators.
* {forward}`Orientation.koszulDifferential_hodgeStar`: $`\iota_u(\star x) = (-1)^k \star(u \land x)`
  for $`x \in \bigwedge^k V`.
* {forward}`Orientation.hodgeStar_koszulDifferential`: $`\star(\iota_u x) = (-1)^k u \land \star x`
  for $`x \in \bigwedge^{k+1} V`.
* {forward}`Orientation.koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar`: on
  $`\bigwedge^{k+1} V` with $`m = \operatorname{finrank}(\mathbb{R}, V)`,
  $`\iota_u = (-1)^{m k} \star \varepsilon_u \star`.
* {forward}`Orientation.ι_twoVectorContraction_of_hodgeStar_eq_self`: in dimension four, the
  contraction $`u \lrcorner \beta` of a self-dual two-vector is $`\star(u \land \beta)`, and
  {forward}`Orientation.sum_twoVectorContraction_eq_zero_of_hodgeStar_eq_self`: for self-dual
  $`\beta_k`, $`\sum_k u_k \land \beta_k = 0` implies $`\sum_k u_k \lrcorner \beta_k = 0`.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1 and §6.2.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti

/-- *Wedging with a vector is adjoint to contracting with it*: for $`u : V`, $`x \in \bigwedge^n V`
and $`y \in \bigwedge^{n+1} V`, $`\langle u \land x, y \rangle = \langle x, \iota_u y \rangle`,
where $`\iota_u` is the contraction by $`\langle u, \cdot \rangle`. -/
theorem inner_wedgeLeft_eq_inner_koszulDifferential (u : V) (n : ℕ) (x : ⋀[ℝ]^n V)
    (y : ⋀[ℝ]^(n + 1) V) :
    ⟪ExteriorAlgebra.wedgeLeft u n x, y⟫ = ⟪x, koszulDifferential (innerₗ V u) n y⟫ := by
  -- On wedges of vectors both sides are Gram determinants, related by the Laplace expansion of
  -- `det ⟪(u, v₁, …, vₙ)ⱼ, wᵢ⟫` along the column of `u`.
  have key : (innerₗ (⋀[ℝ]^(n + 1) V)).comp (ExteriorAlgebra.wedgeLeft u n) =
      (innerₗ (⋀[ℝ]^n V)).compl₂ (koszulDifferential (innerₗ V u) n) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
    simp [koszulDifferential_ιMulti, inner_ιMulti_ιMulti, Matrix.det_succ_column_zero,
      Fin.removeNth, Matrix.submatrix]
  exact LinearMap.congr_fun₂ key x y

/-- The adjoint of exterior multiplication by {lean}`u` is the contraction by
$`\langle u, \cdot \rangle`. -/
theorem adjoint_wedgeLeft (u : V) (n : ℕ) :
    LinearMap.adjoint (ExteriorAlgebra.wedgeLeft u n) = koszulDifferential (innerₗ V u) n :=
  ((LinearMap.eq_adjoint_iff _ _).2 fun y x ↦ by
    rw [real_inner_comm, ← inner_wedgeLeft_eq_inner_koszulDifferential, real_inner_comm]).symm

/-- Exterior multiplication by {lean}`u` squares to zero as a bounded operator,
$`u \land u \land x = 0`. -/
@[simp]
theorem toContinuousLinearMap_wedgeLeft_comp_wedgeLeft (u : V) (n : ℕ) :
    (ExteriorAlgebra.wedgeLeft (R := ℝ) u (n + 1)).toContinuousLinearMap ∘L
        (ExteriorAlgebra.wedgeLeft (R := ℝ) u n).toContinuousLinearMap = 0 :=
  ContinuousLinearMap.ext fun v ↦
    LinearMap.congr_fun (ExteriorAlgebra.wedgeLeft_comp_wedgeLeft u n) v

/-- *Exterior multiplication and its adjoint anticommute to $`\|u\|^2`*: on $`\bigwedge^{n+1} V`,
the Laplacian $`\varepsilon_u \varepsilon_u^* + \varepsilon_u^* \varepsilon_u` of
$`\bigwedge^n V \to \bigwedge^{n+1} V \to \bigwedge^{n+2} V` is $`\|u\|^2`, where
$`\varepsilon_u = u \land \cdot` and $`\varepsilon_u^*` is the contraction by
$`\langle u, \cdot \rangle`. -/
theorem hodgeLaplacian_wedgeLeft (u : V) (n : ℕ) :
    (ExteriorAlgebra.wedgeLeft (R := ℝ) u n).toContinuousLinearMap.hodgeLaplacian
        (ExteriorAlgebra.wedgeLeft (R := ℝ) u (n + 1)).toContinuousLinearMap =
      (‖u‖ ^ 2 : ℝ) • ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.hodgeLaplacian_apply, ← LinearMap.adjoint_toContinuousLinearMap,
      ← LinearMap.adjoint_toContinuousLinearMap]
    simpa [adjoint_wedgeLeft, real_inner_self_eq_norm_sq] using
      LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add (innerₗ V u) u n) v

/-- On scalars $`\bigwedge^0 V`, $`\varepsilon_u^* \varepsilon_u = \|u\|^2`, where
$`\varepsilon_u = u \land \cdot` and $`\varepsilon_u^*` is the contraction by
$`\langle u, \cdot \rangle`. -/
theorem adjoint_wedgeLeft_comp_wedgeLeft_zero (u : V) :
    ContinuousLinearMap.adjoint (ExteriorAlgebra.wedgeLeft (R := ℝ) u 0).toContinuousLinearMap ∘L
        (ExteriorAlgebra.wedgeLeft (R := ℝ) u 0).toContinuousLinearMap =
      (‖u‖ ^ 2 : ℝ) • ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, ← LinearMap.adjoint_toContinuousLinearMap]
    simpa [adjoint_wedgeLeft, real_inner_self_eq_norm_sq] using
      LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero (innerₗ V u) u) v

end TauCeti

namespace Orientation

open TauCeti

variable {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))

/-- *Contraction of a Hodge star*: for $`x \in \bigwedge^k V`,
$`\iota_u(\star x) = (-1)^k \star(u \land x)`. -/
theorem koszulDifferential_hodgeStar (u : V) {k l : ℕ} (hkl : k + (l + 1) = finrank ℝ V)
    (hkl' : k + 1 + l = finrank ℝ V) (x : ⋀[ℝ]^k V) :
    koszulDifferential (innerₗ V u) l (o.hodgeStar hkl x) =
      (-1 : ℝ) ^ k • o.hodgeStar hkl' (ExteriorAlgebra.wedgeLeft u k x) := by
  -- Pairing with `y ∈ ⋀ˡ V`, both sides are volumes of top forms: `x ∧ (u ∧ y)` on the left and
  -- `(u ∧ x) ∧ y` on the right, and moving `u` past `x` costs `(-1) ^ k`.
  refine ext_inner_right ℝ fun y ↦ ?_
  set z : ⋀[ℝ]^(finrank ℝ V) V := ⟨_, by
    rw [← hkl']; exact (wedge ℝ V (k + 1) l (ExteriorAlgebra.wedgeLeft u k x) y).property⟩
  have hx : (x : _root_.ExteriorAlgebra ℝ V) * (_root_.ExteriorAlgebra.ι ℝ u * y) =
      (-1 : ℝ) ^ k • (_root_.ExteriorAlgebra.ι ℝ u * x * y) := by
    rw [_root_.ExteriorAlgebra.ι_mul_eq_involute_mul u (x : _root_.ExteriorAlgebra ℝ V),
      ExteriorAlgebra.involute_of_mem_exteriorPower x.property]
    simp [smul_smul, ← mul_pow, mul_assoc]
  -- Both inner products are now volumes of the same top form `z`, up to the sign.
  rw [real_inner_comm, ← inner_wedgeLeft_eq_inner_koszulDifferential, real_inner_comm,
    inner_hodgeStar_apply, real_inner_smul_left, inner_hodgeStar_apply,
    wedgePairing_apply_eq_of_coe_mul_eq _ hkl _ _ ((-1 : ℝ) ^ k • z) (by simp [z, hx]),
    wedgePairing_apply_eq_of_coe_mul_eq _ hkl' _ _ z (by simp [z])]
  simp

/-- *Hodge star of a contraction*: for $`x \in \bigwedge^{k+1} V`,
$`\star(\iota_u x) = (-1)^k u \land \star x`. -/
theorem hodgeStar_koszulDifferential (u : V) {k l : ℕ} (hkl : k + (l + 1) = finrank ℝ V)
    (hkl' : k + 1 + l = finrank ℝ V) (x : ⋀[ℝ]^(k + 1) V) :
    o.hodgeStar hkl (koszulDifferential (innerₗ V u) k x) =
      (-1 : ℝ) ^ k • ExteriorAlgebra.wedgeLeft u l (o.hodgeStar hkl' x) := by
  -- Apply `koszulDifferential_hodgeStar` to `⋆x` and cancel the two double stars.
  have hlk : l + (k + 1) = finrank ℝ V := by omega
  have hlk' : l + 1 + k = finrank ℝ V := by omega
  have h := congrArg (o.hodgeStar hkl)
    (o.koszulDifferential_hodgeStar u hlk hlk' (o.hodgeStar hkl' x))
  simp only [o.hodgeStar_hodgeStar hkl' hlk, map_smul, o.hodgeStar_hodgeStar hlk' hkl,
    smul_smul] at h
  rw [← smul_right_inj (pow_ne_zero ((k + 1) * l) (neg_ne_zero.2 (one_ne_zero (α := ℝ)))), h]
  -- It remains to compare the signs.
  simp only [smul_smul, ← pow_add]
  congr 2
  ring

/-- *The contraction is conjugate to exterior multiplication by the Hodge star*: on
$`\bigwedge^{k+1} V`, $`\iota_u = (-1)^{m k} \star \varepsilon_u \star` with
$`m = \operatorname{finrank}(\mathbb{R}, V)`. For $`p = k + 1` the sign is $`(-1)^{m (p + 1)}`, the
pointwise form of $`d^* = (-1)^{m(p+1)+1} \star d \star` on $`p`-forms. -/
theorem koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar (u : V) {k l : ℕ}
    (hkl : k + 1 + l = finrank ℝ V) (hlk : l + 1 + k = finrank ℝ V) (x : ⋀[ℝ]^(k + 1) V) :
    koszulDifferential (innerₗ V u) k x =
      (-1 : ℝ) ^ (finrank ℝ V * k) •
        o.hodgeStar hlk (ExteriorAlgebra.wedgeLeft u l (o.hodgeStar hkl x)) := by
  -- Apply `koszulDifferential_hodgeStar` to `⋆x` and cancel the double star on the left.
  have h := o.koszulDifferential_hodgeStar u (by omega : l + (k + 1) = finrank ℝ V) hlk
    (o.hodgeStar hkl x)
  rw [o.hodgeStar_hodgeStar hkl (by omega), map_smul] at h
  rw [← smul_right_inj (pow_ne_zero ((k + 1) * l) (neg_ne_zero.2 (one_ne_zero (α := ℝ)))), h,
    smul_smul, ← pow_add, ← hkl]
  -- The signs agree: `(k + 1) l + (k + 1 + l) k = l + 2 (k l + j)` where `k (k + 1) = 2 j`.
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have he : (k + 1) * l + (k + 1 + l) * k = l + 2 * (k * l + j) := by nlinarith [hj]
  simp [he, pow_add, pow_mul]

/-- *The contraction of a self-dual two-vector is the Hodge star of a wedge*: in dimension four, if
$`\star\beta = \beta` then $`u \lrcorner \beta = \star(u \land \beta)`, with $`u \lrcorner \beta`
the vector {lean}`TauCeti.twoVectorContraction β u` read in $`\bigwedge^1 V`. -/
theorem ι_twoVectorContraction_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    {β : ⋀[ℝ]^2 V} (hβ : o.hodgeStar hkl β = β) (u : V) :
    _root_.ExteriorAlgebra.ι ℝ (twoVectorContraction β u) =
      (o.hodgeStar (k := 2 + 1) (l := 1) hkl (ExteriorAlgebra.wedgeLeft u 2 β) :
        _root_.ExteriorAlgebra ℝ V) := by
  have h := o.koszulDifferential_hodgeStar u hkl hkl β
  rw [hβ] at h
  rw [ι_twoVectorContraction, ← coe_koszulDifferential_apply, h]
  simp

/-- *A closed self-dual two-form is coclosed, pointwise*: in dimension four, if the two-vectors
$`\beta_k` are self-dual and $`\sum_k u_k \land \beta_k = 0`, then
$`\sum_k u_k \lrcorner \beta_k = 0`. -/
theorem sum_twoVectorContraction_eq_zero_of_hodgeStar_eq_self (hkl : 2 + 2 = finrank ℝ V)
    {ι : Type*} {s : Finset ι} {β : ι → ⋀[ℝ]^2 V} (hβ : ∀ k ∈ s, o.hodgeStar hkl (β k) = β k)
    {u : ι → V} (h : ∑ k ∈ s, ExteriorAlgebra.wedgeLeft (u k) 2 (β k) = 0) :
    ∑ k ∈ s, twoVectorContraction (β k) (u k) = 0 := by
  apply (_root_.ExteriorAlgebra.ι_leftInverse (R := ℝ) (M := V)).injective
  rw [map_sum, map_zero, Finset.sum_congr rfl fun k hk ↦
    o.ι_twoVectorContraction_of_hodgeStar_eq_self hkl (hβ k hk) (u k), ← Submodule.coe_sum,
    ← map_sum, h, map_zero, Submodule.coe_zero]

end Orientation
