/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.ExteriorAlgebra.DegreeScaling
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.LinearAlgebra.ExteriorPower.SesquilinearForm
public import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sesquilinear Gram forms and the Hermitian metric of an exterior algebra

Let $`M` be a module over a commutative ring $`R`, $`\sigma : R \to R` a ring endomorphism, and $`B`
a $`\sigma`-sesquilinear form on $`M`. Assembling the exterior-power Gram forms
{name}`LinearMap.sesqExteriorPower` of $`B` in degree $`n` orthogonally across the grading
$`\bigwedge M = \bigoplus_n \bigwedge^n M` gives a basis-free $`\sigma`-sesquilinear Gram form
{forward}`LinearMap.sesqExteriorAlgebra` of $`B` on the whole exterior algebra
{name}`ExteriorAlgebra` of $`M` over $`R`:

* on homogeneous elements of distinct degrees $`p \ne q`, {forward}`LinearMap.sesqExteriorAlgebra`
  of $`B` vanishes;
* on pure wedges of degree $`n` (including degree zero, where it sends $`1, 1` to the empty
  determinant $`1`), {forward}`LinearMap.sesqExteriorAlgebra` of $`B` evaluates to the Gram
  determinant $`\det(B(v(i), w(j)))`;
* exterior multiplication by $`x` is adjoint to contraction by $`B(x)`,
  $`\operatorname{sesqExteriorAlgebra}_B(x \wedge s, t) = \operatorname{sesqExteriorAlgebra}_B(s, B(x) \lrcorner t)`,
  without any basis or finiteness assumption.

When $`M` has a finite ordered basis $`b`, the coordinate form {name}`Matrix.toLinearMapₛₗ₂` of
the identity matrix in the increasing wedge basis {name}`Module.Basis.ExteriorAlgebra` of $`b`,
which makes that basis orthonormal, equals {forward}`LinearMap.sesqExteriorAlgebra` of the form
{name}`Matrix.toLinearMapₛₗ₂` of the identity matrix in $`b`, so it inherits degree
orthogonality, the Gram-determinant formula, left creation–annihilation adjointness,
basis-independence, and degree-scaling adjointness directly for any ring endomorphism $`\sigma`
(while right creation–annihilation adjointness
{forward (full := LinearMap.sesqExteriorAlgebra_ι_mul_right)}`sesqExteriorAlgebra_ι_mul_right` holds
when $`\sigma` is involutive, so that the $`\sigma`-sesquilinear form {name}`Matrix.toLinearMapₛₗ₂`
of the identity matrix in the basis $`b` is $`\sigma`-Hermitian).

## Main definitions

* {forward}`LinearMap.sesqExteriorAlgebra`: the basis-free $`\sigma`-sesquilinear Gram form on
  {name}`ExteriorAlgebra` of $`M` over $`R`.

## Main results

* {forward}`LinearMap.sesqExteriorAlgebra_coe_left`,
  {forward}`LinearMap.sesqExteriorAlgebra_coe_right`,
  {forward}`LinearMap.sesqExteriorAlgebra_coe_coe`,
  {forward}`LinearMap.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne`, and
  {forward}`LinearMap.eq_sesqExteriorAlgebra_iff`: projection formulas, restriction to
  $`\bigwedge^n_R M`, orthogonality of distinct exterior powers, and uniqueness characterization.
* {forward}`LinearMap.sesqExteriorAlgebra_ιMulti_ιMulti`: the Gram-determinant formula on pure
  wedges in every degree.
* {forward}`LinearMap.sesqExteriorAlgebra_ι_mul_left` and
  {forward}`LinearMap.sesqExteriorAlgebra_ι_mul_right`: basis-free creation–annihilation
  adjointness.
* {forward}`LinearMap.IsSymm.sesqExteriorAlgebra`: $`\sigma`-Hermitian symmetry when $`\sigma` is
  involutive.
* {forward}`Module.Basis.toLinearMapₛₗ₂_exteriorAlgebra_one`: the wedge-basis form equals
  {forward}`LinearMap.sesqExteriorAlgebra` of the form {name}`Matrix.toLinearMapₛₗ₂` of the
  identity matrix in $`b`.

## References

* W. Greub, _Multilinear Algebra_, 2nd ed., Springer (1978), Chapter 5.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §5.
* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_, 3rd ed., World Scientific (2020),
  §2.2.4.
-/

public section

open CliffordAlgebra Matrix TauCeti.ExteriorAlgebra
open scoped DirectSum

namespace LinearMap

variable {R M M' : Type*} [CommRing R] {σ : R →+* R}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- The basis-free {lean}`σ`-sesquilinear Gram form on {lean}`ExteriorAlgebra R M` induced by
{lean}`B : M →ₛₗ[σ] M →ₗ[R] R`: the orthogonal direct sum of {name}`LinearMap.sesqExteriorPower` of
$`B` in degree $`n` across the homogeneous exterior powers $`\bigwedge^n_R M`. -/
noncomputable def sesqExteriorAlgebra (B : M →ₛₗ[σ] M →ₗ[R] R) :
    _root_.ExteriorAlgebra R M →ₛₗ[σ] _root_.ExteriorAlgebra R M →ₗ[R] R :=
  let Φ : (⨁ n, ⋀[R]^n M) →ₗ[R] (_root_.ExteriorAlgebra R M →ₛₗ[σ] R) :=
    DirectSum.toModule R ℕ (_root_.ExteriorAlgebra R M →ₛₗ[σ] R) fun n ↦
      (B.sesqExteriorPower n).flip.compl₂ (TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) n)
  (Φ.comp (DirectSum.decomposeLinearEquiv (fun n ↦ ⋀[R]^n M)).toLinearMap).flip

/-- Pairing an arbitrary element with a homogeneous element of degree {lean}`n` projects the first
argument onto {lean}`⋀[R]^n M` and evaluates {lean}`B.sesqExteriorPower n`. -/
theorem sesqExteriorAlgebra_coe_right (B : M →ₛₗ[σ] M →ₗ[R] R) {n : ℕ}
    (x : _root_.ExteriorAlgebra R M) (y : ⋀[R]^n M) :
    B.sesqExteriorAlgebra x (y : _root_.ExteriorAlgebra R M) =
      B.sesqExteriorPower n (TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) n x) y := by
  simp [sesqExteriorAlgebra]

/-- Pairing a homogeneous element of degree {lean}`n` with an arbitrary element projects the second
argument onto {lean}`⋀[R]^n M` and evaluates {lean}`B.sesqExteriorPower n`. -/
theorem sesqExteriorAlgebra_coe_left (B : M →ₛₗ[σ] M →ₗ[R] R) {n : ℕ}
    (x : ⋀[R]^n M) (y : _root_.ExteriorAlgebra R M) :
    B.sesqExteriorAlgebra (x : _root_.ExteriorAlgebra R M) y =
      B.sesqExteriorPower n x (TauCeti.homogeneousProj (fun k ↦ ⋀[R]^k M) n y) := by
  induction y using DirectSum.Decomposition.inductionOn fun m ↦ ⋀[R]^m M with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
  | @homogeneous m y =>
    rcases eq_or_ne n m with rfl | hnm
    · rw [sesqExteriorAlgebra_coe_right,
        TauCeti.homogeneousProj_apply_of_mem (fun k ↦ ⋀[R]^k M) x.property,
        TauCeti.homogeneousProj_apply_of_mem (fun k ↦ ⋀[R]^k M) y.property]
    · rw [sesqExteriorAlgebra_coe_right,
        TauCeti.homogeneousProj_apply_of_mem_ne (fun k ↦ ⋀[R]^k M) x.property hnm,
        TauCeti.homogeneousProj_apply_of_mem_ne (fun k ↦ ⋀[R]^k M) y.property hnm.symm,
        map_zero, LinearMap.zero_apply, map_zero]

/-- On homogeneous elements of the same degree {lean}`n`, {lean}`B.sesqExteriorAlgebra` agrees with
{lean}`B.sesqExteriorPower n`. -/
@[simp]
theorem sesqExteriorAlgebra_coe_coe (B : M →ₛₗ[σ] M →ₗ[R] R) {n : ℕ} (x y : ⋀[R]^n M) :
    B.sesqExteriorAlgebra (x : _root_.ExteriorAlgebra R M) (y : _root_.ExteriorAlgebra R M) =
      B.sesqExteriorPower n x y := by
  rw [sesqExteriorAlgebra_coe_right,
    TauCeti.homogeneousProj_apply_of_mem (fun k ↦ ⋀[R]^k M) x.property]

/-- *Distinct exterior powers are orthogonal* for {lean}`B.sesqExteriorAlgebra`. -/
theorem sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne (B : M →ₛₗ[σ] M →ₗ[R] R)
    {p q : ℕ} (hpq : p ≠ q) {s t : _root_.ExteriorAlgebra R M}
    (hs : s ∈ ⋀[R]^p M) (ht : t ∈ ⋀[R]^q M) :
    B.sesqExteriorAlgebra s t = 0 := by
  rw [sesqExteriorAlgebra_coe_right B s ⟨t, ht⟩,
    TauCeti.homogeneousProj_apply_of_mem_ne (fun k ↦ ⋀[R]^k M) hs hpq, map_zero,
    LinearMap.zero_apply]

/-- A {lean}`σ`-sesquilinear form on {lean}`ExteriorAlgebra R M` equals
{lean}`B.sesqExteriorAlgebra` if and only if it restricts to {name}`LinearMap.sesqExteriorPower` of
$`B` in degree $`n` on each homogeneous exterior power $`\bigwedge^n_R M` and makes distinct
exterior powers orthogonal. -/
theorem eq_sesqExteriorAlgebra_iff {B : M →ₛₗ[σ] M →ₗ[R] R}
    {F : _root_.ExteriorAlgebra R M →ₛₗ[σ] _root_.ExteriorAlgebra R M →ₗ[R] R} :
    F = B.sesqExteriorAlgebra ↔
      (∀ (n : ℕ) (x y : ⋀[R]^n M), F x y = B.sesqExteriorPower n x y) ∧
      (∀ {p q : ℕ}, p ≠ q → ∀ (x : ⋀[R]^p M) (y : ⋀[R]^q M), F x y = 0) := by
  refine ⟨by rintro rfl; exact ⟨fun _ _ _ ↦ sesqExteriorAlgebra_coe_coe B _ _,
      fun hpq x y ↦ B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq x.property
        y.property⟩,
    fun ⟨hsame, hne⟩ ↦ linearMap_ext₂_exteriorPower fun {p q} s t ↦ ?_⟩
  rcases eq_or_ne p q with rfl | hpq
  · rw [hsame, sesqExteriorAlgebra_coe_coe]
  · rw [hne hpq, B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq s.property t.property]

/-- *Gram-determinant formula on the exterior algebra*: in every degree {lean}`n` (including
$`n = 0`), {lean}`B.sesqExteriorAlgebra` evaluates on pure wedges to $`\det(B(v(i), w(j)))`. -/
@[simp]
theorem sesqExteriorAlgebra_ιMulti_ιMulti (B : M →ₛₗ[σ] M →ₗ[R] R) (n : ℕ) (v w : Fin n → M) :
    B.sesqExteriorAlgebra (_root_.ExteriorAlgebra.ιMulti R n v)
        (_root_.ExteriorAlgebra.ιMulti R n w) =
      (Matrix.of fun i j ↦ B (v i) (w j)).det := by
  rw [← exteriorPower.ιMulti_apply_coe, ← exteriorPower.ιMulti_apply_coe,
    sesqExteriorAlgebra_coe_coe, sesqExteriorPower_ιMulti_ιMulti]

/-- The vacuum $`1` is a unit vector for {lean}`B.sesqExteriorAlgebra`:
{lean}`B.sesqExteriorAlgebra 1 1 = 1`. -/
@[simp]
theorem sesqExteriorAlgebra_one_one (B : M →ₛₗ[σ] M →ₗ[R] R) :
    B.sesqExteriorAlgebra 1 1 = 1 := by
  have h1 : (1 : _root_.ExteriorAlgebra R M) = _root_.ExteriorAlgebra.ιMulti R 0 Fin.elim0 := by
    simp [_root_.ExteriorAlgebra.ιMulti_zero_apply]
  rw [h1, sesqExteriorAlgebra_ιMulti_ιMulti, det_isEmpty]

/-- On generators $`\iota R v` and $`\iota R w`, {lean}`B.sesqExteriorAlgebra` recovers
{lean}`B v w`. -/
@[simp]
theorem sesqExteriorAlgebra_ι_ι (B : M →ₛₗ[σ] M →ₗ[R] R) (v w : M) :
    B.sesqExteriorAlgebra (_root_.ExteriorAlgebra.ι R v) (_root_.ExteriorAlgebra.ι R w) =
      B v w := by
  have hι (u : M) : _root_.ExteriorAlgebra.ι R u = _root_.ExteriorAlgebra.ιMulti R 1 ![u] := by
    simp [_root_.ExteriorAlgebra.ιMulti_succ_apply, _root_.ExteriorAlgebra.ιMulti_zero_apply]
  rw [hι v, hι w, sesqExteriorAlgebra_ιMulti_ιMulti, det_unique]
  simp

/-- *Naturality on the exterior algebra*: an {lean}`R`-linear map pulling {lean}`B'` back to
{lean}`B` pulls {lean}`B'.sesqExteriorAlgebra` back to {lean}`B.sesqExteriorAlgebra`. -/
theorem sesqExteriorAlgebra_map_map {B : M →ₛₗ[σ] M →ₗ[R] R} {B' : M' →ₛₗ[σ] M' →ₗ[R] R}
    {f : M →ₗ[R] M'} (hf : ∀ u w, B' (f u) (f w) = B u w) (s t : _root_.ExteriorAlgebra R M) :
    B'.sesqExteriorAlgebra (_root_.ExteriorAlgebra.map f s) (_root_.ExteriorAlgebra.map f t) =
      B.sesqExteriorAlgebra s t := by
  have h : ((B'.sesqExteriorAlgebra.comp (_root_.ExteriorAlgebra.map f).toLinearMap).compl₂
      (_root_.ExteriorAlgebra.map f).toLinearMap) = B.sesqExteriorAlgebra := by
    rw [eq_sesqExteriorAlgebra_iff]
    refine ⟨fun n x y ↦ ?_, fun hpq x y ↦ ?_⟩
    · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        ← exteriorPower.coe_map, sesqExteriorAlgebra_coe_coe, sesqExteriorPower_map_map hf]
    · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        ← exteriorPower.coe_map]
      exact B'.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq
        (Subtype.prop _) (Subtype.prop _)
  exact LinearMap.congr_fun₂ h s t

/-- *Hermitian symmetry on the exterior algebra*: if {lean}`σ` is involutive and {lean}`B` is
{lean}`σ`-Hermitian, then {lean}`B.sesqExteriorAlgebra` is {lean}`σ`-Hermitian. -/
theorem IsSymm.sesqExteriorAlgebra {B : M →ₛₗ[σ] M →ₗ[R] R} (hσ : Function.Involutive σ)
    (hB : B.IsSymm) : B.sesqExteriorAlgebra.IsSymm := by
  let F : _root_.ExteriorAlgebra R M →ₛₗ[σ] _root_.ExteriorAlgebra R M →ₗ[R] R :=
    { toFun s :=
        { toFun t := σ (B.sesqExteriorAlgebra t s)
          map_add' t₁ t₂ := by simp
          map_smul' r t := by simp [hσ r] }
      map_add' s₁ s₂ := LinearMap.ext fun t ↦ by simp
      map_smul' r s := LinearMap.ext fun t ↦ by simp }
  have hF : F = B.sesqExteriorAlgebra := by
    refine eq_sesqExteriorAlgebra_iff.mpr ⟨fun n x y ↦ ?_, fun hpq x y ↦ ?_⟩
    · simp [F, (hB.sesqExteriorPower hσ n).eq]
    · simp [F, B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq.symm y.property
        x.property]
  exact isSymm_def.mpr fun s t ↦ LinearMap.congr_fun₂ hF t s

private theorem sesqExteriorAlgebra_ιMulti_contractLeft_eq_zero (B : M →ₛₗ[σ] M →ₗ[R] R)
    (f : Module.Dual R M) {p q : ℕ} (hpq : p + 1 ≠ q) (u : Fin p → M) (v : Fin q → M) :
    B.sesqExteriorAlgebra (_root_.ExteriorAlgebra.ιMulti R p u)
      (contractLeft (Q := (0 : QuadraticForm R M)) f (_root_.ExteriorAlgebra.ιMulti R q v)) =
        0 := by
  rcases q with _ | q
  · rw [contractLeft_eq_zero_of_mem_exteriorPower_zero f
      (_root_.ExteriorAlgebra.ιMulti_range R 0 ⟨v, rfl⟩), map_zero]
  · exact B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne (by omega)
      (_root_.ExteriorAlgebra.ιMulti_range R p ⟨u, rfl⟩)
      (contractLeft_mem_exteriorPower f (_root_.ExteriorAlgebra.ιMulti_range R (q + 1) ⟨v, rfl⟩))

private theorem sesqExteriorAlgebra_contractLeft_ιMulti_eq_zero (B : M →ₛₗ[σ] M →ₗ[R] R)
    (f : Module.Dual R M) {p q : ℕ} (hpq : p ≠ q + 1) (u : Fin p → M) (v : Fin q → M) :
    B.sesqExteriorAlgebra
      (contractLeft (Q := (0 : QuadraticForm R M)) f (_root_.ExteriorAlgebra.ιMulti R p u))
      (_root_.ExteriorAlgebra.ιMulti R q v) = 0 := by
  rcases p with _ | p
  · rw [contractLeft_eq_zero_of_mem_exteriorPower_zero f
      (_root_.ExteriorAlgebra.ιMulti_range R 0 ⟨u, rfl⟩), map_zero, LinearMap.zero_apply]
  · exact B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne (by omega)
      (contractLeft_mem_exteriorPower f (_root_.ExteriorAlgebra.ιMulti_range R (p + 1) ⟨u, rfl⟩))
      (_root_.ExteriorAlgebra.ιMulti_range R q ⟨v, rfl⟩)

/-- *Basis-free creation–annihilation adjointness*: exterior multiplication by {lean}`x` is adjoint
to contraction by {lean}`B x` with respect to {lean}`B.sesqExteriorAlgebra`, with no basis or
finiteness assumption on {lean}`M`. -/
theorem sesqExteriorAlgebra_ι_mul_left (B : M →ₛₗ[σ] M →ₗ[R] R) (x : M)
    (s t : _root_.ExteriorAlgebra R M) :
    B.sesqExteriorAlgebra (_root_.ExteriorAlgebra.ι R x * s) t =
      B.sesqExteriorAlgebra s (contractLeft (Q := (0 : QuadraticForm R M)) (B x) t) := by
  have key : B.sesqExteriorAlgebra.comp (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R x)) =
      B.sesqExteriorAlgebra.compl₂ (contractLeft (Q := (0 : QuadraticForm R M)) (B x)) := by
    refine LinearMap.ext_on_range (_root_.ExteriorAlgebra.ιMulti_span R M) fun ⟨p, u⟩ ↦ ?_
    refine LinearMap.ext_on_range (_root_.ExteriorAlgebra.ιMulti_span R M) fun ⟨q, v⟩ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mulLeft_apply,
      _root_.ExteriorAlgebra.ι_mul_ιMulti]
    rcases eq_or_ne (p + 1) q with rfl | hpq
    · rw [sesqExteriorAlgebra_ιMulti_ιMulti, Matrix.det_succ_row_zero, contractLeft_ιMulti, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : (Matrix.of fun i k : Fin (p + 1) ↦
          B ((Fin.cons x u : Fin (p + 1) → M) i) (v k)).submatrix Fin.succ j.succAbove =
            Matrix.of fun i k ↦ B (u i) (j.removeNth v k) := by
        ext i k; simp [Fin.removeNth_apply]
      rw [map_smul, sesqExteriorAlgebra_ιMulti_ιMulti, smul_eq_mul, hsub]
      simp only [Matrix.of_apply, Fin.cons_zero]
    · rw [B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq
          (_root_.ExteriorAlgebra.ιMulti_range R (p + 1) ⟨_, rfl⟩)
          (_root_.ExteriorAlgebra.ιMulti_range R q ⟨v, rfl⟩),
        sesqExteriorAlgebra_ιMulti_contractLeft_eq_zero B (B x) hpq u v]
  exact LinearMap.congr_fun₂ key s t

/-- *Basis-free right creation–annihilation adjointness*: when {lean}`B` is {lean}`σ`-Hermitian,
{lean}`B.sesqExteriorAlgebra s (_root_.ExteriorAlgebra.ι R x * t) = B.sesqExteriorAlgebra (contractLeft (Q := (0 : QuadraticForm R M)) (B x) s) t`.
-/
theorem sesqExteriorAlgebra_ι_mul_right {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm) (x : M)
    (s t : _root_.ExteriorAlgebra R M) :
    B.sesqExteriorAlgebra s (_root_.ExteriorAlgebra.ι R x * t) =
      B.sesqExteriorAlgebra (contractLeft (Q := (0 : QuadraticForm R M)) (B x) s) t := by
  have key : B.sesqExteriorAlgebra.compl₂ (LinearMap.mulLeft R (_root_.ExteriorAlgebra.ι R x)) =
      B.sesqExteriorAlgebra.comp (contractLeft (Q := (0 : QuadraticForm R M)) (B x)) := by
    refine LinearMap.ext_on_range (_root_.ExteriorAlgebra.ιMulti_span R M) fun ⟨p, u⟩ ↦ ?_
    refine LinearMap.ext_on_range (_root_.ExteriorAlgebra.ιMulti_span R M) fun ⟨q, v⟩ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mulLeft_apply,
      _root_.ExteriorAlgebra.ι_mul_ιMulti]
    rcases eq_or_ne p (q + 1) with rfl | hpq
    · rw [sesqExteriorAlgebra_ιMulti_ιMulti, Matrix.det_succ_column_zero, contractLeft_ιMulti,
        map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : (Matrix.of fun j k : Fin (q + 1) ↦
          B (u j) ((Fin.cons x v : Fin (q + 1) → M) k)).submatrix i.succAbove Fin.succ =
            Matrix.of fun j k ↦ B (i.removeNth u j) (v k) := by
        ext j k; simp [Fin.removeNth_apply]
      rw [map_smulₛₗ, LinearMap.smul_apply, sesqExteriorAlgebra_ιMulti_ιMulti, smul_eq_mul,
        map_mul, map_pow, map_neg, map_one, hB.eq x (u i), hsub]
      simp only [Matrix.of_apply, Fin.cons_zero]
    · rw [B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq
          (_root_.ExteriorAlgebra.ιMulti_range R p ⟨u, rfl⟩)
          (_root_.ExteriorAlgebra.ιMulti_range R (q + 1) ⟨_, rfl⟩),
        sesqExteriorAlgebra_contractLeft_ιMulti_eq_zero B (B x) hpq u v]
  exact LinearMap.congr_fun₂ key s t

/-- *Basis-free degree-scaling adjointness*: the degree scaling by $`r : R^x` on the left is adjoint
to the degree scaling by {lean}`Units.map σ.toMonoidHom r` on the right. -/
theorem sesqExteriorAlgebra_degreeScaling_left (B : M →ₛₗ[σ] M →ₗ[R] R) (r : Rˣ)
    (s t : _root_.ExteriorAlgebra R M) :
    B.sesqExteriorAlgebra (degreeScaling r s) t =
      B.sesqExteriorAlgebra s (degreeScaling (Units.map σ.toMonoidHom r) t) := by
  have h : B.sesqExteriorAlgebra.comp (degreeScaling r).toLinearMap =
      B.sesqExteriorAlgebra.compl₂ (degreeScaling (Units.map σ.toMonoidHom r)).toLinearMap := by
    refine linearMap_ext₂_exteriorPower fun {p q} x y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, AlgEquiv.toLinearMap_apply,
      degreeScaling_of_mem_exteriorPower _ x.property,
      degreeScaling_of_mem_exteriorPower _ y.property]
    rcases eq_or_ne p q with rfl | hpq
    · simp
    · simp [B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq x.property y.property]
  exact LinearMap.congr_fun₂ h s t

/-- *Basis-free degree-scaling rescaling*: on {lean}`s ∈ ⋀[R]^p M`, {lean}`B.sesqExteriorAlgebra`
rescales under $`\operatorname{degreeScaling}(r)` in both arguments by {lean}`(σ r * r) ^ p`. -/
theorem sesqExteriorAlgebra_degreeScaling_degreeScaling_of_mem_exteriorPower
    (B : M →ₛₗ[σ] M →ₗ[R] R) (r : Rˣ) {p : ℕ} {s : _root_.ExteriorAlgebra R M}
    (hs : s ∈ ⋀[R]^p M) (t : _root_.ExteriorAlgebra R M) :
    B.sesqExteriorAlgebra (degreeScaling r s) (degreeScaling r t) =
      (σ r * r) ^ p * B.sesqExteriorAlgebra s t := by
  rw [degreeScaling_of_mem_exteriorPower r hs, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    map_pow]
  induction t using DirectSum.Decomposition.inductionOn fun q ↦ ⋀[R]^q M with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | @homogeneous q t =>
    rw [degreeScaling_of_mem_exteriorPower r t.property, map_smul, smul_eq_mul]
    rcases eq_or_ne p q with rfl | hpq
    · rw [mul_pow]
      ring
    · simp [B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq hs t.property]

end LinearMap

namespace Module.Basis

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I] (b : _root_.Module.Basis I R M)

/-- *The wedge-basis coordinate form is the exterior Gram form*: for any ring endomorphism
{lean}`σ`, the {lean}`σ`-sesquilinear form making {lean}`b.ExteriorAlgebra` orthonormal equals
{lean}`(toLinearMapₛₗ₂ σ b b 1).sesqExteriorAlgebra`. -/
theorem toLinearMapₛₗ₂_exteriorAlgebra_one (σ : R →+* R) :
    toLinearMapₛₗ₂ σ b.ExteriorAlgebra b.ExteriorAlgebra (1 : Matrix (Finset I) (Finset I) R) =
      (toLinearMapₛₗ₂ σ b b (1 : Matrix I I R)).sesqExteriorAlgebra := by
  refine LinearMap.ext_basis b.ExteriorAlgebra b.ExteriorAlgebra fun S T ↦ ?_
  rw [toLinearMapₛₗ₂_apply_basis, Matrix.one_apply]
  rcases eq_or_ne S.card T.card with hcard | hcard
  · let s : Set.powersetCard I S.card := ⟨S, rfl⟩
    let t : Set.powersetCard I S.card := ⟨T, Set.powersetCard.mem_iff.mpr hcard.symm⟩
    rw [_root_.ExteriorAlgebra.basis_eq_coe_basis b s,
      _root_.ExteriorAlgebra.basis_eq_coe_basis b t,
      LinearMap.sesqExteriorAlgebra_coe_coe, ← b.toLinearMapₛₗ₂_exteriorPower_one,
      toLinearMapₛₗ₂_apply_basis, Matrix.one_apply]
    simp [Subtype.ext_iff, s, t]
  · have hne : S ≠ T := fun h ↦ hcard (congrArg Finset.card h)
    rw [LinearMap.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne _ hcard
      (_root_.ExteriorAlgebra.basis_mem_exteriorPower b S)
      (_root_.ExteriorAlgebra.basis_mem_exteriorPower b T)]
    simp [hne]

end Module.Basis

namespace ExteriorAlgebra

/-- *The Gram-determinant formula for the wedge-basis coordinate form*: on decomposable wedges of
every degree {lean}`p`,
{lean}`toLinearMapₛₗ₂ σ b.ExteriorAlgebra b.ExteriorAlgebra (1 : Matrix (Finset I) (Finset I) R)`
evaluates to the Gram determinant of {lean}`toLinearMapₛₗ₂ σ b b (1 : Matrix I I R)`. -/
theorem toLinearMapₛₗ₂_ιMulti_ιMulti {R M I : Type*} [CommRing R] {σ : R →+* R}
    [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]
    (b : _root_.Module.Basis I R M) (p : ℕ) (x y : Fin p → M) :
    toLinearMapₛₗ₂ σ b.ExteriorAlgebra b.ExteriorAlgebra (1 : Matrix (Finset I) (Finset I) R)
        (_root_.ExteriorAlgebra.ιMulti R p x) (_root_.ExteriorAlgebra.ιMulti R p y) =
      (Matrix.of fun i j ↦
        toLinearMapₛₗ₂ σ b b (1 : Matrix I I R) (x i) (y j)).det := by
  rw [b.toLinearMapₛₗ₂_exteriorAlgebra_one σ, LinearMap.sesqExteriorAlgebra_ιMulti_ιMulti]

end ExteriorAlgebra
