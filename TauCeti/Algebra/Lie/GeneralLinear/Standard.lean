/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.GeneralLinear.Carrier
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard $`\operatorname{gl}(n)`-module and its dual

The standard module of $`\operatorname{gl}(n, R) = \operatorname{Matrix}(n, n, R)` is the coordinate
space $`n \to R`, with a matrix acting by multiplication on vectors; this is Mathlib's
{name}`Matrix.instLieRingModuleForall`, whose bracket is $`[A, v] = A v`. Its dual
{name}`Module.Dual` of $`n \to R` over $`R` carries the contragredient action
$`[A, f](v) = -f(A v)` of {name}`Module.Dual.instLieRingModule`. This file computes the action of
the matrix units on both, and identifies both with named irreducible carriers
{name}`TauCeti.glIrreducible`.

Writing $`\varepsilon_t`, the tuple {name}`Pi.single` with value $`1` at $`t`, for the coordinate
tuples, the standard basis vector {name}`Pi.single` (at $`t`, with value $`1`) of $`n \to R` has
weight $`\varepsilon_t` and the dual basis functional {name}`LinearMap.proj` at $`t` has weight
$`-\varepsilon_t`. The identity matrix spans the centre of $`\operatorname{gl}(n, R)` and acts by
$`1` on the standard module and by $`-1` on its dual, so away from characteristic two the two
modules are not isomorphic ({forward}`TauCeti.isEmpty_lieModuleEquiv_dual_pi`). This is why, over a
characteristic-zero field, the dual standard module carries a Pieri rule
$`V^* \otimes L(\mu) \cong \bigoplus_t L(\mu - \varepsilon_t)` of its own rather than inheriting the
one for the standard module, the sum running only over those $`t` for which $`\mu - \varepsilon_t`
is dominant integral (for $`\mu = 0` only $`t = \mathrm{last}` survives, recovering
$`V^* \cong L(-\varepsilon_{\mathrm{last}})`). That decomposition is not proved here, only the
description of $`V^*` which it presupposes.

In the matrix unit positive system of {module}`TauCeti.Algebra.Lie.GeneralLinear.Borel` the raising
matrix units move a standard basis vector _down_ the order and a dual basis functional _up_ it. The
highest weight vector of the standard module is therefore the basis vector at the least index, of
weight $`\varepsilon_{\mathrm{first}}`, while the highest weight vector of the dual is the
functional at the _greatest_ index, of weight $`-\varepsilon_{\mathrm{last}}`. Both modules are
irreducible — the standard one because the matrix unit $`E_{st}` carries a vector with nonzero
$`t`-th coordinate to a multiple of the $`s`-th basis vector, the dual one by
{name}`TauCeti.LieModule.isIrreducible_dual` — so for {forward_lean}`Fin (N + 1)` over a
characteristic-zero field each is _the_ irreducible of its highest weight:

$`(\operatorname{Fin}(N + 1) \to K) \cong L(\varepsilon_0)` and
$`\operatorname{Dual}_K(\operatorname{Fin}(N + 1) \to K) \cong L(-\varepsilon_{\mathrm{last}})`.

Both weights are dominant: dominance of $`\operatorname{gl}` weights is a condition on consecutive
differences, and each of $`\varepsilon_0` and $`-\varepsilon_{\mathrm{last}}` is constant apart from
a single drop by one — at the first consecutive step for $`\varepsilon_0`, at the last for
$`-\varepsilon_{\mathrm{last}}`, and nowhere at all when $`N = 0`.

## Main results

* {forward}`TauCeti.lie_single_one_pi` and {forward}`TauCeti.lie_single_one_dual`: the action of the
  matrix unit $`E_{ij}` on a vector of the standard module and on a dual basis functional.
* {forward}`TauCeti.one_lie_pi` and {forward}`Module.Dual.one_lie_pi`: the identity matrix, which
  spans the centre of $`\operatorname{gl}(n, R)`, acts by $`1` on the standard module and by $`-1`
  on its dual.
* {forward}`TauCeti.isGlHighestWeightVector_pi_single` and
  {forward}`TauCeti.isGlHighestWeightVector_proj`: the basis vector at a least index is a highest
  weight vector of weight $`\varepsilon_t`, and the dual basis functional at a greatest index is one
  of weight $`-\varepsilon_t`.
* {forward}`TauCeti.isIrreducible_pi` and {forward}`TauCeti.isIrreducible_dual_pi`: *both modules
  are irreducible* over a field, as soon as the index type is nonempty.
* {forward}`TauCeti.isEmpty_lieModuleEquiv_dual_pi`: *the standard module is not isomorphic to its
  dual* outside characteristic two.
* {forward}`TauCeti.isGlDominantIntegral_pi_single_zero` and
  {forward}`TauCeti.isGlDominantIntegral_neg_pi_single_last`: the two highest weights are dominant
  integral.
* {forward}`TauCeti.nonempty_lieModuleEquiv_glIrreducible_pi` and
  {forward}`TauCeti.nonempty_lieModuleEquiv_glIrreducible_dual_pi`: *the standard module is
  $`L(\varepsilon_0)` and its dual is $`L(-\varepsilon_{\mathrm{last}})`*, with
  {forward}`TauCeti.finrank_glIrreducible_pi_single_zero` and
  {forward}`TauCeti.finrank_glIrreducible_neg_pi_single_last` reading off that both have dimension
  $`N + 1`.

## References

* W. Fulton, J. Harris, _Representation Theory: A First Course_, Springer GTM 129 (1991), §15.1 and
  §15.3.
-/

public section

namespace TauCeti

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-! ### The matrix units on the standard module and on its dual -/

section CommRing

variable {R : Type*} [CommRing R] {n : Type*} [DecidableEq n] [Fintype n]

/-- *A matrix unit on the standard module.* The matrix unit $`E_{ij}` sends a vector {lean}`v` of
$`n \to R` to the {lean}`j`-th coordinate of {lean}`v` placed in the {lean}`i`-th slot. -/
theorem lie_single_one_pi (i j : n) (v : n → R) :
    ⁅(Matrix.single i j (1 : R) : Matrix n n R), v⁆ = Pi.single i (v j) := by
  rw [Matrix.lie_apply, Matrix.single_mulVec_eq, one_mul,
    ← Pi.single_smul' i (v j) (1 : R), smul_eq_mul, mul_one]

/-- *A matrix unit on the dual standard module.* Against the contragredient action the matrix unit
$`E_{ij}` sends the dual basis functional at {lean}`i` to minus the one at {lean}`j`, and kills the
dual basis functional at every other index. -/
@[simp]
theorem lie_single_one_dual (i j t : n) :
    ⁅(Matrix.single i j (1 : R) : Matrix n n R), (LinearMap.proj t : Dual R (n → R))⁆ =
      if i = t then -(LinearMap.proj j : Dual R (n → R)) else 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.Dual.lie_apply, lie_single_one_pi]
  by_cases h : i = t
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- *The identity matrix acts by one on the standard module.* The identity spans the centre of
$`\operatorname{gl}(n, R)`, so this is the central weight of the standard module. -/
theorem one_lie_pi (v : n → R) : ⁅(1 : Matrix n n R), v⁆ = v := by
  rw [Matrix.lie_apply, Matrix.one_mulVec]

/-- *The identity matrix acts by minus one on the dual standard module*: the central weight of
the dual is the negative of that of the standard module. -/
@[simp]
theorem _root_.Module.Dual.one_lie_pi (f : Dual R (n → R)) :
    ⁅(1 : Matrix n n R), f⁆ = -f := by
  refine LinearMap.ext fun v => ?_
  rw [Module.Dual.lie_apply, TauCeti.one_lie_pi, LinearMap.neg_apply]

/-- *The weight of a standard basis vector.* The diagonal matrix unit $`E_{ii}` scales the basis
vector {name}`Pi.single` (at $`t`, with value $`1`) by the {lean}`i`-th entry of the coordinate
tuple $`\varepsilon_t` = {lean}`(Pi.single t (1 : R) : n → R)`, so that basis vector is a weight
vector of weight $`\varepsilon_t`. -/
theorem lie_single_self_pi_single (i t : n) :
    ⁅(Matrix.single i i (1 : R) : Matrix n n R), (Pi.single t (1 : R) : n → R)⁆ =
      (Pi.single t (1 : R) : n → R) i • (Pi.single t (1 : R) : n → R) := by
  rw [lie_single_one_pi, Pi.single_apply]
  by_cases h : i = t
  · subst h
    simp
  · simp [h]

/-- *The weight of a dual basis functional.* The diagonal matrix unit $`E_{ii}` scales the dual
basis functional at {lean}`t` by the {lean}`i`-th entry of $`-\varepsilon_t`, so that functional is
a weight vector of weight $`-\varepsilon_t`. -/
theorem lie_single_self_proj (i t : n) :
    ⁅(Matrix.single i i (1 : R) : Matrix n n R), (LinearMap.proj t : Dual R (n → R))⁆ =
      (-(Pi.single t (1 : R)) : n → R) i • (LinearMap.proj t : Dual R (n → R)) := by
  refine LinearMap.ext fun v => ?_
  rw [Module.Dual.lie_apply, lie_single_one_pi]
  by_cases h : i = t
  · subst h
    simp
  · simp [h, Ne.symm h]

variable [Nontrivial R] [LinearOrder n]

/-- *The highest weight vector of the standard module.* The raising matrix units move a standard
basis vector down the order, so the basis vector at a least index {lean}`t` is annihilated by all of
them, and is a highest weight vector of weight $`\varepsilon_t`. -/
theorem isGlHighestWeightVector_pi_single {t : n} (ht : ∀ i, t ≤ i) :
    IsGlHighestWeightVector (Pi.single t (1 : R)) (Pi.single t (1 : R) : n → R) := by
  refine isGlHighestWeightVector_iff.mpr
    ⟨fun h => ?_, fun i => lie_single_self_pi_single i t, ?_⟩
  · simpa using congrFun h t
  · intro i j hij
    rw [lie_single_one_pi, Pi.single_eq_of_ne ((ht i).trans_lt hij).ne', Pi.single_zero]

/-- *The highest weight vector of the dual standard module.* The raising matrix units move a dual
basis functional up the order, so the functional at a greatest index {lean}`t` is annihilated by all
of them, and is a highest weight vector of weight $`-\varepsilon_t`. -/
theorem isGlHighestWeightVector_proj {t : n} (ht : ∀ i, i ≤ t) :
    IsGlHighestWeightVector (-(Pi.single t (1 : R)))
      (LinearMap.proj t : Dual R (n → R)) := by
  refine isGlHighestWeightVector_iff.mpr
    ⟨fun h => ?_, fun i => lie_single_self_proj i t, ?_⟩
  · simpa using congr($h (Pi.single t (1 : R)))
  · intro i j hij
    rw [lie_single_one_dual, ite_eq_right (hij.trans_le (ht j)).ne]

end CommRing

/-! ### Irreducibility -/

section Field

variable {K : Type u} [Field K] {n : Type*} [DecidableEq n] [Fintype n] [Nonempty n]

/-- *The standard module is irreducible.* Over a field, and as soon as the index type is
nonempty, the coordinate space $`n \to K` has no Lie submodule other than $`\bot` and $`\top`. -/
theorem isIrreducible_pi : _root_.LieModule.IsIrreducible K (Matrix n n K) (n → K) := by
  refine _root_.LieModule.IsIrreducible.mk fun N hN => ?_
  -- A nonzero vector `v` of `N` has some nonzero coordinate `v t`, and the matrix unit `E_{st}`
  -- carries `v` to `v t` times the `s`-th basis vector; dividing by `v t` puts the whole standard
  -- basis in `N`.
  obtain ⟨v, hvN, hv⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt (LieSubmodule.toSubmodule_eq_bot N).mp hN)
  obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
    rw [Function.ne_iff] at hv
    simpa using hv
  have hbasis (s : n) : (Pi.single s (1 : K) : n → K) ∈ N := by
    have hlie : ⁅(Matrix.single s t (1 : K) : Matrix n n K), v⁆ ∈ N :=
      N.lie_mem ((LieSubmodule.mem_toSubmodule N).mp hvN)
    have hmem := SMulMemClass.smul_mem (v t)⁻¹ hlie
    rwa [lie_single_one_pi, ← Pi.single_smul' s (v t)⁻¹ (v t), smul_eq_mul,
      inv_mul_cancel₀ ht] at hmem
  rw [← LieSubmodule.toSubmodule_eq_top]
  exact (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun K n)).mpr fun s => by
    simpa using hbasis s

/-- *The dual standard module is irreducible.* Over a field, and as soon as the index type is
nonempty, the contragredient module {lean}`Module.Dual K (n → K)` has no Lie submodule other than
$`\bot` and $`\top`. -/
theorem isIrreducible_dual_pi :
    _root_.LieModule.IsIrreducible K (Matrix n n K) (Dual K (n → K)) :=
  have := isIrreducible_pi (K := K) (n := n)
  TauCeti.LieModule.isIrreducible_dual

/-- *The standard module is not isomorphic to its dual* away from characteristic two. The
identity matrix acts by $`1` on the standard module and by $`-1` on its dual, so an equivalence
would halve every vector to zero. -/
theorem isEmpty_lieModuleEquiv_dual_pi (h2 : (2 : K) ≠ 0) :
    IsEmpty ((n → K) ≃ₗ⁅K, Matrix n n K⁆ Dual K (n → K)) := by
  refine ⟨fun e => ?_⟩
  have hv : (Pi.single (Classical.arbitrary n) (1 : K) : n → K) ≠ 0 := fun h => by
    simpa using congrFun h (Classical.arbitrary n)
  have hlie := LieModuleHom.map_lie (e : (n → K) →ₗ⁅K, Matrix n n K⁆ Dual K (n → K))
    (1 : Matrix n n K) (Pi.single (Classical.arbitrary n) (1 : K))
  simp only [LieModuleEquiv.coe_coe] at hlie
  rw [one_lie_pi, Module.Dual.one_lie_pi] at hlie
  have h0 : (2 : K) • e (Pi.single (Classical.arbitrary n) (1 : K)) = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← hlie, sub_self]
  refine hv (e.injective ?_)
  rw [map_zero]
  exact (smul_eq_zero.mp h0).resolve_left h2

end Field

/-! ### Dominance of the two highest weights -/

section Dominant

variable {R : Type*} [CommRing R] [CharZero R] (N : ℕ)

/-- *The highest weight of the standard module is dominant*: $`\varepsilon_0` drops by one at the
first consecutive step — of which there is none when $`N = 0` — and is constant afterwards. -/
theorem isGlDominantIntegral_pi_single_zero :
    IsGlDominantIntegral (Pi.single (0 : Fin (N + 1)) (1 : R)) := by
  rw [isGlDominantIntegral_iff]
  intro i j hij
  have hj : j ≠ 0 := fun h => by simp [h] at hij
  by_cases hi : i = 0
  · exact ⟨1, by simp [hi, hj]⟩
  · exact ⟨0, by simp [hi, hj]⟩

/-- *The highest weight of the dual standard module is dominant*: $`-\varepsilon_{\mathrm{last}}` is
constant $`0` and drops to $`-1` at the last consecutive step, of which there is none when $`N = 0`.
-/
theorem isGlDominantIntegral_neg_pi_single_last :
    IsGlDominantIntegral (-(Pi.single (Fin.last N) (1 : R))) := by
  rw [isGlDominantIntegral_iff]
  intro i j hij
  have hi : i ≠ Fin.last N := by
    intro h
    have := j.isLt
    rw [h, Fin.val_last] at hij
    omega
  by_cases hj : j = Fin.last N
  · exact ⟨1, by simp [hi, hj]⟩
  · exact ⟨0, by simp [hi, hj]⟩

end Dominant

/-! ### The two named irreducible carriers -/

section Carrier

variable {K : Type u} [Field K] [CharZero K] (N : ℕ)

/-- *The standard module is the named irreducible $`L(\varepsilon_0)`.* -/
theorem nonempty_lieModuleEquiv_glIrreducible_pi :
    Nonempty ((Fin (N + 1) → K) ≃ₗ⁅K, Matrix (Fin (N + 1)) (Fin (N + 1)) K⁆
      glIrreducible (N + 1) (Pi.single (0 : Fin (N + 1)) (1 : K))) :=
  have := isIrreducible_pi (K := K) (n := Fin (N + 1))
  nonempty_lieModuleEquiv_glIrreducible (isGlDominantIntegral_pi_single_zero N)
    (isGlHighestWeightVector_pi_single Fin.zero_le)

/-- *The dual standard module is the named irreducible $`L(-\varepsilon_{\mathrm{last}})`.* -/
theorem nonempty_lieModuleEquiv_glIrreducible_dual_pi :
    Nonempty (Dual K (Fin (N + 1) → K) ≃ₗ⁅K, Matrix (Fin (N + 1)) (Fin (N + 1)) K⁆
      glIrreducible (N + 1) (-(Pi.single (Fin.last N) (1 : K)))) :=
  have := isIrreducible_dual_pi (K := K) (n := Fin (N + 1))
  nonempty_lieModuleEquiv_glIrreducible (isGlDominantIntegral_neg_pi_single_last N)
    (isGlHighestWeightVector_proj Fin.le_last)

/-- $`L(\varepsilon_0)` for $`\operatorname{gl}(N + 1)` has dimension $`N + 1`: it is the standard
module. -/
@[simp]
theorem finrank_glIrreducible_pi_single_zero :
    finrank K (glIrreducible (N + 1) (Pi.single (0 : Fin (N + 1)) (1 : K))) = N + 1 := by
  obtain ⟨e⟩ := nonempty_lieModuleEquiv_glIrreducible_pi (K := K) N
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- $`L(-\varepsilon_{\mathrm{last}})` for $`\operatorname{gl}(N + 1)` has dimension $`N + 1`: it is
the dual standard module. -/
@[simp]
theorem finrank_glIrreducible_neg_pi_single_last :
    finrank K (glIrreducible (N + 1) (-(Pi.single (Fin.last N) (1 : K)))) = N + 1 := by
  obtain ⟨e⟩ := nonempty_lieModuleEquiv_glIrreducible_dual_pi (K := K) N
  rw [← e.toLinearEquiv.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun]

end Carrier

end TauCeti
