/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousMap.Basic
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Sobolev.Circle.LoopMultiplication
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import scripts.DocRoles

set_option doc.verso true

/-!
# Periodic linear differential operators on the circle Sobolev spaces

Let $`E` be a finite-dimensional complex normed space and
$`S : \operatorname{AddCircle}(T) \to (E \to_{L[\mathbb{R}]} E)` a continuous loop of
_real_-linear maps. The first-order operator

$`L_S \zeta = \zeta' - S \zeta`

acts on $`E`-valued loops of period $`T`. This file realizes it as a bounded real-linear operator
$`H^1(E) \to H^0(E)` between the Fourier-coefficient Sobolev spaces of
{module}`TauCeti.Analysis.Sobolev.Circle.Basic` ({forward}`TauCeti.CircleSobolev.loopOperator`) and
proves that it is a Fredholm operator of index zero whose kernel consists of the classical periodic
solutions of $`\zeta' = S \zeta`. Consequently it is invertible exactly when the equation
$`\zeta' = S \zeta` has no nonzero periodic solution.

Real-linear coefficients are what the linearized Hamiltonian equation along a periodic orbit
produces: in a complex vector space $`E` with its standard complex structure, the linearized
Hamiltonian vector field $`S_t` is real-linear, not complex-linear. The zero-order term is therefore
not a Fourier multiplier. It is defined through continuous representatives: an element of $`H^1` is
a continuous loop, it is multiplied pointwise by $`S`, and the result returns to $`H^0` by its
Fourier coefficients ({name}`TauCeti.CircleSobolev.ofContinuousMap`). This only uses that $`S` is
continuous.

The Fredholm property is a compact perturbation argument. The operator
$`\zeta \mapsto \zeta' + \zeta` is a bijection $`H^{s + 1} \to H^s` for every order $`s`, since it
multiplies the $`n`-th Fourier coefficient by $`1 + 2\pi i n/T`, which is nonzero and has modulus
comparable to $`1 + |n|` ({name}`TauCeti.CircleSobolev.bijective_derivative_add_inclusion`). The
difference between $`L_S` and this isomorphism is $`\zeta \mapsto -(\zeta + S \zeta)`, which factors
through the compact inclusion $`H^1 \to H^{3/4}` (Rellich's theorem,
{name}`TauCeti.CircleSobolev.isCompactOperator_inclusion`) followed by the bounded map
$`H^{3/4} \to C \to H^0`. Hence $`L_S` is Fredholm of index zero, so it is invertible as soon as it
is injective. Its kernel is identified with the periodic solutions of $`\zeta' = S \zeta` by
comparing weak and classical derivatives
({name}`TauCeti.CircleSobolev.hasDerivAt_toContinuousMap_of_derivative_eq`).

## Main definitions

* {name}`TauCeti.CircleSobolev.mulLoop` applied to $`T`, hs and $`S`: for $`s > 1/2`, the bounded
  real-linear map $`H^s(E) \to H^0(E)` multiplying the continuous representative pointwise by $`S`.
* {name}`TauCeti.CircleSobolev.loopOperator` applied to $`T` and $`S`: the operator
  $`\zeta \mapsto \zeta' - S \zeta`, $`H^1(E) \to H^0(E)`.
* {forward}`TauCeti.CircleSobolev.complexLoopOperator`: $`L_S` as a complex-linear operator, for a
  loop $`S` of complex-linear maps ({forward}`TauCeti.CircleSobolev.loopOperator_I_smul`).

## Main statements

* {forward}`TauCeti.CircleSobolev.mulLoop_sub`, {forward}`TauCeti.CircleSobolev.mulLoop_smul`,
  {forward}`TauCeti.CircleSobolev.loopOperator_sub`: the zero-order term and $`L_S` depend linearly
  on the coefficient loop $`S`.
* {forward}`TauCeti.CircleSobolev.mulLoop_const_smul_id`: multiplication by a constant complex
  scalar loop is multiplication by that scalar, so $`L_S` is complex linear for such a loop
  ({forward}`TauCeti.CircleSobolev.loopOperator_const_smul_id_apply_smul`).
* {forward}`TauCeti.CircleSobolev.mulLoop_rotate`,
  {forward}`TauCeti.CircleSobolev.loopOperator_rotate`: the rotation of the circle by $`\theta`
  intertwines $`L_S` with $`L` of the translated loop $`x \mapsto S (x + \theta)`, so $`L_S`
  commutes with the rotation when $`S (x + \theta) = S x`
  ({forward}`TauCeti.CircleSobolev.loopOperator_rotate_of_invariant`).
* {forward}`TauCeti.CircleSobolev.loopOperator_I_smul`: for a loop of complex-linear maps, $`L_S` is
  complex linear.
* {forward}`TauCeti.CircleSobolev.mulLoopL2_inclusion`: on an inner product space, the zero-order
  term is the multiplication by $`S` on all of $`H^0` ({name}`TauCeti.CircleSobolev.mulLoopL2`)
  after the inclusion.
* {forward}`TauCeti.CircleSobolev.isCompactOperator_mulLoop`: the zero-order term is compact.
* {forward}`TauCeti.CircleSobolev.norm_mulLoop_le`: for a loop with $`\|S t\| \le M`, the zero-order
  term has norm at most $`M` for the $`H^0` norms, and
  {forward}`TauCeti.CircleSobolev.norm_sq_le_of_loopOperator` controls the $`H^1` norm of $`a` by
  the $`H^0` norms of $`a` and of $`L_S a`.
* {forward}`TauCeti.CircleSobolev.isFredholm_loopOperator`,
  {forward}`TauCeti.CircleSobolev.index_loopOperator`: $`L_S` is a Fredholm operator of index zero.
* {forward}`TauCeti.CircleSobolev.loopOperator_eq_zero_iff`: the kernel of $`L_S` consists of the
  elements whose continuous representative solves $`\zeta' = S \zeta` classically.
* {forward}`TauCeti.CircleSobolev.isInvertible_loopOperator_iff`: $`L_S` is invertible exactly when
  $`\zeta' = S \zeta` has no nonzero continuous periodic solution.
* {forward}`TauCeti.CircleSobolev.continuous_I_smul_loopOperator`,
  {forward}`TauCeti.CircleSobolev.tendsto_I_smul_loopOperator`: $`i L_S` depends continuously on
  $`S`, and along a path of loops with limits at both ends it differs from $`i L_{S'}` by operators
  bounded through the inclusion $`H^1 \to H^0`, uniformly along the path
  ({forward}`TauCeti.CircleSobolev.exists_forall_norm_I_smul_loopOperator_sub_apply_le`).
* {forward}`TauCeti.CircleSobolev.isFredholm_I_smul_loopOperator`,
  {forward}`TauCeti.CircleSobolev.index_I_smul_loopOperator`,
  {forward}`TauCeti.CircleSobolev.I_smul_loopOperator_sub_smul_const_I`: Fredholmness, index zero,
  and constant-$`I` loop shift of $`I \cdot \operatorname{loopOperator}(T, S)`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the operator $`J_0 \partial_t + S` on $`W^{1,2}(S^1)` and its
  invertibility at nondegenerate orbits).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, Appendix A.1
  (compact perturbations of Fredholm operators).
-/

public section

noncomputable section

open Complex Filter
open ContinuousMap (applyContinuousLinearMap applyContinuousLinearMap_apply)
open scoped Real Topology

namespace TauCeti

namespace CircleSobolev

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (T : ℝ) [hT : Fact (0 < T)] [FiniteDimensional ℂ E]

/-- For $`s > 1/2`, multiplication by a continuous loop {lean}`S` of real-linear maps, as a bounded
real-linear map $`H^s(E) \to H^0(E)`: the continuous representative of $`a` is multiplied pointwise
by {lean}`S`, and the resulting continuous loop is sent to $`H^0(E)` by its Fourier coefficients. -/
def mulLoop (hs : 1 / 2 < s) (S : C(AddCircle T, E →L[ℝ] E)) :
    CircleSobolev s E →L[ℝ] CircleSobolev 0 E :=
  (ofContinuousMap T).restrictScalars ℝ ∘L applyContinuousLinearMap S ∘L
    (toContinuousMap T hs).restrictScalars ℝ

theorem mulLoop_apply (hs : 1 / 2 < s) (S : C(AddCircle T, E →L[ℝ] E)) (a : CircleSobolev s E) :
    mulLoop T hs S a =
      ofContinuousMap T (applyContinuousLinearMap S (toContinuousMap T hs a)) :=
  (rfl)

/-- The zero-order multiplication operator depends continuously in operator norm on its
coefficient loop, with the uniform norm on coefficients. -/
@[fun_prop]
theorem continuous_mulLoop (hs : 1 / 2 < s) :
    Continuous (mulLoop (E := E) T hs) := by
  exact continuous_const.clm_comp
    (ContinuousMap.applyContinuousLinearMap.continuous.clm_comp continuous_const)

/-- Multiplication by {lean}`S` only depends on the continuous representative, so it commutes with
the inclusions between the spaces $`H^s`, $`s > 1/2`. -/
@[simp]
theorem mulLoop_inclusion (ht : 1 / 2 < t) (h : t ≤ s) (S : C(AddCircle T, E →L[ℝ] E))
    (a : CircleSobolev s E) :
    mulLoop T ht S (inclusion h a) = mulLoop T (ht.trans_le h) S a := by
  simp only [mulLoop_apply, toContinuousMap_inclusion]

/-- Multiplication by a loop is additive in the loop. -/
theorem mulLoop_sub (hs : 1 / 2 < s) (S₁ S₂ : C(AddCircle T, E →L[ℝ] E)) :
    mulLoop T hs (S₁ - S₂) = mulLoop T hs S₁ - mulLoop T hs S₂ := by
  ext a : 1
  simp only [mulLoop_apply, map_sub, sub_apply]

/-- Multiplication by a loop is real-homogeneous in the loop. -/
theorem mulLoop_smul (hs : 1 / 2 < s) (c : ℝ) (S : C(AddCircle T, E →L[ℝ] E)) :
    mulLoop T hs (c • S) = c • mulLoop T hs S := by
  ext a : 1
  simp only [mulLoop_apply, map_smul, smul_apply]
  exact (ofContinuousMap T).map_smul_of_tower c _

/-- Multiplication by the constant loop $`z \cdot id`, for a complex scalar {lean}`z`, is
multiplication by {lean}`z` after the inclusion $`H^s \subseteq H^0`. -/
theorem mulLoop_const_smul_id (hs : 1 / 2 < s) (z : ℂ) (a : CircleSobolev s E) :
    mulLoop T hs (ContinuousMap.const _ (z • ContinuousLinearMap.id ℝ E)) a =
      z • inclusion (by linarith) a := by
  rw [← ofContinuousMap_toContinuousMap T hs, ← map_smul, mulLoop_apply]
  congr 1
  ext x
  simp

/-- *Rotation equivariance of the zero-order term.* Multiplication by {lean}`S` intertwines the
rotation by {lean}`θ` with multiplication by the translated loop $`x \mapsto S (x + \theta)`. -/
@[simp]
theorem mulLoop_rotate (hs : 1 / 2 < s) (S : C(AddCircle T, E →L[ℝ] E)) (θ : AddCircle T)
    (a : CircleSobolev s E) :
    mulLoop T hs (S.comp (ContinuousMap.addRight θ)) (rotate θ a) =
      rotate θ (mulLoop T hs S a) := by
  rw [mulLoop_apply, mulLoop_apply, rotate_ofContinuousMap]
  congr 1
  ext x
  simp

/-- *The zero-order term is compact.* For $`s > 1/2`, multiplication by a continuous loop {lean}`S`
is a compact operator $`H^s(E) \to H^0(E)`: it factors through the compact inclusion into $`H^t` for
any $`1/2 < t < s`. -/
theorem isCompactOperator_mulLoop (hs : 1 / 2 < s) (S : C(AddCircle T, E →L[ℝ] E)) :
    IsCompactOperator (mulLoop T hs S) := by
  obtain ⟨t, ht, hts⟩ := exists_between hs
  have hfac : ⇑(mulLoop T hs S) = mulLoop T ht S ∘ inclusion (E := E) hts.le := by
    funext a
    exact (mulLoop_inclusion T ht hts.le S a).symm
  rw [hfac]
  exact (isCompactOperator_inclusion hts).clm_comp (mulLoop T ht S)

/-- The periodic first-order operator $`\zeta \mapsto \zeta' - S \zeta`, as a bounded real-linear
map $`H^1(E) \to H^0(E)`, for a continuous loop {lean}`S` of real-linear maps of {lean}`E`. -/
def loopOperator (S : C(AddCircle T, E →L[ℝ] E)) : CircleSobolev 1 E →L[ℝ] CircleSobolev 0 E :=
  (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num)).restrictScalars ℝ -
    mulLoop T (by norm_num) S

theorem loopOperator_apply (S : C(AddCircle T, E →L[ℝ] E)) (a : CircleSobolev 1 E) :
    loopOperator T S a =
      derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a - mulLoop T (by norm_num) S a :=
  (rfl)

/-- For the zero loop, $`L_0 \zeta = \zeta'` is the derivative. -/
@[simp]
theorem loopOperator_zero :
    loopOperator (E := E) T 0 =
      (derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num)).restrictScalars ℝ := by
  ext a : 1
  simp [loopOperator_apply, mulLoop_apply]

/-- *Complex-linear loops give complex-linear operators.* If every $`S(t)` commutes with
multiplication by {name}`I`, so does $`L_S \zeta = \zeta' - S \zeta`. -/
theorem loopOperator_I_smul {S : C(AddCircle T, E →L[ℝ] E)}
    (hS : ∀ t v, S t (I • v) = I • S t v) (a : CircleSobolev 1 E) :
    loopOperator T S (I • a) = I • loopOperator T S a := by
  have h : applyContinuousLinearMap S (toContinuousMap T (by norm_num) (I • a)) =
      I • applyContinuousLinearMap S (toContinuousMap T (by norm_num) a) := by
    ext t
    simp [hS]
  rw [loopOperator_apply, loopOperator_apply, mulLoop_apply, mulLoop_apply, map_smul, h,
    map_smul, smul_sub]

/-- Subtracting {lean}`S₂` from the coefficient loop adds multiplication by {lean}`S₂` to $`L_S`. -/
theorem loopOperator_sub (S₁ S₂ : C(AddCircle T, E →L[ℝ] E)) :
    loopOperator T (S₁ - S₂) = loopOperator T S₁ + mulLoop T (by norm_num) S₂ := by
  rw [loopOperator, loopOperator, mulLoop_sub]
  abel

/-- *Complex linearity for a constant complex scalar loop.* For $`z : \mathbb{C}`, the operator
$`\zeta \mapsto \zeta' - z \zeta` commutes with multiplication by complex scalars. -/
theorem loopOperator_const_smul_id_apply_smul (z c : ℂ) (a : CircleSobolev 1 E) :
    loopOperator T (ContinuousMap.const _ (z • ContinuousLinearMap.id ℝ E)) (c • a) =
      c • loopOperator T (ContinuousMap.const _ (z • ContinuousLinearMap.id ℝ E)) a := by
  simp only [loopOperator_apply, mulLoop_const_smul_id T (s := 1) (by norm_num), map_smul,
    smul_sub, smul_comm z c]

/-- *Rotation equivariance.* If $`\zeta' - S \zeta = \eta`, then the rotated loop
$`x \mapsto \zeta (x + \theta)` solves the equation of the translated loop
$`x \mapsto S (x + \theta)` with right side $`x \mapsto \eta (x + \theta)`. In particular $`L_S`
commutes with the rotation by {lean}`θ` when $`S (x + \theta) = S x`
({forward}`TauCeti.CircleSobolev.loopOperator_rotate_of_invariant`). -/
@[simp]
theorem loopOperator_rotate (S : C(AddCircle T, E →L[ℝ] E)) (θ : AddCircle T)
    (a : CircleSobolev 1 E) :
    loopOperator T (S.comp (ContinuousMap.addRight θ)) (rotate θ a) =
      rotate θ (loopOperator T S a) := by
  rw [loopOperator_apply, loopOperator_apply, mulLoop_rotate, derivative_rotate, map_sub]

/-- If the loop {lean}`S` is invariant under the rotation by {lean}`θ`, $`S (x + \theta) = S x`,
then $`L_S` commutes with that rotation. -/
theorem loopOperator_rotate_of_invariant {S : C(AddCircle T, E →L[ℝ] E)} {θ : AddCircle T}
    (hS : ∀ x, S (x + θ) = S x) (a : CircleSobolev 1 E) :
    loopOperator T S (rotate θ a) = rotate θ (loopOperator T S a) := by
  have hS' : S.comp (ContinuousMap.addRight θ) = S := by
    ext1 x
    simp [hS]
  rw [← loopOperator_rotate, hS']

/-- The periodic first-order operator depends continuously in operator norm on its
coefficient loop, with the uniform norm on coefficients. -/
@[fun_prop]
theorem continuous_loopOperator : Continuous (loopOperator (E := E) T) :=
  continuous_const.sub (continuous_mulLoop T (by norm_num))

/-- The operators $`i L_{S(s)}` of a family of loops {lean}`S` converge to $`i L_{S'}` for the limit
loop {lean}`S'`. -/
theorem tendsto_I_smul_loopOperator {α : Type*} {l : Filter α} {S : α → C(AddCircle T, E →L[ℝ] E)}
    {S' : C(AddCircle T, E →L[ℝ] E)} (h : Tendsto S l (𝓝 S')) :
    Tendsto (fun s ↦ I • loopOperator T (S s)) l (𝓝 (I • loopOperator T S')) :=
  (((continuous_loopOperator T).tendsto S').comp h).const_smul I

/-- The operators $`i L_{S(s)}` of a continuous family of loops {lean}`S` depend continuously on the
parameter. -/
theorem continuous_I_smul_loopOperator {α : Type*} [TopologicalSpace α]
    {S : α → C(AddCircle T, E →L[ℝ] E)} (hS : Continuous S) :
    Continuous fun s ↦ I • loopOperator T (S s) :=
  ((continuous_loopOperator T).comp hS).const_smul I

/-- $`L_S` differs from the isomorphism $`\zeta \mapsto \zeta' + \zeta` by a compact operator. -/
private theorem loopOperator_eq_add (S : C(AddCircle T, E →L[ℝ] E)) :
    loopOperator T S =
      (derivativeAddInclusionEquiv (E := E) T (show (0 : ℝ) + 1 = 1 by norm_num) :
        CircleSobolev 1 E →L[ℂ] CircleSobolev 0 E).restrictScalars ℝ +
      -((inclusion (show (0 : ℝ) ≤ 1 by norm_num)).restrictScalars ℝ +
        mulLoop T (by norm_num) S) := by
  ext a : 1
  simp only [loopOperator_apply, add_apply, neg_apply, coe_derivativeAddInclusionEquiv,
    ContinuousLinearMap.coe_restrictScalars']
  abel

private theorem isCompactOperator_inclusion_add_mulLoop (S : C(AddCircle T, E →L[ℝ] E)) :
    IsCompactOperator
      (-((inclusion (show (0 : ℝ) ≤ 1 by norm_num)).restrictScalars ℝ + mulLoop T (by norm_num) S :
        CircleSobolev 1 E →L[ℝ] CircleSobolev 0 E)) := by
  rw [FunLike.coe_neg, FunLike.coe_add, ContinuousLinearMap.coe_restrictScalars']
  exact ((isCompactOperator_inclusion (by norm_num)).add (isCompactOperator_mulLoop T _ S)).neg

/-- *$`L_S` is a Fredholm operator.* -/
theorem isFredholm_loopOperator (S : C(AddCircle T, E →L[ℝ] E)) :
    (loopOperator T S).IsFredholm := by
  rw [loopOperator_eq_add]
  exact ((derivativeAddInclusionEquiv (E := E) T _).isFredholm.restrictScalars ℝ)
    |>.add_of_isCompactOperator (isCompactOperator_inclusion_add_mulLoop T S)

/-- *$`L_S` has index zero.* -/
@[simp]
theorem index_loopOperator (S : C(AddCircle T, E →L[ℝ] E)) : (loopOperator T S).index = 0 := by
  rw [loopOperator_eq_add, ContinuousLinearMap.index_add_of_isCompactOperator
    ((derivativeAddInclusionEquiv (E := E) T _).isFredholm.restrictScalars ℝ)
    (isCompactOperator_inclusion_add_mulLoop T S), ContinuousLinearMap.index_restrictScalars_real,
    ContinuousLinearEquiv.index_eq_zero, mul_zero]

/-- *The kernel of $`L_S`.* An element $`a \in H^1(E)` lies in the kernel of
$`\zeta \mapsto \zeta' - S \zeta` exactly when its continuous representative $`\zeta` solves
$`\zeta' = S \zeta` classically. -/
theorem loopOperator_eq_zero_iff (S : C(AddCircle T, E →L[ℝ] E)) (a : CircleSobolev 1 E) :
    loopOperator T S a = 0 ↔ ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ toContinuousMap T (by norm_num) a y)
        (S x (toContinuousMap T (by norm_num) a x)) x := by
  rw [loopOperator_apply, sub_eq_zero, mulLoop_apply]
  refine ⟨fun h x ↦ by
    simpa only [applyContinuousLinearMap_apply] using
      hasDerivAt_toContinuousMap_of_derivative_eq T a _ h x, fun h ↦ ?_⟩
  obtain ⟨b, hb, hdb⟩ := exists_toContinuousMap_eq_and_derivative_eq T
    (toContinuousMap T (by norm_num) a)
    (applyContinuousLinearMap S (toContinuousMap T (by norm_num) a))
    fun x ↦ by simpa only [applyContinuousLinearMap_apply] using h x
  rwa [toContinuousMap_injective T _ hb] at hdb

/-- *$`L_S` is invertible exactly when $`\zeta' = S \zeta` has no nonzero periodic solution.* Since
$`L_S` is Fredholm of index zero, it is invertible as soon as it is injective, and its kernel
consists of the periodic solutions of $`\zeta' = S \zeta`. -/
theorem isInvertible_loopOperator_iff (S : C(AddCircle T, E →L[ℝ] E)) :
    (loopOperator T S).IsInvertible ↔
      ∀ ζ : C(AddCircle T, E), (∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ζ y) (S x (ζ x)) x) → ζ = 0 := by
  refine ⟨fun h ζ hζ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, ha, -⟩ :=
      exists_toContinuousMap_eq_and_derivative_eq T ζ (applyContinuousLinearMap S ζ)
        fun x ↦ by simpa only [applyContinuousLinearMap_apply] using hζ x
    have ha0 : loopOperator T S a = 0 :=
      (loopOperator_eq_zero_iff T S a).2 fun x ↦ by rw [ha]; exact hζ x
    rw [← ha, h.injective (ha0.trans (map_zero _).symm), map_zero]
  · have hinj : Function.Injective (loopOperator T S) :=
      (injective_iff_map_eq_zero _).2 fun a ha ↦ toContinuousMap_injective T (by norm_num)
        ((h _ ((loopOperator_eq_zero_iff T S a).1 ha)).trans (map_zero _).symm)
    exact (isFredholm_loopOperator T S).isInvertible_of_injective_of_index_eq_zero hinj
      (index_loopOperator T S)

/-- {lean}`I • loopOperator T S` is a Fredholm operator of real Banach spaces. -/
theorem isFredholm_I_smul_loopOperator (S : C(AddCircle T, E →L[ℝ] E)) :
    (I • loopOperator T S).IsFredholm := by
  rw [← Complex.smulIEquiv_comp]
  exact (isFredholm_loopOperator T S).equiv_comp (Complex.smulIEquiv _)

/-- {lean}`I • loopOperator T S` has Fredholm index zero. -/
@[simp]
theorem index_I_smul_loopOperator (S : C(AddCircle T, E →L[ℝ] E)) :
    (I • loopOperator T S).index = 0 := by
  rw [← Complex.smulIEquiv_comp, ContinuousLinearMap.index_equiv_comp, index_loopOperator]

/-- Subtracting the constant complex-structure loop $`\delta \cdot (I \cdot id)` from {lean}`S`
subtracts $`\delta \cdot \iota` from the asymptotic loop operator {lean}`I • loopOperator T S`. -/
theorem I_smul_loopOperator_sub_smul_const_I (S : C(AddCircle T, E →L[ℝ] E)) (δ : ℝ) :
    I • loopOperator T (S - δ • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ E)) =
      I • loopOperator T S - δ • (inclusion (E := E) zero_le_one).restrictScalars ℝ := by
  ext a : 1
  simp only [smul_apply, loopOperator_sub, add_apply, mulLoop_smul,
    mulLoop_const_smul_id T (s := 1) (by norm_num), smul_add, sub_apply,
    ContinuousLinearMap.coe_restrictScalars']
  rw [← Complex.coe_smul δ (I • inclusion zero_le_one a), smul_smul, smul_smul,
    show I * (δ : ℂ) * I = -(δ : ℂ) by linear_combination (δ : ℂ) * I_sq, neg_smul,
    Complex.coe_smul, sub_eq_add_neg]

/-! ### Loops of complex-linear maps -/

section ComplexLinear

variable {S : C(AddCircle T, E →L[ℝ] E)}

/-- Multiplication by a loop of complex-linear maps commutes with multiplication by {name}`I`. -/
theorem mulLoop_apply_I_smul (hs : 1 / 2 < s) (hS : ∀ t v, S t (I • v) = I • S t v)
    (a : CircleSobolev s E) : mulLoop T hs S (I • a) = I • mulLoop T hs S a := by
  rw [mulLoop_apply, mulLoop_apply, map_smul (toContinuousMap T hs), ← map_smul (ofContinuousMap T)]
  refine congrArg (ofContinuousMap T) (ContinuousMap.ext fun t ↦ ?_)
  simp [hS]

/-- *The loop operator of a loop of complex-linear maps is complex linear.* This is
$`\zeta \mapsto \zeta' - S \zeta` as a complex-linear operator $`H^1(E) \to H^0(E)`. It is given by
its fields, rather than by {name}`ContinuousLinearMap.complexOfMapISmul`, so that its underlying
real operator is {lean}`TauCeti.CircleSobolev.loopOperator T S` by definition, and complex
orientations of its determinant line are elements of the determinant line of $`L_S`. -/
@[expose]
def complexLoopOperator (hS : ∀ t v, S t (I • v) = I • S t v) :
    CircleSobolev 1 E →L[ℂ] CircleSobolev 0 E where
  toFun := loopOperator T S
  map_add' := map_add _
  map_smul' := by
    exact (loopOperator T S : CircleSobolev 1 E →ₗ[ℝ] CircleSobolev 0 E).map_smul_of_map_I_smul
      (loopOperator_I_smul T hS)
  cont := (loopOperator T S).continuous

@[simp]
theorem complexLoopOperator_apply (hS : ∀ t v, S t (I • v) = I • S t v) (a : CircleSobolev 1 E) :
    complexLoopOperator T hS a = loopOperator T S a :=
  (rfl)

/-- The real operator underlying {name}`TauCeti.CircleSobolev.complexLoopOperator` is the loop
operator. -/
@[simp]
theorem restrictScalars_complexLoopOperator (hS : ∀ t v, S t (I • v) = I • S t v) :
    (complexLoopOperator T hS).restrictScalars ℝ = loopOperator T S :=
  (rfl)

/-- For a loop of complex-linear maps, $`L_S` commutes with multiplication by complex scalars. -/
theorem loopOperator_smul (hS : ∀ t v, S t (I • v) = I • S t v) (c : ℂ) (a : CircleSobolev 1 E) :
    loopOperator T S (c • a) = c • loopOperator T S a :=
  map_smul (complexLoopOperator T hS) c a

end ComplexLinear

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- On $`H^s`, $`s > 1/2`, multiplication of continuous representatives by {lean}`S` is the
multiplication by {lean}`S` on all of $`H^0` ({name}`CircleSobolev.mulLoopL2`) after the inclusion
$`H^s \to H^0`. -/
theorem mulLoopL2_inclusion (hs : 1 / 2 < s) (S : C(AddCircle T, F →L[ℝ] F))
    (a : CircleSobolev s F) :
    mulLoopL2 T S (inclusion (show (0 : ℝ) ≤ s by linarith) a) = mulLoop T hs S a := by
  rw [mulLoop_apply, ← mulLoopL2_ofContinuousMap, ofContinuousMap_toContinuousMap]

/-- *The multiplication operator is bounded on $`H^0`.* If $`\|S t\| \le M` for every $`t`,
multiplication by the loop {lean}`S` has $`H^0` norm at most {lean}`M` times the $`H^0` norm of its
argument, by Parseval's identity. -/
theorem norm_mulLoop_le (hs : 1 / 2 < s) {S : C(AddCircle T, F →L[ℝ] F)} {M : ℝ}
    (hM : ∀ t, ‖S t‖ ≤ M) (a : CircleSobolev s F) :
    ‖mulLoop T hs S a‖ ≤ M * ‖inclusion (show (0 : ℝ) ≤ s by linarith) a‖ := by
  rw [← mulLoopL2_inclusion T hs]
  exact norm_mulLoopL2_apply_le T hM _

/-- *Changing the loop changes $`L_S` by a multiplication.* The operators $`L_{S_1}` and $`L_{S_2}`
differ by the multiplication by $`S_2 - S_1`, so on $`a \in H^1` their difference is bounded by the
uniform norm of $`S_1 - S_2` times the $`H^0` norm of {lean}`a`. -/
theorem norm_loopOperator_apply_sub_loopOperator_apply_le (S₁ S₂ : C(AddCircle T, F →L[ℝ] F))
    (a : CircleSobolev 1 F) :
    ‖loopOperator T S₁ a - loopOperator T S₂ a‖ ≤ ‖S₁ - S₂‖ * ‖inclusion zero_le_one a‖ := by
  have h : loopOperator T S₁ a - loopOperator T S₂ a = -mulLoop T (by norm_num) (S₁ - S₂) a := by
    rw [loopOperator_apply, loopOperator_apply, mulLoop_sub, sub_apply]
    abel
  rw [h, norm_neg]
  exact norm_mulLoop_le T _ (S₁ - S₂).norm_coe_le_norm a

/-- Along a continuous path {lean}`S` of loops with limits at both ends, the operators $`i L_{S(s)}`
differ from $`i L_{S'}` for a fixed loop {lean}`S'` by operators bounded through the inclusion
$`H^1 \to H^0`, uniformly in $`s`: the difference is the multiplication by $`-i(S(s) - S')`. -/
theorem exists_forall_norm_I_smul_loopOperator_sub_apply_le {S : ℝ → C(AddCircle T, F →L[ℝ] F)}
    (hS : Continuous S) {Sm Sp : C(AddCircle T, F →L[ℝ] F)} (hbot : Tendsto S atBot (𝓝 Sm))
    (htop : Tendsto S atTop (𝓝 Sp)) (S' : C(AddCircle T, F →L[ℝ] F)) :
    ∃ c, ∀ s a, ‖(I • loopOperator T (S s) - I • loopOperator T S') a‖ ≤
      c * ‖inclusion zero_le_one a‖ := by
  obtain ⟨M, hM⟩ := exists_forall_norm_le_of_tendsto (F := C(AddCircle T, F →L[ℝ] F)) hS hbot htop
  refine ⟨M + ‖S'‖, fun s a ↦ ?_⟩
  rw [sub_apply, smul_apply, smul_apply, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  refine (norm_loopOperator_apply_sub_loopOperator_apply_le T _ _ a).trans ?_
  gcongr
  exact (norm_sub_le (S s) S').trans (by linarith [hM s])

/-- For two loops {lean}`S₁` and {lean}`S₂`, the operators $`i L_{S_1}` and $`i L_{S_2}` differ by
an operator bounded through the inclusion $`H^1 \to H^0`, read as a real-linear map. -/
theorem exists_norm_I_smul_loopOperator_sub_apply_le (S₁ S₂ : C(AddCircle T, F →L[ℝ] F)) :
    ∃ c, ∀ a, ‖(I • loopOperator T S₁ - I • loopOperator T S₂) a‖ ≤
      c * ‖(inclusion (E := F) zero_le_one).restrictScalars ℝ a‖ :=
  (exists_forall_norm_I_smul_loopOperator_sub_apply_le T (S := fun _ : ℝ ↦ S₁) continuous_const
    tendsto_const_nhds tendsto_const_nhds S₂).imp fun _ hc a ↦ by
      rw [ContinuousLinearMap.coe_restrictScalars']; exact hc 0 a

/-- The bound of {name}`exists_forall_norm_I_smul_loopOperator_sub_apply_le` for almost every $`s`
in each bounded interval, through the inclusion $`H^1 \to H^0` read as a real-linear map: the form
taken by the index theorems for trajectory operators. -/
theorem forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le
    {S : ℝ → C(AddCircle T, F →L[ℝ] F)} (hS : Continuous S) {Sm Sp : C(AddCircle T, F →L[ℝ] F)}
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (S' : C(AddCircle T, F →L[ℝ] F)) (r : ℝ) :
    ∃ c, ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioo (-r) r → ∀ a,
      ‖(I • loopOperator T (S s) - I • loopOperator T S') a‖ ≤
        c * ‖(inclusion (E := F) zero_le_one).restrictScalars ℝ a‖ :=
  (exists_forall_norm_I_smul_loopOperator_sub_apply_le T hS hbot htop S').imp fun _ hc ↦
    MeasureTheory.ae_of_all _ fun s _ a ↦ by
      rw [ContinuousLinearMap.coe_restrictScalars']; exact hc s a

/-- *The $`H^1` estimate for $`\zeta \mapsto \zeta' - S \zeta`.* If $`\|S t\| \le M` for every $`t`,
the $`H^1` norm of {lean}`a` is controlled by the $`H^0` norms of {lean}`a` and of
$`L_S a = a' - S a`: $`\|a\|^2 \le 2 \|a\|_{H^0}^2 + 2 (T / 2\pi)^2 (\|L_S a\| + M \|a\|_{H^0})^2`.
-/
theorem norm_sq_le_of_loopOperator {S : C(AddCircle T, F →L[ℝ] F)} {M : ℝ} (hM : ∀ t, ‖S t‖ ≤ M)
    (a : CircleSobolev 1 F) :
    ‖a‖ ^ 2 ≤ 2 * ‖inclusion zero_le_one a‖ ^ 2 +
      2 * (T / (2 * π)) ^ 2 * (‖loopOperator T S a‖ + M * ‖inclusion zero_le_one a‖) ^ 2 := by
  have hd : ‖derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a‖ ≤
      ‖loopOperator T S a‖ + M * ‖inclusion zero_le_one a‖ := by
    rw [show derivative T (show (0 : ℝ) + 1 ≤ 1 by norm_num) a =
      loopOperator T S a + mulLoop T (by norm_num) S a by rw [loopOperator_apply, sub_add_cancel]]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_mulLoop_le T _ hM a) _)
  refine (norm_sq_le_of_derivative T (show (0 : ℝ) + 1 = 1 by norm_num) a).trans ?_
  gcongr

end Inner

end CircleSobolev

end TauCeti
