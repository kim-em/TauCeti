/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.NormalOperator
public import TauCeti.Analysis.Calculus.ContDiff.Twisted
public import TauCeti.Analysis.InnerProductSpace.SymplecticCokernel
public import TauCeti.LinearAlgebra.Determinant.Line
import TauCeti.Analysis.ODE.HamiltonianCokernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernel, adjoint kernel and determinant line of the orbit-torus operator

Let $`D u = \partial s u + (J_0 \partial t u + S(t) u)` be the model normal operator of an orbit
torus ({name}`TauCeti.orbitTorusOperator`), with $`J_0` an orthogonal complex structure on the fibre
$`V` and $`S` a $`d`-periodic path of symmetric operators, and let

$`D^\dagger u = -\partial_s u + (J_0 \partial_t u + S(t) u)`

be its formal adjoint ({name}`TauCeti.orbitTorusAdjoint`), both defined in
{module}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.NormalOperator`. There, for $`C^1` maps
twisted by the same signs $`\varepsilon_1`, $`\varepsilon_2` along the two periods,
$`\int \langle D u, v \rangle = \int \langle u, D^\dagger v \rangle` over the fundamental rectangle
({name}`TauCeti.setIntegral_inner_orbitTorusOperator_eq_setIntegral_inner_orbitTorusAdjoint`), and
the reflection $`(s, t) \mapsto (-s, t)` intertwines $`D` and $`D^\dagger`
({name}`TauCeti.orbitTorusOperator_comp_neg_fst`, {name}`TauCeti.orbitTorusAdjoint_comp_neg_fst`),
so the analysis of the kernel of $`D` in that file applies to $`D^\dagger` as well.

This file turns that analysis into linear algebra. On a finite cover of the torus with deck group
spanned by $`(k \mathcal{l}, 0)` and $`(a \mathcal{l}, n d)`, consider the $`C^2` maps twisted by
the signs $`\varepsilon_1` and $`\varepsilon_2` along these generators
({name}`TauCeti.doublyTwistedContDiff`), on which $`D` and $`D^\dagger` act as linear maps
({forward}`TauCeti.orbitTorusOperatorₗ`, {forward}`TauCeti.orbitTorusAdjointₗ`). Write $`\Psi` for
the propagator of the loop equation $`w' = J_0 S(t) w` and $`Q = \Psi(d)^n` for the return map of
the $`n`-th iterate.

* If $`\varepsilon_1 = -1`, both kernels vanish ({forward}`TauCeti.ker_orbitTorusOperatorₗ_eq_bot`,
  {forward}`TauCeti.ker_orbitTorusAdjointₗ_eq_bot`). This uses only that $`J_0` is skew-adjoint and
  $`S` symmetric, not that $`J_0^2 = -1` or that $`S` is periodic.
* If $`\varepsilon_1 = 1`, evaluation at the origin is a linear equivalence from each kernel onto
  the $`\varepsilon_2`-eigenspace $`\ker (\varepsilon_2 - Q)` of the return map, with inverse
  $`v \mapsto ((s, t) \mapsto \Psi(t) v)` ({forward}`TauCeti.kerOrbitTorusOperatorEquiv`,
  {forward}`TauCeti.kerOrbitTorusAdjointEquiv`).
* In finite dimension, $`v \mapsto -\varepsilon_2 J_0 v` induces a linear equivalence from
  $`\ker (\varepsilon_2 - Q)` onto the cokernel $`V / \operatorname{range}(\varepsilon_2 - Q)`
  ({name}`TauCeti.kerEquivQuotientRangeOfInnerApplyEq`). The return map preserves the symplectic
  form $`\langle J_0 \cdot, \cdot \rangle`, for which $`J_0 S(t)` is skew
  ({name}`TauCeti.inner_apply_dysonSeriesLeft_apply_dysonSeriesLeft_apply_of_skew`), so $`J_0`
  carries the $`\varepsilon_2`-eigenspace into the orthogonal complement of the range; it meets the
  range only in $`0`, and dimensions agree. Hence the kernel of $`D^\dagger` is identified with the
  cokernel of $`\varepsilon_2 - Q` ({forward}`TauCeti.kerOrbitTorusAdjointEquivQuotientRange`). The
  factor $`-\varepsilon_2` is the normalization of variation of constants: for $`v` in the
  eigenspace, the solution of $`A w = \Psi(t) v` with $`w(0) = 0`, where
  $`A = J_0 \partial t + S(t)`, solves $`w' = J_0 S(t) w - J_0 \Psi(t) v`, so its value at $`n d` is
  the endpoint $`E (-J_0 \Psi(\cdot) v)` of variation of constants, and
  $`v \mapsto [E (-J_0 \Psi(\cdot) v)]` differs from $`v \mapsto [-\varepsilon_2 J_0 v]` by an
  automorphism of the eigenspace of positive determinant
  ({name}`TauCeti.det_pos_symm_comp_kerTwistedLinearOperatorToQuotientRange`, for the path
  $`J_0 S(t)` of period $`n d`, after multiplying both maps by $`-\varepsilon_2`).
* Consequently the determinant line $`\det(\ker D) \otimes (\det(\ker D^\dagger))^*` of the twisted
  operator is isomorphic to the determinant line
  $`\det(\ker(\varepsilon_2 - Q)) \otimes (\det(\operatorname{coker}(\varepsilon_2 - Q)))^*` of the
  finite map $`\varepsilon_2 - Q` ({forward}`TauCeti.orbitTorusDetLineEquiv`), and the two kernels
  have the same dimension as $`\ker (\varepsilon_2 - Q)`
  ({forward}`TauCeti.finrank_ker_orbitTorusOperatorₗ`,
  {forward}`TauCeti.finrank_ker_orbitTorusAdjointₗ`).

For the four real sign characters of an orbit torus, the twists untwisted along the circle factor
are thus compared with $`\det (1 - \Psi(d))` and $`\det (-1 - \Psi(d))`, at the level of kernels,
adjoint kernels and determinant lines. Here the kernel of the formal adjoint on $`C^2` twisted maps
plays the role of the cokernel. Its identification with the cokernel of a Sobolev realization of
$`D`, and the determinant signs obtained by transport to a complex-linear reference operator, are
separate.

## Main definitions

* {forward}`TauCeti.orbitTorusOperatorₗ`, {forward}`TauCeti.orbitTorusAdjointₗ`: $`D` and
  $`D^\dagger` on these maps.
* {forward}`TauCeti.kerOrbitTorusOperatorEquiv`, {forward}`TauCeti.kerOrbitTorusAdjointEquiv`: the
  kernels of $`D` and $`D^\dagger` are $`\ker (\varepsilon_2 - \Psi(d)^n)`.
* {forward}`TauCeti.kerOrbitTorusAdjointEquivQuotientRange`: the kernel of $`D^\dagger` is
  $`V / \operatorname{range}(\varepsilon_2 - \Psi(d)^n)`.
* {forward}`TauCeti.orbitTorusDetLineEquiv`: the comparison of determinant lines.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant lines).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace TensorProduct

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J₀ : V →L[ℝ] V} {S : ℝ → V →L[ℝ] V} {u v : ℝ × ℝ → V} {ε₁ ε₂ ℓ d : ℝ}

section Kernel

variable (J₀ S) in
/-- The orbit-torus operator $`D` as a linear map on doubly twisted $`C^2` maps. -/
def orbitTorusOperatorₗ (p q : ℝ × ℝ) (ε₁ ε₂ : ℝ) :
    doublyTwistedContDiff ℝ V 2 p q ε₁ ε₂ →ₗ[ℝ] ℝ × ℝ → V where
  toFun u := orbitTorusOperator J₀ S u
  map_add' u v := funext fun z => orbitTorusOperator_add
    ((mem_doublyTwistedContDiff.1 u.property).1.differentiable two_ne_zero z)
    ((mem_doublyTwistedContDiff.1 v.property).1.differentiable two_ne_zero z)
  map_smul' c _ := orbitTorusOperator_smul c

variable (J₀ S) in
/-- The formal adjoint $`D^\dagger` as a linear map on doubly twisted $`C^2` maps. -/
def orbitTorusAdjointₗ (p q : ℝ × ℝ) (ε₁ ε₂ : ℝ) :
    doublyTwistedContDiff ℝ V 2 p q ε₁ ε₂ →ₗ[ℝ] ℝ × ℝ → V where
  toFun u := orbitTorusAdjoint J₀ S u
  map_add' u v := funext fun z => orbitTorusAdjoint_add
    ((mem_doublyTwistedContDiff.1 u.property).1.differentiable two_ne_zero z)
    ((mem_doublyTwistedContDiff.1 v.property).1.differentiable two_ne_zero z)
  map_smul' c _ := orbitTorusAdjoint_smul c

@[simp]
theorem orbitTorusOperatorₗ_apply {p q : ℝ × ℝ} (u : doublyTwistedContDiff ℝ V 2 p q ε₁ ε₂) :
    orbitTorusOperatorₗ J₀ S p q ε₁ ε₂ u = orbitTorusOperator J₀ S u :=
  (rfl)

@[simp]
theorem orbitTorusAdjointₗ_apply {p q : ℝ × ℝ} (u : doublyTwistedContDiff ℝ V 2 p q ε₁ ε₂) :
    orbitTorusAdjointₗ J₀ S p q ε₁ ε₂ u = orbitTorusAdjoint J₀ S u :=
  (rfl)

theorem mem_ker_orbitTorusOperatorₗ {p q : ℝ × ℝ} {u : doublyTwistedContDiff ℝ V 2 p q ε₁ ε₂} :
    u ∈ LinearMap.ker (orbitTorusOperatorₗ J₀ S p q ε₁ ε₂) ↔
      ∀ z, orbitTorusOperator J₀ S u z = 0 := by
  rw [LinearMap.mem_ker, orbitTorusOperatorₗ_apply, funext_iff]
  rfl

theorem mem_ker_orbitTorusAdjointₗ {p q : ℝ × ℝ} {u : doublyTwistedContDiff ℝ V 2 p q ε₁ ε₂} :
    u ∈ LinearMap.ker (orbitTorusAdjointₗ J₀ S p q ε₁ ε₂) ↔
      ∀ z, orbitTorusAdjoint J₀ S u z = 0 := by
  rw [LinearMap.mem_ker, orbitTorusAdjointₗ_apply, funext_iff]
  rfl

/-- The twists along the generators $`(k \mathcal{l}, 0)` and $`(a \mathcal{l}, n d)` of the deck
group of a finite cover, in the coordinate form of the kernel theorems for
{name}`TauCeti.orbitTorusOperator`. -/
private theorem twists_of_mem {k n : ℕ} {a : ℤ}
    (hu : u ∈ doublyTwistedContDiff ℝ V 2 ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) ε₁ ε₂) :
    (∀ s t, u (s + k * ℓ, t) = ε₁ • u (s, t)) ∧
      ∀ s t, u (s + a * ℓ, t + n * d) = ε₂ • u (s, t) := by
  rw [mem_doublyTwistedContDiff] at hu
  exact ⟨fun s t => by simpa using hu.2.1 (s, t), fun s t => by simpa using hu.2.2 (s, t)⟩

/-- The reflection $`(s, t) \mapsto u (-s, t)` of a map twisted by {lean}`ε₁` along
$`(k \mathcal{l}, 0)` and by {lean}`ε₂` along $`(a \mathcal{l}, n d)` is twisted by {lean}`ε₁` along
$`(k \mathcal{l}, 0)` and by {lean}`ε₂` along $`(-a \mathcal{l}, n d)`. -/
private theorem reflect_mem {k n : ℕ} {a : ℤ} (hε₁ : ε₁ ^ 2 = 1)
    (hu : u ∈ doublyTwistedContDiff ℝ V 2 ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) ε₁ ε₂) :
    (fun w : ℝ × ℝ => u (-w.1, w.2)) ∈
      doublyTwistedContDiff ℝ V 2 ((k : ℝ) * ℓ, 0) (((-a : ℤ) : ℝ) * ℓ, (n : ℝ) * d) ε₁ ε₂ := by
  obtain ⟨hs, ht⟩ := twists_of_mem hu
  rw [mem_doublyTwistedContDiff] at hu ⊢
  refine ⟨hu.1.comp (contDiff_fst.neg.prodMk contDiff_snd), fun ⟨s, t⟩ => ?_,
    fun ⟨s, t⟩ => ?_⟩
  · have h := hs (-s - k * ℓ) t
    rw [sub_add_cancel] at h
    simp only [Prod.mk_add_mk, add_zero, neg_add_rev]
    rw [show -((k : ℝ) * ℓ) + -s = -s - k * ℓ by ring, h, smul_smul, ← sq, hε₁, one_smul]
  · have h := ht (-s) t
    simp only [Prod.mk_add_mk, Int.cast_neg]
    rw [show -(s + -(a : ℝ) * ℓ) = -s + a * ℓ by ring, h]

/-- *Twisting along the circle factor kills the kernel of $`D`.* On maps antiperiodic along
$`(k \mathcal{l}, 0)` and twisted by {lean}`ε₂` along $`(a \mathcal{l}, n d)`, the operator $`D` is
injective. -/
theorem ker_orbitTorusOperatorₗ_eq_bot (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    LinearMap.ker (orbitTorusOperatorₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) (-1) ε₂) =
      ⊥ := by
  refine eq_bot_iff.2 fun u hu => ?_
  obtain ⟨hs, ht⟩ := twists_of_mem u.property
  have h := eq_one_or_eq_zero_of_orbitTorusOperator_eq_zero hℓ hd hJ₀ hS hScont
    (mem_doublyTwistedContDiff.1 u.property).1 (by norm_num) hε₂ hk hn hs ht
    (mem_ker_orbitTorusOperatorₗ.1 hu)
  rw [Submodule.mem_bot]
  exact Subtype.ext (h.resolve_left (by norm_num))

/-- The reflection $`(s, t) \mapsto (-s, t)` is a linear equivalence from the kernel of $`D^\dagger`
on maps twisted along $`(k \mathcal{l}, 0)` and $`(a \mathcal{l}, n d)` onto the kernel of $`D` on
maps twisted along $`(k \mathcal{l}, 0)` and $`(-a \mathcal{l}, n d)`. -/
private def kerOrbitTorusAdjointEquivReflect (hε₁ : ε₁ ^ 2 = 1) (k n : ℕ) (a : ℤ) :
    LinearMap.ker
        (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) ε₁ ε₂) ≃ₗ[ℝ]
      LinearMap.ker
        (orbitTorusOperatorₗ J₀ S ((k : ℝ) * ℓ, 0) (((-a : ℤ) : ℝ) * ℓ, (n : ℝ) * d) ε₁ ε₂) where
  toFun u := ⟨⟨fun w => (u : ℝ × ℝ → V) (-w.1, w.2), reflect_mem hε₁ u.val.property⟩,
    mem_ker_orbitTorusOperatorₗ.2 fun z => by
      rw [orbitTorusOperator_comp_neg_fst]
      exact mem_ker_orbitTorusAdjointₗ.1 u.property _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨⟨fun w => (u : ℝ × ℝ → V) (-w.1, w.2), by
      simpa only [neg_neg] using reflect_mem hε₁ u.val.property⟩,
    mem_ker_orbitTorusAdjointₗ.2 fun z => by
      rw [orbitTorusAdjoint_comp_neg_fst]
      exact mem_ker_orbitTorusOperatorₗ.1 u.property _⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp

/-- *Twisting along the circle factor kills the kernel of $`D^\dagger`.* On maps antiperiodic along
$`(k \mathcal{l}, 0)` and twisted by {lean}`ε₂` along $`(a \mathcal{l}, n d)`, the formal adjoint
$`D^\dagger` is injective. The reflection $`(s, t) \mapsto (-s, t)` carries its kernel into the
kernel of $`D` on maps twisted along $`(k \mathcal{l}, 0)` and $`(-a \mathcal{l}, n d)`. -/
theorem ker_orbitTorusAdjointₗ_eq_bot (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    LinearMap.ker (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) (-1) ε₂) =
      ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
  set e := kerOrbitTorusAdjointEquivReflect (J₀ := J₀) (S := S) (ℓ := ℓ) (d := d) (ε₁ := -1)
    (ε₂ := ε₂) (by norm_num) k n a
  have h0 : e ⟨u, hu⟩ = 0 := Subtype.ext <| (Submodule.eq_bot_iff _).1
    (ker_orbitTorusOperatorₗ_eq_bot hℓ hd hJ₀ hS hScont hε₂ hk hn (-a)) _ (e ⟨u, hu⟩).property
  simpa using congrArg Subtype.val (e.injective (h0.trans e.map_zero.symm))

section Complete

variable [CompleteSpace V]

/-- The propagator $`\Psi` of the loop equation $`w' = J_0 S(t) w` applied to {lean}`v`, extended
constantly in $`s`. -/
private def propagatorField (J₀ : V →L[ℝ] V) (S : ℝ → V →L[ℝ] V) (v : V) (z : ℝ × ℝ) : V :=
  dysonSeriesLeft (fun t => J₀ ∘L S t) z.2 v

/-- For {lean}`v` in the {lean}`ε₂`-eigenspace of $`\Psi(d)^n`, the propagator field of {lean}`v` is
a $`C^2` map periodic along $`(k \mathcal{l}, 0)` and twisted by {lean}`ε₂` along
$`(a \mathcal{l}, n d)`. -/
private theorem propagatorField_mem (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d)
    (k : ℕ) {n : ℕ} (a : ℤ) {v : V}
    (hv : v ∈ LinearMap.ker
      (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V))) :
    propagatorField J₀ S v ∈
      doublyTwistedContDiff ℝ V 2 ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂ := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    ContinuousLinearMap.coe_coe, sub_eq_zero] at hv
  rw [mem_doublyTwistedContDiff]
  refine ⟨contDiff_dysonSeriesLeft_apply_snd (m := 1) hS1 v, fun z => ?_, fun ⟨_, t⟩ => ?_⟩
  · simp [propagatorField]
  · exact dysonSeriesLeft_add_natCast_mul_apply_of_eq_smul
      ((continuous_const (y := J₀)).clm_comp hS1.continuous) (hper.comp (J₀ ∘L ·)) hv.symm t

/-- A kernel element of $`D` on maps twisted by {lean}`ε₁` along $`(k \mathcal{l}, 0)` and by
{lean}`ε₂` along $`(a \mathcal{l}, n d)` is the propagator field of its value at the origin, and
that value lies in the {lean}`ε₂`-eigenspace $`\ker (\varepsilon_2 - \Psi(d)^n)`. -/
private theorem of_mem_ker (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hScont : Continuous S)
    (hper : Function.Periodic S d) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k)
    (hn : 0 < n) {a : ℤ}
    (hu : u ∈ doublyTwistedContDiff ℝ V 2 ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) ε₁ ε₂)
    (hD : ∀ z, orbitTorusOperator J₀ S u z = 0) :
    u = propagatorField J₀ S (u 0) ∧ u 0 ∈ LinearMap.ker
      (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)) := by
  obtain ⟨hs, ht⟩ := twists_of_mem hu
  have hu := (mem_doublyTwistedContDiff.1 hu).1
  refine ⟨funext
    (apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero_of_twists hℓ hd hJ₀ hJ₀sq hS
      hScont hu hε₁ hε₂ hk hn hs ht hD), ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    ContinuousLinearMap.coe_coe, dysonSeriesLeft_pow_apply_eq_smul_of_orbitTorusOperator_eq_zero hℓ
      hd hJ₀ hJ₀sq hS hScont hper hu hε₁ hε₂ hk hn hs ht hD, sub_self]

/-- *The kernel of $`D` is the eigenspace of the return map.* On maps periodic along
$`(k \mathcal{l}, 0)` and twisted by {lean}`ε₂` along $`(a \mathcal{l}, n d)`, evaluation at the
origin is a linear equivalence from the kernel of $`D` onto the {lean}`ε₂`-eigenspace
$`\ker (\varepsilon_2 - \Psi(d)^n)` of the return map of the {lean}`n`-th iterate of the loop. Its
inverse sends $`v` to $`(s, t) \mapsto \Psi(t) v`
({forward}`TauCeti.kerOrbitTorusOperatorEquiv_symm_apply`). -/
def kerOrbitTorusOperatorEquiv (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    LinearMap.ker
        (orbitTorusOperatorₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂) ≃ₗ[ℝ]
      LinearMap.ker
        (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)) where
  toFun u := ⟨u.val.val 0, (of_mem_ker hℓ hd hJ₀ hJ₀sq hS hS1.continuous hper (one_pow 2) hε₂ hk hn
    u.val.property (mem_ker_orbitTorusOperatorₗ.1 u.property)).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨⟨propagatorField J₀ S v, propagatorField_mem hS1 hper k a v.property⟩,
      mem_ker_orbitTorusOperatorₗ.2
        (orbitTorusOperator_dysonSeriesLeft_apply_eq_zero hJ₀sq hS1.continuous v)⟩
  left_inv u := by
    ext1; ext1
    exact (of_mem_ker hℓ hd hJ₀ hJ₀sq hS hS1.continuous hper (one_pow 2) hε₂ hk hn u.val.property
      (mem_ker_orbitTorusOperatorₗ.1 u.property)).1.symm
  right_inv v := by ext; simp [propagatorField, dysonSeriesLeft_zero]

/-- *The kernel of $`D^\dagger` is the eigenspace of the return map.* On maps periodic along
$`(k \mathcal{l}, 0)` and twisted by {lean}`ε₂` along $`(a \mathcal{l}, n d)`, evaluation at the
origin is a linear equivalence from the kernel of the formal adjoint $`D^\dagger` onto
$`\ker (\varepsilon_2 - \Psi(d)^n)`, with inverse $`v \mapsto ((s, t) \mapsto \Psi(t) v)`
({forward}`TauCeti.kerOrbitTorusAdjointEquiv_symm_apply`). It is the reflection
$`(s, t) \mapsto (-s, t)` onto the kernel of $`D` on maps twisted along $`(-a \mathcal{l}, n d)`,
followed by {name}`TauCeti.kerOrbitTorusOperatorEquiv`. -/
def kerOrbitTorusAdjointEquiv (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    LinearMap.ker
        (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂) ≃ₗ[ℝ]
      LinearMap.ker
        (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)) :=
  (kerOrbitTorusAdjointEquivReflect (one_pow 2) k n a).trans
    (kerOrbitTorusOperatorEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn (-a))

section Apply

variable (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
  (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
  (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ}
  (hk : 0 < k) (hn : 0 < n) (a : ℤ)

@[simp]
theorem kerOrbitTorusOperatorEquiv_apply
    (u : LinearMap.ker
      (orbitTorusOperatorₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂)) :
    (kerOrbitTorusOperatorEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a u : V) =
      (u : ℝ × ℝ → V) 0 :=
  (rfl)

@[simp]
theorem kerOrbitTorusOperatorEquiv_symm_apply
    (v : LinearMap.ker
      (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)))
    (z : ℝ × ℝ) :
    ((kerOrbitTorusOperatorEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a).symm v :
      ℝ × ℝ → V) z = dysonSeriesLeft (fun t => J₀ ∘L S t) z.2 v :=
  (rfl)

@[simp]
theorem kerOrbitTorusAdjointEquiv_apply
    (u : LinearMap.ker
      (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂)) :
    (kerOrbitTorusAdjointEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a u : V) =
      (u : ℝ × ℝ → V) 0 := by
  simp [kerOrbitTorusAdjointEquiv, kerOrbitTorusAdjointEquivReflect, Prod.zero_eq_mk]

@[simp]
theorem kerOrbitTorusAdjointEquiv_symm_apply
    (v : LinearMap.ker
      (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)))
    (z : ℝ × ℝ) :
    ((kerOrbitTorusAdjointEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a).symm v :
      ℝ × ℝ → V) z = dysonSeriesLeft (fun t => J₀ ∘L S t) z.2 v :=
  (rfl)

/-- The kernel of $`D`, on maps periodic along $`(k \mathcal{l}, 0)` and twisted by {lean}`ε₂` along
$`(a \mathcal{l}, n d)`, has the dimension of the {lean}`ε₂`-eigenspace of $`\Psi(d)^n`. -/
theorem finrank_ker_orbitTorusOperatorₗ (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    Module.finrank ℝ (LinearMap.ker
        (orbitTorusOperatorₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂)) =
      Module.finrank ℝ (LinearMap.ker
        (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V))) :=
  (kerOrbitTorusOperatorEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a).finrank_eq

/-- The kernel of $`D^\dagger`, on maps periodic along $`(k \mathcal{l}, 0)` and twisted by
{lean}`ε₂` along $`(a \mathcal{l}, n d)`, has the dimension of the {lean}`ε₂`-eigenspace of
$`\Psi(d)^n`. -/
theorem finrank_ker_orbitTorusAdjointₗ (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    Module.finrank ℝ (LinearMap.ker
        (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂)) =
      Module.finrank ℝ (LinearMap.ker
        (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V))) :=
  (kerOrbitTorusAdjointEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a).finrank_eq

end Apply

end Complete

variable [FiniteDimensional ℝ V]

/-- *The kernel of $`D^\dagger` is the cokernel of $`\varepsilon_2 - \Psi(d)^n`.* On maps periodic
along $`(k \mathcal{l}, 0)` and twisted by {lean}`ε₂` along $`(a \mathcal{l}, n d)`, the map
$`u \mapsto [-\varepsilon_2 J_0 (u 0)]` is a linear equivalence from the kernel of the formal
adjoint $`D^\dagger` onto $`V / \operatorname{range}(\varepsilon_2 - \Psi(d)^n)`. It is the
composite of {name}`TauCeti.kerOrbitTorusAdjointEquiv` with
{name}`TauCeti.kerEquivQuotientRangeOfInnerApplyEq` for $`J = -\varepsilon_2 J_0` and the return map
$`\Psi(d)^n`, which preserves the symplectic form $`\langle J_0 \cdot, \cdot \rangle`. The factor
$`-\varepsilon_2` matches the variation-of-constants identification of the cokernel, as explained in
the module docstring. -/
def kerOrbitTorusAdjointEquivQuotientRange (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hS1 : ContDiff ℝ 1 S)
    (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (a : ℤ) :
    LinearMap.ker
        (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂) ≃ₗ[ℝ]
      V ⧸ LinearMap.range
        (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)) :=
  (kerOrbitTorusAdjointEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a).trans
    (kerEquivQuotientRangeOfInnerApplyEq (J := -(ε₂ • (J₀ : V →ₗ[ℝ] V)))
      (Q := ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V))
      (Function.LeftInverse.injective (g := fun x => ε₂ • J₀ x) fun x => by
        simp [hJ₀sq, smul_smul, ← sq, hε₂])
      (fun x y => by
        have hM : Continuous fun t => J₀ ∘L S t :=
          (continuous_const (y := J₀)).clm_comp hS1.continuous
        have hMper : Function.Periodic (fun t => J₀ ∘L S t) d := fun t => by simp only [hper t]
        have h : ⟪J₀ ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n) x),
            (dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n) y⟫ = ⟪J₀ x, y⟫ := by
          simpa [← dysonSeriesLeft_natCast_mul_of_periodic hM hMper n] using
            inner_apply_dysonSeriesLeft_apply_dysonSeriesLeft_apply_of_skew hM
              (fun r x y => by simp [hJ₀sq, hJ₀ x, hS r]) (n * d) x y
        simp only [LinearMap.neg_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          inner_neg_left, real_inner_smul_left, h])
      hε₂ (fun x => by simp))

@[simp]
theorem kerOrbitTorusAdjointEquivQuotientRange_apply (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hS1 : ContDiff ℝ 1 S)
    (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (a : ℤ)
    (u : LinearMap.ker
      (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂)) :
    kerOrbitTorusAdjointEquivQuotientRange hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a u =
      Submodule.Quotient.mk (-(ε₂ • J₀ ((u : ℝ × ℝ → V) 0))) := by
  rw [kerOrbitTorusAdjointEquivQuotientRange, LinearEquiv.trans_apply,
    kerEquivQuotientRangeOfInnerApplyEq_apply, kerOrbitTorusAdjointEquiv_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]

/-- *The determinant line of the twisted orbit-torus operator.* On maps periodic along
$`(k \mathcal{l}, 0)` and twisted by {lean}`ε₂` along $`(a \mathcal{l}, n d)`, the line
$`\det(\ker D) \otimes (\det(\ker D^\dagger))^*`, with the kernel of the formal adjoint in the place
of the cokernel, is isomorphic to the determinant line
$`\det(\ker(\varepsilon_2 - Q)) \otimes (\det(\operatorname{coker}(\varepsilon_2 - Q)))^*` of the
finite map $`\varepsilon_2 - Q`, where $`Q = \Psi(d)^n` is the return map of the {lean}`n`-th
iterate of the loop. The isomorphism is induced by {name}`TauCeti.kerOrbitTorusOperatorEquiv` on the
kernel and by {name}`TauCeti.kerOrbitTorusAdjointEquivQuotientRange` on the cokernel. -/
def orbitTorusDetLineEquiv (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    detLine ℝ (LinearMap.ker
        (orbitTorusOperatorₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂)) ⊗[ℝ]
      Module.Dual ℝ (detLine ℝ (LinearMap.ker
        (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂))) ≃ₗ[ℝ]
      LinearMap.detLine
        (ε₂ • 1 - ((dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)) :=
  TensorProduct.congr
    (LinearEquiv.detLineCongr (kerOrbitTorusOperatorEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a))
    (LinearEquiv.detLineCongr
      (kerOrbitTorusAdjointEquivQuotientRange hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a)).symm.dualMap

/-- {name}`TauCeti.orbitTorusDetLineEquiv` on a pure tensor $`x \otimes \varphi`: the kernel factor
{lean}`x` is transported along {name}`TauCeti.kerOrbitTorusOperatorEquiv`, and the dual factor
{lean}`φ` is transported contravariantly, by precomposition with the determinant-line transport
along the inverse of {name}`TauCeti.kerOrbitTorusAdjointEquivQuotientRange`. -/
@[simp]
theorem orbitTorusDetLineEquiv_tmul (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hS1 : ContDiff ℝ 1 S)
    (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (a : ℤ)
    (x : detLine ℝ (LinearMap.ker
      (orbitTorusOperatorₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂)))
    (φ : Module.Dual ℝ (detLine ℝ (LinearMap.ker
      (orbitTorusAdjointₗ J₀ S ((k : ℝ) * ℓ, 0) ((a : ℝ) * ℓ, (n : ℝ) * d) 1 ε₂)))) :
    orbitTorusDetLineEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a (x ⊗ₜ φ) =
      LinearEquiv.detLineCongr (kerOrbitTorusOperatorEquiv hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn a)
          x ⊗ₜ
        (LinearEquiv.detLineCongr
          (kerOrbitTorusAdjointEquivQuotientRange hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₂ hk hn
            a).symm).dualMap φ := by
  simp [orbitTorusDetLineEquiv]

end Kernel

end TauCeti
