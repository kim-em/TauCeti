/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Integral.Rectangle
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the model normal operator of an orbit torus

Let $`\gamma` be a closed orbit of period $`d` of the suspension flow of a surface diffeomorphism,
and let $`C = S^1 \times \gamma` be the corresponding orbit torus in $`S^1 \times Y_{\varphi}`, with
coordinates $`s \in \mathbb{R} / \mathcal{l}\mathbb{Z}` along the circle factor and
$`t \in \mathbb{R} / d\mathbb{Z}` along $`\gamma` (in the geometric application $`\mathcal{l} = 1`).
In a unitary trivialization of its normal bundle the normal operator of $`C` is independent of $`s`:

$`D u = \partial s u + A u`,  $`A u = J_0 \partial t u + S(t) u`,

with $`J_0` an orthogonal complex structure on the fibre $`V` and $`S(t)` a $`d`-periodic path of
symmetric operators. The asymptotic operator $`A` is formally self-adjoint, and the twisted versions
of $`D` act on maps $`u : \mathbb{R} \times \mathbb{R} \to V` with
$`u (s + \mathcal{l}, t) = \varepsilon_1 u (s, t)` and $`u (s, t + d) = \varepsilon_2 u (s, t)` for
signs $`\varepsilon_1, \varepsilon_2`, which are the four real sign characters of the torus. This
file computes the kernels of these four operators.

The integrated form of $`D^* D = -\partial s^2 + A^2` is the energy identity
({forward}`TauCeti.setIntegral_norm_sq_orbitTorusOperator`): over the fundamental rectangle,

$`\int \|D u\|^2 = \int (\|\partial s u\|^2 + \|A u\|^2)`.

The cross term $`2 \langle \partial s u, A u \rangle` is a sum of an $`s`-derivative and a
$`t`-derivative of quantities that are periodic because $`\varepsilon_1^2 = \varepsilon_2^2 = 1`, so
it integrates to zero. Consequently every kernel element is independent of $`s`. For the two
characters twisted along the circle factor ($`\varepsilon_1 = -1`) this forces $`u = 0`
({forward}`TauCeti.eq_zero_of_orbitTorusOperator_eq_zero_of_antiperiodic`). For the two characters
untwisted along the circle factor ($`\varepsilon_1 = 1`), a kernel element is a solution of the loop
equation $`w' = J_0 S(t) w`, hence $`u (s, t) = \Psi(t) (u 0)` with $`\Psi` the propagator of that
equation, and its value at the origin lies in the $`\varepsilon_2`-eigenspace of the return map
$`\Psi(d)`, nonzero exactly when $`u` is. Conversely every such eigenvector produces a nonzero
kernel element. In finite dimension the kernel is therefore nonzero exactly when
$`\det (\varepsilon_2 - \Psi(d)) = 0`
({forward}`TauCeti.exists_ne_zero_orbitTorusOperator_eq_zero_iff_det_eq_zero`): the untwisted
operator is degenerate exactly when $`\det (1 - \Psi(d)) = 0`, and the operator twisted along
$`\gamma` exactly when $`\det (1 + \Psi(d)) = 0`. In the geometric application $`\Psi(d)` is the
linearized return map of the orbit, written in the chosen trivialization.

The same analysis applies on every finite cover of the torus. Such a cover is the quotient of the
plane by a sublattice spanned by $`(k \mathcal{l}, 0)` and $`(a \mathcal{l}, n d)`, with
$`k, n \ge 1` and $`a \in \mathbb{Z}`, and its four real sign characters take the values
$`\varepsilon_1, \varepsilon_2 \in \{\pm 1\}` on these generators. Passing to the rectangular
sublattice spanned by $`(k \mathcal{l}, 0)` and $`(0, 2 k n d)`, kernel elements are again
independent of $`s`; they vanish unless $`\varepsilon_1 = 1`, and are then given by the propagator
with initial value in the $`\varepsilon_2`-eigenspace of $`\Psi(n d) = \Psi(d)^n`. Hence the twisted
operator on the cover is degenerate exactly when $`\varepsilon_1 = 1` and
$`\det (\varepsilon_2 - \Psi(d)^n) = 0`
({forward}`TauCeti.exists_ne_zero_orbitTorusOperator_eq_zero_iff_eq_one_and_det_eq_zero`); only the
degree $`n` of the cover along $`\gamma` enters. Since
$`1 - \Psi(d)^{2 n} = (1 - \Psi(d)^n) (1 + \Psi(d)^n)`, all four twisted operators on a cover of
degree $`n` along $`\gamma` are nondegenerate exactly when $`\det (1 - \Psi(d)^{2 n}) \ne 0`
({forward}`TauCeti.forall_eq_zero_of_orbitTorusOperator_eq_zero_iff_det_ne_zero`). So if no iterate
$`\Psi(d)^j` with $`1 \le j \le 2 N` has eigenvalue $`1`, every twisted operator on every cover of
degree at most $`N` along $`\gamma` is nondegenerate: nondegeneracy of the return map through $`2 N`
controls both sign twists and all covers through $`N`.

These are statements about the model operator in a fixed trivialization. Identifying the normal
operator of an actual orbit torus with this model, and the determinant signs of the four twisted
operators, are separate.

## Main results

* {forward}`TauCeti.orbitTorusOperator`: the operator
  $`D u = \partial s u + (J_0 \partial t u + S(t) u)`.
* {forward}`TauCeti.orbitTorusAdjoint`: the formal adjoint
  $`D^\dagger u = -\partial s u + (J_0 \partial t u + S(t) u)`.
* {forward}`TauCeti.setIntegral_inner_orbitTorusOperator_eq_setIntegral_inner_orbitTorusAdjoint`,
  {forward}`TauCeti.orbitTorusOperator_comp_neg_fst` and
  {forward}`TauCeti.orbitTorusAdjoint_comp_neg_fst`: $`D^\dagger` is the formal adjoint of $`D` on
  twisted maps, and the reflection $`(s, t) \mapsto (-s, t)` intertwines $`D` and $`D^\dagger`.
* {forward}`TauCeti.setIntegral_norm_sq_orbitTorusOperator`: the energy identity on the fundamental
  rectangle.
* {forward}`TauCeti.fderiv_apply_stdComplexLineReal_eq_zero_of_orbitTorusOperator_eq_zero`: kernel
  elements are independent of $`s`.
* {forward}`TauCeti.eq_zero_of_orbitTorusOperator_eq_zero_of_antiperiodic`: the operators twisted
  along the circle factor have no kernel.
* {forward}`TauCeti.apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero`,
  {forward}`TauCeti.dysonSeriesLeft_apply_eq_smul_of_orbitTorusOperator_eq_zero` and
  {forward}`TauCeti.orbitTorusOperator_dysonSeriesLeft_apply_eq_zero`: the kernel of the operators
  untwisted along the circle factor is described by the propagator and the return map.
* {forward}`TauCeti.exists_ne_zero_orbitTorusOperator_eq_zero_iff_det_eq_zero`: such a kernel is
  nonzero exactly when $`\det (\varepsilon_2 - \Psi(d)) = 0`.
* {forward}`TauCeti.periodic_snd_of_twists` and
  {forward}`TauCeti.eq_one_or_eq_zero_of_orbitTorusOperator_eq_zero`: on a finite cover, twisted
  maps are periodic in $`t`, and the operators twisted along the circle factor have no kernel.
* {forward}`TauCeti.apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero_of_twists` and
  {forward}`TauCeti.dysonSeriesLeft_pow_apply_eq_smul_of_orbitTorusOperator_eq_zero`: the kernel of
  the twisted operators on a finite cover, described by the propagator and the $`n`-th power of the
  return map.
* {forward}`TauCeti.exists_ne_zero_orbitTorusOperator_eq_zero_iff_eq_one_and_det_eq_zero`: on a
  finite cover the kernel is nonzero exactly when $`\varepsilon_1 = 1` and
  $`\det (\varepsilon_2 - \Psi(d)^n) = 0`.
* {forward}`TauCeti.forall_eq_zero_of_orbitTorusOperator_eq_zero_iff_det_ne_zero`: all four twisted
  operators on a cover of degree $`n` along $`\gamma` are nondegenerate exactly when
  $`\det (1 - \Psi(d)^{2 n}) \ne 0`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* M. Hutchings and M. Sullivan, _The periodic Floer homology of a Dehn twist_,
  Algebraic & Geometric Topology 5 (2005), 301--354.
* D. Salamon, _Lectures on Floer homology_, in Symplectic Geometry and Topology, IAS/Park City Math.
  Ser. 7 (1999), Section 2, for the operator $`\partial s + A` with $`A` self-adjoint.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti

section Operator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J₀ : V →L[ℝ] V} {S : ℝ → V →L[ℝ] V} {u : ℝ × ℝ → V} {ε₁ ε₂ ℓ d : ℝ}

/-- The model normal operator $`D u = \partial s u + (J_0 \partial t u + S(t) u)` of an orbit torus,
acting on maps $`u : \mathbb{R} \times \mathbb{R} \to V` with $`s` the first and $`t` the second
coordinate. Here $`\partial s u` and $`\partial t u` are the derivatives of {lean}`u` in the
directions $`(1, 0)` and $`(0, 1)`. -/
def orbitTorusOperator (J₀ : V →L[ℝ] V) (S : ℝ → V →L[ℝ] V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  fderiv ℝ u z stdComplexLineReal + (J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z))

/-- Unfolding {name}`orbitTorusOperator` at a point. -/
theorem orbitTorusOperator_apply (z : ℝ × ℝ) :
    orbitTorusOperator J₀ S u z =
      fderiv ℝ u z stdComplexLineReal + (J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)) :=
  (rfl)

/-- The orbit-torus operator vanishes on the zero map. -/
@[simp]
theorem orbitTorusOperator_zero : orbitTorusOperator J₀ S (0 : ℝ × ℝ → V) = 0 := by
  funext z
  simp [orbitTorusOperator_apply]

/-- The orbit-torus operator is additive on maps differentiable at the point. -/
theorem orbitTorusOperator_add {v : ℝ × ℝ → V} {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    orbitTorusOperator J₀ S (u + v) z =
      orbitTorusOperator J₀ S u z + orbitTorusOperator J₀ S v z := by
  simp only [orbitTorusOperator_apply, fderiv_add hu hv, add_apply, map_add,
    Pi.add_apply]
  abel

/-- The orbit-torus operator commutes with multiplication by a real scalar. -/
@[simp]
theorem orbitTorusOperator_smul (c : ℝ) :
    orbitTorusOperator J₀ S (c • u) = c • orbitTorusOperator J₀ S u := by
  funext z
  simp only [orbitTorusOperator_apply, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, map_smul, smul_add]

section Adjoint

variable {v : ℝ × ℝ → V}

/-- The formal adjoint $`D^\dagger u = -\partial s u + (J_0 \partial t u + S(t) u)` of the
orbit-torus operator {name}`TauCeti.orbitTorusOperator`, for {lean}`J₀` skew-adjoint and {lean}`S`
symmetric
({forward}`TauCeti.setIntegral_inner_orbitTorusOperator_eq_setIntegral_inner_orbitTorusAdjoint`). -/
def orbitTorusAdjoint (J₀ : V →L[ℝ] V) (S : ℝ → V →L[ℝ] V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  -fderiv ℝ u z stdComplexLineReal + (J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z))

/-- Unfolding {name}`orbitTorusAdjoint` at a point. -/
theorem orbitTorusAdjoint_apply (z : ℝ × ℝ) :
    orbitTorusAdjoint J₀ S u z =
      -fderiv ℝ u z stdComplexLineReal + (J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)) :=
  (rfl)

/-- *$`D^\dagger` is the formal adjoint of $`D`.* For $`C^1` maps {lean}`u` and {lean}`v`, both
twisted by the signs {lean}`ε₁` along $`(\mathcal{l}, 0)` and {lean}`ε₂` along $`(0, d)` with
$`\varepsilon_1^2 = \varepsilon_2^2 = 1`, and for {lean}`J₀` skew-adjoint and {lean}`S` symmetric,
$`\int \langle D u, v \rangle = \int \langle u, D^\dagger v \rangle` over the fundamental rectangle
$`[0, \mathcal{l}] \times [0, d]`. The difference of the integrands is
$`\partial s \langle u, v \rangle - \partial t \langle u, J_0 v \rangle`, whose two potentials are
periodic because the twists square to one. -/
theorem setIntegral_inner_orbitTorusOperator_eq_setIntegral_inner_orbitTorusAdjoint
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1) (hus : ∀ s t, u (s + ℓ, t) = ε₁ • u (s, t))
    (hut : ∀ s t, u (s, t + d) = ε₂ • u (s, t)) (hvs : ∀ s t, v (s + ℓ, t) = ε₁ • v (s, t))
    (hvt : ∀ s t, v (s, t + d) = ε₂ • v (s, t)) :
    ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, ⟪orbitTorusOperator J₀ S u z, v z⟫ =
      ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, ⟪u z, orbitTorusAdjoint J₀ S v z⟫ := by
  set e₁ := stdComplexLineReal
  set e₂ := stdComplexLineImag
  have hR : IsCompact (Icc (0 : ℝ) ℓ ×ˢ Icc 0 d) := isCompact_Icc.prod isCompact_Icc
  have hu1 : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hv1 : Differentiable ℝ v := hv.differentiable one_ne_zero
  have hu0 := hu.continuous
  have hv0 := hv.continuous
  -- The two potentials and their partial derivatives.
  set φ₁ : ℝ × ℝ → ℝ := fun z => ⟪u z, fderiv ℝ v z e₁⟫ + ⟪fderiv ℝ u z e₁, v z⟫
  set φ₂ : ℝ × ℝ → ℝ := fun z => ⟪u z, J₀ (fderiv ℝ v z e₂)⟫ + ⟪fderiv ℝ u z e₂, J₀ (v z)⟫
  have hφ₁ : Continuous φ₁ := by fun_prop
  have hφ₂ : Continuous φ₂ := by fun_prop
  have hI₁ : ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, φ₁ z = 0 := by
    refine setIntegral_rect_eq_zero_of_hasDerivAt_fst hφ₁ (Φ := fun z => ⟪u z, v z⟫)
      (fun s t => HasDerivAt.inner ℝ (hasDerivAt_slice_left (hu1 (s, t)))
        (hasDerivAt_slice_left (hv1 (s, t)))) fun t => ?_
    have hu' : u (ℓ, t) = ε₁ • u (0, t) := by simpa using hus 0 t
    have hv' : v (ℓ, t) = ε₁ • v (0, t) := by simpa using hvs 0 t
    simp only [hu', hv', real_inner_smul_left, real_inner_smul_right]
    linear_combination ⟪u (0, t), v (0, t)⟫ * hε₁
  have hI₂ : ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, φ₂ z = 0 := by
    refine setIntegral_rect_eq_zero_of_hasDerivAt_snd hφ₂ (Φ := fun z => ⟪u z, J₀ (v z)⟫)
      (fun s t => HasDerivAt.inner ℝ (hasDerivAt_slice_right (hu1 (s, t)))
        (J₀.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_right (hv1 (s, t)))))
      fun s => ?_
    have hu' : u (s, d) = ε₂ • u (s, 0) := by simpa using hut s 0
    have hv' : v (s, d) = ε₂ • v (s, 0) := by simpa using hvt s 0
    simp only [hu', hv', map_smul, real_inner_smul_left, real_inner_smul_right]
    linear_combination ⟪u (s, 0), J₀ (v (s, 0))⟫ * hε₂
  -- Pointwise, the difference of the two integrands is `φ₁ - φ₂`.
  have hpt : (fun z => ⟪orbitTorusOperator J₀ S u z, v z⟫ - ⟪u z, orbitTorusAdjoint J₀ S v z⟫) =
      fun z => φ₁ z - φ₂ z := by
    funext z
    simp only [orbitTorusOperator_apply, orbitTorusAdjoint_apply, φ₁, φ₂, e₁, e₂, inner_add_left,
      inner_add_right, inner_neg_right, hJ₀ (fderiv ℝ u z stdComplexLineImag), hS z.2 (u z)]
    ring
  have hc₁ : Continuous fun z => ⟪orbitTorusOperator J₀ S u z, v z⟫ := by
    simp only [orbitTorusOperator_apply]
    fun_prop
  have hc₂ : Continuous fun z => ⟪u z, orbitTorusAdjoint J₀ S v z⟫ := by
    simp only [orbitTorusAdjoint_apply]
    fun_prop
  have h := congrArg (fun f : ℝ × ℝ → ℝ => ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, f z) hpt
  rw [integral_sub (hc₁.continuousOn.integrableOn_compact hR)
      (hc₂.continuousOn.integrableOn_compact hR),
    integral_sub (hφ₁.continuousOn.integrableOn_compact hR)
      (hφ₂.continuousOn.integrableOn_compact hR), hI₁, hI₂, sub_self, sub_eq_zero] at h
  exact h

/-- *Reflection intertwines $`D` and $`D^\dagger`.* The operator $`D` applied to the reflection
$`(s, t) \mapsto u (-s, t)` is the reflection of $`D^\dagger u`. -/
theorem orbitTorusOperator_comp_neg_fst (z : ℝ × ℝ) :
    orbitTorusOperator J₀ S (fun w => u (-w.1, w.2)) z = orbitTorusAdjoint J₀ S u (-z.1, z.2) := by
  simp only [orbitTorusOperator_apply, orbitTorusAdjoint_apply, stdComplexLineReal,
    stdComplexLineImag, fderiv_comp_neg_fst_apply_mk_zero, fderiv_comp_neg_fst_apply_zero_mk]

/-- *Reflection intertwines $`D^\dagger` and $`D`.* The formal adjoint $`D^\dagger` applied to the
reflection $`(s, t) \mapsto u (-s, t)` is the reflection of $`D u`. -/
theorem orbitTorusAdjoint_comp_neg_fst (z : ℝ × ℝ) :
    orbitTorusAdjoint J₀ S (fun w => u (-w.1, w.2)) z = orbitTorusOperator J₀ S u (-z.1, z.2) := by
  simpa using (orbitTorusOperator_comp_neg_fst (J₀ := J₀) (S := S)
    (u := fun w => u (-w.1, w.2)) (-z.1, z.2)).symm

/-- The orbit-torus adjoint is additive on maps differentiable at the point. -/
theorem orbitTorusAdjoint_add {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    orbitTorusAdjoint J₀ S (u + v) z = orbitTorusAdjoint J₀ S u z + orbitTorusAdjoint J₀ S v z := by
  simp only [orbitTorusAdjoint_apply, fderiv_add hu hv, add_apply, map_add, Pi.add_apply]
  abel

/-- The orbit-torus adjoint commutes with multiplication by a real scalar. -/
@[simp]
theorem orbitTorusAdjoint_smul (c : ℝ) :
    orbitTorusAdjoint J₀ S (c • u) = c • orbitTorusAdjoint J₀ S u := by
  funext z
  simp only [orbitTorusAdjoint_apply, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, map_smul, smul_add, smul_neg]

/-- The orbit-torus adjoint vanishes on the zero map. -/
@[simp]
theorem orbitTorusAdjoint_zero : orbitTorusAdjoint J₀ S (0 : ℝ × ℝ → V) = 0 := by
  funext z
  simp [orbitTorusAdjoint_apply]

/-- Where the $`s`-derivative of {lean}`u` vanishes, $`D^\dagger u = D u`. -/
theorem orbitTorusAdjoint_eq_orbitTorusOperator {z : ℝ × ℝ}
    (h : fderiv ℝ u z stdComplexLineReal = 0) :
    orbitTorusAdjoint J₀ S u z = orbitTorusOperator J₀ S u z := by
  rw [orbitTorusAdjoint_apply, orbitTorusOperator_apply, h, neg_zero]

end Adjoint

/-- The first potential $`\varphi_1` of the cross term
$`\langle \partial s u, J_0 \partial t u + S(t) u \rangle`: the $`s`-derivative of
$`\langle u, S u \rangle + \langle u, J_0 \partial t u \rangle`. -/
private def crossTermPotential₁ (J₀ : V →L[ℝ] V) (S : ℝ → V →L[ℝ] V) (u : ℝ × ℝ → V)
    (z : ℝ × ℝ) : ℝ :=
  (⟪u z, S z.2 (fderiv ℝ u z stdComplexLineReal)⟫ +
      ⟪fderiv ℝ u z stdComplexLineReal, S z.2 (u z)⟫) +
    (⟪u z, J₀ (fderiv ℝ (fderiv ℝ u) z stdComplexLineReal stdComplexLineImag)⟫ +
      ⟪fderiv ℝ u z stdComplexLineReal, J₀ (fderiv ℝ u z stdComplexLineImag)⟫)

/-- The second potential $`\varphi_2` of the cross term
$`\langle \partial s u, J_0 \partial t u + S(t) u \rangle`: the $`t`-derivative of
$`\langle u, J_0 \partial s u \rangle`. -/
private def crossTermPotential₂ (J₀ : V →L[ℝ] V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : ℝ :=
  ⟪u z, J₀ (fderiv ℝ (fderiv ℝ u) z stdComplexLineImag stdComplexLineReal)⟫ +
    ⟪fderiv ℝ u z stdComplexLineImag, J₀ (fderiv ℝ u z stdComplexLineReal)⟫

/-- Pointwise, the cross term $`\langle \partial s u, J_0 \partial t u + S(t) u \rangle` is half of
$`\varphi_1 - \varphi_2`, by symmetry of {lean}`S` and of the second derivative and skew-adjointness
of {lean}`J₀`. -/
private theorem inner_fderiv_eq_half_sub
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hu : ContDiff ℝ 2 u) (z : ℝ × ℝ) :
    ⟪fderiv ℝ u z stdComplexLineReal, J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)⟫ =
      (crossTermPotential₁ J₀ S u z - crossTermPotential₂ J₀ u z) / 2 := by
  have k₁ : ⟪u z, S z.2 (fderiv ℝ u z stdComplexLineReal)⟫ =
      ⟪fderiv ℝ u z stdComplexLineReal, S z.2 (u z)⟫ := by
    rw [← hS, real_inner_comm]
  have k₂ : ⟪fderiv ℝ u z stdComplexLineImag, J₀ (fderiv ℝ u z stdComplexLineReal)⟫ =
      -⟪fderiv ℝ u z stdComplexLineReal, J₀ (fderiv ℝ u z stdComplexLineImag)⟫ := by
    rw [← hJ₀, real_inner_comm]
  have k₃ : fderiv ℝ (fderiv ℝ u) z stdComplexLineReal stdComplexLineImag =
      fderiv ℝ (fderiv ℝ u) z stdComplexLineImag stdComplexLineReal :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  simp only [crossTermPotential₁, crossTermPotential₂, inner_add_right, k₁, k₂, k₃]
  ring

/-- The first potential $`\varphi_1` of a $`C^2` map is continuous. -/
private theorem continuous_crossTermPotential₁ (hScont : Continuous S) (hu : ContDiff ℝ 2 u) :
    Continuous (crossTermPotential₁ J₀ S u) := by
  have hdu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  unfold crossTermPotential₁
  fun_prop

/-- The second potential $`\varphi_2` of a $`C^2` map is continuous. -/
private theorem continuous_crossTermPotential₂ (hu : ContDiff ℝ 2 u) :
    Continuous (crossTermPotential₂ J₀ u) := by
  have hdu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  unfold crossTermPotential₂
  fun_prop

/-- The first potential $`\varphi_1` integrates to zero over the fundamental rectangle: its
primitive $`\langle u, S u \rangle + \langle u, J_0 \partial t u \rangle` in $`s` is
{lean}`ℓ`-periodic in $`s` because $`\varepsilon_1^2 = 1`. -/
private theorem setIntegral_crossTermPotential₁_eq_zero (hScont : Continuous S)
    (hu : ContDiff ℝ 2 u) (hε₁ : ε₁ ^ 2 = 1) (hs : ∀ s t, u (s + ℓ, t) = ε₁ • u (s, t)) :
    ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, crossTermPotential₁ J₀ S u z = 0 := by
  set e₁ := stdComplexLineReal
  set e₂ := stdComplexLineImag
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu1 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hus (s t : ℝ) : HasDerivAt (fun s => u (s, t)) (fderiv ℝ u (s, t) e₁) s :=
    (hu1 _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left s t)
  refine setIntegral_rect_eq_zero_of_hasDerivAt_fst (continuous_crossTermPotential₁ hScont hu)
    (Φ := fun z => ⟪u z, S z.2 (u z)⟫ + ⟪u z, J₀ (fderiv ℝ u z e₂)⟫)
    (fun s t => ((hus s t).inner ℝ ((S t).hasFDerivAt.comp_hasDerivAt s (hus s t))).add
      ((hus s t).inner ℝ (J₀.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_fderiv_apply_fst (hdu1 _) e₂)))) fun t => ?_
  have h0 : u (ℓ, t) = ε₁ • u (0, t) := by simpa using hs 0 t
  have h0' : fderiv ℝ u (ℓ, t) = ε₁ • fderiv ℝ u (0, t) := by
    simpa using fderiv_add_eq_smul (c := (ℓ, (0 : ℝ)))
      (fun ⟨a, b⟩ => by simpa using hs a b) (0, t)
  simp only [h0, h0', map_smul, smul_apply, real_inner_smul_left, real_inner_smul_right]
  linear_combination (⟪u (0, t), S t (u (0, t))⟫ + ⟪u (0, t), J₀ (fderiv ℝ u (0, t) e₂)⟫) * hε₁

/-- The second potential $`\varphi_2` integrates to zero over the fundamental rectangle: its
primitive $`\langle u, J_0 \partial s u \rangle` in $`t` is {lean}`d`-periodic in $`t` because
$`\varepsilon_2^2 = 1`. -/
private theorem setIntegral_crossTermPotential₂_eq_zero (hu : ContDiff ℝ 2 u)
    (hε₂ : ε₂ ^ 2 = 1) (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t)) :
    ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, crossTermPotential₂ J₀ u z = 0 := by
  set e₁ := stdComplexLineReal
  set e₂ := stdComplexLineImag
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu1 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hut (s t : ℝ) : HasDerivAt (fun t => u (s, t)) (fderiv ℝ u (s, t) e₂) t :=
    (hu1 _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodMk_right s t)
  refine setIntegral_rect_eq_zero_of_hasDerivAt_snd (continuous_crossTermPotential₂ hu)
    (Φ := fun z => ⟪u z, J₀ (fderiv ℝ u z e₁)⟫)
    (fun s t => (hut s t).inner ℝ (J₀.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_fderiv_apply_snd (hdu1 _) e₁))) fun s => ?_
  have h0 : u (s, d) = ε₂ • u (s, 0) := by simpa using ht s 0
  have h0' : fderiv ℝ u (s, d) = ε₂ • fderiv ℝ u (s, 0) := by
    simpa using fderiv_add_eq_smul (c := ((0 : ℝ), d))
      (fun ⟨a, b⟩ => by simpa using ht a b) (s, 0)
  simp only [h0, h0', map_smul, smul_apply, real_inner_smul_left, real_inner_smul_right]
  linear_combination ⟪u (s, 0), J₀ (fderiv ℝ u (s, 0) e₁)⟫ * hε₂

/-- The cross term $`\langle \partial s u, J_0 \partial t u + S(t) u \rangle` of $`\|D u\|^2`
integrates to zero over the fundamental rectangle: it is half of
$`\partial s \langle u, S u + J_0 \partial t u \rangle - \partial t \langle u, J_0 \partial s u \rangle`,
and both potentials are periodic because the twists square to one. -/
private theorem setIntegral_inner_fderiv_eq_zero
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hu : ContDiff ℝ 2 u) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hs : ∀ s t, u (s + ℓ, t) = ε₁ • u (s, t)) (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t)) :
    ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d,
      ⟪fderiv ℝ u z stdComplexLineReal, J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)⟫ =
      0 := by
  have hR : IsCompact (Icc (0 : ℝ) ℓ ×ˢ Icc 0 d) := isCompact_Icc.prod isCompact_Icc
  simp only [inner_fderiv_eq_half_sub hJ₀ hS hu]
  rw [integral_div, integral_sub
    ((continuous_crossTermPotential₁ hScont hu).continuousOn.integrableOn_compact hR)
    ((continuous_crossTermPotential₂ hu).continuousOn.integrableOn_compact hR),
    setIntegral_crossTermPotential₁_eq_zero hScont hu hε₁ hs,
    setIntegral_crossTermPotential₂_eq_zero hu hε₂ ht, sub_self, zero_div]

/-- *The energy identity for the orbit-torus operator.* For a $`C^2` map {lean}`u` which is twisted
periodic with signs {lean}`ε₁` in $`s` and {lean}`ε₂` in $`t`, with {lean}`J₀` skew-adjoint and
{lean}`S` symmetric, the $`L^2` norm of $`D u = \partial s u + A u` over the fundamental rectangle
$`[0, \mathcal{l}] \times [0, d]` splits as $`\|\partial s u\|^2 + \|A u\|^2`, where
$`A u = J_0 \partial t u + S(t) u`. This is the integrated form of $`D^* D = -\partial s^2 + A^2`.
-/
theorem setIntegral_norm_sq_orbitTorusOperator
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hu : ContDiff ℝ 2 u) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hs : ∀ s t, u (s + ℓ, t) = ε₁ • u (s, t)) (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t)) :
    ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, ‖orbitTorusOperator J₀ S u z‖ ^ 2 =
      ∫ z in Icc (0 : ℝ) ℓ ×ˢ Icc 0 d, (‖fderiv ℝ u z stdComplexLineReal‖ ^ 2 +
        ‖J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)‖ ^ 2) := by
  have hR : IsCompact (Icc (0 : ℝ) ℓ ×ˢ Icc 0 d) := isCompact_Icc.prod isCompact_Icc
  have hdu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hu0 := hu.continuous
  have hpt : (fun z => ‖orbitTorusOperator J₀ S u z‖ ^ 2) = fun z =>
      (‖fderiv ℝ u z stdComplexLineReal‖ ^ 2 +
        ‖J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)‖ ^ 2) +
      2 * ⟪fderiv ℝ u z stdComplexLineReal,
        J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)⟫ := by
    funext z
    rw [orbitTorusOperator_apply, norm_add_sq_real]
    ring
  have h₁ : Continuous fun z : ℝ × ℝ => ‖fderiv ℝ u z stdComplexLineReal‖ ^ 2 +
      ‖J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)‖ ^ 2 := by fun_prop
  have h₂ : Continuous fun z : ℝ × ℝ => 2 * ⟪fderiv ℝ u z stdComplexLineReal,
      J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)⟫ := by fun_prop
  rw [hpt, integral_add (h₁.continuousOn.integrableOn_compact hR)
    (h₂.continuousOn.integrableOn_compact hR), integral_const_mul,
    setIntegral_inner_fderiv_eq_zero hJ₀ hS hScont hu hε₁ hε₂ hs ht, mul_zero, add_zero]

/-- *Elements of the kernel are independent of $`s`.* If a twisted periodic $`C^2` map, with twists
squaring to one, period $`\mathcal{l} > 0` in $`s` and period $`d > 0` in $`t`, solves $`D u = 0`,
then $`\partial s u = 0` everywhere. -/
theorem fderiv_apply_stdComplexLineReal_eq_zero_of_orbitTorusOperator_eq_zero (hℓ : 0 < ℓ)
    (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hu : ContDiff ℝ 2 u) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    (hs : ∀ s t, u (s + ℓ, t) = ε₁ • u (s, t)) (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t))
    (hD : ∀ z, orbitTorusOperator J₀ S u z = 0) (z : ℝ × ℝ) :
    fderiv ℝ u z stdComplexLineReal = 0 := by
  have hdu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hu0 := hu.continuous
  have hf : Continuous fun z : ℝ × ℝ => ‖fderiv ℝ u z stdComplexLineReal‖ ^ 2 +
      ‖J₀ (fderiv ℝ u z stdComplexLineImag) + S z.2 (u z)‖ ^ 2 := by fun_prop
  have hzero := eqOn_zero_of_setIntegral_rect_eq_zero hℓ hd hf.continuousOn
      (fun z _ => by positivity) <| by
    rw [← setIntegral_norm_sq_orbitTorusOperator hJ₀ hS hScont hu hε₁ hε₂ hs ht]
    simp [hD]
  -- `‖∂s u‖` is periodic in both variables, so it suffices to look at the rectangle.
  have habs₁ : |ε₁| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg ε₁) two_ne_zero).1
    (by rw [sq_abs, hε₁])
  have habs₂ : |ε₂| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg ε₂) two_ne_zero).1
    (by rw [sq_abs, hε₂])
  set g : ℝ × ℝ → ℝ := fun z => ‖fderiv ℝ u z stdComplexLineReal‖
  have hg₁ (t : ℝ) : Function.Periodic (fun s => g (s, t)) ℓ := fun s => by
    have := fderiv_add_eq_smul (𝕜 := ℝ) (c := (ℓ, (0 : ℝ))) (a := ε₁)
      (fun ⟨a, b⟩ => by simpa using hs a b) (s, t)
    simp only [Prod.mk_add_mk, add_zero] at this
    simp [g, this, norm_smul, habs₁]
  have hg₂ (s : ℝ) : Function.Periodic (fun t => g (s, t)) d := fun t => by
    have := fderiv_add_eq_smul (𝕜 := ℝ) (c := ((0 : ℝ), d)) (a := ε₂)
      (fun ⟨a, b⟩ => by simpa using ht a b) (s, t)
    simp only [Prod.mk_add_mk, add_zero] at this
    simp [g, this, norm_smul, habs₂]
  obtain ⟨s, t⟩ := z
  obtain ⟨s₀, hs₀, h₁⟩ := (hg₁ t).exists_mem_Ico₀ hℓ s
  obtain ⟨t₀, ht₀, h₂⟩ := (hg₂ s₀).exists_mem_Ico₀ hd t
  have h₀ := @hzero (s₀, t₀) ⟨Ico_subset_Icc_self hs₀, Ico_subset_Icc_self ht₀⟩
  have hg0 : g (s₀, t₀) = 0 := by
    have _ : 0 ≤ ‖J₀ (fderiv ℝ u (s₀, t₀) stdComplexLineImag) + S t₀ (u (s₀, t₀))‖ ^ 2 := by
      positivity
    have h₄ : 0 ≤ g (s₀, t₀) := norm_nonneg _
    simp only [Pi.zero_apply] at h₀
    nlinarith
  have hz : g (s, t) = 0 := by rw [h₁, h₂, hg0]
  simpa [g] using hz

/-- *Twisting along the circle factor kills the kernel.* A $`C^2` solution of $`D u = 0` which is
antiperiodic in $`s` with period $`\mathcal{l} > 0`, and twisted periodic in $`t` with period
$`d > 0` and a sign {lean}`ε₂`, vanishes. -/
theorem eq_zero_of_orbitTorusOperator_eq_zero_of_antiperiodic (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hu : ContDiff ℝ 2 u) (hε₂ : ε₂ ^ 2 = 1)
    (hs : ∀ s t, u (s + ℓ, t) = -u (s, t)) (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t))
    (hD : ∀ z, orbitTorusOperator J₀ S u z = 0) : u = 0 := by
  have h0 := fderiv_apply_stdComplexLineReal_eq_zero_of_orbitTorusOperator_eq_zero (ε₁ := -1)
    hℓ hd hJ₀ hS hScont hu (by norm_num) hε₂ (fun s t => by rw [hs, neg_one_smul]) ht hD
  have hc := apply_eq_apply_zero_of_fderiv_fst_eq_zero (hu.differentiable (by norm_num)) h0
  funext ⟨s, t⟩
  have h1 := hs 0 t
  rw [zero_add, hc] at h1
  rw [Pi.zero_apply, hc]
  have h2 : (2 : ℝ) • u (0, t) = 0 := by rw [two_smul]; nth_rw 1 [h1]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

section Complete

variable [CompleteSpace V]

/-- *The kernel without circle twist is given by the propagator.* If $`J_0^2 = -1`, a $`C^2`
solution of $`D u = 0` which is periodic in $`s` with period $`\mathcal{l} > 0` is
$`u (s, t) = \Psi(t) (u 0)`, where $`\Psi = \operatorname{dysonSeriesLeft}(J_0 \circ S)` is the
propagator of the loop equation $`w' = J_0 S(t) w`. -/
theorem apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hScont : Continuous S) (hu : ContDiff ℝ 2 u)
    (hε₂ : ε₂ ^ 2 = 1) (hs : ∀ s t, u (s + ℓ, t) = u (s, t))
    (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t)) (hD : ∀ z, orbitTorusOperator J₀ S u z = 0)
    (z : ℝ × ℝ) : u z = dysonSeriesLeft (fun t => J₀ ∘L S t) z.2 (u 0) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h0 := fderiv_apply_stdComplexLineReal_eq_zero_of_orbitTorusOperator_eq_zero (ε₁ := 1)
    hℓ hd hJ₀ hS hScont hu (one_pow 2) hε₂ (fun s t => by rw [hs, one_smul]) ht hD
  have hc := apply_eq_apply_zero_of_fderiv_fst_eq_zero hu1 h0
  -- On the line `s = 0`, the equation `J₀ ∂t u + S u = 0` reads `∂t u = J₀ S u`.
  have hw (t : ℝ) : HasDerivAt (fun t => u (0, t)) ((J₀ ∘L S t) (u (0, t))) t := by
    have hl : HasDerivAt (fun t => u (0, t)) (fderiv ℝ u (0, t) stdComplexLineImag) t :=
      (hu1 _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodMk_right 0 t)
    have hz := hD (0, t)
    rw [orbitTorusOperator_apply, h0, zero_add, add_eq_zero_iff_eq_neg] at hz
    have hb : fderiv ℝ u (0, t) stdComplexLineImag = J₀ (S t (u (0, t))) := by
      have h2 := congrArg J₀ hz
      rwa [hJ₀sq, map_neg, neg_inj] at h2
    simpa [Function.comp_def, hb] using hl
  obtain ⟨s, t⟩ := z
  rw [hc, eq_dysonSeriesLeft_apply (continuous_const.clm_comp hScont) hw t]
  rfl

/-- *Return condition.* For a $`C^2` solution of $`D u = 0` periodic in $`s` and twisted by
{lean}`ε₂` in $`t`, the value {lean}`u 0` lies in the {lean}`ε₂`-eigenspace of the return map
$`\Psi(d)`, that is, $`\Psi(d) (u 0) = \varepsilon_2 \cdot u 0`. -/
theorem dysonSeriesLeft_apply_eq_smul_of_orbitTorusOperator_eq_zero (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hScont : Continuous S) (hu : ContDiff ℝ 2 u)
    (hε₂ : ε₂ ^ 2 = 1) (hs : ∀ s t, u (s + ℓ, t) = u (s, t))
    (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t)) (hD : ∀ z, orbitTorusOperator J₀ S u z = 0) :
    dysonSeriesLeft (fun t => J₀ ∘L S t) d (u 0) = ε₂ • u 0 := by
  have h := apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero hℓ hd hJ₀ hJ₀sq hS
    hScont hu hε₂ hs ht hD (0, d)
  have h' := ht 0 0
  rw [zero_add] at h'
  rw [← h, h']
  rfl

/-- The propagator $`\Psi` of the loop equation $`w' = J_0 S(t) w`, applied to a vector {lean}`v`
and extended constantly in $`s`, solves $`D u = 0`. -/
theorem orbitTorusOperator_dysonSeriesLeft_apply_eq_zero (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    (hScont : Continuous S) (v : V) (z : ℝ × ℝ) :
    orbitTorusOperator J₀ S (fun z => dysonSeriesLeft (fun t => J₀ ∘L S t) z.2 v) z = 0 := by
  have hg := hasDerivAt_dysonSeriesLeft_apply
    ((continuous_const (y := J₀)).clm_comp hScont) v z.2
  have hf : HasFDerivAt (fun z : ℝ × ℝ => dysonSeriesLeft (fun t => J₀ ∘L S t) z.2 v) _ z :=
    (hasDerivAt_iff_hasFDerivAt.1 hg).comp z hasFDerivAt_snd
  rw [orbitTorusOperator_apply, hf.fderiv]
  simp [stdComplexLineReal, stdComplexLineImag, hJ₀sq]

/-- For a $`C^m` path {lean}`S`, the propagator $`\Psi` of the loop equation $`w' = J_0 S(t) w`,
applied to a vector {lean}`v` and extended constantly in $`s`, is a $`C^{m+1}` map. -/
theorem contDiff_dysonSeriesLeft_apply_snd {m : ℕ} (hS : ContDiff ℝ m S) (v : V) :
    ContDiff ℝ (m + 1) fun z : ℝ × ℝ => dysonSeriesLeft (fun t => J₀ ∘L S t) z.2 v :=
  ((contDiff_dysonSeriesLeft ((contDiff_const (c := J₀)).clm_comp hS)).clm_apply
    contDiff_const).comp contDiff_snd

end Complete

/-! ### Finite covers

A finite cover of the torus
$`(\mathbb{R} / \mathcal{l}\mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z})` is the quotient of the
plane by a sublattice of finite index in $`\mathcal{l}\mathbb{Z} \times d\mathbb{Z}`. Every such
sublattice has a basis $`(k \mathcal{l}, 0)`, $`(a \mathcal{l}, n d)` with $`k, n \ge 1` and
$`a \in \mathbb{Z}` (its Hermite normal form), and a real sign character of the cover is determined
by its values $`\varepsilon_1, \varepsilon_2 \in \{\pm 1\}` on these two generators. Since $`S` is
$`d`-periodic, the model operator lifts to every cover, and its twisted versions act on maps $`u`
with $`u (s + k \mathcal{l}, t) = \varepsilon_1 u (s, t)` and
$`u (s + a \mathcal{l}, t + n d) = \varepsilon_2 u (s, t)`. -/

/-- *Periodicity in $`t` on a finite cover.* Let $`k, n \in \mathbb{N}` and $`a \in \mathbb{Z}`. If
{lean}`w` is twisted by a sign {lean}`ε₁` along $`(k \mathcal{l}, 0)` and by a sign {lean}`ε₂` along
$`(a \mathcal{l}, n d)`, then {lean}`w` is periodic in $`t` with period $`2 k n d`, because
$`2 k (a \mathcal{l}, n d) - 2 a (k \mathcal{l}, 0) = (0, 2 k n d)`. -/
theorem periodic_snd_of_twists {M : Type*} [MulAction ℝ M] {w : ℝ × ℝ → M}
    (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ} {a : ℤ}
    (hs : ∀ s t, w (s + k * ℓ, t) = ε₁ • w (s, t))
    (ht : ∀ s t, w (s + a * ℓ, t + n * d) = ε₂ • w (s, t)) (s : ℝ) :
    Function.Periodic (fun t => w (s, t)) (2 * k * n * d) := fun t => by
  -- A sign twist along a translation `p` gives periodicity along `2 p`.
  have hper₂ {p : ℝ × ℝ} {ε : ℝ} (hε : ε ^ 2 = 1) (h : ∀ z, w (z + p) = ε • w z) :
      Function.Periodic w (2 • p) := fun z => by
    rw [two_smul, ← add_assoc, h, h, smul_smul, ← sq, hε, one_smul]
  have h₁ := hper₂ (p := ((k : ℝ) * ℓ, 0)) hε₁ fun ⟨s, t⟩ => by
    rw [Prod.mk_add_mk, add_zero]; exact hs s t
  have h₂ := hper₂ (p := ((a : ℝ) * ℓ, (n : ℝ) * d)) hε₂ fun ⟨s, t⟩ => by
    rw [Prod.mk_add_mk]; exact ht s t
  have hv : (k : ℤ) • (2 • ((a : ℝ) * ℓ, (n : ℝ) * d)) - a • (2 • ((k : ℝ) * ℓ, (0 : ℝ))) =
      ((0 : ℝ), 2 * k * n * d) := by
    ext <;> simp <;> ring
  have h := (h₂.zsmul (k : ℤ)).sub_period (h₁.zsmul a) (s, t)
  rwa [hv, Prod.mk_add_mk, add_zero] at h

/-- *Twisting along the circle factor kills the kernel on a finite cover.* Let $`k, n \ge 1` and
$`a \in \mathbb{Z}`. A $`C^2` solution of $`D u = 0` which is twisted by the sign {lean}`ε₁` along
$`(k \mathcal{l}, 0)` and by the sign {lean}`ε₂` along $`(a \mathcal{l}, n d)` either vanishes or
has $`\varepsilon_1 = 1`. -/
theorem eq_one_or_eq_zero_of_orbitTorusOperator_eq_zero (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hu : ContDiff ℝ 2 u) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {a : ℤ}
    (hs : ∀ s t, u (s + k * ℓ, t) = ε₁ • u (s, t))
    (ht : ∀ s t, u (s + a * ℓ, t + n * d) = ε₂ • u (s, t))
    (hD : ∀ z, orbitTorusOperator J₀ S u z = 0) :
    ε₁ = 1 ∨ u = 0 := by
  -- On the rectangular cover with periods `k ℓ` and `2 k n d`, the twist along `(k ℓ, 0)` forces
  -- `ε₁ = 1` or `u = 0`.
  rcases sq_eq_one_iff.1 hε₁ with h | h
  · exact .inl h
  · have hT : 0 < 2 * (k : ℝ) * n * d := by positivity
    exact .inr <| eq_zero_of_orbitTorusOperator_eq_zero_of_antiperiodic
      (mul_pos (Nat.cast_pos.2 hk) hℓ) hT hJ₀ hS hScont hu (one_pow 2)
      (fun s t => by rw [hs, h, neg_one_smul])
      (fun s t => by rw [one_smul]; exact periodic_snd_of_twists hε₁ hε₂ hs ht s t) hD

section Complete

variable [CompleteSpace V]

/-- *Kernel elements on a finite cover.* Let $`k, n \ge 1` and $`a \in \mathbb{Z}`. A $`C^2`
solution of $`D u = 0` which is twisted by the sign {lean}`ε₁` along $`(k \mathcal{l}, 0)` and by
the sign {lean}`ε₂` along $`(a \mathcal{l}, n d)` is given by the propagator,
$`u (s, t) = \Psi(t) (u 0)`. -/
theorem apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero_of_twists
    (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hScont : Continuous S) (hu : ContDiff ℝ 2 u) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {a : ℤ}
    (hs : ∀ s t, u (s + k * ℓ, t) = ε₁ • u (s, t))
    (ht : ∀ s t, u (s + a * ℓ, t + n * d) = ε₂ • u (s, t))
    (hD : ∀ z, orbitTorusOperator J₀ S u z = 0) (z : ℝ × ℝ) :
    u z = dysonSeriesLeft (fun t => J₀ ∘L S t) z.2 (u 0) := by
  have hkℓ : 0 < (k : ℝ) * ℓ := mul_pos (Nat.cast_pos.2 hk) hℓ
  have hT : 0 < 2 * (k : ℝ) * n * d := by positivity
  -- Either `ε₁ = 1` and `u` is periodic on a rectangular cover, or `u = 0`.
  rcases eq_one_or_eq_zero_of_orbitTorusOperator_eq_zero hℓ hd hJ₀ hS hScont hu hε₁ hε₂ hk hn hs
    ht hD with h | h
  · exact apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero hkℓ hT hJ₀ hJ₀sq hS
      hScont hu (one_pow 2) (fun s t => by rw [hs, h, one_smul])
      (fun s t => by rw [one_smul]; exact periodic_snd_of_twists hε₁ hε₂ hs ht s t) hD z
  · simp [h]

/-- *Return condition on a finite cover.* Let $`k, n \ge 1` and $`a \in \mathbb{Z}`. For a $`C^2`
solution of $`D u = 0` which is twisted by the sign {lean}`ε₁` along $`(k \mathcal{l}, 0)` and by
the sign {lean}`ε₂` along $`(a \mathcal{l}, n d)`, the value {lean}`u 0` lies in the
{lean}`ε₂`-eigenspace of $`\Psi(d)^n`, the return map of the {lean}`n`-th iterate of the loop. -/
theorem dysonSeriesLeft_pow_apply_eq_smul_of_orbitTorusOperator_eq_zero (hℓ : 0 < ℓ) (hd : 0 < d)
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hScont : Continuous S)
    (hper : Function.Periodic S d) (hu : ContDiff ℝ 2 u) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {a : ℤ}
    (hs : ∀ s t, u (s + k * ℓ, t) = ε₁ • u (s, t))
    (ht : ∀ s t, u (s + a * ℓ, t + n * d) = ε₂ • u (s, t))
    (hD : ∀ z, orbitTorusOperator J₀ S u z = 0) :
    (dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n) (u 0) = ε₂ • u 0 := by
  have hΨ := apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero_of_twists hℓ hd hJ₀
    hJ₀sq hS hScont hu hε₁ hε₂ hk hn hs ht hD
  -- The twist along `(a ℓ, n d)` at the origin is the return condition for `Ψ(n d) = Ψ(d) ^ n`.
  have hM : Continuous fun t => J₀ ∘L S t := (continuous_const (y := J₀)).clm_comp hScont
  have hMper : Function.Periodic (fun t => J₀ ∘L S t) d := fun t => by simp only [hper t]
  have h := ht 0 0
  rw [zero_add, zero_add, hΨ, ← Prod.zero_eq_mk] at h
  rwa [dysonSeriesLeft_natCast_mul_of_periodic hM hMper] at h

end Complete

/-- *Nondegeneracy on finite covers.* Let {lean}`V` be finite-dimensional, {lean}`J₀` an orthogonal
complex structure, and {lean}`S` a $`C^1` path of symmetric operators with period $`d > 0`. On the
cover of the torus $`(\mathbb{R} / \mathcal{l}\mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z})` with
deck group spanned by $`(k \mathcal{l}, 0)` and $`(a \mathcal{l}, n d)`, where $`k, n \ge 1`, the
operator $`D = \partial s + J_0 \partial t + S(t)` twisted by the signs {lean}`ε₁` and {lean}`ε₂`
along these generators has a nonzero $`C^2` kernel element exactly when $`\varepsilon_1 = 1` and
$`\det (\varepsilon_2 - \Psi(d)^n) = 0`, where $`\Psi(d)` is the return map of the loop equation
$`w' = J_0 S(t) w`. Only the degree {lean}`n` of the cover along $`t` enters. -/
theorem exists_ne_zero_orbitTorusOperator_eq_zero_iff_eq_one_and_det_eq_zero
    [FiniteDimensional ℝ V] (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫)
    (hS1 : ContDiff ℝ 1 S) (hper : Function.Periodic S d) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    (∃ u : ℝ × ℝ → V, ContDiff ℝ 2 u ∧ u ≠ 0 ∧ (∀ s t, u (s + k * ℓ, t) = ε₁ • u (s, t)) ∧
      (∀ s t, u (s + a * ℓ, t + n * d) = ε₂ • u (s, t)) ∧
      ∀ z, orbitTorusOperator J₀ S u z = 0) ↔
      ε₁ = 1 ∧ LinearMap.det
        ((ε₂ • 1 - dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V) = 0 := by
  set Ψ := dysonSeriesLeft (fun t => J₀ ∘L S t)
  have hScont := hS1.continuous
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨u, hu, hne, hs, ht, hD⟩
    have hε₁' := eq_one_or_eq_zero_of_orbitTorusOperator_eq_zero hℓ hd hJ₀ hS hScont hu hε₁ hε₂
      hk hn hs ht hD
    have hΨ := apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero_of_twists hℓ hd hJ₀
      hJ₀sq hS hScont hu hε₁ hε₂ hk hn hs ht hD
    have hret := dysonSeriesLeft_pow_apply_eq_smul_of_orbitTorusOperator_eq_zero hℓ hd hJ₀ hJ₀sq hS
      hScont hper hu hε₁ hε₂ hk hn hs ht hD
    refine ⟨hε₁'.resolve_right hne, u 0, ?_, fun h0 => hne <| funext fun z => ?_⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
        one_apply_eq_self, hret, sub_self]
    · rw [hΨ z, h0, map_zero, Pi.zero_apply]
  · rintro ⟨rfl, v, hv, hne⟩
    have hΨv : (Ψ d ^ n) v = ε₂ • v := by
      have h0 : (ε₂ • 1 - Ψ d ^ n) v = 0 := hv
      rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at h0
      exact h0.symm
    refine ⟨fun z => Ψ z.2 v, contDiff_dysonSeriesLeft_apply_snd (m := 1) hS1 v, fun h => hne ?_,
      fun _ _ => (one_smul ℝ _).symm, fun _ t => dysonSeriesLeft_add_natCast_mul_apply_of_eq_smul
        ((continuous_const (y := J₀)).clm_comp hScont) (hper.comp (J₀ ∘L ·)) hΨv t,
      orbitTorusOperator_dysonSeriesLeft_apply_eq_zero hJ₀sq hScont v⟩
    simpa [Ψ] using congrFun h (0, 0)

/-- *Nondegeneracy of the untwisted circle direction.* Let {lean}`V` be finite-dimensional,
{lean}`J₀` an orthogonal complex structure, and {lean}`S` a $`C^1` path of symmetric operators with
period $`d > 0`. The operator $`D = \partial s + J_0 \partial t + S(t)` has a nonzero $`C^2` kernel
element which is periodic in $`s` with period $`\mathcal{l} > 0` and twisted by the sign {lean}`ε₂`
in $`t` exactly when $`\det (\varepsilon_2 - \Psi(d)) = 0`, where $`\Psi(d)` is the return map of
the loop equation $`w' = J_0 S(t) w`. For $`\varepsilon_2 = 1` this is $`\det (1 - \Psi(d)) = 0`,
and for $`\varepsilon_2 = -1` it is $`\det (-1 - \Psi(d)) = 0`, equivalently
$`\det (1 + \Psi(d)) = 0`. -/
theorem exists_ne_zero_orbitTorusOperator_eq_zero_iff_det_eq_zero [FiniteDimensional ℝ V]
    (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hS1 : ContDiff ℝ 1 S)
    (hper : Function.Periodic S d) (hε₂ : ε₂ ^ 2 = 1) :
    (∃ u : ℝ × ℝ → V, ContDiff ℝ 2 u ∧ u ≠ 0 ∧ (∀ s t, u (s + ℓ, t) = u (s, t)) ∧
      (∀ s t, u (s, t + d) = ε₂ • u (s, t)) ∧ ∀ z, orbitTorusOperator J₀ S u z = 0) ↔
      LinearMap.det
        ((ε₂ • 1 - dysonSeriesLeft (fun t => J₀ ∘L S t) d : V →L[ℝ] V) : V →ₗ[ℝ] V) = 0 := by
  simpa using exists_ne_zero_orbitTorusOperator_eq_zero_iff_eq_one_and_det_eq_zero hℓ hd hJ₀
    hJ₀sq hS hS1 hper (one_pow 2) hε₂ one_pos one_pos 0

/-- *Nondegeneracy on finite covers through twice the period.* Under the hypotheses of
{name}`exists_ne_zero_orbitTorusOperator_eq_zero_iff_eq_one_and_det_eq_zero`, the operators twisted
by all four real sign characters of the cover with deck group spanned by $`(k \mathcal{l}, 0)` and
$`(a \mathcal{l}, n d)` have no nonzero $`C^2` kernel element exactly when
$`\det (1 - \Psi(d)^{2 n}) \ne 0`, that is, when the $`2 n`-th iterate of the return map has no
eigenvalue $`1`. Indeed $`1 - \Psi(d)^{2 n} = (1 - \Psi(d)^n) (1 + \Psi(d)^n)` accounts for the
twists $`\varepsilon_2 = 1` and $`\varepsilon_2 = -1`. Consequently, if no iterate $`\Psi(d)^j` with
$`1 \le j \le 2 N` has eigenvalue $`1`, then all twisted operators on all covers of degree at most
$`N` along $`t` are nondegenerate. -/
theorem forall_eq_zero_of_orbitTorusOperator_eq_zero_iff_det_ne_zero [FiniteDimensional ℝ V]
    (hℓ : 0 < ℓ) (hd : 0 < d) (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫)
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ∀ t x y, ⟪S t x, y⟫ = ⟪x, S t y⟫) (hS1 : ContDiff ℝ 1 S)
    (hper : Function.Periodic S d) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (a : ℤ) :
    (∀ ε₁ ε₂ : ℝ, ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 → ∀ u : ℝ × ℝ → V, ContDiff ℝ 2 u →
      (∀ s t, u (s + k * ℓ, t) = ε₁ • u (s, t)) →
      (∀ s t, u (s + a * ℓ, t + n * d) = ε₂ • u (s, t)) →
      (∀ z, orbitTorusOperator J₀ S u z = 0) → u = 0) ↔
      LinearMap.det
        ((1 - dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ (2 * n) : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0 := by
  set Q := dysonSeriesLeft (fun t => J₀ ∘L S t) d ^ n with hQ
  have hcov (ε₁ ε₂ : ℝ) (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) :=
    exists_ne_zero_orbitTorusOperator_eq_zero_iff_eq_one_and_det_eq_zero (ε₁ := ε₁) (ε₂ := ε₂)
      hℓ hd hJ₀ hJ₀sq hS hS1 hper hε₁ hε₂ hk hn a
  -- `1 - Q ^ 2 = (1 - Q) (1 + Q)`, and `1 + Q` is `-1` times the twisted operator `-1 - Q`.
  have hfac : LinearMap.det ((1 - Q ^ 2 : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      LinearMap.det (((1 : ℝ) • 1 - Q : V →L[ℝ] V) : V →ₗ[ℝ] V) *
        ((-1) ^ Module.finrank ℝ V *
          LinearMap.det (((-1 : ℝ) • 1 - Q : V →L[ℝ] V) : V →ₗ[ℝ] V)) := by
    have h : (1 - Q ^ 2 : V →L[ℝ] V) = ((1 : ℝ) • 1 - Q) * ((-1 : ℝ) • ((-1 : ℝ) • 1 - Q)) := by
      simp only [one_smul, neg_smul, smul_sub, neg_neg]
      noncomm_ring
    rw [h, ContinuousLinearMap.toLinearMap_mul, map_mul, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul]
  rw [pow_mul', hfac]
  constructor
  · intro h
    have hne (ε₂ : ℝ) (hε₂ : ε₂ ^ 2 = 1) :
        LinearMap.det ((ε₂ • 1 - Q : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0 := fun h0 => by
      obtain ⟨u, hu, hne, hs, ht, hD⟩ := (hcov 1 ε₂ (one_pow 2) hε₂).2 ⟨rfl, h0⟩
      exact hne (h 1 ε₂ (one_pow 2) hε₂ u hu hs ht hD)
    exact mul_ne_zero (hne 1 (one_pow 2)) (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (hne (-1) (by norm_num)))
  · intro h ε₁ ε₂ hε₁ hε₂ u hu hs ht hD
    by_contra hne
    obtain ⟨-, h0⟩ := (hcov ε₁ ε₂ hε₁ hε₂).1 ⟨u, hu, hne, hs, ht, hD⟩
    rw [← hQ] at h0
    rcases sq_eq_one_iff.1 hε₂ with rfl | rfl
    · exact h (by rw [h0, zero_mul])
    · exact h (by rw [h0, mul_zero, mul_zero])

end Operator

end TauCeti
