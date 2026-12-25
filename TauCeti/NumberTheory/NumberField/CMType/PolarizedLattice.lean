/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.NumberTheory.NumberField.CMType.RealTensor
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Polarized CM lattices

Let $`E` be a CM algebra, a finite product of CM fields, with complex conjugation
$`x \mapsto \operatorname{conj}(x)` given by the star operation, and let $`\Phi` be a CM type on
$`E`. For $`\xi \in E` the *trace Riemann form*

  $`E_{\xi}(x, y) = \operatorname{Tr}_{E/\mathbb{Q}}(\xi x \operatorname{conj}(y))`

is a rational bilinear form on $`E` ({forward}`TauCeti.traceRiemannForm`). When
$`\operatorname{conj}(\xi) = -\xi` it is alternating. Through the type coordinates
$`\mathbb{R} \otimes_{\mathbb{Q}} E \cong \mathbb{C}^{\Phi}` of
{name}`TauCeti.CMType.realTensorEquiv`, its real scalar extension is
$`E_{\xi}(u, v) = 2 \sum_{\varphi \in \Phi} \operatorname{Re}(\varphi(\xi) u_{\varphi} \operatorname{conj}(v_{\varphi}))`.
For the complex structure $`J` of $`\Phi` (multiplication by $`i` in every coordinate) this gives
$`E_{\xi}(u, J u) = 2 \sum_{\varphi \in \Phi} \operatorname{Im} \varphi(\xi) |u_{\varphi}|^2`. So
$`E_{\xi}(u, J u) > 0` for every $`u \ne 0` exactly when $`\operatorname{Im} \varphi(\xi) > 0` for
every $`\varphi \in \Phi`. This is the positivity condition of Milne's criterion for $`E_{\xi}` to
be a Riemann form on the complex torus $`\mathbb{C}^{\Phi} / \Phi(I)` attached to a lattice
$`I \subseteq E`.

*Polarized CM lattice data* of type $`\Phi` for a subring $`O \subseteq E` consist of a full
$`\mathbb{Z}`-lattice $`I \subseteq E` stable under $`O`, and an element
{forward (full := TauCeti.CMType.PolarizedLattice.ξ)}`ξ` with $`\operatorname{conj}(\xi) = -\xi`,
$`\operatorname{Im} \varphi(\xi) > 0` for $`\varphi \in \Phi`, and
$`E_{\xi}(I, I) \subseteq \mathbb{Z}` ({forward}`TauCeti.CMType.PolarizedLattice`). The datum also
records that the star operation of $`E` is complex conjugation at every complex embedding,
$`\varphi(\operatorname{conj}(x)) = \operatorname{conj}(\varphi(x))`, which is what makes $`E_{\xi}`
positive. Integrality says that $`I` lies in its dual lattice
$`I^{\#} = \{x \mid E_{\xi}(x, I) \subseteq \mathbb{Z}\}`, Mathlib's
{name}`LinearMap.BilinForm.dualSubmodule`. The datum is _principal_ when $`I = I^{\#}`. The units of
$`E` act on polarized CM lattice data by homotheties: $`u` carries $`(I, \xi)` to
$`(u I, \xi / (u \operatorname{conj}(u)))` without changing the form,
$`E_{\xi / (u \operatorname{conj}(u))}(u x, u y) = E_{\xi}(x, y)`
({forward}`TauCeti.CMType.PolarizedLattice.lattice_smul`,
{forward}`TauCeti.CMType.PolarizedLattice.ξ_smul`). Polarized CM lattice data are considered up to
these homotheties, and they preserve principality.

## Main definitions

* {forward}`TauCeti.traceRiemannForm` ξ: the bilinear form
  $`E_{\xi}(x, y) = \operatorname{Tr}_{E/\mathbb{Q}}(\xi x \operatorname{conj}(y))`.
* {forward}`TauCeti.CMType.PolarizedLattice` Φ O: polarized CM lattice data $`(I, \xi)` of type
  $`\Phi` for $`O`.
* {forward}`TauCeti.CMType.PolarizedLattice.IsPrincipallyPolarized`: the datum is principally
  polarized, $`I = I^{\#}`.
* The action {name}`MulAction` of Eˣ on {forward}`TauCeti.CMType.PolarizedLattice` Φ O by the
  homotheties $`u \cdot (I, \xi) = (u I, \xi / (u \operatorname{conj}(u)))`.

## Main results

* {forward}`TauCeti.traceRiemannForm_self`, {forward}`TauCeti.traceRiemannForm_swap`: $`E_{\xi}` is
  alternating when $`\operatorname{conj}(\xi) = -\xi`.
* {forward}`TauCeti.traceRiemannForm_mul_mul`:
  $`E_{\xi}(u x, u y) = E_{\xi u \operatorname{conj}(u)}(x, y)`.
* {forward}`TauCeti.traceRiemannForm_mul_inv_mul_star_inv`:
  $`E_{\xi / (u \operatorname{conj}(u))}(u x, u y) = E_{\xi}(x, y)`.
* {forward}`TauCeti.dualSubmodule_traceRiemannForm_units_smul`: the dual lattice of $`u I` for
  $`E_{\xi / (u \operatorname{conj}(u))}` is $`u I^{\#}`.
* {forward}`TauCeti.nondegenerate_traceRiemannForm`: $`E_{\xi}` is nondegenerate for a unit
  {forward (full := TauCeti.CMType.PolarizedLattice.ξ)}`ξ` of an étale algebra.
* {forward}`TauCeti.CMType.baseChange_traceRiemannForm_apply`: the real scalar extension of
  $`E_{\xi}` in the coordinates of $`\Phi`.
* {forward}`TauCeti.CMType.forall_pos_baseChange_traceRiemannForm_iff`: $`E_{\xi}(u, J u) > 0` for
  all $`u \ne 0` if and only if $`\operatorname{Im} \varphi(\xi) > 0` for all $`\varphi \in \Phi`.
* {forward}`TauCeti.CMType.PolarizedLattice.isPrincipallyPolarized_smul_iff`: homothety preserves
  principality.

## Conventions

The form is $`E_{\xi}(x, y) = \operatorname{Tr}(\xi x \operatorname{conj}(y))` with positivity
$`E_{\xi}(x, J x) > 0`. Streng uses
$`\operatorname{Tr}(\xi \operatorname{conj}(x) y) = -E_{\xi}(x, y)` with the same
{forward (full := TauCeti.CMType.PolarizedLattice.ξ)}`ξ`. The Riemann forms $`E(i u, u) > 0` of
{name (scope := "TauCeti.Analysis.Complex.AppellHumbert.Positive")}`ContinuousLinearMap.HasPositiveRiemannForm`
have the opposite sign convention.

## References

* J. S. Milne, _Complex Multiplication_, §2, Example 2.9, pp.25–26, and Proposition 3.17, p.31.
* M. Streng, _An explicit version of Shimura's reciprocity law for Siegel modular functions_,
  §2.5.
-/

public section

open scoped Pointwise TensorProduct ComplexConjugate

namespace TauCeti

section Form

variable {E : Type*} [CommRing E] [StarRing E] [Algebra ℚ E]

/-- The *trace Riemann form*
$`E_{\xi}(x, y) = \operatorname{Tr}_{E/\mathbb{Q}}(\xi x \operatorname{conj}(y))` of an element
{lean}`ξ` of a rational algebra with conjugation. For a CM algebra {lean}`E` and a CM type $`\Phi`,
its real scalar extension satisfies $`E_{\xi}(u, J u) > 0` for every nonzero $`u`, where $`J` is the
complex structure of $`\Phi`, exactly when $`\operatorname{Im} \varphi(\xi) > 0` for every
$`\varphi \in \Phi` ({forward}`TauCeti.CMType.forall_pos_baseChange_traceRiemannForm_iff`). -/
noncomputable def traceRiemannForm (ξ : E) : LinearMap.BilinForm ℚ E :=
  (Algebra.traceForm ℚ E).compl₁₂ (LinearMap.mulLeft ℚ ξ)
    (starRingAut (R := E)).toRatAlgEquiv.toLinearMap

@[simp]
theorem traceRiemannForm_apply (ξ x y : E) :
    traceRiemannForm ξ x y = Algebra.trace ℚ E (ξ * x * star y) := by
  simp [traceRiemannForm, Algebra.traceForm_apply, starRingAut_apply]

/-- *The trace Riemann form is alternating* when {lean}`conj ξ = -ξ`. -/
theorem traceRiemannForm_self {ξ : E} (hξ : star ξ = -ξ) (x : E) : traceRiemannForm ξ x x = 0 := by
  -- The trace is invariant under the conjugation of `E`.
  have h := Algebra.trace_eq_of_algEquiv (starRingAut : E ≃+* E).toRatAlgEquiv (ξ * x * star x)
  simp only [RingEquiv.coe_toRatAlgEquiv, starRingAut_apply] at h
  rw [star_mul', star_mul', star_star, hξ, show -ξ * star x * x = -(ξ * x * star x) by ring,
    map_neg] at h
  rw [traceRiemannForm_apply]
  linarith

/-- The trace Riemann form is antisymmetric when {lean}`conj ξ = -ξ`. -/
theorem traceRiemannForm_swap {ξ : E} (hξ : star ξ = -ξ) (x y : E) :
    traceRiemannForm ξ y x = -traceRiemannForm ξ x y :=
  (LinearMap.IsAlt.neg (B := traceRiemannForm ξ) (traceRiemannForm_self hξ) x y).symm

/-- *Homothety of the trace Riemann form*:
$`E_{\xi}(u x, u y) = E_{\xi u \operatorname{conj}(u)}(x, y)`. In particular
$`E_{\xi / (u \operatorname{conj}(u))}(u x, u y) = E_{\xi}(x, y)` for a unit {lean}`u`. -/
theorem traceRiemannForm_mul_mul (ξ u x y : E) :
    traceRiemannForm ξ (u * x) (u * y) = traceRiemannForm (ξ * u * star u) x y := by
  simp only [traceRiemannForm_apply, star_mul']
  congr 1
  ring

/-- A rational scalar factors out of the first argument of the trace Riemann form. -/
theorem traceRiemannForm_algebraMap_mul_left (ξ : E) (q : ℚ) (x y : E) :
    traceRiemannForm ξ (algebraMap ℚ E q * x) y = q * traceRiemannForm ξ x y := by
  rw [← Algebra.smul_def, LinearMap.map_smul₂, smul_eq_mul]

/-- A rational scalar factors out of the second argument of the trace Riemann form. -/
theorem traceRiemannForm_algebraMap_mul_right (ξ : E) (q : ℚ) (x y : E) :
    traceRiemannForm ξ x (algebraMap ℚ E q * y) = q * traceRiemannForm ξ x y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Algebra ℚ E] in
/-- The rescaled parameter $`\xi / (u \operatorname{conj}(u))` of a homothety. -/
private theorem mul_inv_mul_star_inv_mul_mul_star (ξ : E) (u : Eˣ) :
    ξ * ↑u⁻¹ * star (↑u⁻¹ : E) * u * star (u : E) = ξ := by
  have h : star (↑u⁻¹ : E) * star (u : E) = 1 := by rw [← star_mul', Units.inv_mul, star_one]
  linear_combination (ξ * ↑u⁻¹ * u) * h + ξ * (u.inv_mul)

/-- *Homothety of the trace Riemann form* by a unit:
$`E_{\xi / (u \operatorname{conj}(u))}(u x, u y) = E_{\xi}(x, y)`. -/
theorem traceRiemannForm_mul_inv_mul_star_inv (ξ : E) (u : Eˣ) (x y : E) :
    traceRiemannForm (ξ * ↑u⁻¹ * star (↑u⁻¹ : E)) (u * x) (u * y) = traceRiemannForm ξ x y := by
  rw [traceRiemannForm_mul_mul, mul_inv_mul_star_inv_mul_mul_star]

/-- The dual lattice of $`u I` for $`E_{\xi / (u \operatorname{conj}(u))}` is $`u I^{\#}`. -/
theorem dualSubmodule_traceRiemannForm_units_smul (ξ : E) (u : Eˣ) (I : Submodule ℤ E) :
    (traceRiemannForm (ξ * ↑u⁻¹ * star (↑u⁻¹ : E))).dualSubmodule (u • I) =
      u • (traceRiemannForm ξ).dualSubmodule I := by
  ext x
  rw [Submodule.mem_units_smul_iff_inv_mul_mem, LinearMap.BilinForm.mem_dualSubmodule,
    LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro h y hy
    have := h (u * y)
      (Submodule.mem_units_smul_iff_inv_mul_mem.mpr (by simpa [← mul_assoc] using hy))
    rwa [← traceRiemannForm_mul_inv_mul_star_inv ξ u, ← mul_assoc, Units.mul_inv, one_mul]
  · intro h y hy
    have := h _ (Submodule.mem_units_smul_iff_inv_mul_mem.mp hy)
    rwa [← traceRiemannForm_mul_inv_mul_star_inv ξ u, ← mul_assoc, ← mul_assoc, Units.mul_inv,
      one_mul, one_mul] at this

/-- *The trace Riemann form of a unit is nondegenerate* on an algebra whose trace form is
nondegenerate, such as an étale algebra over $`\mathbb{Q}`. -/
theorem nondegenerate_traceRiemannForm (hE : (Algebra.traceForm ℚ E).Nondegenerate) {ξ : E}
    (hξ : IsUnit ξ) : (traceRiemannForm ξ).Nondegenerate := by
  obtain ⟨u, rfl⟩ := hξ
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have : ↑u * x = 0 := hE.1 _ fun z ↦ by
      simpa [Algebra.traceForm_apply] using hx (star z)
    simpa using this
  · have : star y = 0 := hE.1 _ fun z ↦ by
      simpa [Algebra.traceForm_apply, ← mul_assoc, mul_comm z] using hy (↑u⁻¹ * z)
    simpa using this

end Form

namespace CMType

section RealForm

variable {E : Type*} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E] [StarRing E]

/-- *The trace Riemann form through a CM type*: if every complex embedding of {lean}`E` carries the
conjugation of {lean}`E` to complex conjugation, then
$`E_{\xi}(x, y) = 2 \operatorname{Re} \sum_{\varphi \in \Phi} \varphi(\xi) \varphi(x) \operatorname{conj}(\varphi(y))`.
-/
theorem algebraMap_traceRiemannForm_apply (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ x y : E) :
    algebraMap ℚ ℝ (traceRiemannForm ξ x y) =
      2 * (∑ᶠ φ : Φ, φ.val ξ * φ.val x * conj (φ.val y)).re := by
  rw [traceRiemannForm_apply, algebraMap_trace_eq_two_mul_re_typeTrace Φ, typeTrace_apply,
    ← finsum_set_coe_eq_finsum_mem]
  simp only [map_mul, hstar, ← SetLike.coe_sort_coe]

/-- *The real Riemann form in the coordinates of a CM type.* Under the type coordinates
$`\mathbb{R} \otimes_{\mathbb{Q}} E \cong \mathbb{C}^{\Phi}`, the real scalar extension of
$`E_{\xi}` is
$`E_{\xi}(u, v) = 2 \operatorname{Re} \sum_{\varphi \in \Phi} \varphi(\xi) u_{\varphi} \operatorname{conj}(v_{\varphi})`.
-/
theorem baseChange_traceRiemannForm_apply (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ : E) (u v : ℝ ⊗[ℚ] E) :
    (traceRiemannForm ξ).baseChange ℝ u v =
      2 * (∑ᶠ φ : Φ, φ.val ξ * Φ.realTensorEquiv u φ * conj (Φ.realTensorEquiv v φ)).re := by
  classical
  have := Fintype.ofFinite Φ
  simp only [finsum_eq_sum_of_fintype]
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simp only [map_add, LinearMap.add_apply, hu, hu', Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib, Complex.add_re]
  | tmul r x =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' =>
      simp only [map_add, hv, hv', Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
        Complex.add_re]
    | tmul s y =>
      have h := algebraMap_traceRiemannForm_apply Φ hstar ξ x y
      rw [finsum_eq_sum_of_fintype] at h
      simp only [LinearMap.BilinForm.baseChange_tmul, realTensorEquiv_tmul, Algebra.smul_def,
        map_mul, Complex.conj_ofReal]
      rw [mul_comm, h]
      have (φ : Φ) : φ.val ξ * (r * φ.val x) * (s * conj (φ.val y)) =
          ((r * s : ℝ) : ℂ) * (φ.val ξ * φ.val x * conj (φ.val y)) := by
        push_cast
        ring
      simp only [this, ← Finset.mul_sum, Complex.re_ofReal_mul]
      ring

/-- The real Riemann form evaluated on a vector and its image under the complex structure of
{lean}`Φ`:
$`E_{\xi}(u, J u) = 2 \sum_{\varphi \in \Phi} \operatorname{Im} \varphi(\xi) |u_{\varphi}|^2`, where
$`J u = i u` in the type coordinates. -/
theorem baseChange_traceRiemannForm_complexScalarHom_I_mul (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ : E) (u : ℝ ⊗[ℚ] E) :
    (traceRiemannForm ξ).baseChange ℝ u (Φ.complexScalarHom Complex.I * u) =
      2 * ∑ᶠ φ : Φ, (φ.val ξ).im * Complex.normSq (Φ.realTensorEquiv u φ) := by
  classical
  have := Fintype.ofFinite Φ
  rw [baseChange_traceRiemannForm_apply Φ hstar]
  simp only [finsum_eq_sum_of_fintype, map_mul, realTensorEquiv_complexScalarHom, Pi.mul_apply,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.normSq_apply]
  ring

/-- *Positivity of the CM Riemann form* (Milne, _Complex Multiplication_, Example 2.9). The real
scalar extension of $`E_{\xi}` satisfies $`E_{\xi}(u, J u) > 0` for every nonzero
$`u \in \mathbb{R} \otimes_{\mathbb{Q}} E`, where $`J` is the complex structure of {lean}`Φ`,
exactly when $`\operatorname{Im} \varphi(\xi) > 0` for every $`\varphi \in \Phi`. -/
theorem forall_pos_baseChange_traceRiemannForm_iff (Φ : CMType E)
    (hstar : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)) (ξ : E) :
    (∀ u : ℝ ⊗[ℚ] E, u ≠ 0 →
        0 < (traceRiemannForm ξ).baseChange ℝ u (Φ.complexScalarHom Complex.I * u)) ↔
      ∀ φ ∈ Φ, 0 < (φ ξ).im := by
  classical
  have := Fintype.ofFinite Φ
  simp only [baseChange_traceRiemannForm_complexScalarHom_I_mul Φ hstar,
    finsum_eq_sum_of_fintype]
  constructor
  · intro h φ hφ
    -- Test positivity on the vector with coordinate `1` at `φ` and `0` elsewhere.
    have hu : Φ.realTensorEquiv.symm (Pi.single ⟨φ, hφ⟩ 1) ≠ 0 := by
      simp [Pi.single_eq_zero_iff]
    have := h _ hu
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using this
  · intro h u hu
    have hz : Φ.realTensorEquiv u ≠ 0 := by simpa using hu
    obtain ⟨φ, hφ⟩ := Function.ne_iff.mp hz
    refine mul_pos two_pos (Finset.sum_pos' (fun ψ _ ↦ ?_) ⟨φ, Finset.mem_univ _, ?_⟩)
    · exact mul_nonneg (h ψ.val ψ.property).le (Complex.normSq_nonneg _)
    · exact mul_pos (h φ.val φ.property) (Complex.normSq_pos.mpr hφ)

end RealForm

section PolarizedLattice

variable {E : Type*} [CommRing E] [StarRing E] [Algebra ℚ E]

/-- *Polarized CM lattice data* of type {lean}`Φ` for a subring {lean}`O` of a CM algebra {lean}`E`,
whose star operation is complex conjugation at every complex embedding: a full $`\mathbb{Z}`-lattice
$`I \subseteq E` stable under {lean}`O`, and an element
{forward (full := TauCeti.CMType.PolarizedLattice.ξ)}`ξ` with {forward_lean}`conj ξ = -ξ` and
$`\operatorname{Im} \varphi(\xi) > 0` for every $`\varphi \in \Phi`, such that the trace Riemann
form $`E_{\xi}(x, y) = \operatorname{Tr}_{E/\mathbb{Q}}(\xi x \operatorname{conj}(y))` is integral
on $`I`. Integrality says that $`I` lies in its dual lattice $`I^{\#}` for $`E_{\xi}`. The sign
conditions make the real scalar extension of $`E_{\xi}` positive, $`E_{\xi}(u, J u) > 0` for every
nonzero $`u \in \mathbb{R} \otimes_{\mathbb{Q}} E`, where $`J` is the complex structure of {lean}`Φ`
({forward}`TauCeti.CMType.PolarizedLattice.baseChange_traceRiemannForm_pos`). -/
@[ext]
structure PolarizedLattice (Φ : CMType E) (O : Subring E) where
  /-- The star operation of {lean}`E` is complex conjugation at every complex embedding. -/
  map_star : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = conj (φ x)
  /-- The lattice $`I \subseteq E`. -/
  lattice : Submodule ℤ E
  /-- The lattice is full: finitely generated, with $`\mathbb{Q}`-span {lean}`E`. -/
  isFullLattice : lattice.IsFullLattice ℚ
  /-- The lattice is stable under multiplication by the subring {lean}`O`. -/
  mul_mem : ∀ a ∈ O, ∀ x ∈ lattice, a * x ∈ lattice
  /-- The parameter {forward (full := TauCeti.CMType.PolarizedLattice.ξ)}`ξ` of the Riemann form
  $`E_{\xi}(x, y) = \operatorname{Tr}_{E/\mathbb{Q}}(\xi x \operatorname{conj}(y))`. -/
  ξ : E
  /-- {name (full := TauCeti.CMType.PolarizedLattice.ξ)}`ξ` is totally imaginary:
  {forward_lean}`conj ξ = -ξ`. -/
  star_ξ : star ξ = -ξ
  /-- {name (full := TauCeti.CMType.PolarizedLattice.ξ)}`ξ` has positive imaginary part at every
  embedding of the CM type. -/
  im_pos : ∀ φ ∈ Φ, 0 < (φ ξ).im
  /-- The Riemann form is integral on the lattice: $`I \subseteq I^{\#}`. -/
  le_dualSubmodule : lattice ≤ (traceRiemannForm ξ).dualSubmodule lattice

namespace PolarizedLattice

variable {Φ : CMType E} {O : Subring E} (D : PolarizedLattice Φ O)

/-- The Riemann form of polarized CM lattice data takes integer values on the lattice. -/
theorem traceRiemannForm_mem_one {x y : E} (hx : x ∈ D.lattice) (hy : y ∈ D.lattice) :
    traceRiemannForm D.ξ x y ∈ (1 : Submodule ℤ ℚ) :=
  (LinearMap.BilinForm.mem_dualSubmodule _).mp (D.le_dualSubmodule hx) y hy

/-- The Riemann form of polarized CM lattice data is alternating. -/
theorem traceRiemannForm_self (x : E) : traceRiemannForm D.ξ x x = 0 :=
  TauCeti.traceRiemannForm_self D.star_ξ x

/-- *The polarization is positive*: the real scalar extension of $`E_{\xi}` satisfies
$`E_{\xi}(u, J u) > 0` for $`u \ne 0`, where $`J` is the complex structure of {lean}`Φ`. -/
theorem baseChange_traceRiemannForm_pos [Module.Finite ℚ E] [IsReduced E] {u : ℝ ⊗[ℚ] E}
    (hu : u ≠ 0) :
    0 < (traceRiemannForm D.ξ).baseChange ℝ u (Φ.complexScalarHom Complex.I * u) :=
  (forall_pos_baseChange_traceRiemannForm_iff Φ D.map_star D.ξ).mpr D.im_pos u hu

/-- Polarized CM lattice data are *principally polarized* when the lattice is its own dual for the
Riemann form, $`I = I^{\#}`; equivalently, the polarization of $`\mathbb{C}^{\Phi} / \Phi(I)` is
principal. -/
def IsPrincipallyPolarized : Prop :=
  (traceRiemannForm D.ξ).dualSubmodule D.lattice = D.lattice

theorem isPrincipallyPolarized_def :
    D.IsPrincipallyPolarized ↔ (traceRiemannForm D.ξ).dualSubmodule D.lattice = D.lattice :=
  Iff.rfl

theorem isPrincipallyPolarized_iff_dualSubmodule_le :
    D.IsPrincipallyPolarized ↔ (traceRiemannForm D.ξ).dualSubmodule D.lattice ≤ D.lattice :=
  ⟨le_of_eq, fun h ↦ le_antisymm h D.le_dualSubmodule⟩

/-- Elementwise form of principality: polarized CM lattice data are principal when every $`x`
with $`E_{\xi}(x, I) \subseteq \mathbb{Z}` lies in $`I`. -/
theorem isPrincipallyPolarized_iff :
    D.IsPrincipallyPolarized ↔
      ∀ x, (∀ y ∈ D.lattice, traceRiemannForm D.ξ x y ∈ (1 : Submodule ℤ ℚ)) → x ∈ D.lattice := by
  rw [isPrincipallyPolarized_iff_dualSubmodule_le, le_iff_mem_imp_mem]
  simp only [LinearMap.BilinForm.mem_dualSubmodule]

/-- *Homothety of polarized CM lattice data*: a unit $`u` carries $`(I, \xi)` to
$`(u I, \xi / (u \operatorname{conj}(u)))`. It preserves the Riemann form,
$`E_{\xi / (u \operatorname{conj}(u))}(u x, u y) = E_{\xi}(x, y)`
({name}`TauCeti.traceRiemannForm_mul_inv_mul_star_inv`), and polarized CM lattice data are
considered up to these homotheties. -/
noncomputable instance : SMul Eˣ (PolarizedLattice Φ O) where
  smul u D :=
    { map_star := D.map_star
      lattice := u • D.lattice
      isFullLattice := have := D.isFullLattice; Submodule.IsFullLattice.pointwise_smul D.lattice u
      mul_mem a ha x hx := by
        rw [Submodule.mem_units_smul_iff_inv_mul_mem] at hx ⊢
        rw [mul_left_comm]
        exact D.mul_mem a ha _ hx
      ξ := D.ξ * ↑u⁻¹ * star (↑u⁻¹ : E)
      star_ξ := by
        rw [star_mul', star_mul', star_star, D.star_ξ]
        ring
      im_pos φ hφ := by
        have hne : φ (↑u⁻¹ : E) ≠ 0 := ((u⁻¹).isUnit.map φ).ne_zero
        rw [map_mul, map_mul, D.map_star, mul_assoc, Complex.mul_conj, Complex.im_mul_ofReal]
        exact mul_pos (D.im_pos φ hφ) (Complex.normSq_pos.mpr hne)
      le_dualSubmodule x hx := by
        rw [dualSubmodule_traceRiemannForm_units_smul, Submodule.mem_units_smul_iff_inv_mul_mem]
        exact D.le_dualSubmodule (Submodule.mem_units_smul_iff_inv_mul_mem.mp hx) }

@[simp]
theorem lattice_smul (u : Eˣ) : (u • D).lattice = u • D.lattice :=
  (rfl)

@[simp]
theorem ξ_smul (u : Eˣ) : (u • D).ξ = D.ξ * ↑u⁻¹ * star (↑u⁻¹ : E) :=
  (rfl)

theorem mem_lattice_smul {u : Eˣ} {x : E} : x ∈ (u • D).lattice ↔ ↑u⁻¹ * x ∈ D.lattice :=
  Submodule.mem_units_smul_iff_inv_mul_mem

noncomputable instance : MulAction Eˣ (PolarizedLattice Φ O) where
  one_smul D := by ext <;> simp
  mul_smul u v D := by
    ext x
    · simp [mul_smul]
    · simp only [ξ_smul, mul_inv_rev, Units.val_mul, star_mul']
      ring

/-- *Homothety preserves principality*: $`(u I, \xi / (u \operatorname{conj}(u)))` is principal
exactly when $`(I, \xi)` is, since the dual lattice of $`u I` is $`u I^{\#}`. -/
@[simp]
theorem isPrincipallyPolarized_smul_iff (u : Eˣ) :
    (u • D).IsPrincipallyPolarized ↔ D.IsPrincipallyPolarized := by
  simp only [IsPrincipallyPolarized, lattice_smul, ξ_smul,
    dualSubmodule_traceRiemannForm_units_smul]
  exact smul_left_cancel_iff u

end PolarizedLattice

end PolarizedLattice

end CMType

end TauCeti
