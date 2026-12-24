/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import TauCeti.NumberTheory.NumberField.CMType.PolarizedLattice
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The principally polarized Gaussian lattice

This file checks the polarized CM lattice API of {name}`TauCeti.CMType.PolarizedLattice` on
$`\mathbb{Q}(i)`, with the CM type $`\Phi = \{i \mapsto I\}` of the namespace
TauCeti.GaussianRationalsCMType and complex conjugation as the star operation.

For $`\xi = i / 2` the trace Riemann form
$`E_{\xi}(x, y) = \operatorname{Tr}(\xi x \operatorname{conj}(y))` takes the values
$`E_{\xi}(1, i) = 1` and $`E_{\xi}(i, 1) = -1`
({forward (full := TauCeti.GaussianRationalsCMType.traceRiemannForm_one_ζ)}`traceRiemannForm_one_ζ`,
{forward (full := TauCeti.GaussianRationalsCMType.traceRiemannForm_ζ_one)}`traceRiemannForm_ζ_one`):
it is alternating, not symmetric. Together with $`E_{\xi}(1, 1) = E_{\xi}(i, i) = 0`, the Gram
matrix of $`E_{\xi}` on the basis $`1, i` of $`\mathbb{Z}[i]` has determinant one. So
$`(\mathbb{Z}[i], i / 2)` is principally polarized CM lattice data for the order $`\mathbb{Z}[i]`
({forward (full := TauCeti.GaussianRationalsCMType.gaussianLattice)}`gaussianLattice`,
{forward (full := TauCeti.GaussianRationalsCMType.isPrincipallyPolarized_gaussianLattice)}`isPrincipallyPolarized_gaussianLattice`):
the dual of $`\mathbb{Z}[i]` for $`E_{\xi}` is $`\mathbb{Z}[i]` itself. The parameter $`-i / 2`
violates the positivity at the selected embedding
({forward (full := TauCeti.GaussianRationalsCMType.ξ_ne_neg)}`ξ_ne_neg`).

The homothety by $`2` carries $`(\mathbb{Z}[i], i / 2)` to the equivalent principal datum
$`(2 \mathbb{Z}[i], i / 8)`
({forward (full := TauCeti.GaussianRationalsCMType.ξ_smul_two)}`ξ_smul_two`,
{forward (full := TauCeti.GaussianRationalsCMType.isPrincipallyPolarized_smul_two)}`isPrincipallyPolarized_smul_two`).
On the scaled lattice $`E_{i/8}(2, 2i) = 1`, whereas keeping the parameter $`i / 2` gives
$`E_{i/2}(2, 2i) = 4`
({forward (full := TauCeti.GaussianRationalsCMType.traceRiemannForm_two_two_ζ)}`traceRiemannForm_two_two_ζ`):
the homothety must rescale $`\xi` by $`1 / (u \operatorname{conj}(u)) = 1 / 4`.

## References

* J. S. Milne, _Complex Multiplication_, §2, Example 2.9, pp.25–26.
-/

public section

open NumberField

namespace TauCeti.GaussianRationalsCMType

attribute [local instance] isCMField_K

local instance : IsCyclotomicExtension {4} ℚ K :=
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  CyclotomicField.isCyclotomicExtension 4 ℚ

/-- Complex conjugation, the star operation of the CM field $`\mathbb{Q}(i)`, is complex conjugation
at every complex embedding. -/
theorem map_star (ψ : K →+* ℂ) (x : K) : ψ (star x) = starRingEnd ℂ (ψ x) :=
  IsCMField.complexEmbedding_complexConj K ψ x

theorem star_ζ : star ζ = -ζ := φ.injective (by simp [map_star, φ_ζ])

theorem trace_algebraMap (q : ℚ) : Algebra.trace ℚ K (algebraMap ℚ K q) = 2 * q := by
  rw [Algebra.trace_algebraMap, finrank_eq_two_of_isCyclotomicExtension_four, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- The parameter $`\xi = i / 2` of the standard Gaussian polarization. -/
noncomputable abbrev ξ₀ : K := 2⁻¹ * ζ

theorem star_ξ₀ : star ξ₀ = -ξ₀ := by
  simp [ξ₀, star_ζ]

/-! ### The values of the Riemann form on $`1` and $`i` -/

theorem traceRiemannForm_one_one : traceRiemannForm ξ₀ 1 1 = 0 :=
  TauCeti.traceRiemannForm_self star_ξ₀ 1

/-- *$`E_{i/2}(1, i) = 1`.* -/
theorem traceRiemannForm_one_ζ : traceRiemannForm ξ₀ 1 ζ = 1 := by
  have h : ξ₀ * 1 * star ζ = algebraMap ℚ K 2⁻¹ := by
    rw [star_ζ, map_inv₀, map_ofNat]
    linear_combination (-(2 : K)⁻¹) * isPrimitiveRoot_ζ.sq_eq_neg_one
  rw [traceRiemannForm_apply, h, trace_algebraMap]
  norm_num

/-- *$`E_{i/2}(i, 1) = -1`*: interchanging the arguments reverses the sign. -/
theorem traceRiemannForm_ζ_one : traceRiemannForm ξ₀ ζ 1 = -1 := by
  rw [traceRiemannForm_swap star_ξ₀, traceRiemannForm_one_ζ]

theorem traceRiemannForm_ζ_ζ : traceRiemannForm ξ₀ ζ ζ = 0 :=
  TauCeti.traceRiemannForm_self star_ξ₀ ζ

/-- The Riemann form $`E_{i/2}` of $`p + q i` against $`1` and $`i`. -/
theorem traceRiemannForm_add_mul_ζ (p q : ℚ) (y : K) :
    traceRiemannForm ξ₀ (algebraMap ℚ K p + algebraMap ℚ K q * ζ) y =
      p * traceRiemannForm ξ₀ 1 y + q * traceRiemannForm ξ₀ ζ y := by
  rw [← mul_one (algebraMap ℚ K p), map_add, LinearMap.add_apply,
    traceRiemannForm_algebraMap_mul_left, traceRiemannForm_algebraMap_mul_left]

/-! ### The Gaussian lattice -/

/-- The Gaussian integers $`\mathbb{Z}[i] = \mathbb{Z} + \mathbb{Z} i \subseteq \mathbb{Q}(i)`, as a
$`\mathbb{Z}`-lattice. -/
noncomputable abbrev gaussianIntegers : Submodule ℤ K := Submodule.span ℤ {1, ζ}

/-- The subring $`\mathbb{Z}[i]` of $`\mathbb{Q}(i)` generated by $`i`. -/
noncomputable abbrev gaussianOrder : Subring K := Subring.closure {ζ}

/-- Every element of $`\mathbb{Q}(i)` is $`p + q i` with $`p, q \in \mathbb{Q}`. -/
theorem exists_eq_add_mul_ζ (x : K) :
    ∃ p q : ℚ, x = algebraMap ℚ K p + algebraMap ℚ K q * ζ := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_eq_two_of_isCyclotomicExtension_four⟩
  have hζ : ζ ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨r, hr⟩
    have h := congrArg (fun z ↦ (φ z).im) hr
    simp [φ_ζ] at h
  obtain ⟨a, b, h⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K hζ x
  exact ⟨b, a, h⟩

theorem one_mem_gaussianIntegers : (1 : K) ∈ gaussianIntegers :=
  Submodule.subset_span (by simp)

theorem ζ_mem_gaussianIntegers : ζ ∈ gaussianIntegers :=
  Submodule.subset_span (by simp)

/-- $`1` and $`i` span $`\mathbb{Q}(i)` over $`\mathbb{Q}`. -/
theorem span_one_ζ : Submodule.span ℚ ({1, ζ} : Set K) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨p, q, rfl⟩ := exists_eq_add_mul_ζ x
  rw [Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- $`\mathbb{Z}[i]` is a full lattice in $`\mathbb{Q}(i)`. -/
theorem isFullLattice_gaussianIntegers : gaussianIntegers.IsFullLattice ℚ :=
  Submodule.isFullLattice_span (Set.toFinite _) span_one_ζ

/-- $`\mathbb{Z}[i]` is stable under multiplication by $`i`, hence by the order $`\mathbb{Z}[i]`. -/
theorem mul_mem_gaussianIntegers {a x : K} (ha : a ∈ gaussianOrder) (hx : x ∈ gaussianIntegers) :
    a * x ∈ gaussianIntegers := by
  induction ha using Subring.closure_induction generalizing x with
  | mem a ha =>
    rw [Set.mem_singleton_iff.mp ha]
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hx
    have : ζ * (c • 1 + d • ζ) = (-d) • (1 : K) + c • ζ := by
      simp only [zsmul_eq_mul, Int.cast_neg]
      linear_combination (d : K) * isPrimitiveRoot_ζ.sq_eq_neg_one
    rw [this]
    exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
  | zero => simp
  | one => simpa using hx
  | add a b _ _ ha hb => simpa [add_mul] using add_mem (ha hx) (hb hx)
  | neg a _ ha => simpa [neg_mul] using neg_mem (ha hx)
  | mul a b _ _ ha hb => simpa [mul_assoc] using ha (hb hx)

/-- The Riemann form $`E_{i/2}` of {lean}`x` against $`\mathbb{Z}[i]` is integral when it is
integral at $`1` and $`i`. -/
theorem traceRiemannForm_mem_one_of_mem_gaussianIntegers {x y : K}
    (h₁ : traceRiemannForm ξ₀ x 1 ∈ (1 : Submodule ℤ ℚ))
    (hζ : traceRiemannForm ξ₀ x ζ ∈ (1 : Submodule ℤ ℚ)) (hy : y ∈ gaussianIntegers) :
    traceRiemannForm ξ₀ x y ∈ (1 : Submodule ℤ ℚ) := by
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [map_add, map_zsmul, map_zsmul]
  exact add_mem (Submodule.smul_of_tower_mem _ c h₁) (Submodule.smul_of_tower_mem _ d hζ)

/-- *The Gaussian polarized CM lattice* $`(\mathbb{Z}[i], i / 2)` of type $`\{i \mapsto I\}` for the
order $`\mathbb{Z}[i]`. -/
noncomputable def gaussianLattice : CMType.PolarizedLattice Φ gaussianOrder where
  map_star := map_star
  lattice := gaussianIntegers
  isFullLattice := isFullLattice_gaussianIntegers
  mul_mem _ ha _ hx := mul_mem_gaussianIntegers ha hx
  ξ := ξ₀
  star_ξ := star_ξ₀
  im_pos ψ hψ := by
    rw [mem_Φ_iff.mp hψ]
    simp [ξ₀, φ_ζ, map_ofNat]
  le_dualSubmodule x hx := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hx
    refine traceRiemannForm_mem_one_of_mem_gaussianIntegers ?_ ?_ hy <;>
      simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
        traceRiemannForm_one_one, traceRiemannForm_one_ζ, traceRiemannForm_ζ_one,
        traceRiemannForm_ζ_ζ]
    · exact Submodule.mem_one.mpr ⟨-d, by simp⟩
    · exact Submodule.mem_one.mpr ⟨c, by simp⟩

@[simp]
theorem lattice_gaussianLattice : gaussianLattice.lattice = gaussianIntegers :=
  (rfl)

@[simp]
theorem ξ_gaussianLattice : gaussianLattice.ξ = ξ₀ :=
  (rfl)

/-- *The Gaussian polarization is principal*: the dual of $`\mathbb{Z}[i]` for $`E_{i/2}` is
$`\mathbb{Z}[i]`, since $`E_{i/2}(p + q i, 1) = -q` and $`E_{i/2}(p + q i, i) = p`. -/
theorem isPrincipallyPolarized_gaussianLattice : gaussianLattice.IsPrincipallyPolarized := by
  rw [CMType.PolarizedLattice.isPrincipallyPolarized_iff]
  intro x hx
  obtain ⟨p, q, rfl⟩ := exists_eq_add_mul_ζ x
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx 1 one_mem_gaussianIntegers)
  obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hx ζ ζ_mem_gaussianIntegers)
  simp only [ξ_gaussianLattice, traceRiemannForm_add_mul_ζ, traceRiemannForm_one_one,
    traceRiemannForm_ζ_one, traceRiemannForm_one_ζ, traceRiemannForm_ζ_ζ,
    algebraMap_int_eq, eq_intCast] at hm hn
  have hp : p = n := by linarith
  have hq : q = -m := by linarith
  refine Submodule.mem_span_pair.mpr ⟨n, -m, ?_⟩
  rw [hp, hq]
  simp [zsmul_eq_mul]

/-- *$`-i / 2` is not a polarization parameter for $`\{i \mapsto I\}`*: its imaginary part
at the selected embedding is negative. -/
theorem ξ_ne_neg {O : Subring K} (D : CMType.PolarizedLattice Φ O) : D.ξ ≠ -ξ₀ := by
  intro h
  have := D.im_pos φ (mem_Φ_iff.mpr rfl)
  rw [h] at this
  simp [ξ₀, φ_ζ, map_ofNat] at this
  linarith

/-! ### The homothety by $`2` -/

/-- The unit $`2` of $`\mathbb{Q}(i)`. -/
noncomputable abbrev two : Kˣ := Units.mk0 2 two_ne_zero

/-- *$`(\mathbb{Z}[i], i / 2)` is equivalent to $`(2 \mathbb{Z}[i], i / 8)`*: the homothety by $`2`
divides the parameter by $`2 \cdot \operatorname{conj}(2) = 4`. -/
theorem ξ_smul_two : (two • gaussianLattice).ξ = 8⁻¹ * ζ := by
  simp only [CMType.PolarizedLattice.ξ_smul, ξ_gaussianLattice, Units.val_inv_eq_inv_val,
    Units.val_mk0, star_inv₀, star_ofNat]
  ring

/-- The scaled datum $`(2 \mathbb{Z}[i], i / 8)` is again principal. -/
theorem isPrincipallyPolarized_smul_two : (two • gaussianLattice).IsPrincipallyPolarized :=
  (CMType.PolarizedLattice.isPrincipallyPolarized_smul_iff _ _).mpr
    isPrincipallyPolarized_gaussianLattice

/-- *The homothety must rescale $`\xi`*: on the scaled lattice $`2 \mathbb{Z}[i]`,
$`E_{i/8}(2, 2i) = 1`, while keeping the parameter $`i / 2` gives $`E_{i/2}(2, 2i) = 4`. -/
theorem traceRiemannForm_two_two_ζ :
    traceRiemannForm (8⁻¹ * ζ) 2 (2 * ζ) = 1 ∧ traceRiemannForm ξ₀ 2 (2 * ζ) = 4 := by
  have h₈ : traceRiemannForm (8⁻¹ * ζ) 2 (2 * ζ) = traceRiemannForm ξ₀ 1 ζ := by
    rw [← ξ_smul_two, CMType.PolarizedLattice.ξ_smul, ξ_gaussianLattice]
    simpa using traceRiemannForm_mul_inv_mul_star_inv ξ₀ two 1 ζ
  have h₂ : traceRiemannForm ξ₀ 2 (2 * ζ) = 2 * (2 * traceRiemannForm ξ₀ 1 ζ) := by
    rw [show (2 : K) = algebraMap ℚ K 2 * 1 by simp, mul_assoc, one_mul,
      traceRiemannForm_algebraMap_mul_left, traceRiemannForm_algebraMap_mul_right]
  rw [h₈, h₂, traceRiemannForm_one_ζ]
  norm_num

end TauCeti.GaussianRationalsCMType
