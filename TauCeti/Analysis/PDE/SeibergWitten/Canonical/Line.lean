/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.SelfDualSplitting
public import TauCeti.LinearAlgebra.CliffordAlgebra.Kahler
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Module.Pairing
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Clifford multiplication on the canonical line of an almost Hermitian four-space

Let $`V` be an oriented real inner product space of dimension four with an orthogonal complex
structure $`J`, and let $`\omega` be its Kähler form. Let $`W` be a Hermitian Clifford module,
$`c(v) = \rho(\iota_Q(v))` with $`Q(v) = -\|v\|^2`, and $`W^+` its positive half-spinors. Taubes
writes a positive spinor as $`\psi = \alpha u_0 + \beta`, where $`u_0` spans the $`-2i`-eigenspace
of $`c_2(\omega)` in $`W^+`, the range of the projection $`P_{\alpha}`
({name}`TauCeti.SeibergWitten.cliffordProjection`), and $`\beta` lies in the complementary
$`2i`-eigenspace. When $`W` is a spin module, so that $`W^+` has complex dimension two, both
eigenspaces are lines: the canonical line and its complement. The results below hold on the
eigenspaces of any Hermitian Clifford module, without assuming that $`J` induces the orientation
$`o`.

On the $`-2i`-eigenspace, Clifford multiplication turns $`J` into multiplication by $`i`: if
$`P_{\alpha} \psi = \psi` then $`c(J v) \psi = i c(v) \psi`, while on the complementary eigenspace
$`c(J v) \beta = -i c(v) \beta`. Conversely, these relations cut out the two eigenspaces
({forward}`TauCeti.SeibergWitten.cliffordProjection_kahlerForm_apply_eq_self_iff`,
{forward}`TauCeti.SeibergWitten.cliffordProjection_kahlerForm_apply_eq_zero_iff`): both directions
follow algebraically from $`c_2(\omega) = c(e_0) c(e_1) + c(e_2) c(e_3)` in any unitary frame
$`(e_0, e_1, e_2, e_3)` with $`J e_0 = e_1` and $`J e_2 = e_3`
({name}`TauCeti.AlmostComplexStructure.two_smul_ι_apply_apply_of_bivectorExterior_apply_eq_smul`).
Consequently, when the Clifford generators are skew-adjoint,
$`\langle c(v) \psi, c(w) \psi\rangle = (\langle v, w\rangle - i \langle v, J w\rangle) \|\psi\|^2`,
so $`v \mapsto c(v) \psi` is a complex-linear map from $`(V, J)` to the negative half-spinors,
isometric up to the factor $`\|\psi\|`.

This is the pointwise symbol of Taubes's identity
$`D_A(\alpha u_0) = \sqrt{2}\, \bar\partial_a \alpha + \alpha D_A u_0`. Write the symbol of the
Dirac operator on a complex-valued covector with components $`x_k`, such as the covariant derivative
$`x_k = (\nabla_a \alpha)(e_k)`, as $`\sum_k x_k c(e_k) \psi`. In a unitary frame,

$`\sum_k x_k c(e_k) \psi = (x_0 + i x_1) c(e_0) \psi + (x_2 + i x_3) c(e_2) \psi`,
$`\|\sum_k x_k c(e_k) \psi\|^2 = (|x_0 + i x_1|^2 + |x_2 + i x_3|^2) \|\psi\|^2`.

The factors $`x_0 + i x_1` and $`x_2 + i x_3` are twice the $`\bar\partial`-derivatives in the
complex coordinates of the planes $`\langle e_0, e_1\rangle` and $`\langle e_2, e_3\rangle`. In
particular, for $`\psi \ne 0` the symbol vanishes exactly when the real-linear covector $`L` with
$`x_k = L e_k` is complex linear, $`L(J v) = i L(v)`, for any orthonormal basis $`e` and without
skew-adjointness of $`\rho`: Clifford multiplication of $`\alpha u_0` sees only
$`\bar\partial_a \alpha`. This is the pointwise algebra by which, for fields on
$`\mathbb{C} \times \mathbb{C}` that depend only on the normal factor $`\langle e_2, e_3\rangle`,
the Dirac equation on the canonical line becomes the holomorphicity equation
$`\bar\partial_a \alpha = 0` of the plane vortex equations, in the convention
$`\bar\partial_a \alpha = (\nabla_1 \alpha + i \nabla_2 \alpha) / 2` of
{name (scope := "TauCeti.Analysis.PDE.Vortex.Deformation")}`TauCeti.Vortex.equation`. No
differential operator is constructed here.

Two Clifford multiplications carry the canonical eigenspace back to $`W^+`. These formulas hold for
every $`\psi \in W` with $`c_2(\omega) \psi = -2i \psi`, with no chirality or orientation
assumption: there $`c(e_0) c(e_1)` and $`c(e_2) c(e_3)` both act by $`-i`. In the basis
$`(e_0, e_2)` of the complex vector space $`(V, J)`, with coordinates
$`z_0(v) = \langle e_0, v\rangle + i \langle e_1, v\rangle` and
$`z_2(v) = \langle e_2, v\rangle + i \langle e_3, v\rangle`, one has
$`c(v) \psi = z_0(v) c(e_0) \psi + z_2(v) c(e_2) \psi` and

$`c(v) c(w) \psi = (z_0(v) z_2(w) - z_2(v) z_0(w)) c(e_0) c(e_2) \psi - (\langle v, w\rangle - i \langle v, J w\rangle) \psi`,

where $`c(e_0) c(e_2) \psi` lies in the complementary eigenspace. So the component of
$`c(v) c(w) \psi` in the complementary eigenspace is the complex determinant of $`v, w`, a complex
bilinear alternating form of $`(V, J)`, and its component along $`\psi` is minus the Hermitian
product of $`v, w`. This is the Clifford algebra behind the splitting
$`W^+ = \Lambda^{0,0} \oplus \Lambda^{0,2}` of the canonical $`\operatorname{Spin}^c` structure.

The *paired spinor* $`\beta_0 = c(e_2) c(e_0) u_0` of a canonical spinor $`u_0` is orthogonal to
$`u_0` and has its norm, so $`(u_0, \beta_0)` is a unitary frame of $`W^+` when $`W^+` has rank two.
Clifford multiplication of a complex covector on $`\beta_0` sees only its $`\partial`-components,

$`\sum_k y_k c(e_k) \beta_0 = (y_0 - i y_1) c(e_2) u_0 - (y_2 - i y_3) c(e_0) u_0`,

and the Clifford map sends $`u_0` to $`u_0`, $`-i \beta_0` and $`\beta_0` along $`e_0 \land e_1`,
$`e_0 \land e_2` and $`e_0 \land e_3`.

## Main results

The formulas for Clifford multiplication on any eigenvector of $`c_2(\omega)`, in particular
{name}`TauCeti.AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply`
($`c(J v) \psi = i c(v) \psi`),
{name}`TauCeti.AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply` (the Dirac symbol)
and {name}`TauCeti.AlmostComplexStructure.ι_apply_ι_apply_of_bivectorExterior_apply`
($`c(v) c(w) \psi`), are in {module}`TauCeti.LinearAlgebra.CliffordAlgebra.Kahler`. This file
applies them to the eigenspaces of $`P_{\alpha}` in $`W^+`.

* {forward}`TauCeti.SeibergWitten.exists_orthonormalBasis_of_cliffordProjection_apply_eq_self` gives
  a positively oriented unitary frame whenever the canonical eigenspace is nonzero.
* {forward}`TauCeti.SeibergWitten.cliffordProjection_kahlerForm_apply_eq_self_iff` and
  {forward}`TauCeti.SeibergWitten.cliffordProjection_kahlerForm_apply_eq_zero_iff`:
  $`P_{\alpha} \psi = \psi` iff $`c(J v) \psi = i c(v) \psi` for all $`v`, and
  $`P_{\alpha} \beta = 0` iff $`c(J v) \beta = -i c(v) \beta` for all $`v`, with forward
  implications {forward}`TauCeti.SeibergWitten.ι_apply_apply_of_cliffordProjection_apply_eq_self`
  and {forward}`TauCeti.SeibergWitten.ι_apply_apply_of_cliffordProjection_apply_eq_zero`.
* {forward}`TauCeti.SeibergWitten.inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self`:
  $`\langle c(v) \psi, c(w) \psi\rangle = (\langle v, w\rangle - i \langle v, J w\rangle) \|\psi\|^2`.
* {forward}`TauCeti.SeibergWitten.norm_sum_smul_ι_apply_sq_of_cliffordProjection_apply_eq_self`: the
  norm of the Dirac symbol on the canonical eigenspace.
* {forward}`TauCeti.SeibergWitten.sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self`
  and
  {forward}`TauCeti.SeibergWitten.sum_apply_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self`:
  it vanishes exactly when both $`\bar\partial`-components vanish, that is when the covector is
  complex linear.
* {forward}`TauCeti.SeibergWitten.pairedSpinor`, {forward}`TauCeti.SeibergWitten.norm_pairedSpinor`,
  {forward}`TauCeti.SeibergWitten.inner_pairedSpinor_pairedSpinor` and
  {forward}`TauCeti.SeibergWitten.inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self`:
  the paired spinor completes $`u_0` to a unitary frame.
* {forward (full := TauCeti.SeibergWitten.orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self)}`orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self`
  and
  {forward (full := TauCeti.SeibergWitten.inner_smul_add_inner_smul_pairedSpinor_of_cliffordProjection_apply_eq_self)}`inner_smul_add_inner_smul_pairedSpinor_of_cliffordProjection_apply_eq_self`
  (both in the namespace TauCeti.SeibergWitten): for a unit $`u_0` the frame $`(u_0, \beta_0)` is
  orthonormal, and when $`W^+` has rank two every positive spinor is expanded in it.
* {forward}`TauCeti.SeibergWitten.sum_smul_ι_apply_pairedSpinor_of_cliffordProjection_apply_eq_self`:
  the Dirac symbol on the paired spinor in terms of the two $`\partial`-components.
* {forward (full := TauCeti.SeibergWitten.cliffordRestriction_ιMulti_zero_one_apply_of_cliffordProjection_apply_eq_self)}`cliffordRestriction_ιMulti_zero_one_apply_of_cliffordProjection_apply_eq_self`,
  {forward (full := TauCeti.SeibergWitten.cliffordRestriction_ιMulti_zero_two_apply)}`cliffordRestriction_ιMulti_zero_two_apply`
  and
  {forward (full := TauCeti.SeibergWitten.cliffordRestriction_ιMulti_zero_three_apply_of_cliffordProjection_apply_eq_self)}`cliffordRestriction_ιMulti_zero_three_apply_of_cliffordProjection_apply_eq_self`
  (all in the namespace TauCeti.SeibergWitten): the Clifford map along $`e_0 \land e_1`,
  $`e_0 \land e_2`, $`e_0 \land e_3` on the frame $`(u_0, \beta_0)`.

## References

* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module
open AlmostComplexStructure
  (exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation)
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### $`J` acts by $`\pm i` on the two eigenspaces -/

section Orthogonal

variable {J : AlmostComplexStructure V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
include hQ hJ

/-- A nonzero canonical spinor forces the complex orientation. In particular there is a
unitary frame with orientation {lean}`o`, without a rank assumption on the half-spinors. -/
theorem exists_orthonormalBasis_of_cliffordProjection_apply_eq_self
    {ψ : positiveHalfSpinors o ρ} (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ)
    (hψ₀ : ψ ≠ 0) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      e.toBasis.orientation = o ∧ J (e 0) = e 1 ∧ J (e 2) = e 3 := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  refine ⟨e, ?_, h₀, h₂⟩
  rcases e.toBasis.orientation_eq_or_eq_neg o with h | h
  · exact h.symm
  · -- In the opposite orientation the Kähler action vanishes on all positive spinors.
    have hmem : (ψ : W) ∈ End.eigenspace (ρ (chirality Q o)) 1 := by
      rw [← positiveHalfSpinors_eq_eigenspace]
      exact ψ.property
    exfalso
    apply hψ₀
    exact Subtype.ext
      (AlmostComplexStructure.eq_zero_of_bivectorExterior_apply_of_orientation_eq_neg
        hQ h₀ h₂ h (ρ := ρ) (μ := -2 * Complex.I) (by simp) (ψ := ⟨_, hmem⟩)
        (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hψ))

/-- *The canonical eigenspace is cut out by {lean}`J`*: a positive half-spinor {lean}`ψ` is fixed by
$`P_{\alpha}` exactly when Clifford multiplication turns {lean}`J` into $`i` on it,
$`c(J v) \psi = i c(v) \psi` for every $`v`. -/
theorem cliffordProjection_kahlerForm_apply_eq_self_iff {ψ : positiveHalfSpinors o ρ} :
    cliffordProjection o ρ J.kahlerForm ψ = ψ ↔
      ∀ v, ρ (ι Q (J v)) ψ = Complex.I • ρ (ι Q v) ψ := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  refine ⟨fun hψ ↦ AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply hQ h₀ h₂
    (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hψ), fun h ↦
    cliffordProjection_apply_eq_self_of_bivectorExterior_apply o ρ
      (AlmostComplexStructure.bivectorExterior_apply_eq_smul_of_ι_one_apply_of_ι_three_apply
        hQ h₀ h₂ (h₀ ▸ h (e 0)) (h₂ ▸ h (e 2)))⟩

/-- *On the canonical eigenspace, Clifford multiplication turns {lean}`J` into $`i`*: if
$`P_{\alpha} \psi = \psi`, then $`c(J v) \psi = i c(v) \psi`
({name}`AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply`). -/
theorem ι_apply_apply_of_cliffordProjection_apply_eq_self {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (v : V) :
    ρ (ι Q (J v)) ψ = Complex.I • ρ (ι Q v) ψ :=
  (cliffordProjection_kahlerForm_apply_eq_self_iff hQ hJ).1 hψ v

/-- *The complementary eigenspace is cut out by {lean}`J`*: a positive half-spinor {lean}`β` is
killed by $`P_{\alpha}` exactly when Clifford multiplication turns {lean}`J` into $`-i` on it,
$`c(J v) \beta = -i c(v) \beta` for every $`v`. -/
theorem cliffordProjection_kahlerForm_apply_eq_zero_iff {β : positiveHalfSpinors o ρ} :
    cliffordProjection o ρ J.kahlerForm β = 0 ↔
      ∀ v, ρ (ι Q (J v)) β = -Complex.I • ρ (ι Q v) β := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  refine ⟨fun hβ v ↦ ?_, fun h ↦ ?_⟩
  · have h := AlmostComplexStructure.two_smul_ι_apply_apply_of_bivectorExterior_apply_eq_smul
      hQ h₀ h₂ (by simp) (bivectorExterior_apply_of_cliffordProjection_apply_eq_zero o ρ hβ) v
    linear_combination (norm := module) (2⁻¹ : ℂ) • h
  · have hβ := AlmostComplexStructure.bivectorExterior_apply_eq_smul_of_ι_one_apply_of_ι_three_apply
      hQ h₀ h₂ (h₀ ▸ h (e 0)) (h₂ ▸ h (e 2))
    rw [neg_mul_neg] at hβ
    exact cliffordProjection_apply_eq_zero_of_bivectorExterior_apply o ρ hβ

/-- On the complementary eigenspace, Clifford multiplication turns {lean}`J` into $`-i`: if
$`P_{\alpha} \beta = 0`, then $`c(J v) \beta = -i c(v) \beta`
({name}`AlmostComplexStructure.two_smul_ι_apply_apply_of_bivectorExterior_apply_eq_smul`). -/
theorem ι_apply_apply_of_cliffordProjection_apply_eq_zero {β : positiveHalfSpinors o ρ}
    (hβ : cliffordProjection o ρ J.kahlerForm β = 0) (v : V) :
    ρ (ι Q (J v)) β = -Complex.I • ρ (ι Q v) β :=
  (cliffordProjection_kahlerForm_apply_eq_zero_iff hQ hJ).1 hβ v

/-! ### The Hermitian structure of $`v \mapsto c(v) \psi` -/

/-- On the canonical eigenspace, $`v \mapsto c(v) \psi` is a complex-linear isometric map from
$`(V, J)` up to the factor $`\|\psi\|`:
$`\langle c(v) \psi, c(w) \psi\rangle = (\langle v, w\rangle - i \langle v, J w\rangle) \|\psi\|^2`.
-/
theorem inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (v w : V) :
    ⟪ρ (ι Q v) ψ, ρ (ι Q w) ψ⟫_ℂ = ((⟪v, w⟫ : ℂ) - ⟪v, J w⟫ * Complex.I) * ‖(ψ : W)‖ ^ 2 := by
  have hre (v w : V) : (⟪ρ (ι Q v) ψ, ρ (ι Q w) ψ⟫_ℂ).re = ⟪v, w⟫ * ‖(ψ : W)‖ ^ 2 := by
    rw [re_inner_map_ι_apply_map_ι_apply hρ, QuadraticMap.polar_eq_neg_two_inner hQ]
    ring
  -- The imaginary part is the real part for `J w`, since `c(J w) ψ = i c(w) ψ`.
  have him : (⟪ρ (ι Q v) ψ, ρ (ι Q w) ψ⟫_ℂ).im = -⟪v, J w⟫ * ‖(ψ : W)‖ ^ 2 := by
    have h := hre v (J w)
    rw [ι_apply_apply_of_cliffordProjection_apply_eq_self hQ hJ hψ, inner_smul_right,
      Complex.mul_re, Complex.I_re, Complex.I_im] at h
    linarith
  apply Complex.ext <;> simp [hre, him, ← Complex.ofReal_pow]

end Orthogonal

/-! ### The Dirac symbol on the canonical eigenspace -/

section DiracSymbol

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
include hQ h₀ h₂

/-- The norm of the Dirac symbol on the canonical eigenspace
({name}`AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply`):
$`\|\sum_k x_k c(e_k) \psi\|^2 = (|x_0 + i x_1|^2 + |x_2 + i x_3|^2) \|\psi\|^2`. -/
theorem norm_sum_smul_ι_apply_sq_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (x : Fin 4 → ℂ) :
    ‖∑ k, x k • ρ (ι Q (e k)) ψ‖ ^ 2 =
      (‖x 0 + Complex.I * x 1‖ ^ 2 + ‖x 2 + Complex.I * x 3‖ ^ 2) * ‖(ψ : W)‖ ^ 2 := by
  -- `c(e₀) ψ` and `c(e₂) ψ` are orthogonal of norm `‖ψ‖`.
  have horth : ⟪ρ (ι Q (e 0)) ψ, ρ (ι Q (e 2)) ψ⟫_ℂ = 0 := by
    rw [inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self hQ
        (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) hρ hψ, h₂,
      e.orthonormal.2 (by decide), e.orthonormal.2 (by decide)]
    simp
  have hnorm (k : Fin 4) : ‖ρ (ι Q (e k)) ψ‖ = ‖(ψ : W)‖ := by
    rw [norm_map_ι_apply hQ hρ, e.orthonormal.1 k, one_mul]
  rw [AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply hQ h₀ h₂
      (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hψ),
    norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, horth]
  simp only [mul_zero, RCLike.zero_re, add_zero, norm_smul, hnorm]
  ring

/-- *The Dirac symbol on the canonical eigenspace vanishes exactly on $`\bar\partial`-closed
covectors*: for $`P_{\alpha} \psi = \psi`, $`\sum_k x_k c(e_k) \psi = 0` if and only if $`\psi = 0`
or $`x_0 + i x_1 = x_2 + i x_3 = 0`
({name}`AlmostComplexStructure.sum_smul_ι_apply_eq_zero_iff_of_bivectorExterior_apply`). -/
theorem sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self
    {ψ : positiveHalfSpinors o ρ} (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ)
    (x : Fin 4 → ℂ) :
    ∑ k, x k • ρ (ι Q (e k)) ψ = 0 ↔
      (ψ : W) = 0 ∨ (x 0 + Complex.I * x 1 = 0 ∧ x 2 + Complex.I * x 3 = 0) :=
  AlmostComplexStructure.sum_smul_ι_apply_eq_zero_iff_of_bivectorExterior_apply hQ h₀ h₂
    (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hψ) x

end DiracSymbol

/-- *The Dirac symbol on the canonical eigenspace sees only $`\bar\partial`*: for
$`P_{\alpha} \psi = \psi`, any orthonormal basis {lean}`e` of {lean}`V`, and a real-linear complex
covector {lean}`L`, such as a covariant derivative $`\nabla_a \alpha` at a point,
$`\sum_k L(e_k) c(e_k) \psi = 0` if and only if $`\psi = 0` or {lean}`L` is complex linear for
{lean}`J`, $`L(J v) = i L(v)`. -/
theorem sum_apply_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self
    {J : AlmostComplexStructure V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {κ : Type*} [Fintype κ]
    {e : OrthonormalBasis κ ℝ V} {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (L : V →ₗ[ℝ] ℂ) :
    ∑ k, L (e k) • ρ (ι Q (e k)) ψ = 0 ↔ (ψ : W) = 0 ∨ ∀ v, L (J v) = Complex.I * L v := by
  obtain ⟨b, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  -- The contraction `∑ₖ L(eₖ) c(eₖ) ψ` is the metric trace of `ρ.cliffordPairing (v ↦ L v • ψ)`,
  -- hence independent of the orthonormal basis `e`.
  have hsum : ∑ k, L (e k) • ρ (ι Q (e k)) ψ = ∑ j, L (b j) • ρ (ι Q (b j)) ψ := by
    let B : LinearMap.BilinMap ℝ V W :=
      ρ.cliffordPairing (((LinearMap.toSpanSingleton ℂ W (ψ : W)).restrictScalars ℝ).comp L)
    simpa only [B, AlgHom.cliffordPairing_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, map_smul] using
      (B.metricTrace_eq_sum e).symm.trans (B.metricTrace_eq_sum b)
  have h₁ : J (b 1) = -b 0 := by rw [← h₀, J.apply_apply]
  have h₃ : J (b 3) = -b 2 := by rw [← h₂, J.apply_apply]
  rw [hsum, sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hψ
    (fun k ↦ L (b k))]
  refine or_congr_right ⟨fun ⟨h01, h23⟩ v ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · -- `L` commutes with `J` on the frame, hence everywhere.
    have key (i : Fin 4) : L (J (b i)) = Complex.I * L (b i) := by
      fin_cases i
      · simp only [Fin.zero_eta, h₀]
        linear_combination (-Complex.I) * h01 + L (b 1) * Complex.I_sq
      · simp only [Fin.mk_one, h₁, map_neg]
        linear_combination -h01
      · simp only [Fin.reduceFinMk, h₂]
        linear_combination (-Complex.I) * h23 + L (b 3) * Complex.I_sq
      · simp only [Fin.reduceFinMk, h₃, map_neg]
        linear_combination -h23
    exact LinearMap.congr_fun
      (b.toBasis.ext (f₁ := L.comp J.toLinearMap) (f₂ := (LinearMap.mulLeft ℝ Complex.I).comp L)
        fun i ↦ by simpa using key i) v
  · have h0 := h (b 0)
    rw [h₀] at h0
    linear_combination Complex.I * h0 + L (b 0) * Complex.I_sq
  · have h2 := h (b 2)
    rw [h₂] at h2
    linear_combination Complex.I * h2 + L (b 2) * Complex.I_sq

/-! ### The paired spinor -/

section PairedSpinor

open Complex _root_.exteriorPower

section Algebraic

variable {K W : Type*} [CommRing K] [Algebra ℝ K] [AddCommGroup W] [Module K W] [Module ℝ W]
  [IsScalarTower ℝ K W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End K W}
  {e : OrthonormalBasis (Fin 4) ℝ V}

variable (e) in
/-- The *paired spinor* $`c(e_2) c(e_0) u_0` of a positive spinor {lean}`u₀`, for an orthonormal
frame {lean}`e`. When {lean}`u₀` spans the canonical eigenspace, it spans the complementary
eigenspace of $`W^+`, and together with {lean}`u₀` it gives a unitary frame of $`W^+` when $`W^+`
has rank two ({forward}`norm_pairedSpinor`,
{forward}`inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self`). -/
def pairedSpinor (u₀ : positiveHalfSpinors o ρ) : positiveHalfSpinors o ρ :=
  ⟨ρ (ι Q (e 2)) (ρ (ι Q (e 0)) u₀), by
    simpa [map_mul, mul_apply_eq_comp] using
      mapsTo_positiveHalfSpinors o ρ
        (commute_chirality_of_mem_even o (ι_mul_ι_mem_evenOdd_zero Q (e 2) (e 0))) u₀ u₀.property⟩

/-- The paired spinor as a vector of {lean}`W`. -/
@[simp]
theorem coe_pairedSpinor (u₀ : positiveHalfSpinors o ρ) :
    (pairedSpinor e u₀ : W) = ρ (ι Q (e 2)) (ρ (ι Q (e 0)) u₀) :=
  (rfl)

/-- $`c(e_0) \beta_0 = c(e_2) u_0` for the paired spinor $`\beta_0 = c(e_2) c(e_0) u_0`. -/
theorem ι_zero_apply_pairedSpinor (hQ : ∀ v, Q v = -‖v‖ ^ 2) (u₀ : positiveHalfSpinors o ρ) :
    ρ (ι Q (e 0)) (pairedSpinor e u₀ : W) = ρ (ι Q (e 2)) u₀ := by
  rw [coe_pairedSpinor, e.map_ι_apply_map_ι_apply_comm hQ ρ (by decide),
    e.map_ι_apply_map_ι_apply hQ ρ, map_neg, neg_neg]

/-- $`c(e_2) \beta_0 = -c(e_0) u_0` for the paired spinor $`\beta_0 = c(e_2) c(e_0) u_0`. -/
theorem ι_two_apply_pairedSpinor (hQ : ∀ v, Q v = -‖v‖ ^ 2) (u₀ : positiveHalfSpinors o ρ) :
    ρ (ι Q (e 2)) (pairedSpinor e u₀ : W) = -ρ (ι Q (e 0)) u₀ := by
  rw [coe_pairedSpinor, e.map_ι_apply_map_ι_apply hQ ρ]

end Algebraic

section Hermitian

variable {e : OrthonormalBasis (Fin 4) ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
include hQ

/-- $`C(i e_0 \land e_2) \psi = -i \beta` for a positive spinor {lean}`ψ` and its paired spinor
$`\beta`. -/
theorem cliffordRestriction_ιMulti_zero_two_apply (ψ : positiveHalfSpinors o ρ) :
    cliffordRestriction o ρ (ιMulti ℝ 2 ![e 0, e 2]) ψ = -I • pairedSpinor e ψ := by
  apply Subtype.ext
  rw [coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero o ρ hQ (e.orthonormal.2 (by decide)),
    map_mul, mul_apply_eq_comp, Submodule.coe_smul, coe_pairedSpinor,
    e.map_ι_apply_map_ι_apply_comm hQ ρ (by decide), smul_neg, neg_smul]

/-- The paired spinor has the norm of {lean}`u₀`. -/
theorem norm_pairedSpinor (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (u₀ : positiveHalfSpinors o ρ) : ‖pairedSpinor e u₀‖ = ‖u₀‖ := by
  rw [← Submodule.norm_coe, coe_pairedSpinor, norm_map_ι_apply hQ hρ, norm_map_ι_apply hQ hρ,
    e.orthonormal.1 2, e.orthonormal.1 0, one_mul, one_mul, Submodule.norm_coe]

/-- The paired spinor has the self inner product of {lean}`u₀`. -/
theorem inner_pairedSpinor_pairedSpinor (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (u₀ : positiveHalfSpinors o ρ) : ⟪pairedSpinor e u₀, pairedSpinor e u₀⟫_ℂ = ⟪u₀, u₀⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_pairedSpinor hQ hρ]

section Canonical

variable {J : AlmostComplexStructure V} (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
include h₀ h₂

/-- The paired spinor of a canonical spinor {lean}`u₀` is orthogonal to {lean}`u₀`. -/
theorem inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
    (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) :
    ⟪u₀, pairedSpinor e u₀⟫_ℂ = 0 := by
  rw [Submodule.coe_inner, coe_pairedSpinor, ← LinearMap.adjoint_inner_left, hρ,
    LinearMap.neg_apply, inner_neg_left,
    inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self hQ
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) hρ hu₀, h₀,
    e.orthonormal.2 (by decide : (2 : Fin 4) ≠ 0), e.orthonormal.2 (by decide : (2 : Fin 4) ≠ 1)]
  simp

variable {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
include hu₀

/-- *The unitary frame $`(u_0, \beta_0)`*: a unit canonical spinor {lean}`u₀` and its paired spinor
$`\beta_0 = c(e_2) c(e_0) u_0` are orthonormal. -/
theorem orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (hu₀₁ : ‖u₀‖ = 1) :
    Orthonormal ℂ ![u₀, pairedSpinor e u₀] := by
  have h0 := inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hρ hu₀
  have h1 : ‖pairedSpinor e u₀‖ = 1 := by rw [norm_pairedSpinor hQ hρ, hu₀₁]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [inner_self_eq_norm_sq_to_K, hu₀₁, h1, h0, ← inner_conj_symm (pairedSpinor e u₀)]

/-- *Coordinates in the unitary frame $`(u_0, \beta_0)`*: when $`W^+` has rank two, every positive
spinor is $`\zeta = \langle u_0, \zeta\rangle u_0 + \langle \beta_0, \zeta\rangle \beta_0` for a
unit canonical spinor {lean}`u₀` and its paired spinor $`\beta_0`. -/
theorem inner_smul_add_inner_smul_pairedSpinor_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (ζ : positiveHalfSpinors o ρ) :
    ⟪u₀, ζ⟫_ℂ • u₀ + ⟪pairedSpinor e u₀, ζ⟫_ℂ • pairedSpinor e u₀ = ζ := by
  have hon := orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀ hρ hu₀₁
  have hsp := (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hW])).ge
  simpa [Fin.sum_univ_two] using (OrthonormalBasis.mk hon hsp).sum_repr' ζ

/-- $`c(e_1) \beta_0 = -i c(e_2) u_0` for the paired spinor $`\beta_0 = c(e_2) c(e_0) u_0`
({name}`AlmostComplexStructure.ι_apply_ι_zero_apply_ι_two_apply_of_bivectorExterior_apply`). -/
theorem ι_one_apply_pairedSpinor_of_cliffordProjection_apply_eq_self :
    ρ (ι Q (e 1)) (pairedSpinor e u₀ : W) = -I • ρ (ι Q (e 2)) u₀ := by
  rw [coe_pairedSpinor, e.map_ι_apply_map_ι_apply_comm hQ ρ (i := 2) (j := 0) (by decide),
    map_neg,
    (AlmostComplexStructure.ι_apply_ι_zero_apply_ι_two_apply_of_bivectorExterior_apply hQ h₀ h₂
      (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)).1, neg_smul]

/-- $`c(e_3) \beta_0 = i c(e_0) u_0` for the paired spinor $`\beta_0 = c(e_2) c(e_0) u_0`
({name}`AlmostComplexStructure.ι_apply_ι_zero_apply_ι_two_apply_of_bivectorExterior_apply`). -/
theorem ι_three_apply_pairedSpinor_of_cliffordProjection_apply_eq_self :
    ρ (ι Q (e 3)) (pairedSpinor e u₀ : W) = I • ρ (ι Q (e 0)) u₀ := by
  rw [coe_pairedSpinor, e.map_ι_apply_map_ι_apply_comm hQ ρ (i := 2) (j := 0) (by decide),
    map_neg,
    (AlmostComplexStructure.ι_apply_ι_zero_apply_ι_two_apply_of_bivectorExterior_apply hQ h₀ h₂
      (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)).2, neg_smul, neg_neg]

/-- *The Dirac symbol on the paired spinor*: for the paired spinor $`\beta_0 = c(e_2) c(e_0) u_0` of
a canonical spinor {lean}`u₀`,
$`\sum_k y_k c(e_k) \beta_0 = (y_0 - i y_1) c(e_2) u_0 - (y_2 - i y_3) c(e_0) u_0`. Only the two
$`\partial`-components $`y_0 - i y_1` and $`y_2 - i y_3` survive, and they land on the two frame
vectors $`c(e_2) u_0` and $`c(e_0) u_0` of $`W^-` in the opposite order from the canonical
eigenspace ({name}`AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply`). -/
theorem sum_smul_ι_apply_pairedSpinor_of_cliffordProjection_apply_eq_self (y : Fin 4 → ℂ) :
    ∑ k, y k • ρ (ι Q (e k)) (pairedSpinor e u₀ : W) =
      (y 0 - I * y 1) • ρ (ι Q (e 2)) u₀ - (y 2 - I * y 3) • ρ (ι Q (e 0)) u₀ := by
  rw [Fin.sum_univ_four, ι_zero_apply_pairedSpinor hQ,
    ι_one_apply_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀,
    ι_two_apply_pairedSpinor hQ,
    ι_three_apply_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀]
  module

/-- $`C(i e_0 \land e_1) u_0 = u_0` for a canonical spinor {lean}`u₀`. -/
theorem cliffordRestriction_ιMulti_zero_one_apply_of_cliffordProjection_apply_eq_self :
    cliffordRestriction o ρ (ιMulti ℝ 2 ![e 0, e 1]) u₀ = u₀ := by
  apply Subtype.ext
  obtain ⟨h₁, -⟩ := AlmostComplexStructure.ι_one_apply_and_ι_three_apply_of_bivectorExterior_apply
    hQ h₀ h₂ (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)
  rw [coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero o ρ hQ (e.orthonormal.2 (by decide)),
    map_mul, mul_apply_eq_comp, h₁, map_smul, smul_smul, I_mul_I]
  simp [hQ, e.orthonormal.1 0]

/-- $`C(i e_0 \land e_3) u_0 = \beta_0` for a canonical spinor {lean}`u₀` and its paired spinor
$`\beta_0`. -/
theorem cliffordRestriction_ιMulti_zero_three_apply_of_cliffordProjection_apply_eq_self :
    cliffordRestriction o ρ (ιMulti ℝ 2 ![e 0, e 3]) u₀ = pairedSpinor e u₀ := by
  apply Subtype.ext
  obtain ⟨-, h₃⟩ := AlmostComplexStructure.ι_one_apply_and_ι_three_apply_of_bivectorExterior_apply
    hQ h₀ h₂ (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)
  rw [coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero o ρ hQ (e.orthonormal.2 (by decide)),
    map_mul, mul_apply_eq_comp, h₃, map_smul, smul_smul, I_mul_I,
    coe_pairedSpinor, e.map_ι_apply_map_ι_apply_comm hQ ρ (by decide),
    neg_smul, one_smul, neg_neg]

end Canonical

end Hermitian

end PairedSpinor

end TauCeti.SeibergWitten
