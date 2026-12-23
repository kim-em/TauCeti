/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure
public import TauCeti.Analysis.PDE.SeibergWitten.SelfDualSplitting
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.Trace.Semilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Charge conjugation of the Seiberg–Witten quadratic map

Charge conjugation sends a Seiberg–Witten configuration $`(A, \psi)` on a $`\operatorname{Spin}^c`
structure to the configuration $`(\operatorname{conj}(A), j(\psi))` on the conjugate
$`\operatorname{Spin}^c` structure, where $`j` is the quaternionic structure of the half-spinors: a
conjugate-linear isometry with $`j(j(\psi)) = -\psi`
({name (scope := "TauCeti.Analysis.InnerProductSpace.QuaternionicStructure.Standard")}`TauCeti.stdQuaternionicStructure`
on $`\mathbb{C}^2`). Conjugation negates the imaginary curvature form $`F_A`. The curvature equation
$`F_A^+ = Q_0(\psi) + \eta` is therefore carried to the curvature equation with forcing $`-\eta`,
because the quadratic map changes sign:

$`Q_0(j \psi) = -Q_0(\psi)`, where $`Q_0(\psi) = \psi\psi^* - (\|\psi\|^2 / 2) \operatorname{Id}`.

The first part of this file proves that sign change and its consequences for the polarization
and derivative of $`Q_0`, pointwise on a complex inner product space $`E` of complex dimension two.
The proof uses the decomposition $`\psi\psi^* + (j \psi)(j \psi)^* = \|\psi\|^2 \operatorname{Id}`
({name}`LinearIsometry.rankOne_self_add_rankOne_map_self`).

Any conjugate-linear isometry $`j : E \to F` intertwines $`Q_0(\psi)` with $`Q_0(j \psi)`; with the
sign change, a quaternionic structure anticommutes with every $`Q_0(\psi)`.

## Clifford modules

The second part works with the quadratic term of the actual curvature equation
$`F_A^+ = q(\psi) + \eta`, the self-dual two-form $`q(\psi) = \tau(Q_0(\psi)) / 4`
({name}`TauCeti.SeibergWitten.quadraticTwoForm`). Let $`W` and $`W'` be Hermitian Clifford modules
over the same oriented four-space $`V`, and let $`j : W \to W'` be a conjugate-linear isometric
equivalence commuting with Clifford multiplication, $`j(c(v) w) = c(v)(j w)`. Such a $`j` identifies
$`W'` with the conjugate of $`W`; for the spinors of $`\operatorname{Spin}^c(4)` it is
multiplication by the quaternion $`j`, and $`W'` is the spinor module of the conjugate
$`\operatorname{Spin}^c` structure. Then $`j` commutes with every Clifford element
({name}`CliffordAlgebra.map_apply_of_forall_ιₛₗ`), in particular with the chirality element, so it
restricts to the positive half-spinors ({name}`CliffordAlgebra.positiveHalfSpinorsConjEquiv`). Since
$`j` is conjugate-linear, it anticommutes with the Clifford map $`C(i\alpha) = i c_2(\alpha)`:

$`C(i\alpha)(j \psi) = -j(C(i\alpha) \psi)`.

Since $`j` conjugates traces ({name}`LinearEquiv.trace_eq_map_trace`), the adjoint $`\tau = C^*`
also changes sign, and hence so does $`q`:

$`q(j \psi) = -q(\psi)`,  $`q'(j \psi, j \varphi) = -q'(\psi, \varphi)`.

This holds for every such $`j` and in any dimension of $`W^+`, without assuming $`j^2 = -1`. Since
conjugation negates $`F_A`, these are the pointwise identities by which
$`(A, \psi, \eta) \mapsto (\operatorname{conj}(A), j \psi, -\eta)` carries the curvature equation,
and through the polarization, which is the derivative of $`q`, its linearization, to those of the
conjugate $`\operatorname{Spin}^c` structure. Finally $`j` exchanges the $`\pm2`-eigenspaces of
$`C(i\omega)` for a self-dual form $`\omega` of norm $`\sqrt{2}`:
$`P_{\alpha}(j \psi) = j(P_{\beta} \psi)`, where $`P_{\alpha} = (1 + C(i\omega) / 2) / 2` and
$`P_{\beta}` is the complementary projection. When $`W^+` has complex dimension two these
eigenspaces are lines, the summands of Taubes's decomposition $`\psi = \alpha u_0 + \beta`.

This section follows the unitary $`\operatorname{Spin}^c` equivariance of
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.Naturality`, which passes from the Clifford map
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Naturality")}`TauCeti.SeibergWitten.cliffordRestriction_map`)
to its adjoint
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Naturality")}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint_conjContinuousAlgEquiv`),
the quadratic two-form
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Naturality")}`TauCeti.SeibergWitten.quadraticTwoForm_positiveHalfSpinorsEquiv`)
and its polarization
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Naturality")}`TauCeti.SeibergWitten.quadraticTwoFormPolar_positiveHalfSpinorsEquiv`);
here a conjugate-linear $`j` replaces the unitary equivalence, so each step acquires a sign.

## Main results

* {forward}`TauCeti.SeibergWitten.map_quadraticEnd_apply`: $`j (Q_0(\psi) v) = Q_0(j \psi) (j v)`
  for every conjugate-linear isometry $`j`.
* {forward}`TauCeti.SeibergWitten.quadraticEnd_map`: $`Q_0(j \psi) = -Q_0(\psi)` in complex
  dimension two.
* {forward}`TauCeti.SeibergWitten.quadraticEndPolar_map_map`: the polarization, which is also the
  derivative of $`Q_0`, satisfies $`B(j \psi, j \varphi) = -B(\psi, \varphi)`.
* {forward}`TauCeti.SeibergWitten.map_quadraticEnd_apply_eq_neg`: $`j` anticommutes with
  $`Q_0(\psi)`.
* {forward}`TauCeti.SeibergWitten.cliffordRestriction_positiveHalfSpinorsConjEquiv`:
  $`C(i\alpha)(j \psi) = -j(C(i\alpha) \psi)`.
* {forward}`TauCeti.SeibergWitten.cliffordRestrictionAdjoint_eq_neg`: $`\tau(T') = -\tau(T)` when
  $`T' j = j T`.
* {forward}`TauCeti.SeibergWitten.quadraticTwoForm_positiveHalfSpinorsConjEquiv`:
  $`q(j \psi) = -q(\psi)`.
* {forward}`TauCeti.SeibergWitten.quadraticTwoFormPolar_positiveHalfSpinorsConjEquiv`:
  $`q'(j \psi, j \varphi) = -q'(\psi, \varphi)`.
* {forward}`TauCeti.SeibergWitten.cliffordProjection_positiveHalfSpinorsConjEquiv`:
  $`P_{\alpha}(j \psi) = j(P_{\beta} \psi)`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

section QuadraticEnd

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- A conjugate-linear isometry {lean}`j` intertwines $`Q_0(\psi)` with $`Q_0(j \psi)`:
$`j (Q_0(\psi) v) = Q_0(j \psi) (j v)`. -/
theorem map_quadraticEnd_apply (j : E →ₗᵢ⋆[ℂ] F) (ψ v : E) :
    j (quadraticEnd ψ v) = quadraticEnd (j ψ) (j v) := by
  simp only [quadraticEnd_apply, map_sub, map_smulₛₗ, j.inner_map_map_eq_conj, j.norm_map,
    map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]

/-- A conjugate-linear isometry {lean}`j` intertwines $`B(\psi, \varphi)` with
$`B(j \psi, j \varphi)`: $`j (B(\psi, \varphi) v) = B(j \psi, j \varphi) (j v)`. -/
theorem map_quadraticEndPolar_apply (j : E →ₗᵢ⋆[ℂ] F) (ψ φ v : E) :
    j (quadraticEndPolar ψ φ v) = quadraticEndPolar (j ψ) (j φ) (j v) := by
  simp only [quadraticEndPolar_apply_apply, map_sub, map_add, map_smulₛₗ,
    j.inner_map_map_eq_conj, Complex.conj_ofReal, Complex.conj_re]

variable {j : E →ₗᵢ⋆[ℂ] E}

/-- *Charge conjugation reverses the quadratic map*: for a quaternionic structure {lean}`j` in
complex dimension two, $`Q_0(j \psi) = -Q_0(\psi)`. -/
theorem quadraticEnd_map (hj : ∀ ψ, j (j ψ) = -ψ) (h₂ : Module.finrank ℂ E = 2) (ψ : E) :
    quadraticEnd (j ψ) = -quadraticEnd ψ := by
  have h := j.rankOne_self_add_rankOne_map_self hj h₂ ψ
  rw [quadraticEnd_def, quadraticEnd_def, j.norm_map, eq_sub_of_add_eq' h]
  module

/-- For a quaternionic structure {lean}`j` in complex dimension two, the polarization of $`Q_0`
satisfies $`B(j \psi, j \varphi) = -B(\psi, \varphi)`. Since $`B(\psi, \cdot)` is the derivative of
$`Q_0` at {lean}`ψ`, charge conjugation also reverses the linearized curvature equation. -/
theorem quadraticEndPolar_map_map (hj : ∀ ψ, j (j ψ) = -ψ) (h₂ : Module.finrank ℂ E = 2)
    (ψ φ : E) : quadraticEndPolar (j ψ) (j φ) = -quadraticEndPolar ψ φ := by
  have h := quadraticEnd_add (j ψ) (j φ)
  rw [← map_add, quadraticEnd_map hj h₂, quadraticEnd_map hj h₂, quadraticEnd_map hj h₂,
    quadraticEnd_add] at h
  linear_combination (norm := module) -h

/-- In complex dimension two a quaternionic structure {lean}`j` anticommutes with every
$`Q_0(\psi)`: $`j (Q_0(\psi) v) = -Q_0(\psi) (j v)`. -/
theorem map_quadraticEnd_apply_eq_neg (hj : ∀ ψ, j (j ψ) = -ψ) (h₂ : Module.finrank ℂ E = 2)
    (ψ v : E) : j (quadraticEnd ψ v) = -quadraticEnd ψ (j v) := by
  rw [map_quadraticEnd_apply, quadraticEnd_map hj h₂, neg_apply]

end QuadraticEnd

/-! ### Conjugate-linear Clifford intertwiners -/

section Clifford

open CliffordAlgebra Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  (ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W')
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ W']

attribute [local instance] finiteDimensional_of_finrank_four

/-- *Charge conjugation anticommutes with the Clifford map*:
$`C(i\alpha)(j \psi) = -j(C(i\alpha) \psi)` on positive half-spinors, since {lean}`j` commutes with
$`c_2(\alpha)` and conjugates the scalar $`i`.
-/
theorem cliffordRestriction_positiveHalfSpinorsConjEquiv (x : ⋀[ℝ]^2 V)
    (ψ : positiveHalfSpinors o ρ) :
    cliffordRestriction o ρ' x (positiveHalfSpinorsConjEquiv o ρ ρ' j hj ψ) =
      -positiveHalfSpinorsConjEquiv o ρ ρ' j hj (cliffordRestriction o ρ x ψ) := by
  apply Subtype.ext
  have h (a : CliffordAlgebra Q) (w : W) : j (ρ a w) = ρ' a (j w) :=
    map_apply_of_forall_ιₛₗ (fun r ↦ Complex.conj_ofReal r) (U := j.toLinearEquiv.toLinearMap)
      hj a w
  simp [map_smulₛₗ, h]

/-- *Charge conjugation reverses the adjoint of the Clifford map*: if endomorphisms {lean}`T` of
$`W^+` and {lean}`T'` of $`W'^+` are related by $`T'(j \psi) = j(T \psi)`, then
$`\tau(T') = -\tau(T)`.
-/
theorem cliffordRestrictionAdjoint_eq_neg (hkl : 2 + 2 = finrank ℝ V)
    {T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ}
    {T' : positiveHalfSpinors o ρ' →L[ℂ] positiveHalfSpinors o ρ'}
    (hT : ∀ ψ, T' (positiveHalfSpinorsConjEquiv o ρ ρ' j hj ψ) =
      positiveHalfSpinorsConjEquiv o ρ ρ' j hj (T ψ)) :
    cliffordRestrictionAdjoint o ρ' hkl T' = -cliffordRestrictionAdjoint o ρ hkl T := by
  refine ext_inner_right ℝ fun β ↦ ?_
  -- `j` relates `T' C(iβ)` to `-T C(iβ)`, so their traces are conjugate.
  rw [inner_neg_left, inner_cliffordRestrictionAdjoint_left, inner_cliffordRestrictionAdjoint_left,
    ← ContinuousLinearMap.toLinearMap_mul, ← ContinuousLinearMap.toLinearMap_mul,
    (positiveHalfSpinorsConjEquiv o ρ ρ' j hj).toLinearEquiv.trace_eq_map_trace
      (T := ((-(T * cliffordRestriction o ρ β) : positiveHalfSpinors o ρ →L[ℂ] _) :
        Module.End ℂ (positiveHalfSpinors o ρ))) ?_]
  · simp
  · intro ψ
    simp [cliffordRestriction_positiveHalfSpinorsConjEquiv, hT]

/-- *Charge conjugation reverses the quadratic two-form*: $`q(j \psi) = -q(\psi)`. With
$`F_{\operatorname{conj}(A)} = -F_A`, this turns the curvature equation $`F_A^+ = q(\psi) + \eta`
into the curvature equation for $`(\operatorname{conj}(A), j(\psi))` with forcing $`-\eta`. -/
theorem quadraticTwoForm_positiveHalfSpinorsConjEquiv (hkl : 2 + 2 = finrank ℝ V)
    (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ' hkl (positiveHalfSpinorsConjEquiv o ρ ρ' j hj ψ) =
      -quadraticTwoForm o ρ hkl ψ := by
  rw [quadraticTwoForm_def, quadraticTwoForm_def,
    cliffordRestrictionAdjoint_eq_neg o ρ ρ' j hj hkl (T := quadraticEnd ψ)
      (T' := quadraticEnd (positiveHalfSpinorsConjEquiv o ρ ρ' j hj ψ))
      fun φ ↦ (map_quadraticEnd_apply (positiveHalfSpinorsConjEquiv o ρ ρ' j hj).toLinearIsometry
        ψ φ).symm, smul_neg]

/-- *Charge conjugation reverses the polarization of $`q`*, which is its real derivative:
$`q'(j \psi, j \varphi) = -q'(\psi, \varphi)`, the corresponding identity for the linearized
curvature equation. -/
theorem quadraticTwoFormPolar_positiveHalfSpinorsConjEquiv (hkl : 2 + 2 = finrank ℝ V)
    (ψ φ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ' hkl (positiveHalfSpinorsConjEquiv o ρ ρ' j hj ψ)
        (positiveHalfSpinorsConjEquiv o ρ ρ' j hj φ) =
      -quadraticTwoFormPolar o ρ hkl ψ φ := by
  rw [quadraticTwoFormPolar_apply, quadraticTwoFormPolar_apply,
    cliffordRestrictionAdjoint_eq_neg o ρ ρ' j hj hkl (T := quadraticEndPolar ψ φ)
      (T' := quadraticEndPolar (positiveHalfSpinorsConjEquiv o ρ ρ' j hj ψ)
        (positiveHalfSpinorsConjEquiv o ρ ρ' j hj φ))
      fun χ ↦ (map_quadraticEndPolar_apply
        (positiveHalfSpinorsConjEquiv o ρ ρ' j hj).toLinearIsometry ψ φ χ).symm, smul_neg]

/-- *Charge conjugation exchanges the Clifford projections*:
$`P_{\alpha}(j \psi) = j(P_{\beta} \psi)`, where $`P_{\alpha} = (1 + C(i\omega) / 2) / 2` and
$`P_{\beta}` is the same projection for $`-\omega`. For self-dual {lean}`ω` with
$`\|\omega\|^2 = 2`, {lean}`j` thus maps the $`-2`-eigenspace of $`C(i\omega)` on $`W^+` to the
$`2`-eigenspace on $`W'^+`, and the $`2`-eigenspace to the $`-2`-eigenspace; in complex dimension
two these are lines. -/
theorem cliffordProjection_positiveHalfSpinorsConjEquiv (ω : ⋀[ℝ]^2 V)
    (ψ : positiveHalfSpinors o ρ) :
    cliffordProjection o ρ' ω (positiveHalfSpinorsConjEquiv o ρ ρ' j hj ψ) =
      positiveHalfSpinorsConjEquiv o ρ ρ' j hj (cliffordProjection o ρ (-ω) ψ) := by
  simp only [cliffordProjection_eq_smul, smul_apply, add_apply, one_apply_eq_self, map_neg,
    neg_apply, cliffordRestriction_positiveHalfSpinorsConjEquiv, map_smulₛₗ, map_add, smul_neg,
    map_inv₀, map_ofNat]

end Clifford

end TauCeti.SeibergWitten
