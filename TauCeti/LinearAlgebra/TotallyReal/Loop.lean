/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Complex
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Complex.FixedLine
import scripts.DocRoles

set_option doc.verso true

/-!
# Loops of totally real subspaces

Let $`E` be a complex seminormed space. A _loop of maximal totally real subspaces_ of $`E`
({forward}`TauCeti.TotallyRealLoop`) is a family
$`\Lambda : [0, 1] \to \operatorname{Submodule}_{\mathbb{R}}(E)` with $`\Lambda 0 = \Lambda 1` of
the form $`\Lambda t = A t L_0`, where $`L_0` is maximal totally real and $`A` is a continuous path
of complex-linear automorphisms of $`E`. In finite-dimensional normed spaces, this is the usual
notion of a continuous loop in the totally real Grassmannian
$`\operatorname{GL}(n, \mathbb{C}) / \operatorname{GL}(n, \mathbb{R})`, since paths in that
homogeneous space lift to $`\operatorname{GL}(n, \mathbb{C})`. Such loops give boundary conditions
for Cauchy--Riemann operators.

## Main declarations

* {forward}`TauCeti.TotallyRealLoop`: loops of maximal totally real subspaces.
* {forward}`TauCeti.TotallyRealLoop.isMaximalTotallyReal`: every subspace of such a loop is maximal
  totally real.
* {forward}`TauCeti.TotallyRealLoop.const`: the constant loop at a maximal totally real subspace.
* {forward}`TauCeti.exists_frame_map`: composing a frame with a continuous family of automorphisms
  gives a frame of the image.
* {forward}`TauCeti.TotallyRealLoop.map`: the pointwise image $`t \mapsto B(t)(\Lambda(t))` under a
  loop $`B` of complex-linear automorphisms.
* {forward}`TauCeti.TotallyRealLoop.symm`: the loop $`t \mapsto \Lambda (1 - t)` traversed
  backwards.
* {forward}`TauCeti.TotallyRealLoop.rotation`: the half-turn $`t \mapsto e^{i\pi t} L_0`, which
  closes up since $`-L_0 = L_0`.
* {forward}`TauCeti.TotallyRealLoop.rotationZPow`: the $`k`-fold half-turn
  $`t \mapsto e^{i\pi k t} L_0` for an integer $`k`, which closes up since $`e^{i\pi k} = \pm 1`.
* {forward}`TauCeti.TotallyRealLoop.mem_rotationZPow_span_one_iff`: at the point $`e^{2\pi i t}` of
  the unit circle, the $`k`-fold half-turn of the real line $`\mathbb{R} \subseteq \mathbb{C}` is
  the line $`v = (e^{2\pi i t})^k \cdot \overline{v}`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix C.3 (loops of totally real subspaces as boundary
  conditions).
-/

public section

open Real
open scoped ComplexConjugate unitInterval

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- Composing a frame with a continuous family of complex-linear automorphisms gives a frame of the
image: if $`\Lambda x = A x L_0` for a continuous family $`A`, then
$`B(x)(\Lambda(x)) = (B(x) \circ A(x)) L_0`, and $`x \mapsto B x \circ A x` is again continuous. -/
theorem exists_frame_map {X : Type*} [TopologicalSpace X] {Λ : X → Submodule ℝ E}
    (hΛ : ∃ L₀ : Submodule ℝ E,
      IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ ∧
      ∃ A : X → E ≃L[ℂ] E, Continuous (fun x => (A x : E →L[ℂ] E)) ∧
        ∀ x, Λ x = L₀.map (((A x).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ))
    (B : X → E ≃L[ℂ] E) (hB : Continuous fun x => (B x : E →L[ℂ] E)) :
    ∃ L₀ : Submodule ℝ E,
      IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ ∧
      ∃ A : X → E ≃L[ℂ] E, Continuous (fun x => (A x : E →L[ℂ] E)) ∧
        ∀ x, (Λ x).map (((B x).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) =
          L₀.map (((A x).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) := by
  obtain ⟨L₀, hL₀, A, hA, hΛ⟩ := hΛ
  refine ⟨L₀, hL₀, fun x => (A x).trans (B x), ?_, fun x => ?_⟩
  · have h : (fun x => ((A x).trans (B x) : E →L[ℂ] E)) =
        fun x => (B x : E →L[ℂ] E) ∘L (A x : E →L[ℂ] E) := by
      funext x
      ext y
      simp
    rw [h]
    exact hB.clm_comp hA
  · rw [hΛ x, ← Submodule.map_comp]
    rfl

variable (E) in
/-- A *loop of maximal totally real subspaces* of a complex seminormed space {lean}`E`, parametrized
by the unit interval: a family $`\Lambda t` with $`\Lambda 0 = \Lambda 1` of the form
$`\Lambda t = A t L_0` for a maximal totally real subspace $`L_0` and a continuous path $`A` of
complex-linear automorphisms. -/
structure TotallyRealLoop where
  /-- The subspace at time $`t`. -/
  toFun : I → Submodule ℝ E
  /-- The loop is moved by a continuous frame of complex-linear automorphisms from a maximal
  totally real subspace. -/
  exists_frame : ∃ L₀ : Submodule ℝ E,
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ ∧
    ∃ A : I → E ≃L[ℂ] E, Continuous (fun t => (A t : E →L[ℂ] E)) ∧
      ∀ t, toFun t = L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)
  /-- The loop is closed. -/
  toFun_zero_eq_toFun_one : toFun 0 = toFun 1

namespace TotallyRealLoop

attribute [coe] toFun

instance : CoeFun (TotallyRealLoop E) fun _ => I → Submodule ℝ E := ⟨toFun⟩

@[ext]
theorem ext {Λ Λ' : TotallyRealLoop E} (h : ∀ t, Λ t = Λ' t) : Λ = Λ' := by
  cases Λ
  cases Λ'
  congr
  exact funext h

variable (Λ : TotallyRealLoop E)

/-- Every subspace of a loop of maximal totally real subspaces is maximal totally real. -/
theorem isMaximalTotallyReal (t : I) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (Λ t) := by
  obtain ⟨L₁, hL₁, A, -, hA⟩ := Λ.exists_frame
  rw [hA t]
  exact hL₁.map_linearEquiv (A t).toLinearEquiv

/-- The constant loop at a maximal totally real subspace. -/
noncomputable def const {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀) :
    TotallyRealLoop E where
  toFun _ := L₀
  exists_frame := ⟨L₀, hL₀, fun _ => ContinuousLinearEquiv.refl ℂ E, continuous_const,
    fun _ => (Submodule.map_id L₀).symm⟩
  toFun_zero_eq_toFun_one := rfl

@[simp]
theorem const_apply {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀) (t : I) :
    const hL₀ t = L₀ :=
  (rfl)

/-- The pointwise image $`t \mapsto B(t)(\Lambda(t))` of a loop of maximal totally real subspaces
under a loop {lean}`B` of complex-linear automorphisms. -/
noncomputable def map (B : I → E ≃L[ℂ] E) (hB : Continuous fun t => (B t : E →L[ℂ] E))
    (hB01 : B 0 = B 1) : TotallyRealLoop E where
  toFun t := (Λ t).map (((B t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)
  exists_frame := exists_frame_map Λ.exists_frame B hB
  toFun_zero_eq_toFun_one := by
    rw [Λ.toFun_zero_eq_toFun_one, hB01]

@[simp]
theorem map_apply (B : I → E ≃L[ℂ] E) (hB : Continuous fun t => (B t : E →L[ℂ] E))
    (hB01 : B 0 = B 1) (t : I) :
    Λ.map B hB hB01 t = (Λ t).map (((B t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) :=
  (rfl)

/-- The reverse $`t \mapsto \Lambda (1 - t)` of a loop of maximal totally real subspaces: the same
loop traversed backwards. -/
def symm : TotallyRealLoop E where
  toFun t := Λ (σ t)
  exists_frame := by
    obtain ⟨L₀, hL₀, A, hAc, hA⟩ := Λ.exists_frame
    exact ⟨L₀, hL₀, fun t => A (σ t), hAc.comp unitInterval.continuous_symm, fun t => hA (σ t)⟩
  toFun_zero_eq_toFun_one := by
    simp only [unitInterval.symm_zero, unitInterval.symm_one]
    exact Λ.toFun_zero_eq_toFun_one.symm

@[simp]
theorem symm_apply (t : I) : Λ.symm t = Λ (σ t) :=
  (rfl)

/-- Reversing a loop twice gives the loop back. -/
@[simp]
theorem symm_symm : Λ.symm.symm = Λ :=
  ext fun t => by simp

/-- The frame $`t \mapsto e^{iat} \cdot \operatorname{id}` of the rotations
{forward}`TauCeti.TotallyRealLoop.rotation` ($`a = \pi`) and
{forward}`TauCeti.TotallyRealLoop.rotationZPow` ($`a = \pi k`). -/
private noncomputable def rotationFrame (a : ℝ) (t : I) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 (Complex.exp ((a * t : ℝ) * Complex.I)) (Complex.exp_ne_zero _))

private theorem rotationFrame_toLinearEquiv (a : ℝ) (t : I) :
    (((rotationFrame (E := E) a t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) =
      (LinearMap.lsmul ℂ E (Complex.exp ((a * t : ℝ) * Complex.I))).restrictScalars ℝ := by
  ext x
  simp [rotationFrame]

private theorem continuous_rotationFrame (a : ℝ) :
    Continuous fun t => (rotationFrame (E := E) a t : E →L[ℂ] E) := by
  have h (t : I) : (rotationFrame (E := E) a t : E →L[ℂ] E) =
      Complex.exp ((a * t : ℝ) * Complex.I) • ContinuousLinearMap.id ℂ E := by
    ext x
    simp [rotationFrame]
  simp_rw [h]
  fun_prop

/-- The loop $`t \mapsto e^{i\pi t} L_0`, $`t \in [0, 1]`, turning a maximal totally real subspace
{lean}`L₀` through half a revolution; it closes up because $`-L_0 = L_0`. -/
noncomputable def rotation {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀) :
    TotallyRealLoop E where
  toFun t := L₀.map
    ((LinearMap.lsmul ℂ E (Complex.exp ((π * t : ℝ) * Complex.I))).restrictScalars ℝ)
  exists_frame := by
    exact ⟨L₀, hL₀, rotationFrame π, continuous_rotationFrame π,
      fun t => by rw [rotationFrame_toLinearEquiv]⟩
  toFun_zero_eq_toFun_one := by
    have h1 :
        (LinearMap.lsmul ℂ E (Complex.exp ((π * (1 : I) : ℝ) * Complex.I))).restrictScalars ℝ =
          -LinearMap.id := by
      ext x
      simp [Complex.exp_pi_mul_I]
    have h0 :
        (LinearMap.lsmul ℂ E (Complex.exp ((π * (0 : I) : ℝ) * Complex.I))).restrictScalars ℝ =
          LinearMap.id := by
      ext x
      simp
    rw [h0, h1, Submodule.map_neg]

@[simp]
theorem rotation_apply {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀) (t : I) :
    rotation hL₀ t =
      L₀.map ((LinearMap.lsmul ℂ E (Complex.exp ((π * t : ℝ) * Complex.I))).restrictScalars ℝ) :=
  (rfl)

/-- The loop $`t \mapsto e^{i\pi k t} L_0`, $`t \in [0, 1]`, turning a maximal totally real subspace
{lean}`L₀` through {lean}`k` half revolutions, for an integer {lean}`k`; it closes up because
$`e^{i\pi k} = \pm 1` and $`-L_0 = L_0`. For $`k = 1` it is the half-turn
{name}`TauCeti.TotallyRealLoop.rotation` ({forward}`TauCeti.TotallyRealLoop.rotationZPow_one`). On
the unit circle $`\theta = 2\pi t`, this is the loop $`\theta \mapsto e^{ik\theta/2} L_0`. -/
noncomputable def rotationZPow {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀) (k : ℤ) :
    TotallyRealLoop E where
  toFun t := L₀.map
    ((LinearMap.lsmul ℂ E (Complex.exp ((π * k * t : ℝ) * Complex.I))).restrictScalars ℝ)
  exists_frame :=
    ⟨L₀, hL₀, rotationFrame (π * k), continuous_rotationFrame (π * k),
      fun t => by rw [rotationFrame_toLinearEquiv]⟩
  toFun_zero_eq_toFun_one := by
    have h0 :
        (LinearMap.lsmul ℂ E (Complex.exp ((π * k * (0 : I) : ℝ) * Complex.I))).restrictScalars ℝ =
          LinearMap.id := by
      ext x
      simp
    -- `e^{iπk} = (-1) ^ k` acts as `±1`.
    have hk : Complex.exp ((π * k * (1 : I) : ℝ) * Complex.I) = (-1) ^ k := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]
      push_cast
      ring_nf
    rw [h0, hk, Submodule.map_id]
    rcases Int.even_or_odd k with he | ho
    · rw [he.neg_one_zpow]
      have : (LinearMap.lsmul ℂ E (1 : ℂ)).restrictScalars ℝ = LinearMap.id := by
        ext x
        simp
      rw [this, Submodule.map_id]
    · rw [ho.neg_one_zpow]
      have : (LinearMap.lsmul ℂ E (-1 : ℂ)).restrictScalars ℝ = -LinearMap.id := by
        ext x
        simp
      rw [this, Submodule.map_neg, Submodule.map_id]

@[simp]
theorem rotationZPow_apply {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀) (k : ℤ)
    (t : I) :
    rotationZPow hL₀ k t = L₀.map
      ((LinearMap.lsmul ℂ E (Complex.exp ((π * k * t : ℝ) * Complex.I))).restrictScalars ℝ) :=
  (rfl)

/-- At the point $`e^{2\pi i t}` of the unit circle, the {lean}`k`-fold half-turn of the real line
is the line $`\{v \mid v = (e^{2\pi i t})^k \cdot \overline{v}\}` of the rotating-line boundary
condition. -/
theorem mem_rotationZPow_span_one_iff (k : ℤ) (t : I) {v : ℂ} :
    v ∈ rotationZPow isMaximalTotallyReal_span_one k t ↔
      v = Complex.exp (2 * π * t * Complex.I) ^ k * conj v := by
  set r := Complex.exp ((π * k * t : ℝ) * Complex.I)
  have hrr : r * r = Complex.exp (2 * π * t * Complex.I) ^ k := by
    rw [← Complex.exp_add, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    ring
  rw [← hrr, eq_mul_mul_conj_iff_exists_mul_ofReal (Complex.norm_exp_ofReal_mul_I _),
    rotationZPow_apply, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨a, by simp [mul_comm]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a : ℂ), Submodule.mem_span_singleton.2 ⟨a, by simp⟩, by simp [mul_comm]⟩

/-- The single half-turn is the half-turn {name}`TauCeti.TotallyRealLoop.rotation`. -/
@[simp]
theorem rotationZPow_one {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀) :
    rotationZPow hL₀ 1 = rotation hL₀ :=
  ext fun t => by simp

/-- Zero half-turns give the constant loop. -/
@[simp]
theorem rotationZPow_zero {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀) :
    rotationZPow hL₀ 0 = const hL₀ :=
  ext fun t => by
    have : (LinearMap.lsmul ℂ E (1 : ℂ)).restrictScalars ℝ = LinearMap.id := by
      ext x
      simp
    simp [this]

end TotallyRealLoop

end TauCeti
