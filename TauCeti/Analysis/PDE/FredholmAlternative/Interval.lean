/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FredholmAlternative
public import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fredholm alternative for $`-u'' - \kappa u` on an interval

On a bounded interval $`(a, b)` consider the Dirichlet problem for the operator $`-u'' - \kappa u`
with a constant $`\kappa \in \mathbb{R}`,

$`-u'' - \kappa u = f` in $`(a, b)`, $`u(a) = u(b) = 0`,

whose weak form is $`\int u' v' - \kappa \int u v = \mathcal{l}(v)` for every $`v \in H^1_0(a, b)`.
For $`\kappa > 0` the energy form need not be coercive, and the problem is governed by the Fredholm
alternative ({name}`TauCeti.PDE.UniformlyEllipticOn.exists_forall_energyFormH1_eq_iff`). On an
interval everything in it is explicit, because the Dirichlet spectrum of $`-\Delta` is the set of
numbers $`\kappa_k = (k \pi / (b - a))^2`, $`k \ge 1`, with eigenfunctions the sine modes
$`s_k(x) = \sin (k \pi (x - a) / (b - a))`
({name}`TauCeti.PDE.isDirichletEigenvalue_laplacian_intervalDomain_iff`).

* *Away from resonance*, when $`\kappa` is none of the $`\kappa_k`, the problem has exactly one weak
  solution for every $`\mathcal{l} \in H^{-1}(a, b)`, and at an eigenvalue uniqueness fails
  ({forward}`TauCeti.PDE.forall_existsUnique_forall_energyFormH1_eq_iff_intervalDomain`). This holds
  although the form is not coercive once $`\kappa \ge \kappa_1`
  ({forward}`TauCeti.PDE.not_isCoercive_energyFormH1L0_intervalDomain_of_le`).
* *At resonance*, $`\kappa = \kappa_k`, the homogeneous problem has the one-dimensional solution
  space spanned by $`s_k`
  ({forward}`TauCeti.PDE.forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain`). The
  form is symmetric, so this is also the adjoint kernel, and the problem with forcing
  $`f \in L^2(a, b)` is solvable exactly when $`\int f s_k = 0`
  ({forward}`TauCeti.PDE.exists_isWeakSolutionDirichlet_iff_setIntegral_mul_sin_eq_zero_intervalDomain`).
* *Forcing by another mode* $`f = s_m`, $`m \ne k`, at resonance $`\kappa = \kappa_k`: the problem
  is solvable ({forward}`TauCeti.PDE.exists_isWeakSolutionDirichlet_intervalDomain_of_ae_eq_sin`),
  and its weak solutions are exactly $`s_m / (\kappa_m - \kappa_k) + t s_k`, $`t \in \mathbb{R}`
  ({forward}`TauCeti.PDE.isWeakSolutionDirichlet_iff_exists_value_ae_eq_intervalDomain_of_ae_eq_sin`).

The interval $`(0, \pi)` with $`\kappa = 1` gives the standard examples: $`-u'' - u = 1` has no weak
solution, since $`\int_0^{\pi} \sin x dx = 2`
({forward}`TauCeti.PDE.not_exists_isWeakSolutionDirichlet_neg_one_intervalDomain_zero_pi_of_ae_eq_one`),
while the weak solutions of $`-u'' - u = \sin 2x` are exactly the functions
$`\sin(2x) / 3 + t \sin x`
({forward}`TauCeti.PDE.isWeakSolutionDirichlet_neg_one_iff_intervalDomain_zero_pi_of_ae_eq_sin_two_mul`).
With $`\kappa = 2`, which is not a square of an integer, the problem $`-u'' - 2u = \mathcal{l}` is
uniquely solvable for every $`\mathcal{l}`
({forward}`TauCeti.PDE.existsUnique_forall_energyFormH1_neg_two_eq_intervalDomain_zero_pi`),
although its form is not coercive. Gårding's inequality
$`(1/2) \|u\|^2_{H^1} \le \int |u'|^2 - 2 \int u^2 + \beta \|u\|^2_{L^2}` holds on $`H^1_0(0, \pi)`
exactly for $`\beta \ge 2`
({forward}`TauCeti.PDE.isLeast_half_mul_norm_sq_le_energyFormH1_add_intervalDomain_zero_pi`), with
equality at $`\beta = 2` on $`\sin x`, whose energy is $`\pi/2 - \pi = -\pi/2`
({forward}`TauCeti.PDE.energyFormH1_neg_two_self_eq_of_value_ae_eq_sin`). So a shift is needed, and
the shift $`5/2` of the general Gårding inequality is not optimal.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 6.2.3.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.6.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Bornology MeasureTheory Set TopologicalSpace
open scoped Real InnerProductSpace

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {a b : ℝ}

/-- The principal coefficient $`1` of $`-u''` is symmetric. -/
private theorem ae_isSymm_one :
    ∀ᵐ x ∂volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))),
      ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x).IsSymm :=
  ae_of_all _ fun _ ↦ Matrix.isSymm_one

/-- The sine modes are weak Dirichlet eigenfunctions
({name}`TauCeti.PDE.exists_value_ae_eq_sin_and_energyFormH1_eq`). Restating this here fixes the
instances of {name}`W1p0` to those of this file once, so that rewriting with the eigenfunction
identity does not compare two instance paths. -/
private theorem exists_value_ae_eq_sin (hab : a < b) (k : ℕ) :
    ∃ s : W1p0 volume (intervalDomain a b) 2,
      W1p.value (s : W1p volume (intervalDomain a b) 2)
          =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        (fun x ↦ Real.sin (k * π * (x 0 - a) / (b - a))) ∧
      ∀ v : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (s : W1p volume (intervalDomain a b) 2)
            (v : W1p volume (intervalDomain a b) 2) =
          (k * π / (b - a)) ^ 2 * ⟪W1p.value (s : W1p volume (intervalDomain a b) 2),
            W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ :=
  exists_value_ae_eq_sin_and_energyFormH1_eq hab k

/-- Being a weak solution of $`-u'' + c u = f`, with the {name}`W1p0` instances of this file (see
{name}`TauCeti.PDE.isWeakSolutionDirichlet_iff_inner`). -/
private theorem isWeakSolutionDirichlet_one_zero_const_iff (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))))
    (u : W1p0 volume (intervalDomain a b) 2) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ c) f u ↔
      ∀ v : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ c) (u : W1p volume (intervalDomain a b) 2)
            (v : W1p volume (intervalDomain a b) 2) =
          ⟪f, W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ :=
  isWeakSolutionDirichlet_iff_inner f u

/-- An eigenfunction {lean}`u` for the {lean}`k`-th eigenvalue with
$`\langle u, s_k \rangle = t \langle s_k, s_k \rangle` is $`t s_k`: their difference is orthogonal
to every sine mode. -/
private theorem value_eq_smul_of_inner_eq (hab : a < b) {k : ℕ}
    {u s : W1p0 volume (intervalDomain a b) 2}
    (hs : W1p.value (s : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sin (k * π * (x 0 - a) / (b - a)))
    (hseq : ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (s : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) =
        (k * π / (b - a)) ^ 2 * ⟪W1p.value (s : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ)
    (hu : ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) =
        (k * π / (b - a)) ^ 2 * ⟪W1p.value (u : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ)
    {t : ℝ} (ht : ⟪W1p.value (u : W1p volume (intervalDomain a b) 2),
        W1p.value (s : W1p volume (intervalDomain a b) 2)⟫_ℝ =
      t * ⟪W1p.value (s : W1p volume (intervalDomain a b) 2),
        W1p.value (s : W1p volume (intervalDomain a b) 2)⟫_ℝ) :
    W1p.value (u : W1p volume (intervalDomain a b) 2) =
      t • W1p.value (s : W1p volume (intervalDomain a b) 2) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_setIntegral_mul_sin_eq_zero _ fun j _ ↦ ?_
  obtain ⟨sj, hsj, hsjeq⟩ := exists_value_ae_eq_sin hab j
  rw [setIntegral_mul_sin_eq_inner _ hsj, inner_sub_left, real_inner_smul_left]
  by_cases hjk : j = k
  · subst hjk
    rw [show W1p.value (sj : W1p volume (intervalDomain a b) 2) =
      W1p.value (s : W1p volume (intervalDomain a b) 2) from Lp.ext (hsj.trans hs.symm), ht,
      sub_self]
  · have hne := (sq_natCast_mul_pi_div_ne hab hjk).symm
    rw [inner_value_eq_zero_of_energyFormH1_eq_of_ne ae_isSymm_one hne hu hsjeq,
      inner_value_eq_zero_of_energyFormH1_eq_of_ne ae_isSymm_one hne hseq hsjeq, mul_zero,
      sub_zero]

/-- A multiple $`t s_k` of the {lean}`k`-th sine mode solves the homogeneous eigenvalue equation. -/
private theorem energyFormH1_eq_of_value_ae_eq_mul_sin {k : ℕ}
    {u s : W1p0 volume (intervalDomain a b) 2}
    (hs : W1p.value (s : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sin (k * π * (x 0 - a) / (b - a)))
    (hseq : ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (s : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) =
        (k * π / (b - a)) ^ 2 * ⟪W1p.value (s : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ)
    {t : ℝ} (ht : W1p.value (u : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ t * Real.sin (k * π * (x 0 - a) / (b - a)))
    (v : W1p0 volume (intervalDomain a b) 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) =
      (k * π / (b - a)) ^ 2 * ⟪W1p.value (u : W1p volume (intervalDomain a b) 2),
        W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := by
  have hus : (u : W1p volume (intervalDomain a b) 2) =
      t • (s : W1p volume (intervalDomain a b) 2) :=
    W1p.ext_value <| Lp.ext <| by
      filter_upwards [ht, W1p.value_smul_ae t (s : W1p volume (intervalDomain a b) 2), hs]
        with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  rw [hus, energyFormH1_smul_left, hseq v, map_smul, real_inner_smul_left]
  ring

/-- The equation $`\langle U, S \rangle = t \langle S, S \rangle` has a solution $`t`: if
{lean}`⟪S, S⟫_ℝ = 0`, then $`S = 0`. -/
private theorem exists_inner_eq_mul_inner_self
    (U S : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :
    ∃ t : ℝ, ⟪U, S⟫_ℝ = t * ⟪S, S⟫_ℝ := by
  by_cases h0 : ⟪S, S⟫_ℝ = 0
  · refine ⟨0, ?_⟩
    rw [zero_mul, (inner_self_eq_zero (𝕜 := ℝ)).1 h0, inner_zero_right]
  · exact ⟨_, (div_mul_cancel₀ _ h0).symm⟩

/-- *The kernel at resonance.* At the Dirichlet eigenvalue $`\kappa = (k \pi / (b - a))^2`, the weak
solutions $`u \in H^1_0(a, b)` of the homogeneous problem $`-u'' - \kappa u = 0` are exactly the
multiples of the sine mode $`x \mapsto \sin (k \pi (x - a) / (b - a))`. For $`k = 0` the sine mode
vanishes and the statement says that $`-u'' = 0` has only the trivial solution. -/
theorem forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain (hab : a < b) (k : ℕ)
    (u : W1p0 volume (intervalDomain a b) 2) :
    (∀ v : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -(k * π / (b - a)) ^ 2)
          (u : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) = 0) ↔
      ∃ t : ℝ, W1p.value (u : W1p volume (intervalDomain a b) 2)
        =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ t * Real.sin (k * π * (x 0 - a) / (b - a)) := by
  obtain ⟨s, hs, hseq⟩ := exists_value_ae_eq_sin hab k
  simp only [energyFormH1_one_zero_const, neg_mul, ← sub_eq_add_neg, sub_eq_zero]
  refine ⟨fun hu ↦ ?_, fun ⟨t, ht⟩ ↦ energyFormH1_eq_of_value_ae_eq_mul_sin hs hseq ht⟩
  obtain ⟨t, ht⟩ := exists_inner_eq_mul_inner_self
    (W1p.value (u : W1p volume (intervalDomain a b) 2))
    (W1p.value (s : W1p volume (intervalDomain a b) 2))
  refine ⟨t, ?_⟩
  rw [value_eq_smul_of_inner_eq hab hs hseq hu ht]
  filter_upwards [Lp.coeFn_smul t (W1p.value (s : W1p volume (intervalDomain a b) 2)), hs]
    with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- The compatibility condition for $`-u'' + c u` with a constant {lean}`c` and $`L^2` forcing, from
the Fredholm alternative for uniformly elliptic operators; the form is symmetric, so the adjoint
kernel is the kernel. -/
private theorem exists_isWeakSolutionDirichlet_one_zero_const_iff (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :
    (∃ u : W1p0 volume (intervalDomain a b) 2,
        IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ c) f u) ↔
      ∀ w : W1p0 volume (intervalDomain a b) 2,
        (∀ v : W1p0 volume (intervalDomain a b) 2,
          energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ c) (w : W1p volume (intervalDomain a b) 2)
            (v : W1p volume (intervalDomain a b) 2) = 0) →
        ∫ x in intervalDomain a b, f x * W1p.value (w : W1p volume (intervalDomain a b) 2) x =
          0 := by
  have h := (uniformlyEllipticOn_const_one_one (n := Fin 1)
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))).exists_forall_energyFormH1_eq_iff
      (b := 0) (c := fun _ ↦ c) aestronglyMeasurable_const aestronglyMeasurable_const
      aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) (gamma := ‖c‖)
      (fun _ _ ↦ le_rfl) isBounded_intervalDomain (dirichletForcing f)
  simp only [dirichletForcing_apply_eq_setIntegral,
    energyFormH1_comm_of_isSymm_ae ae_isSymm_one _
      (_ : W1p volume (intervalDomain a b) 2)] at h
  simpa only [isWeakSolutionDirichlet_iff] using h

/-- Unique solvability for $`-u'' + c u` with a constant {lean}`c` when the homogeneous problem has
only the trivial solution. -/
private theorem existsUnique_forall_energyFormH1_one_zero_const_eq (c : ℝ)
    (hker : ∀ u : W1p0 volume (intervalDomain a b) 2,
      (∀ v : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ c) (u : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) = 0) → u = 0)
    (ℓ : StrongDual ℝ (W1p0 volume (intervalDomain a b) 2)) :
    ∃! u : W1p0 volume (intervalDomain a b) 2, ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ c) (u : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = ℓ v :=
  (uniformlyEllipticOn_const_one_one (n := Fin 1)
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))).existsUnique_forall_energyFormH1_eq
      (b := 0) (c := fun _ ↦ c) aestronglyMeasurable_const aestronglyMeasurable_const
      aestronglyMeasurable_const (beta := 0) (fun _ _ ↦ by simp) (gamma := ‖c‖)
      (fun _ _ ↦ le_rfl) isBounded_intervalDomain hker ℓ

/-- Integrating against an element $`t s_k` of the resonant kernel is {lean}`t` times integrating
against the sine mode. -/
private theorem setIntegral_mul_value_eq_mul_setIntegral {k : ℕ}
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))))
    {w : W1p0 volume (intervalDomain a b) 2} {t : ℝ}
    (ht : W1p.value (w : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ t * Real.sin (k * π * (x 0 - a) / (b - a))) :
    ∫ x in intervalDomain a b, f x * W1p.value (w : W1p volume (intervalDomain a b) 2) x =
      t * ∫ x in intervalDomain a b, f x * Real.sin (k * π * (x 0 - a) / (b - a)) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [hx]
  ring

/-- *The Fredholm compatibility condition at resonance.* At the Dirichlet eigenvalue
$`\kappa = (k \pi / (b - a))^2`, the problem $`-u'' - \kappa u = f` in $`(a, b)`,
$`u(a) = u(b) = 0`, with $`f \in L^2(a, b)` has a weak solution exactly when {lean}`f` is orthogonal
to the sine mode $`x \mapsto \sin (k \pi (x - a) / (b - a))`, which spans the adjoint kernel. -/
theorem exists_isWeakSolutionDirichlet_iff_setIntegral_mul_sin_eq_zero_intervalDomain (hab : a < b)
    (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :
    (∃ u : W1p0 volume (intervalDomain a b) 2,
        IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ -(k * π / (b - a)) ^ 2) f u) ↔
      ∫ x in intervalDomain a b, f x * Real.sin (k * π * (x 0 - a) / (b - a)) = 0 := by
  rw [exists_isWeakSolutionDirichlet_one_zero_const_iff]
  obtain ⟨s, hs, -⟩ := exists_value_ae_eq_sin hab k
  have hs1 : W1p.value (s : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ 1 * Real.sin (k * π * (x 0 - a) / (b - a)) := by
    filter_upwards [hs] with x hx
    rw [hx, one_mul]
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · have h1 :=
      h s ((forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain hab k s).2 ⟨1, hs1⟩)
    rwa [setIntegral_mul_value_eq_mul_setIntegral f hs1, one_mul] at h1
  · obtain ⟨t, ht⟩ :=
      (forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain hab k w).1 hw
    rw [setIntegral_mul_value_eq_mul_setIntegral f ht, h, mul_zero]

/-- The {lean}`k`-th Dirichlet eigenfunction of $`-\Delta` on $`(a, b)`. Restating
{name}`TauCeti.PDE.isDirichletEigenvalue_laplacian_intervalDomain` here fixes the instances of
{name}`W1p0` to those of this file once, so that rewriting with the eigenfunction identity does not
compare two instance paths. -/
private theorem exists_ne_zero_energyFormH1_eq (hab : a < b) {k : ℕ} (hk : 0 < k) :
    ∃ s : W1p0 volume (intervalDomain a b) 2, s ≠ 0 ∧ ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (s : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) =
        (k * π / (b - a)) ^ 2 * ⟪W1p.value (s : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ :=
  (isDirichletEigenvalue_iff _).1 (isDirichletEigenvalue_laplacian_intervalDomain hab hk)

/-- At a Dirichlet eigenvalue, the homogeneous problem has a nonzero solution. -/
private theorem exists_ne_zero_forall_energyFormH1_eq_zero (hab : a < b) {k : ℕ} (hk : 0 < k) :
    ∃ s : W1p0 volume (intervalDomain a b) 2, s ≠ 0 ∧ ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -(k * π / (b - a)) ^ 2)
        (s : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) = 0 := by
  obtain ⟨s, hs0, hs⟩ := exists_ne_zero_energyFormH1_eq hab hk
  exact ⟨s, hs0, fun v ↦ by rw [energyFormH1_one_zero_const, hs v, neg_mul, add_neg_cancel]⟩

/-- At an eigenvalue, both $`0` and an eigenfunction solve the homogeneous problem. -/
private theorem not_forall_existsUnique_forall_energyFormH1_eq (hab : a < b) {k : ℕ}
    (hk : 0 < k) :
    ¬∀ ℓ : StrongDual ℝ (W1p0 volume (intervalDomain a b) 2),
      ∃! u : W1p0 volume (intervalDomain a b) 2, ∀ v : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -(k * π / (b - a)) ^ 2)
          (u : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) =
            ℓ v := by
  intro h
  obtain ⟨s, hs0, hs⟩ := exists_ne_zero_forall_energyFormH1_eq_zero hab hk
  obtain ⟨u, -, huniq⟩ := h 0
  refine hs0 ((huniq s fun v ↦ ?_).trans (huniq 0 fun v ↦ ?_).symm)
  · rw [hs v, zero_apply]
  · exact energyFormH1_zero_left _ _ _ _

/-- A nonzero solution of the homogeneous problem for $`-u'' - \kappa u` makes {lean}`κ` a Dirichlet
eigenvalue of $`-\Delta`. -/
private theorem isDirichletEigenvalue_of_ne_zero (κ : ℝ) {u : W1p0 volume (intervalDomain a b) 2}
    (hu0 : u ≠ 0)
    (hu : ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -κ) (u : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = 0) :
    IsDirichletEigenvalue volume (intervalDomain a b) (fun _ ↦ 1) 0 0 κ := by
  have h : ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) =
        κ * ⟪W1p.value (u : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := fun v ↦ by
    have h := hu v
    rwa [energyFormH1_one_zero_const, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact (isDirichletEigenvalue_iff κ).2 ⟨u, hu0, h⟩

/-- *The Fredholm alternative for $`-u'' - \kappa u` on an interval.* The Dirichlet problem
$`-u'' - \kappa u = \mathcal{l}` in $`(a, b)`, $`u(a) = u(b) = 0`, has exactly one weak solution
$`u \in H^1_0(a, b)` for every $`\mathcal{l} \in H^{-1}(a, b)` if and only if {lean}`κ` is not a
Dirichlet eigenvalue $`(k \pi / (b - a))^2`, $`k \ge 1`. -/
theorem forall_existsUnique_forall_energyFormH1_eq_iff_intervalDomain (hab : a < b) (κ : ℝ) :
    (∀ ℓ : StrongDual ℝ (W1p0 volume (intervalDomain a b) 2),
      ∃! u : W1p0 volume (intervalDomain a b) 2, ∀ v : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -κ) (u : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) = ℓ v) ↔
      ∀ k : ℕ, 0 < k → κ ≠ (k * π / (b - a)) ^ 2 := by
  refine ⟨?_, fun h ↦ existsUnique_forall_energyFormH1_one_zero_const_eq _ fun u hu ↦ ?_⟩
  · rintro h k hk rfl
    exact not_forall_existsUnique_forall_energyFormH1_eq hab hk h
  by_contra hu0
  obtain ⟨k, hk, hκ⟩ := (isDirichletEigenvalue_laplacian_intervalDomain_iff hab).1
    (isDirichletEigenvalue_of_ne_zero κ hu0 hu)
  exact h k hk hκ

/-- *The form of $`-u'' - \kappa u` is not coercive from the first eigenvalue on.* If
$`\kappa \ge (\pi / (b - a))^2`, the first Dirichlet eigenvalue of $`-\Delta` on $`(a, b)`, the
energy form of $`-u'' - \kappa u` is not coercive on $`H^1_0(a, b)`: it is nonpositive on the first
sine mode. So Lax–Milgram does not apply, and away from the eigenvalues unique solvability comes
from the Fredholm alternative instead
({name}`TauCeti.PDE.forall_existsUnique_forall_energyFormH1_eq_iff_intervalDomain`). -/
theorem not_isCoercive_energyFormH1L0_intervalDomain_of_le (hab : a < b) {κ : ℝ}
    (hκ : (π / (b - a)) ^ 2 ≤ κ)
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
      ((fun _ ↦ -κ : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :
    ¬IsCoercive (energyFormH1L0 hcoeff) := by
  intro hcoercive
  -- The first sine mode is an eigenfunction of the form, with eigenvalue `(π / (b - a))² - κ`.
  obtain ⟨s, hs0, hs⟩ := exists_ne_zero_energyFormH1_eq hab one_pos
  have heig : IsDirichletEigenvalue volume (intervalDomain a b) (fun _ ↦ 1) 0 (fun _ ↦ -κ)
      ((π / (b - a)) ^ 2 - κ) :=
    (isDirichletEigenvalue_iff _).2 ⟨s, hs0, fun v ↦ by
      rw [energyFormH1_one_zero_const, hs v, Nat.cast_one, one_mul, sub_mul, neg_mul,
        ← sub_eq_add_neg]⟩
  linarith [pos_of_isDirichletEigenvalue hcoeff hcoercive heig]

/-! ### Resonant forcing by another sine mode -/

/-- Two representatives of the same function pair the same way with the values of $`H^1_0(a, b)`. -/
private theorem inner_eq_inner_value_of_ae_eq
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))))
    {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : f =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))] g)
    {s : W1p0 volume (intervalDomain a b) 2}
    (hs : W1p.value (s : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))] g)
    (v : W1p0 volume (intervalDomain a b) 2) :
    ⟪f, W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ =
      ⟪W1p.value (s : W1p volume (intervalDomain a b) 2),
        W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := by
  rw [← dirichletForcing_apply, dirichletForcing_apply_eq_setIntegral,
    W1p.inner_value_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [hf, hs] with x h1 h2
  rw [h1, h2]

/-- If {lean}`u₀` solves $`-u'' - \kappa u = \mathcal{l}`, then {lean}`u` solves it exactly when
$`u - u_0` solves the homogeneous problem. -/
private theorem forall_energyFormH1_eq_iff_forall_sub_eq_zero (κ : ℝ)
    {ℓ : W1p0 volume (intervalDomain a b) 2 → ℝ} {u₀ : W1p0 volume (intervalDomain a b) 2}
    (hu₀ : ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -κ) (u₀ : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = ℓ v)
    (u : W1p0 volume (intervalDomain a b) 2) :
    (∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -κ) (u : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = ℓ v) ↔
      ∀ v : W1p0 volume (intervalDomain a b) 2,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -κ) ((u - u₀ : W1p0 volume (intervalDomain a b) 2) :
          W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) = 0 := by
  refine forall_congr' fun v ↦ ?_
  rw [← hu₀ v, Submodule.coe_sub]
  simp only [energyFormH1_one_zero_const, energyFormH1_sub_left
    (memLp_energyIntegrand_const_zero_zero (1 : Matrix (Fin 1) (Fin 1) ℝ)), map_sub,
    inner_sub_left]
  constructor <;> intro h <;> linarith

/-- $`s_m / (\kappa_m - \kappa_k)` is a weak solution of $`-u'' - \kappa_k u = s_m`. -/
private theorem isWeakSolutionDirichlet_of_coe_eq (hab : a < b) {k m : ℕ} (hmk : m ≠ k)
    {u sm : W1p0 volume (intervalDomain a b) 2}
    (hsmeq : ∀ v : W1p0 volume (intervalDomain a b) 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (sm : W1p volume (intervalDomain a b) 2)
          (v : W1p volume (intervalDomain a b) 2) =
        (m * π / (b - a)) ^ 2 * ⟪W1p.value (sm : W1p volume (intervalDomain a b) 2),
          W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ)
    (hus : (u : W1p volume (intervalDomain a b) 2) =
      ((m * π / (b - a)) ^ 2 - (k * π / (b - a)) ^ 2)⁻¹ • (sm : W1p volume (intervalDomain a b) 2))
    (v : W1p0 volume (intervalDomain a b) 2) :
    energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -(k * π / (b - a)) ^ 2)
        (u : W1p volume (intervalDomain a b) 2) (v : W1p volume (intervalDomain a b) 2) =
      ⟪W1p.value (sm : W1p volume (intervalDomain a b) 2),
        W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ := by
  simp only [hus, energyFormH1_smul_left, energyFormH1_one_zero_const, hsmeq v]
  linear_combination ⟪W1p.value (sm : W1p volume (intervalDomain a b) 2),
      W1p.value (v : W1p volume (intervalDomain a b) 2)⟫_ℝ *
    inv_mul_cancel₀ (sub_ne_zero.2 (sq_natCast_mul_pi_div_ne hab hmk))

/-- The value of {lean}`u - c • s` is a.e. the value of {lean}`u` minus {lean}`c` times a
representative of {lean}`s`. -/
private theorem value_sub_smul_ae_eq (u s : W1p0 volume (intervalDomain a b) 2) (c : ℝ)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : W1p.value (s : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))] g) :
    W1p.value ((u - c • s : W1p0 volume (intervalDomain a b) 2) :
        W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ W1p.value (u : W1p volume (intervalDomain a b) 2) x - c * g x := by
  rw [Submodule.coe_sub, Submodule.coe_smul]
  filter_upwards [W1p.value_sub_ae (u : W1p volume (intervalDomain a b) 2)
      (c • (s : W1p volume (intervalDomain a b) 2)),
    W1p.value_smul_ae c (s : W1p volume (intervalDomain a b) 2), hs] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul]

/-- *The resonant problem with forcing by another sine mode.* At the Dirichlet eigenvalue
$`\kappa_k = (k \pi / (b - a))^2` of $`(a, b)`, let {lean}`f` be the sine mode
$`s_m(x) = \sin (m \pi (x - a) / (b - a))` with $`m \ne k`. The weak solutions of
$`-u'' - \kappa_k u = f` with $`u(a) = u(b) = 0` are exactly the functions
$`s_m / (\kappa_m - \kappa_k) + t s_k`, $`t \in \mathbb{R}`: the solution is unique only modulo the
kernel $`\operatorname{span}(s_k)`. Such solutions exist
({forward}`TauCeti.PDE.exists_isWeakSolutionDirichlet_intervalDomain_of_ae_eq_sin`). -/
theorem isWeakSolutionDirichlet_iff_exists_value_ae_eq_intervalDomain_of_ae_eq_sin (hab : a < b)
    {k m : ℕ} (hmk : m ≠ k)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))))
    (hf : f =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sin (m * π * (x 0 - a) / (b - a)))
    (u : W1p0 volume (intervalDomain a b) 2) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ -(k * π / (b - a)) ^ 2) f u ↔
      ∃ t : ℝ, W1p.value (u : W1p volume (intervalDomain a b) 2)
        =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ Real.sin (m * π * (x 0 - a) / (b - a)) /
              ((m * π / (b - a)) ^ 2 - (k * π / (b - a)) ^ 2) +
            t * Real.sin (k * π * (x 0 - a) / (b - a)) := by
  obtain ⟨sm, hsm, hsmeq⟩ := exists_value_ae_eq_sin hab m
  rw [isWeakSolutionDirichlet_one_zero_const_iff]
  simp only [inner_eq_inner_value_of_ae_eq f hf hsm]
  rw [forall_energyFormH1_eq_iff_forall_sub_eq_zero _
      (isWeakSolutionDirichlet_of_coe_eq hab hmk hsmeq (u := ((m * π / (b - a)) ^ 2 -
        (k * π / (b - a)) ^ 2)⁻¹ • sm) (Submodule.coe_smul _ _)),
    forall_energyFormH1_eq_zero_iff_exists_value_ae_eq_intervalDomain hab k]
  have h0 := value_sub_smul_ae_eq u sm (((m * π / (b - a)) ^ 2 - (k * π / (b - a)) ^ 2)⁻¹) hsm
  refine exists_congr fun t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, h0] with x h1 h2
    linear_combination h1 - h2
  · filter_upwards [h, h0] with x h1 h2
    linear_combination h1 + h2

/-- At the Dirichlet eigenvalue $`\kappa_k`, the problem $`-u'' - \kappa_k u = s_m` with a sine mode
$`s_m`, $`m \ne k`, has a weak solution, since $`s_m` is orthogonal to the kernel
$`\operatorname{span}(s_k)`. -/
theorem exists_isWeakSolutionDirichlet_intervalDomain_of_ae_eq_sin (hab : a < b) {k m : ℕ}
    (hmk : m ≠ k)
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))))
    (hf : f =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sin (m * π * (x 0 - a) / (b - a))) :
    ∃ u : W1p0 volume (intervalDomain a b) 2,
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ -(k * π / (b - a)) ^ 2) f u := by
  obtain ⟨sk, hsk, hskeq⟩ := exists_value_ae_eq_sin hab k
  obtain ⟨sm, hsm, hsmeq⟩ := exists_value_ae_eq_sin hab m
  rw [exists_isWeakSolutionDirichlet_iff_setIntegral_mul_sin_eq_zero_intervalDomain hab,
    setIntegral_mul_sin_eq_inner _ hsk, show f = W1p.value (sm : W1p volume (intervalDomain a b) 2)
      from Lp.ext (hf.trans hsm.symm)]
  exact inner_value_eq_zero_of_energyFormH1_eq_of_ne ae_isSymm_one
    (sq_natCast_mul_pi_div_ne hab hmk) hsmeq hskeq

/-! ### The examples on $`(0, \pi)` -/

/-- The first sine mode of $`(0, \pi)` is $`\sin x`. -/
theorem sin_one_mul_pi_div (x : ℝ) :
    Real.sin (((1 : ℕ) : ℝ) * π * (x - 0) / (π - 0)) = Real.sin x := by
  congr 1
  push_cast
  field_simp
  ring

/-- The first Dirichlet eigenvalue of $`(0, \pi)` is $`1`. -/
theorem sq_one_mul_pi_div : (((1 : ℕ) : ℝ) * π / (π - 0)) ^ 2 = 1 := by
  push_cast
  field_simp
  ring

/-- *$`-u'' - u = 1` has no weak solution on $`(0, \pi)`.* The constant forcing $`1` is not
orthogonal to the kernel $`\operatorname{span}(\sin x)`, since $`\int_0^{\pi} \sin x dx = 2`. -/
theorem not_exists_isWeakSolutionDirichlet_neg_one_intervalDomain_zero_pi_of_ae_eq_one
    (f : Lp ℝ 2 (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))))
    (hf : f =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
      fun _ ↦ 1) :
    ¬∃ u : W1p0 volume (intervalDomain 0 π) 2,
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ -1) f u := by
  have h :=
    exists_isWeakSolutionDirichlet_iff_setIntegral_mul_sin_eq_zero_intervalDomain Real.pi_pos 1 f
  simp only [sq_one_mul_pi_div, sin_one_mul_pi_div] at h
  rw [h, integral_congr_ae (g := fun x ↦ Real.sin (x 0)),
    setIntegral_intervalDomain Real.sin, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_sin]
  · norm_num
  · filter_upwards [hf] with x hx
    rw [hx, one_mul]

/-- The second sine mode of $`(0, \pi)` is $`\sin 2x`. -/
private theorem sin_two_mul_pi_div (x : ℝ) :
    Real.sin (((2 : ℕ) : ℝ) * π * (x - 0) / (π - 0)) = Real.sin (2 * x) := by
  congr 1
  push_cast
  field_simp
  ring

/-- The second Dirichlet eigenvalue of $`(0, \pi)` is $`4`. -/
private theorem sq_two_mul_pi_div : (((2 : ℕ) : ℝ) * π / (π - 0)) ^ 2 = 4 := by
  push_cast
  field_simp
  ring

/-- *The resonant problem $`-u'' - u = \sin 2x` on $`(0, \pi)`.* The forcing $`\sin 2x` is
orthogonal to the kernel $`\operatorname{span}(\sin x)`, so the problem is solvable
({name}`TauCeti.PDE.exists_isWeakSolutionDirichlet_intervalDomain_of_ae_eq_sin`), and its weak
solutions are exactly the functions $`\sin(2x) / 3 + t \sin x`, $`t \in \mathbb{R}`: uniqueness
holds only modulo the kernel. -/
theorem isWeakSolutionDirichlet_neg_one_iff_intervalDomain_zero_pi_of_ae_eq_sin_two_mul
    (f : Lp ℝ 2 (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))))
    (hf : f =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sin (2 * x 0))
    (u : W1p0 volume (intervalDomain 0 π) 2) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ -1) f u ↔
      ∃ t : ℝ, W1p.value (u : W1p volume (intervalDomain 0 π) 2)
        =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ Real.sin (2 * x 0) / 3 + t * Real.sin (x 0) := by
  have h := isWeakSolutionDirichlet_iff_exists_value_ae_eq_intervalDomain_of_ae_eq_sin Real.pi_pos
    (k := 1) (m := 2) (by norm_num) f (by simpa only [sin_two_mul_pi_div] using hf) u
  simp only [sq_one_mul_pi_div, sq_two_mul_pi_div, sin_one_mul_pi_div, sin_two_mul_pi_div] at h
  rwa [show (4 : ℝ) - 1 = 3 by norm_num] at h

/-- *$`-u'' - 2u = \mathcal{l}` is uniquely solvable on $`(0, \pi)`.* The Dirichlet eigenvalues of
$`(0, \pi)` are the squares $`k^2`, and $`2` is not one of them, so the homogeneous problem has only
the trivial solution and the problem has exactly one weak solution for every
$`\mathcal{l} \in H^{-1}(0, \pi)`. This holds although the form is not coercive, since $`2` exceeds
the first eigenvalue $`1` ({name}`TauCeti.PDE.not_isCoercive_energyFormH1L0_intervalDomain_of_le`).
-/
theorem existsUnique_forall_energyFormH1_neg_two_eq_intervalDomain_zero_pi
    (ℓ : StrongDual ℝ (W1p0 volume (intervalDomain 0 π) 2)) :
    ∃! u : W1p0 volume (intervalDomain 0 π) 2, ∀ v : W1p0 volume (intervalDomain 0 π) 2,
      energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -2) (u : W1p volume (intervalDomain 0 π) 2)
        (v : W1p volume (intervalDomain 0 π) 2) = ℓ v := by
  refine (forall_existsUnique_forall_energyFormH1_eq_iff_intervalDomain Real.pi_pos 2).2
    (fun k hk0 hk ↦ ?_) ℓ
  rw [sub_zero, mul_div_cancel_right₀ _ Real.pi_ne_zero] at hk
  have hk' : k ^ 2 = 2 := by exact_mod_cast hk.symm
  have : k ≤ 1 := by nlinarith
  interval_cases k
  norm_num at hk'

/-! ### Gårding's inequality for $`-u'' - 2u` on $`(0, \pi)` -/

/-- The energy form of $`-u'' - 2u` on $`(0, \pi)` is the Dirichlet energy minus twice the squared
$`L^2` norm. -/
private theorem energyFormH1_neg_two_self_eq (u : W1p volume (intervalDomain 0 π) 2) :
    energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -2) u u =
      ‖W1p.gradient u‖ ^ 2 - 2 * ‖W1p.value u‖ ^ 2 := by
  rw [energyFormH1_one_zero_const, energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

/-- On $`(0, \pi)`, an element of $`H^1_0(0, \pi)` with value $`\sin x` has Dirichlet energy
$`\int |u'|^2 = \pi/2`. -/
private theorem norm_gradient_sq_of_value_ae_eq_sin {u : W1p0 volume (intervalDomain 0 π) 2}
    (hu : W1p.value (u : W1p volume (intervalDomain 0 π) 2)
      =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sin (x 0)) :
    ‖W1p.gradient (u : W1p volume (intervalDomain 0 π) 2)‖ ^ 2 = π / 2 := by
  have h := energyFormH1_self_eq_of_value_ae_eq_sin Real.pi_pos (k := 1) one_pos
    (by simpa only [sin_one_mul_pi_div] using hu)
  rwa [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq, sq_one_mul_pi_div,
    one_mul, sub_zero] at h

/-- *The form of $`-u'' - 2u` is negative on $`\sin x`.* On $`(0, \pi)`, an element of
$`H^1_0(0, \pi)` with value $`\sin x` has $`\int |u'|^2 - 2 \int u^2 = \pi/2 - \pi = -\pi/2`. -/
theorem energyFormH1_neg_two_self_eq_of_value_ae_eq_sin
    {u : W1p0 volume (intervalDomain 0 π) 2}
    (hu : W1p.value (u : W1p volume (intervalDomain 0 π) 2)
      =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ Real.sin (x 0)) :
    energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -2) (u : W1p volume (intervalDomain 0 π) 2)
      (u : W1p volume (intervalDomain 0 π) 2) = -(π / 2) := by
  rw [energyFormH1_neg_two_self_eq, norm_gradient_sq_of_value_ae_eq_sin hu,
    norm_value_sq_of_value_ae_eq_sin Real.pi_pos (k := 1) one_pos
      (by simpa only [sin_one_mul_pi_div] using hu), sub_zero]
  ring

/-- *The least Gårding shift of $`-u'' - 2u` on $`(0, \pi)`.* With the constant $`C_0 = 1/2` of
Gårding's inequality for the lower ellipticity constant $`\lambda = 1`, the least $`\beta` for which

$`(1/2) \|u\|^2_{H^1} \le \int |u'|^2 - 2 \int u^2 + \beta \|u\|^2_{L^2}` for every
$`u \in H^1_0(0, \pi)`

is $`\beta = 2`. It is attained by $`\sin x`, on which the inequality is an equality at $`\beta = 2`
({name}`TauCeti.PDE.energyFormH1_neg_two_self_eq_of_value_ae_eq_sin`), and it holds for every $`u`
by the sharp Poincaré inequality $`\|u\|_{L^2} \le \|u'\|_{L^2}` on $`(0, \pi)`. The general shift
$`\lambda/2 + \gamma + \beta_0^2/(2\lambda)` of
{name}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le` is $`5/2` here,
for the mass bound $`\gamma = 2` and no drift, so it is not optimal, and no shift below $`2` works.
-/
theorem isLeast_half_mul_norm_sq_le_energyFormH1_add_intervalDomain_zero_pi :
    IsLeast {β : ℝ | ∀ u : W1p0 volume (intervalDomain 0 π) 2,
        1 / 2 * ‖(u : W1p volume (intervalDomain 0 π) 2)‖ ^ 2 ≤
          energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ -2) (u : W1p volume (intervalDomain 0 π) 2)
            (u : W1p volume (intervalDomain 0 π) 2) +
            β * ‖W1p.value (u : W1p volume (intervalDomain 0 π) 2)‖ ^ 2} 2 := by
  refine ⟨fun u ↦ ?_, fun β hβ ↦ ?_⟩
  · -- The sharp Poincaré inequality `‖u‖² ≤ ‖u'‖²` on `(0, π)`.
    have hP := (isGreatest_mul_norm_value_sq_le_energyFormH1_intervalDomain Real.pi_pos).1 u
    rw [sub_zero, div_self Real.pi_ne_zero, one_pow, one_mul, energyFormH1_one_zero_zero_eq_inner,
      real_inner_self_eq_norm_sq] at hP
    rw [energyFormH1_neg_two_self_eq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith
  · -- Test the inequality on `sin x`.
    obtain ⟨s, hs, -⟩ := exists_value_ae_eq_sin Real.pi_pos 1
    have hs' : W1p.value (s : W1p volume (intervalDomain 0 π) 2)
        =ᵐ[volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))]
          fun x ↦ Real.sin (x 0) := by
      simpa only [sin_one_mul_pi_div] using hs
    have h := hβ s
    rw [energyFormH1_neg_two_self_eq_of_value_ae_eq_sin hs',
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      norm_value_sq_of_value_ae_eq_sin Real.pi_pos one_pos hs, sub_zero,
      norm_gradient_sq_of_value_ae_eq_sin hs'] at h
    nlinarith [Real.pi_pos]

end PDE

end TauCeti
