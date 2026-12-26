/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Algebra.DualNumber.Polynomial
public import TauCeti.RingTheory.PowerSeries.Jet
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The truncated derivative $`f \mapsto f + \varepsilon f'`

For a commutative ring $`K` and $`n \ge 0` write $`B_n = K[t]/(t^{n+1})`, which is
$`\operatorname{AdjoinRoot}(X^{n+1} : K[X])`. For $`n \ge 1` the map

$`d_n : B_n \to B_{n-1}[\varepsilon]/(\varepsilon^2), f \mapsto f + \varepsilon f'`

is a well-defined $`K`-algebra homomorphism: the derivative of $`t^{n+1}` is $`(n + 1) t^n`, which
vanishes in $`B_{n-1}`, and $`f \mapsto f + \varepsilon f'` is multiplicative by the Leibniz rule.
It is evaluation of polynomials at $`t + \varepsilon`. On the jets of a power series $`f`, it sends
the $`(n + 1)`-jet of $`f` to $`f + \varepsilon f'` read through the $`n`-jets of $`f` and of its
formal derivative $`f'`. These maps compare the deformation of a representation over $`B_n` with the
first-order deformation obtained by differentiating in $`t`, in the constancy criterion for Artinian
deformations of Landesman–Litt.

The map is indexed here by $`m = n - 1`, as
$`\operatorname{truncatedDerivative}(K, m) : B_{m+1} \to B_m[\varepsilon]`. There is no $`d_0`:
$`f \mapsto f + \varepsilon f'` is not well defined on $`B_0 = K[t]/(t)`
({forward (full := TauCeti.not_exists_forall_mk_X_eq_inl_add_inr_derivative)}`not_exists_forall_mk_X_eq_inl_add_inr_derivative`),
since $`t = 0` there while $`t' = 1`.

## Main declarations

* {forward}`TauCeti.truncatedDerivative` $`K` $`m`: the $`K`-algebra homomorphism
  $`B_{m+1} \to B_m[\varepsilon]`, $`f \mapsto f + \varepsilon f'`.

## Main results

* {forward}`TauCeti.truncatedDerivative_mk`: $`d(f) = f + \varepsilon f'` on classes of polynomials.
* {forward}`TauCeti.truncatedDerivative_jet`: $`d(f) = f + \varepsilon f'` on jets of power series,
  with its components {forward}`TauCeti.fst_truncatedDerivative_jet` and
  {forward}`TauCeti.snd_truncatedDerivative_jet`.
* {forward}`TauCeti.fstHom_comp_truncatedDerivative`: the first component of $`d` is the reduction
  $`B_{m+1} \to B_m`.
* {forward}`TauCeti.truncatedDerivative_injective`: over a ring without additive torsion, $`d_n` is
  injective for every $`n \ge 1`.
* {forward}`TauCeti.not_exists_forall_mk_X_eq_inl_add_inr_derivative`: the formula does not define a
  map on $`B_0`.

## References

* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), arXiv:2205.15352v4, Proposition 3.2.1, pp. 21–23.
-/

public section

open Polynomial TrivSqZeroExt AdjoinRoot

namespace TauCeti

variable (K : Type*) [CommRing K]

/-- *The truncated derivative* $`d_{m+1} : B_{m+1} \to B_m[\varepsilon]`,
$`f \mapsto f + \varepsilon f'`, as evaluation at $`t + \varepsilon`. It is well defined because
$`(t + \varepsilon)^{m+2} = t^{m+2} + (m + 2) t^{m+1} \varepsilon` vanishes in $`B_m[\varepsilon]`.
-/
noncomputable def truncatedDerivative (m : ℕ) :
    AdjoinRoot (X ^ (m + 1 + 1) : K[X]) →ₐ[K] DualNumber (AdjoinRoot (X ^ (m + 1) : K[X])) :=
  liftAlgHom _ (Algebra.ofId _ _) (inl (root _) + DualNumber.eps) <| by
    -- `t^{m+2}` and `(m + 2) t^{m+1}` both vanish in `B_m`.
    rw [Algebra.toRingHom_ofId, ← aeval_def, DualNumber.aeval_inl_add_eps, derivative_X_pow]
    simp [pow_succ _ (m + 1)]

variable {K}

/-- *$`d(f) = f + \varepsilon f'`.* -/
theorem truncatedDerivative_mk (m : ℕ) (p : K[X]) :
    truncatedDerivative K m (mk _ p) = inl (mk _ p) + inr (mk _ (derivative p)) := by
  rw [truncatedDerivative, liftAlgHom_mk, Algebra.toRingHom_ofId, ← aeval_def,
    DualNumber.aeval_inl_add_eps, aeval_eq, aeval_eq]

/-- $`d(t) = t + \varepsilon`. -/
@[simp]
theorem truncatedDerivative_root (m : ℕ) :
    truncatedDerivative K m (root _) = inl (root _) + DualNumber.eps := by
  rw [truncatedDerivative, liftAlgHom_root]

/-- The first component of $`d(f)` is the class of $`f` in $`B_m`. -/
@[simp]
theorem fst_truncatedDerivative_mk (m : ℕ) (p : K[X]) :
    (truncatedDerivative K m (mk _ p)).fst = mk _ p := by
  simp [truncatedDerivative_mk]

/-- The $`\varepsilon`-component of $`d(f)` is the class of $`f'` in $`B_m`. -/
@[simp]
theorem snd_truncatedDerivative_mk (m : ℕ) (p : K[X]) :
    (truncatedDerivative K m (mk _ p)).snd = mk _ (derivative p) := by
  simp [truncatedDerivative_mk]

/-- The first component of $`d : B_{m+1} \to B_m[\varepsilon]` is the reduction $`B_{m+1} \to B_m`.
-/
theorem fstHom_comp_truncatedDerivative (m : ℕ) :
    (fstHom K _ _).comp (truncatedDerivative K m) =
      algHomOfDvd K (X ^ (m + 1 + 1) : K[X]) (X ^ (m + 1)) (pow_dvd_pow X (m + 1).le_succ) := by
  ext
  simp

/-- *$`d_1(a + b t) = a + b \varepsilon`*, in $`B_0[\varepsilon] = K[\varepsilon]`. -/
theorem truncatedDerivative_zero_mk_linear (a b : K) :
    truncatedDerivative K 0 (mk _ (C a + C b * X)) =
      inl (mk _ (C a)) + inr (mk _ (C b)) := by
  have hX : mk (X ^ (0 + 1) : K[X]) (C b * X) = 0 := mk_eq_zero.2 (by simp)
  rw [truncatedDerivative_mk, map_add (mk _), hX, add_zero]
  simp

/-- *$`d_2(a + b t + c t^2) = a + b t + \varepsilon (b + 2 c t)`*, in $`B_1[\varepsilon]`. -/
theorem truncatedDerivative_one_mk_quadratic (a b c : K) :
    truncatedDerivative K 1 (mk _ (C a + C b * X + C c * X ^ 2)) =
      inl (mk _ (C a + C b * X)) + inr (mk _ (C b + C (2 * c) * X)) := by
  have hX2 : mk (X ^ (1 + 1) : K[X]) (C c * X ^ 2) = 0 := mk_eq_zero.2 (dvd_mul_left _ _)
  have hd : derivative (C a + C b * X + C c * X ^ 2 : K[X]) = C b + C (2 * c) * X := by
    simp only [derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow,
      Nat.cast_ofNat, C_mul, C_ofNat]
    ring
  rw [truncatedDerivative_mk, map_add (mk _), hX2, add_zero, hd]

/-- *There is no $`d_0`*: $`f \mapsto f + \varepsilon f'` is not well defined on $`B_0 = K[t]/(t)`,
since $`t = 0` there while $`t' = 1`. -/
theorem not_exists_forall_mk_X_eq_inl_add_inr_derivative [Nontrivial K] :
    ¬ ∃ d : AdjoinRoot (X : K[X]) → DualNumber (AdjoinRoot (X : K[X])),
      ∀ p : K[X], d (mk X p) = inl (mk X p) + inr (mk X (derivative p)) := by
  rintro ⟨d, hd⟩
  -- Compare the `ε`-components of `d(t)` and `d(0)`: the class of `t′ = 1` would vanish in `B₀`.
  have h0 : mk X (X : K[X]) = mk X 0 := by simp
  have h : (1 : AdjoinRoot (X : K[X])) = 0 := by
    simpa using congrArg snd (((hd X).symm.trans (congrArg d h0)).trans (hd 0))
  exact absurd (mk_eq_zero.1 ((map_one _).trans h)) (by simp [X_dvd_iff])

/-- *$`d_n` is injective for every $`n \ge 1`* over a commutative ring without additive torsion,
such as a field of characteristic zero. -/
theorem truncatedDerivative_injective [IsAddTorsionFree K] (m : ℕ) :
    Function.Injective (truncatedDerivative K m) := by
  -- If `f` and `f′` vanish modulo `t^{m+1}`, then `f = t^{m+1} q` with `(m + 1) q(0) = 0`, so
  -- `t^{m+2}` divides `f`.
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨p, rfl⟩ := mk_surjective f
  have h1 : mk (X ^ (m + 1) : K[X]) p = 0 := by simpa using congrArg TrivSqZeroExt.fst hf
  have h2 : mk (X ^ (m + 1) : K[X]) (derivative p) = 0 := by
    simpa using congrArg TrivSqZeroExt.snd hf
  rw [mk_eq_zero] at h1 h2 ⊢
  obtain ⟨q, rfl⟩ := h1
  rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel] at h2
  have h3 : X ^ m * X ∣ X ^ m * (C ((m + 1 : ℕ) : K) * q) := by
    rw [← pow_succ, ← mul_assoc, mul_comm (X ^ m)]
    exact (dvd_add_left (dvd_mul_right _ _)).1 h2
  have h4 : X ∣ C ((m + 1 : ℕ) : K) * q := (isRegular_X_pow m).left.dvd_cancel_left.1 h3
  rw [X_dvd_iff, coeff_C_mul, ← nsmul_eq_mul] at h4
  have hq : X ∣ q := X_dvd_iff.2 ((nsmul_eq_zero_iff_right m.succ_ne_zero).1 h4)
  rw [pow_succ]
  exact mul_dvd_mul_left _ hq

/-- *$`d(f) = f + \varepsilon f'` on jets of power series*:
$`d_{m+1} : B_{m+1} \to B_m[\varepsilon]` sends the $`(m + 2)`-jet of a power series {lean}`f` to
its $`(m + 1)`-jet plus $`\varepsilon` times the $`(m + 1)`-jet of its formal derivative. -/
theorem truncatedDerivative_jet (m : ℕ) (f : PowerSeries K) :
    truncatedDerivative K m (PowerSeries.jet K (m + 1 + 1) f) =
      inl (PowerSeries.jet K (m + 1) f) +
        inr (PowerSeries.jet K (m + 1) (PowerSeries.derivative (R := K) f)) := by
  rw [PowerSeries.jet_apply, truncatedDerivative_mk,
    PowerSeries.jet_apply (PowerSeries.derivative (R := K) f),
    PowerSeries.trunc_derivative]
  congr 2
  refine (PowerSeries.jet_eq_mk_iff.2 fun d hd ↦ ?_).symm
  simp [PowerSeries.coeff_trunc, hd.trans (m + 1).lt_succ_self]

/-- The first component of $`d` on the $`(m + 2)`-jet of {lean}`f` is the $`(m + 1)`-jet of
{lean}`f`. -/
@[simp]
theorem fst_truncatedDerivative_jet (m : ℕ) (f : PowerSeries K) :
    (truncatedDerivative K m (PowerSeries.jet K (m + 1 + 1) f)).fst =
      PowerSeries.jet K (m + 1) f := by
  simp [truncatedDerivative_jet]

/-- The $`\varepsilon`-component of $`d` on the $`(m + 2)`-jet of {lean}`f` is the $`(m + 1)`-jet of
$`f'`. -/
@[simp]
theorem snd_truncatedDerivative_jet (m : ℕ) (f : PowerSeries K) :
    (truncatedDerivative K m (PowerSeries.jet K (m + 1 + 1) f)).snd =
      PowerSeries.jet K (m + 1) (PowerSeries.derivative (R := K) f) := by
  simp [truncatedDerivative_jet]

end TauCeti
