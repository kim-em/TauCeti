/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.AdicCompletion.Perfection
public import TauCeti.RingTheory.AdicCompletion.Principal
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import TauCeti.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.WittVector.PowerSeriesFlat
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclotomic maps $`\mathbb{Z}_p[[T]] \to A_{\mathrm{inf}}` are faithfully flat

Let $`A` be a $`p`-adically complete ring, $`A^\flat` = {name}`PreTilt` $`A` $`p` its tilt and
$`A_{\mathrm{inf}} = W(A^\flat)`, and let $`\varepsilon \in A^\flat` be a primitive root system
({name}`PreTilt.IsPrimitiveRootSystem`), so that in the main example $`A = O_C` the untilts of
$`\varepsilon^{1 / p^n}` are compatible primitive $`p^n`-th roots of unity. For every $`j \ge 0`
there is exactly one ring homomorphism $`\mathbb{Z}_p[[T]] \to A_{\mathrm{inf}}` sending $`T` to the
period $`[\varepsilon^{1 / p^j}] - 1 = \mu(\varepsilon^{1 / p^j})`
({forward}`PreTilt.IsPrimitiveRootSystem.existsUnique_ringHom_apply_X_eq_mu`): it is the evaluation
$`\sum a_n T^n \mapsto \sum a_n ([\varepsilon^{1 / p^j}] - 1)^n`, the sum converging for the
$`(p, [\varepsilon^{1 / p^j}] - 1)`-adic topology of $`A_{\mathrm{inf}}`. If $`A` is a domain, it is
faithfully flat ({forward}`PreTilt.IsPrimitiveRootSystem.faithfullyFlat_of_apply_X_eq_mu`). For
$`j = 0` it sends $`T` to $`\mu = [\varepsilon] - 1`.

The proof reduces to {name}`TauCeti.WittVector.faithfullyFlat_adicEval₂Hom_iff`: modulo $`p` the map
becomes $`\mathbb{F}_p[[T]] \to A^\flat`, $`T \mapsto \varepsilon^{1 / p^j} - 1`, and
$`\varepsilon^{1 / p^j} - 1` is a nonzero element of the domain $`A^\flat` and is not a unit. Both
the evaluation and the last point use that $`A^\flat` is complete for $`\varepsilon^{1 / p^j} - 1`
({forward}`PreTilt.IsPrimitiveRootSystem.isAdicComplete_span_iterate_frobeniusEquiv_symm_sub_one`):
the $`p^j`-th power of this element is $`\varepsilon - 1`, whose untilt is divisible by $`p` because
$`\varepsilon^\sharp = 1`. Consequently $`A_{\mathrm{inf}}` is complete for
$`(p, [\varepsilon^{1 / p^j}] - 1)`
({forward}`PreTilt.IsPrimitiveRootSystem.isAdicComplete_span_natCast_mu`).

## Main results

* {forward}`PreTilt.IsPrimitiveRootSystem.isAdicComplete_span_iterate_frobeniusEquiv_symm_sub_one`:
  the tilt is complete for $`\varepsilon^{1 / p^j} - 1`.
* {forward}`PreTilt.IsPrimitiveRootSystem.isAdicComplete_span_natCast_mu`: $`A_{\mathrm{inf}}` is
  complete for $`(p, [\varepsilon^{1 / p^j}] - 1)`.
* {forward}`PreTilt.IsPrimitiveRootSystem.existsUnique_ringHom_apply_X_eq_mu`: there is a unique
  ring homomorphism $`\mathbb{Z}_p[[T]] \to A_{\mathrm{inf}}` with
  $`T \mapsto [\varepsilon^{1 / p^j}] - 1`.
* {forward}`PreTilt.IsPrimitiveRootSystem.faithfullyFlat_of_apply_X_eq_mu`: for $`A` a domain, it is
  faithfully flat.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128
  (2018), Remark 4.31 and the proof of Lemma 4.30.
-/

public section

open PowerSeries Ideal
open TauCeti.Perfectoid

namespace PreTilt.IsPrimitiveRootSystem

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {ε : PreTilt A p}

/-- The untilt of $`\varepsilon - 1` is divisible by {lean}`p`, as $`\varepsilon^\sharp = 1` and
untilting is additive modulo {lean}`p`. -/
private theorem natCast_dvd_untilt_sub_one (h : IsPrimitiveRootSystem ε) :
    (p : A) ∣ (ε - 1).untilt := by
  rw [← mem_span_singleton, ← Quotient.eq_zero_iff_mem, mk_untilt_eq_coeff_zero, map_sub, map_one,
    ← mk_untilt_eq_coeff_zero, h.untilt_eq_one, map_one, sub_self]

omit [IsAdicComplete (span {(p : A)}) A] in
/-- $`\mu(x)` lies in the ideal $`(p, \mu(x))` of $`A_{\mathrm{inf}}`. -/
private theorem mu_mem_span_natCast_mu (x : PreTilt A p) :
    mu p x ∈ span {(p : WittVector p (PreTilt A p)), mu p x} :=
  subset_span (by simp)

/-- For a primitive root system {lean}`ε`, the tilt is complete for $`\varepsilon^{1 / p^j} - 1`:
the $`p^j`-th power of this element is $`\varepsilon - 1`, whose untilt is divisible by {lean}`p`.
-/
theorem isAdicComplete_span_iterate_frobeniusEquiv_symm_sub_one (h : IsPrimitiveRootSystem ε)
    (j : ℕ) :
    IsAdicComplete (span {(frobeniusEquiv (PreTilt A p) p).symm^[j] ε - 1}) (PreTilt A p) := by
  -- The `p ^ j`-th power of `ε ^ (1 / p ^ j) - 1` is `ε - 1`.
  refine isAdicComplete_span_singleton_of_dvd_untilt_pow (n := p ^ j) ?_
  rw [← map_pow, sub_pow_char_pow, iterate_frobeniusEquiv_symm_pow_p_pow, one_pow]
  exact h.natCast_dvd_untilt_sub_one

/-- For a primitive root system {lean}`ε`, $`A_{\mathrm{inf}} = W(A^\flat)` is complete for the
ideal $`(p, [\varepsilon^{1 / p^j}] - 1)`. -/
theorem isAdicComplete_span_natCast_mu (h : IsPrimitiveRootSystem ε) (j : ℕ) :
    IsAdicComplete
      (span {(p : WittVector p (PreTilt A p)), mu p ((frobeniusEquiv (PreTilt A p) p).symm^[j] ε)})
      (WittVector p (PreTilt A p)) :=
  have := h.isAdicComplete_span_iterate_frobeniusEquiv_symm_sub_one j
  _root_.WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero
    (ϖ := (frobeniusEquiv (PreTilt A p) p).symm^[j] ε - 1) (by simp) (by rw [coeff_zero_mu])

/-- *The cyclotomic map $`\mathbb{Z}_p[[T]] \to A_{\mathrm{inf}}`.* For a primitive root system
{lean}`ε` and $`j : \mathbb{N}`, there is exactly one ring homomorphism
$`\mathbb{Z}_p[[T]] \to A_{\mathrm{inf}}` sending $`T` to
$`[\varepsilon^{1 / p^j}] - 1 = \mu(\varepsilon^{1 / p^j})`. No continuity is imposed: it is forced.
-/
theorem existsUnique_ringHom_apply_X_eq_mu (h : IsPrimitiveRootSystem ε) (j : ℕ) :
    ∃! ψ : ℤ_[p]⟦X⟧ →+* WittVector p (PreTilt A p),
      ψ X = mu p ((frobeniusEquiv (PreTilt A p) p).symm^[j] ε) := by
  have := h.isAdicComplete_span_natCast_mu j
  have ha := mu_mem_span_natCast_mu ((frobeniusEquiv (PreTilt A p) p).symm^[j] ε)
  let φ : ℤ_[p] →+* WittVector p (PreTilt A p) :=
    (WittVector.map (ZMod.castHom dvd_rfl _)).comp (WittVector.equiv p).symm.toRingHom
  refine ⟨adicEval₂Hom φ _ ha, adicEval₂Hom_X _ _ _, fun ψ hψ ↦ eq_adicEval₂Hom _ _ ha ?_ hψ⟩
  exact PadicInt.ringHom_eq_of_isHausdorff _ _

/-- *The cyclotomic map $`\mathbb{Z}_p[[T]] \to A_{\mathrm{inf}}` is faithfully flat.* Let {lean}`A`
be a {lean}`p`-adically complete domain, such as the ring of integers of a complete algebraically
closed extension of $`\mathbb{Q}_p`, and {lean}`ε` a primitive root system in its tilt. For every
$`j : \mathbb{N}`, a ring homomorphism $`\mathbb{Z}_p[[T]] \to A_{\mathrm{inf}} = W(A^\flat)`
sending $`T` to $`[\varepsilon^{1 / p^j}] - 1` is faithfully flat. -/
theorem faithfullyFlat_of_apply_X_eq_mu [IsDomain A] (h : IsPrimitiveRootSystem ε) (j : ℕ)
    {ψ : ℤ_[p]⟦X⟧ →+* WittVector p (PreTilt A p)}
    (hψ : ψ X = mu p ((frobeniusEquiv (PreTilt A p) p).symm^[j] ε)) :
    ψ.FaithfullyFlat := by
  have := h.isAdicComplete_span_iterate_frobeniusEquiv_symm_sub_one j
  have := h.isAdicComplete_span_natCast_mu j
  have ha := mu_mem_span_natCast_mu ((frobeniusEquiv (PreTilt A p) p).symm^[j] ε)
  rw [eq_adicEval₂Hom (ψ.comp C) _ ha rfl hψ, TauCeti.WittVector.faithfullyFlat_adicEval₂Hom_iff _
    _ _ PadicInt.maximalIdeal_eq_span_p, coeff_zero_mu]
  refine ⟨IsLeftRegular.isSMulRegular (isRegular_iff_ne_zero.mpr ?_).left,
    IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self _)⟩
  -- `ε ^ (1 / p ^ j) ≠ 1`, as its `p ^ j`-th power is `ε ≠ 1`.
  rw [sub_ne_zero]
  intro h1
  apply h.ne_one
  rw [← iterate_frobeniusEquiv_symm_pow_p_pow (PreTilt A p) p ε j, h1, one_pow]

end PreTilt.IsPrimitiveRootSystem
