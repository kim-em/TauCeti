/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.SpvOfIdeal.Spectral
import scripts.DocRoles

set_option doc.verso true

/-!
# The inclusion $`\operatorname{Spv}(A, I) \to \operatorname{Spv} A` is not spectral

*Wedhorn, _Adic Spaces_ (arXiv:1910.05934v1), Remark 7.6.* The space $`\operatorname{Spv}(A, I)` is
spectral ({name}`TauCeti.ValuationSpectrum.spectralSpace_spvOfIdeal`, Lemma 7.5(1)) and is a
subspace of the spectral space $`\operatorname{Spv} A`, but the inclusion is not a spectral map in
general. So spectrality of subspaces of $`\operatorname{Spv}(A, I)`, such as
$`\operatorname{Cont} A` and $`\operatorname{Spa}(A, A^+)`, cannot be deduced from
$`\operatorname{Spv} A` through the inclusion; it has to be proved inside
$`\operatorname{Spv}(A, I)`, as is done for
{name}`TauCeti.ValuationSpectrum.isProConstructible_val_preimage_setOfPred_forall_vle_one`.

This file proves the remark for the unit ideal and $`A = k[X_0, X_1]` over any field $`k`. The open
$`\{v : v(X_0) \ne 0\}` of $`\operatorname{Spv} A` is quasi-compact, but its trace on
$`\operatorname{Spv}(A, A)` is not.

* A point $`v` of $`\operatorname{Spv}(A, A)` has full characteristic group, so if $`v(x) \ne 0`
  then $`v(d x) \ge 1` for some $`d \in A`
  ({name (full := TauCeti.ValuationSpectrum.exists_vle_one_mul_of_characteristicSubgroup_eq_top)}`exists_vle_one_mul_of_characteristicSubgroup_eq_top`).
  Hence the opens $`\{v : 1 \le v(d x)\}`, for $`d \in A`, cover the trace of $`\{v : v(x) \ne 0\}`.
* For $`A = k[X_0, X_1]`, pull back the $`t`-adic valuation of $`k(\!(t)\!)` along
  $`X_0 \mapsto t^N`, $`X_1 \mapsto t^{-1}`. This valuation lies in $`\operatorname{Spv}(A, A)`,
  because it has rank one and $`v(X_1) > 1`. For every finite set of $`d`, taking $`N` larger than
  the $`X_1`-degrees of the $`d` gives $`v(d X_0) < 1` for all of them. So no finite subfamily of
  that cover suffices.

## Main results

* {forward}`TauCeti.ValuationSpectrum.not_isCompact_preimage_basicOpen_spvOfIdeal_top`: if
  $`x \in A` is such that for every finite $`F \subseteq A` some point of
  $`\operatorname{Spv}(A, A)` has $`v(x) \ne 0` and $`v(d x) < 1` for all $`d \in F`, then the trace
  of $`\{v : v(x) \ne 0\}` on $`\operatorname{Spv}(A, A)` is not quasi-compact.
* {forward}`TauCeti.ValuationSpectrum.not_isSpectralMap_subtypeVal_spvOfIdeal_top_mvPolynomial`:
  *Remark 7.6*, the inclusion
  $`\operatorname{Spv}(k[X_0, X_1], k[X_0, X_1]) \to \operatorname{Spv} k[X_0, X_1]` is not
  spectral.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, Lemma 7.5 and Remark 7.6.
-/

public section

namespace TauCeti.ValuationSpectrum

open Valuation WithZero

variable {A : Type*} [CommRing A]

/-- *The trace of $`\{v : v(x) \ne 0\}` on $`\operatorname{Spv}(A, A)` is not quasi-compact* as soon
as, for every finite $`F \subseteq A`, some point of $`\operatorname{Spv}(A, A)` satisfies
$`v(x) \ne 0` and $`v(d x) < 1` for all $`d \in F`. The opens $`\{v : 1 \le v(d x)\}`, for
$`d \in A`, cover this trace, and the hypothesis says that no finite subfamily does. -/
theorem not_isCompact_preimage_basicOpen_spvOfIdeal_top
    {hfg : ∃ J : Ideal A, J.FG ∧ (⊤ : Ideal A).radical = J.radical} {x : A}
    (h : ∀ F : Finset A, ∃ v ∈ spvOfIdeal ⊤ hfg,
      ¬ v.toValuativeRel.vle x 0 ∧ ∀ d ∈ F, ¬ v.toValuativeRel.vle 1 (d * x)) :
    ¬ IsCompact (((↑) : spvOfIdeal ⊤ hfg → Spv A) ⁻¹' basicOpen x x) := by
  intro hc
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover
    (fun d ↦ ((↑) : spvOfIdeal ⊤ hfg → Spv A) ⁻¹' basicOpen 1 (d * x))
    (fun d ↦ (isOpen_basicOpen 1 (d * x)).preimage continuous_subtypeVal)
    (fun v hv ↦ by
      obtain ⟨d, hd⟩ := exists_vle_one_mul_of_characteristicSubgroup_eq_top
        (mem_spvOfIdeal_top_iff.mp v.property) ((mem_basicOpen_iff _ _ _).mp hv).2
      exact Set.mem_iUnion.mpr ⟨d, (mem_basicOpen_iff _ _ _).mpr hd⟩)
  obtain ⟨v, hv, hx, hF'⟩ := h F
  obtain ⟨d, hd, hvd⟩ := Set.mem_iUnion₂.mp (hF (show ⟨v, hv⟩ ∈ _ from
    (mem_basicOpen_iff _ _ _).mpr ⟨v.toValuativeRel.vle_refl x, hx⟩))
  exact hF' d hd ((mem_basicOpen_iff _ _ _).mp hvd).1

/-! ### The example $`k[X_0, X_1]` -/

section MvPolynomial

variable (k : Type*) [Field k]

/-- The valuation on $`k[X_0, X_1]` pulled back from the $`t`-adic valuation of $`k(\!(t)\!)` along
$`X_0 \mapsto t^N`, $`X_1 \mapsto t^{-1}`. -/
private noncomputable def laurentValuation (N : ℕ) : Valuation (MvPolynomial (Fin 2) k) ℤᵐ⁰ :=
  (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰).comap
    (MvPolynomial.aeval ![HahnSeries.single (N : ℤ) 1, HahnSeries.single (-1) 1] :
      MvPolynomial (Fin 2) k →ₐ[k] LaurentSeries k).toRingHom

private theorem laurentValuation_X_zero (N : ℕ) :
    laurentValuation k N (MvPolynomial.X 0) = exp (-(N : ℤ)) := by
  simp [laurentValuation, LaurentSeries.valuation_single_zpow]

private theorem laurentValuation_X_one (N : ℕ) :
    laurentValuation k N (MvPolynomial.X 1) = exp 1 := by
  simp [laurentValuation, LaurentSeries.valuation_single_zpow]

private theorem laurentValuation_C_le_one (N : ℕ) (c : k) :
    laurentValuation k N (MvPolynomial.C c) ≤ 1 := by
  simp only [laurentValuation, comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_C]
  -- a constant is the image of a power series, so `intValuation_le_one` applies
  rw [HahnSeries.algebraMap_apply', ← LaurentSeries.coe_algebraMap, LaurentSeries.valuation_def,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

private theorem laurentValuation_monomial (N : ℕ) (m : Fin 2 →₀ ℕ) (c : k) :
    laurentValuation k N (MvPolynomial.monomial m c) =
      laurentValuation k N (MvPolynomial.C c) * exp ((m 1 : ℤ) - N * m 0) := by
  rw [MvPolynomial.monomial_eq, map_mul]
  congr 1
  simp [Finsupp.prod_fintype, Fin.prod_univ_two, laurentValuation_X_zero, laurentValuation_X_one,
    ← exp_nsmul, ← exp_add, -exp_sub]
  ring

/-- If every monomial of {lean}`d` has $`X_1`-degree less than {lean}`N`, then $`v_N(d X_0) < 1`. -/
private theorem laurentValuation_mul_X_zero_lt_one {N : ℕ} {d : MvPolynomial (Fin 2) k}
    (hd : ∀ m ∈ d.support, m 1 < N) : laurentValuation k N (d * MvPolynomial.X 0) < 1 := by
  rw [d.as_sum, Finset.sum_mul]
  refine Valuation.map_sum_lt _ one_ne_zero fun m hm ↦ ?_
  rw [map_mul, laurentValuation_monomial, laurentValuation_X_zero, mul_assoc, ← exp_add]
  have := hd m hm
  have : (0 : ℤ) ≤ N * m 0 := by positivity
  exact (mul_le_of_le_one_left' (laurentValuation_C_le_one k N _)).trans_lt
    (exp_lt_one_iff.mpr (by omega))

/-- $`v_N` lies in $`\operatorname{Spv}(A, A)`: it has rank one and $`v_N(X_1) > 1`. -/
private theorem ofValuation_laurentValuation_mem_spvOfIdeal_top
    (hfg : ∃ J : Ideal (MvPolynomial (Fin 2) k), J.FG ∧ (⊤ : Ideal _).radical = J.radical)
    (N : ℕ) : ofValuation (laurentValuation k N) ∈ spvOfIdeal ⊤ hfg := by
  rw [mem_spvOfIdeal_top_iff, ← hasFullCharacteristicGroup_iff_characteristicSubgroup_eq_top,
    (isEquiv_valuation_ofValuation _).hasFullCharacteristicGroup_iff]
  exact hasFullCharacteristicGroup_of_one_lt (y := MvPolynomial.X 1)
    (by rw [laurentValuation_X_one]; exact one_lt_exp_iff.mpr one_pos)

/-- *Wedhorn, Remark 7.6: the inclusion $`\operatorname{Spv}(A, I) \to \operatorname{Spv} A` is not
spectral in general.* For $`A = k[X_0, X_1]` over a field {lean}`k` and $`I = A`, the quasi-compact
open $`\{v : v(X_0) \ne 0\}` of $`\operatorname{Spv} A` has a trace on $`\operatorname{Spv}(A, A)`
that is not quasi-compact. -/
theorem not_isSpectralMap_subtypeVal_spvOfIdeal_top_mvPolynomial
    (hfg : ∃ J : Ideal (MvPolynomial (Fin 2) k), J.FG ∧ (⊤ : Ideal _).radical = J.radical) :
    ¬ IsSpectralMap ((↑) : spvOfIdeal ⊤ hfg → Spv (MvPolynomial (Fin 2) k)) := by
  intro hspec
  refine not_isCompact_preimage_basicOpen_spvOfIdeal_top (x := MvPolynomial.X 0) (fun F ↦ ?_)
    (hspec.isCompact_preimage_of_isOpen (isOpen_basicOpen _ _) (isCompact_basicOpen _ _))
  obtain ⟨N, hN⟩ := (F.biUnion fun d ↦ d.support.image fun m ↦ m 1).exists_nat_subset_range
  refine ⟨_, ofValuation_laurentValuation_mem_spvOfIdeal_top k hfg (N + 1), ?_, fun d hd ↦ ?_⟩
  · simp [laurentValuation_X_zero]
  · have hlt := laurentValuation_mul_X_zero_lt_one k (N := N + 1) (d := d) fun m hm ↦ by
      have := hN (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image_of_mem _ hm⟩)
      simp only [Finset.mem_range] at this
      omega
    simpa using hlt

end MvPolynomial

end TauCeti.ValuationSpectrum
