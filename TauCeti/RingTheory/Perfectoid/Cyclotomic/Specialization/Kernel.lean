/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

import TauCeti.RingTheory.WittVector.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# The infinite Witt specialization kernel

Let $`C` be a complete perfectoid nonarchimedean field of residue characteristic $`p`, with
valuation ring $`O_C`, tilt $`O_C^\flat` and $`A_{\inf} = W(O_C^\flat)`. Fix
$`\varepsilon \in O_C^\flat` such that the sharp of $`\varepsilon^{1 / p}` is a primitive $`p`-th
root of unity, and let $`\mu = [\varepsilon] - 1` and $`\xi_r = \prod_{j < r} \varphi^{-j}(\xi)` be
the cyclotomic periods. We prove that the ideals $`(\xi_r)`, $`r \ge 1`, intersect in $`(\mu)`:

$`\bigcap_{r \ge 1} (\xi_r) = (\mu)`.

In Lemma 3.23 of Bhatt–Morrow–Scholze, $`\xi_r` generates the kernel of the specialization map
$`\theta_r`, and this intersection is read as the kernel of
$`\theta_\infty \colon A_{\inf} \to W(O_C)`; the formal result here is the ideal identity.

Instead of the limit argument of the reference, we characterize $`(\mu)` directly: $`a \in (\mu)` if
and only if $`\theta(\varphi^j(a)) = 0` for every $`j \ge 0`. The ideal $`I` of such $`a` contains
$`\mu` and is saturated for $`p`. Its zeroth Witt coordinates are all divisible by that of $`\mu`:
otherwise $`\mu_0 = a_0 \cdot c` for some $`a \in I` and a nonunit $`c \in O_C^\flat`, and writing
$`a = \xi \cdot b` (Fontaine's kernel is $`(\xi)`) shows that $`\varphi(b) \in I` with
$`\mu_0 = \varphi(b)_0 \cdot c^p`. Iterating, every power of $`c` divides $`\mu_0 \ne 0`, which is
impossible by {name}`PreTilt.eq_zero_of_forall_pow_dvd`. Then
{name}`WittVector.eq_span_singleton_of_coeff_zero_dvd` gives $`I = (\mu)`. Finally,
$`a \in (\xi_{j+1})` forces $`\theta(\varphi^j(a)) = 0`, because $`\xi` divides
$`\varphi^j(\xi_{j+1})`.

As a consequence the ideal $`(\mu)` does not depend on the choice of $`\varepsilon`.

## Main results

* {forward}`PreTilt.mu_dvd_of_forall_fontaineTheta_iterate_eq_zero`: if $`\theta(\varphi^j(a)) = 0`
  for all $`j`, then $`\mu \mid a`.
* {forward}`PreTilt.mem_span_mu_iff`: $`a \in (\mu)` if and only if $`\theta(\varphi^j(a)) = 0` for
  all $`j`.
* {forward}`PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero`,
  {forward}`PreTilt.mem_span_frobeniusEquiv_symm_mu_iff`: the same for $`\tau = \varphi^{-1}(\mu)`
  and $`j \ge 1`: $`a \in (\tau)` if and only if $`\theta(\varphi^{j+1}(a)) = 0` for all $`j`.
* {forward}`PreTilt.span_mu_eq_span_mu`: the ideal $`(\mu)` is independent of $`\varepsilon`.
* {forward}`PreTilt.iInf_span_xiLevel_eq_span_mu`: $`\bigcap_{r \ge 1} (\xi_r) = (\mu)`.
* {forward}`PreTilt.mu_dvd_teichmuller_sub_one`: if $`\eta^\sharp = 1`, then $`\mu \mid [\eta] - 1`.
* {forward}`PreTilt.teichmuller_mul_mu_dvd_sub_of_untilt_eq`: if $`\varpi'^\sharp = \varpi^\sharp`,
  then $`[\varpi] \cdot \mu \mid [\varpi'] - [\varpi]`.

## Provenance

The divisibility criterion {forward}`PreTilt.mu_dvd_of_forall_fontaineTheta_iterate_eq_zero` and the
coordinate argument behind it are adapted from the source's lemma that $`\mu` divides an element
killed by $`\theta` after every Frobenius iterate,
[New.Period.Witt.dvd\_of\_mem\_of\_constantCoeff\_dvd][grh-Ainf-469]
and the auxiliary the source's lemma on powers dividing the constant coefficient of $`\mu` in
[src/Lib/PadicHodge/PeriodRings/Ainf.lean][grh-Ainf] of grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic, PBC), where they are proved for $`C = \mathbb{C}_p` with a fixed
compatible system of roots of unity. The $`\tau` statements
{forward}`PreTilt.frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero` and
{forward}`PreTilt.mem_span_frobeniusEquiv_symm_mu_iff` follow the source's analogous lemma for
$`\tau` in the same file.

## References

* Bhatt, Morrow and Scholze, _Integral p-adic Hodge theory_, arXiv:1602.03148v3, Lemma 3.23.

[grh-Ainf-469]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L469
[grh-Ainf]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/Ainf.lean
-/

public section

namespace PreTilt

open TauCeti.Perfectoid _root_.WittVector

section PerfectoidField

open scoped NormedField Valued

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- The induction behind {forward}`mu_dvd_of_forall_fontaineTheta_iterate_eq_zero`: if {lean}`a` is
killed by every $`\theta \circ \varphi^j` and $`\mu_0 = a_0 \cdot c`, then $`c^{p^n}` divides
$`\mu_0` for every {lean}`n`. -/
private theorem pow_pow_dvd_coeff_zero_mu (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) (n : ℕ) :
    ∀ (a : WittVector p (PreTilt (𝒪[C]) p)) (c : PreTilt (𝒪[C]) p),
      (∀ j, fontaineTheta (𝒪[C]) p (((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j]) a) = 0) →
      (mu p ε).coeff 0 = a.coeff 0 * c → c ^ p ^ n ∣ (mu p ε).coeff 0 := by
  -- Writing `a = ξ * b` gives `φ^(-1)(μ)₀ = b₀ * c`, hence `μ₀ = φ(b)₀ * c ^ p` with `φ(b)` again
  -- killed by every `θ ∘ φ^j`.
  have hp0 : (p : 𝒪[C]) ≠ 0 := hε.neZero'.out
  induction n with
  | zero =>
    intro a c _ h
    rw [pow_zero, pow_one, h]
    exact dvd_mul_left _ _
  | succ n ih =>
    intro a c ha h
    obtain ⟨b, rfl⟩ : xi p ε ∣ a := by
      rw [← Ideal.mem_span_singleton, ← ker_fontaineTheta_eq_span_xi ε hε]
      simpa only [RingHom.mem_ker, Function.iterate_zero_apply] using ha 0
    -- `θ(φ^(j+1)(ξ)) = p ≠ 0`, so `φ(b)` is again killed by every `θ ∘ φ^j`
    have hb (j : ℕ) : fontaineTheta (𝒪[C]) p
        (((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j]) (frobeniusEquiv p _ b)) = 0 := by
      have := ha (j + 1)
      rw [iterate_map_mul, map_mul, fontaineTheta_iterate_frobeniusEquiv_succ_xi ε
        (ε.untilt_eq_one_of_isPrimitiveRoot hε)] at this
      rw [← Function.iterate_succ_apply]
      exact (mul_eq_zero.mp this).resolve_left hp0
    have hμ := mu_eq_xi_mul_frobeniusEquiv_symm p ε
    -- cancelling `ξ₀` from `μ₀ = ξ₀ * b₀ * c` gives `φ^(-1)(μ)₀ = b₀ * c`
    have h1 : ((frobeniusEquiv p _).symm (mu p ε)).coeff 0 = b.coeff 0 * c := by
      refine mul_left_cancel₀ (coeff_zero_xi_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)) ?_
      rw [← mul_coeff_zero, ← hμ, h, mul_coeff_zero, mul_assoc]
    have h2 : (mu p ε).coeff 0 = (frobeniusEquiv p _ b).coeff 0 * c ^ p := by
      conv_lhs => rw [← (frobeniusEquiv p _).apply_symm_apply (mu p ε)]
      rw [WittVector.frobeniusEquiv_apply, coeff_frobenius_charP, h1, coeff_frobenius_charP,
        mul_pow]
    simpa only [← pow_mul, ← pow_succ'] using ih _ (c ^ p) hb h2

/-- *Divisibility by $`\mu`.* If the sharp of $`\varepsilon^{1 / p}` is a primitive {lean}`p`-th
root of unity and $`\theta(\varphi^j(a)) = 0` for every $`j \ge 0`, then $`\mu` divides {lean}`a`.
-/
theorem mu_dvd_of_forall_fontaineTheta_iterate_eq_zero (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {a : WittVector p (PreTilt (𝒪[C]) p)}
    (ha : ∀ j, fontaineTheta (𝒪[C]) p (((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j]) a) = 0) :
    mu p ε ∣ a := by
  set φ := frobeniusEquiv p (PreTilt (𝒪[C]) p)
  let I : Ideal (WittVector p (PreTilt (𝒪[C]) p)) :=
    ⨅ j : ℕ, RingHom.ker ((fontaineTheta (𝒪[C]) p).comp ((φ : _ →+* _) ^ j))
  have hmem (x) : x ∈ I ↔ ∀ j, fontaineTheta (𝒪[C]) p ((φ^[j]) x) = 0 := by
    simp [I, RingHom.coe_pow]
  have hp0 : (p : 𝒪[C]) ≠ 0 := hε.neZero'.out
  have hI : I = Ideal.span {mu p ε} := by
    -- `I` contains `μ`, is saturated for `p`, and `μ₀` divides the zeroth coordinates of `I`
    refine eq_span_singleton_of_coeff_zero_dvd (mu p ε)
      ((hmem _).mpr (fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε
        (ε.untilt_eq_one_of_isPrimitiveRoot hε))) (fun x hx ↦ (hmem x).mpr fun j ↦ ?_)
      (fun x hx ↦ ?_)
    · have := (hmem _).mp hx j
      rw [iterate_map_mul, Function.iterate_fixed (map_natCast φ p), map_mul,
        map_natCast] at this
      exact (mul_eq_zero.mp this).resolve_left hp0
    · by_contra hndvd
      obtain ⟨c, hc⟩ := (ValuationRing.dvd_total _ _).resolve_left hndvd
      have hcu : ¬IsUnit c := fun hu ↦ hndvd (by rw [hc, hu.mul_right_dvd])
      exact coeff_zero_mu_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)
        (eq_zero_of_forall_pow_dvd c hcu fun n ↦
          (pow_dvd_pow c (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans
            (pow_pow_dvd_coeff_zero_mu ε hε n x c ((hmem x).mp hx) hc))
  exact Ideal.mem_span_singleton.mp (hI ▸ (hmem a).mpr ha)

/-- If $`\eta \in \mathcal{O}[C]^\flat` has untilt $`1`, then $`\mu = [\varepsilon] - 1` divides
$`[\eta] - 1` in $`W(\mathcal{O}[C]^\flat)`. -/
theorem mu_dvd_teichmuller_sub_one (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {η : PreTilt (𝒪[C]) p} (hη : η.untilt = 1) :
    mu p ε ∣ teichmuller p η - 1 := by
  rw [← mu_eq]
  exact mu_dvd_of_forall_fontaineTheta_iterate_eq_zero ε hε
    (fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero η hη)

/-- *Teichmüller difference divisibility.* If two elements
$`\varpi, \varpi' \in \mathcal{O}[C]^\flat` have the same untilt, then $`[\varpi] \cdot \mu` divides
$`[\varpi'] - [\varpi]` in $`W(\mathcal{O}[C]^\flat)`. -/
theorem teichmuller_mul_mu_dvd_sub_of_untilt_eq (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {ϖ ϖ' : PreTilt (𝒪[C]) p} (heq : ϖ'.untilt = ϖ.untilt) :
    teichmuller p ϖ * mu p ε ∣ teichmuller p ϖ' - teichmuller p ϖ := by
  by_cases hϖ : ϖ.untilt = 0
  · obtain rfl := untilt_eq_zero_iff.mp hϖ
    obtain rfl := untilt_eq_zero_iff.mp (heq.trans hϖ)
    simp
  · obtain ⟨η, hη⟩ : ϖ ∣ ϖ' := untilt_dvd_untilt_iff.mp heq.symm.dvd
    have hη_one : η.untilt = 1 :=
      (mul_eq_left₀ hϖ).mp (by simpa [hη] using heq)
    rw [hη, map_mul, ← mul_sub_one]
    exact mul_dvd_mul_left _ (mu_dvd_teichmuller_sub_one ε hε hη_one)

/-- An element of $`A_{\inf}` lies in $`(\mu)` exactly when it is killed by
$`\theta \circ \varphi^j` for every $`j \ge 0`.
-/
theorem mem_span_mu_iff (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {a : WittVector p (PreTilt (𝒪[C]) p)} :
    a ∈ Ideal.span {mu p ε} ↔
      ∀ j, fontaineTheta (𝒪[C]) p (((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j]) a) = 0 := by
  refine ⟨fun h j ↦ ?_, fun h ↦
    Ideal.mem_span_singleton.mpr (mu_dvd_of_forall_fontaineTheta_iterate_eq_zero ε hε h)⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp h
  rw [iterate_map_mul, map_mul,
    fontaineTheta_iterate_frobeniusEquiv_mu_eq_zero ε (ε.untilt_eq_one_of_isPrimitiveRoot hε),
    zero_mul]

/-- An element of $`A_{\inf}` lies in $`(\tau)`, where $`\tau = \varphi^{-1}(\mu)`, exactly when it
is killed by $`\theta \circ \varphi^j` for every $`j \ge 1`, provided the sharp of
$`\varepsilon^{1 / p}` is a primitive {lean}`p`-th root of unity. -/
theorem mem_span_frobeniusEquiv_symm_mu_iff (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {a : WittVector p (PreTilt (𝒪[C]) p)} :
    a ∈ Ideal.span {(frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε)} ↔
      ∀ j, fontaineTheta (𝒪[C]) p (((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j + 1]) a) = 0 := by
  rw [Ideal.mem_span_singleton, ← map_dvd_iff (frobeniusEquiv p (PreTilt (𝒪[C]) p)),
    RingEquiv.apply_symm_apply, ← Ideal.mem_span_singleton, mem_span_mu_iff ε hε]
  simp only [Function.iterate_succ_apply]

/-- *Divisibility by $`\tau = \varphi^{-1}(\mu)`.* If the sharp of $`\varepsilon^{1 / p}` is a
primitive {lean}`p`-th root of unity and $`\theta(\varphi^j(a)) = 0` for every $`j \ge 1`, then
$`\varphi^{-1}(\mu)` divides {lean}`a`. -/
theorem frobeniusEquiv_symm_mu_dvd_of_forall_fontaineTheta_iterate_succ_eq_zero
    (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    {a : WittVector p (PreTilt (𝒪[C]) p)}
    (ha : ∀ j, fontaineTheta (𝒪[C]) p (((frobeniusEquiv p (PreTilt (𝒪[C]) p))^[j + 1]) a) = 0) :
    (frobeniusEquiv p (PreTilt (𝒪[C]) p)).symm (mu p ε) ∣ a :=
  Ideal.mem_span_singleton.mp ((mem_span_frobeniusEquiv_symm_mu_iff ε hε).mpr ha)

/-- The ideal $`(\mu)` does not depend on the choice of {lean}`ε`: any two admissible compatible
systems of roots of unity give the same ideal. -/
theorem span_mu_eq_span_mu (ε ε' : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (hε' : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε')) p) :
    Ideal.span {mu p ε} = Ideal.span {mu p ε'} := by
  ext a
  rw [mem_span_mu_iff ε hε, mem_span_mu_iff ε' hε']

/-- Any two admissible choices of {lean}`ε` give associated elements $`\mu`. -/
theorem associated_mu (ε ε' : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p)
    (hε' : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε')) p) :
    Associated (mu p ε) (mu p ε') :=
  Ideal.span_singleton_eq_span_singleton.mp (span_mu_eq_span_mu ε ε' hε hε')

/-- *The infinite Witt specialization kernel.* The ideals $`(\xi_r)`, $`r \ge 1`, intersect in
$`(\mu)`. In Bhatt–Morrow–Scholze, Lemma 3.23, this is the kernel of
$`\theta_\infty \colon A_{\inf} \to W(O_C)`. -/
theorem iInf_span_xiLevel_eq_span_mu (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) :
    (⨅ (r : ℕ) (_ : 1 ≤ r), Ideal.span {xiLevel p ε r}) = Ideal.span {mu p ε} := by
  refine le_antisymm (fun a ha ↦ (mem_span_mu_iff ε hε).mpr fun j ↦ ?_)
    (le_iInf₂ fun r _ ↦ span_mu_le_span_xiLevel p ε r)
  simp only [Submodule.mem_iInf] at ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (ha (j + 1) (Nat.le_add_left 1 j))
  rw [iterate_map_mul, map_mul,
    fontaineTheta_iterate_frobeniusEquiv_xiLevel_eq_zero ε (fontaineTheta_xi_eq_zero ε hε)
      (Nat.lt_succ_self j), zero_mul]

end PerfectoidField

end PreTilt
