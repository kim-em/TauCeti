/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.DegreeOneForm
public import TauCeti.Topology.Algebra.Group.Profinite.Free.BasisModification.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# The span statement at the dyadic normal form of odd rank

Let {forward_lean (ns := TauCeti.freeProP)}`F = freeProP 2 (Fin n)` be the free pro-$`2` group on an
odd number $`n` of generators, and let $`\rho \in gr_1(F)` be the class of Labute's normal-form word
$`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` with $`f \ge 2`, which is
$`\pi \xi_1 + [\xi_2, \xi_3] + \cdots + [\xi_{n-1}, \xi_n]`. For every $`m \ge 1` the image of the
basis-modification map $`\delta_{\rho} : gr_m(F)^n \to gr_{m+1}(F)` together with the tail
$`T_{m+1}(\rho)`, spanned by the $`2`-powers $`\pi^{m+1} \xi_i` for $`i \ge 2`, is all of
$`gr_{m+1}(F)`:

  $`gr_{m+1}(F) = \operatorname{Im} \delta_{\rho} + T_{m+1}(\rho)`.

This is the dyadic span statement of Labute's successive-approximation argument for the relators
with $`q = 2` of odd rank: the class in $`gr_{m+1}(F)` of a discrepancy between two relators with
class $`\rho` is the class of a basis modification up to the classes of the powers $`x_i^{2^{m+1}}`,
$`i \ge 2`, which the argument carries along rather than absorbs; in Labute's proof they give rise
to the factor $`x_2^{2^f}` of the normal form. It is the instance of
{name}`TauCeti.freeProP.range_basisModificationDelta_sup_gradedPowIterSpan_compl_eq_top_two` at
$`x_1`: the degree-one form of $`\rho` is nondegenerate, and its column at the first coordinate
character is the vector of $`2`-power coefficients of $`\rho`, since $`x_1` is the only generator
with a $`2`-power coefficient and the first coordinate character is orthogonal to the others, with
$`B_{\rho}(\chi_1, \chi_1) = c_1`; the spanning powers $`\pi^{m+1} \xi_i`, $`i \ne 1`, all lie in
the tail $`T_{m+1}(\rho)`.

## Main results

* {forward (full := TauCeti.freeProP.range_basisModificationDelta_sup_basisModificationTail_eq_top_demushkinWordTwoOdd)}`freeProP.range_basisModificationDelta_sup_basisModificationTail_eq_top_demushkinWordTwoOdd`:
  $`gr_{m+1}(F) = \operatorname{Im} \delta_{\rho} + T_{m+1}(\rho)` for the class $`\rho` of
  $`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)`.

## References

* J. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §3,
  Proposition 5 and the proof of Theorem 3.
-/

public section

namespace TauCeti

-- Preferring the ring path keeps a single additive structure on `ZMod 2`, so that the degree-one
-- form below is stated over the module structure of `ZMod 2` on itself.
attribute [local instance 2000] Ring.toAddCommGroup

namespace freeProP

variable {n : ℕ}

/-- *The dyadic span statement at the normal form of odd rank* (Labute, Proposition 5, the case
$`q = 2`). Let {lean}`n` be odd, $`f \ge 2`, and let $`\rho \in gr_1(F)` be the class of
$`x_1^2 x_2^{2^f} (x_2, x_3) \cdots (x_{n-1}, x_n)` in the free pro-$`2` group $`F` on {lean}`n`
generators. Then for every $`m \ge 1`
$`gr_{m+1}(F) = \operatorname{Im} \delta_{\rho} + T_{m+1}(\rho)`, the tail $`T_{m+1}(\rho)` being
spanned by the $`2`-powers $`\pi^{m+1} \xi_i` of the generator classes other than $`\xi_1`. -/
theorem range_basisModificationDelta_sup_basisModificationTail_eq_top_demushkinWordTwoOdd
    (hn : Odd n) {f : ℕ} (hf : 2 ≤ f) {m : ℕ} (hm : 1 ≤ m) :
    LinearMap.range (basisModificationDelta 2 (Fin n) hm
        (gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨demushkinWordTwoOdd f n (freeProPGen 2 n),
          demushkinWordTwoOdd_mem_pLowerCentralSeries_one (zero_lt_two.trans_le hf) n _⟩)) ⊔
      basisModificationTail 2 (Fin n)
        (gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨demushkinWordTwoOdd f n (freeProPGen 2 n),
          demushkinWordTwoOdd_mem_pLowerCentralSeries_one (zero_lt_two.trans_le hf) n _⟩)
        (m + 1) = ⊤ := by
  have hn0 : 0 < n := hn.pos
  have hf0 : 0 < f := zero_lt_two.trans_le hf
  set ρ := gradedMk 2 (freeProP 2 (Fin n)) 1 ⟨demushkinWordTwoOdd f n (freeProPGen 2 n),
    demushkinWordTwoOdd_mem_pLowerCentralSeries_one (zero_lt_two.trans_le hf) n _⟩ with hρ
  -- Every generator other than `x₁` has vanishing `2`-power coefficient.
  have hc (k : Fin n) (hk : k ≠ ⟨0, hn0⟩) : (degreeOneBasis 2 (Fin n)).repr ρ (Sum.inl k) = 0 :=
    (degreeOneBasis_repr_gradedMk_demushkinWordTwoOdd_inl_eq_zero_iff hf k).2
      fun h ↦ hk (Fin.ext h)
  -- The general dyadic statement at `i₁ = x₁`.
  have h : LinearMap.range (basisModificationDelta 2 (Fin n) hm ρ) ⊔
      gradedPowIterSpan 2 (Fin n) {(⟨0, hn0⟩ : Fin n)}ᶜ (m + 1) = ⊤ := by
    refine range_basisModificationDelta_sup_gradedPowIterSpan_compl_eq_top_two hm ?_ fun i ↦ ?_
    · rw [span_range_degreeOneDeriv_eq_top_iff_nondegenerate_degreeOneForm]
      exact nondegenerate_degreeOneForm_demushkinWordTwoOdd hn hf0
    · -- The column of the form at `χ₁`: `B_ρ(χ₁, χ₁) = (2 choose 2) c₁ = c₁`, and for `i ≠ 1`
      -- the entry `χ_i(x₁)` and the coefficient of `π ξ_i` both vanish.
      by_cases hi : i = ⟨0, hn0⟩
      · rw [hi, degreeOneForm_dualBasis_self, Nat.choose_self, one_smul]
      · rw [hc i hi, hρ, degreeOneForm_gradedMk_demushkinWordTwoOdd_dualBasis_zero hn0 hf0,
          toMul_dualBasis_freeProPGen, ite_eq_right fun h ↦ hi (Fin.ext h)]
  -- Its spanning set `{i ≠ 1}` lies in the tail `T_{m+1}(ρ)`.
  rw [basisModificationTail_def]
  exact top_le_iff.1
    (h.ge.trans (sup_le_sup_left (gradedPowIterSpan_mono (fun i hi ↦ hc i hi) _) _))

end freeProP

end TauCeti
