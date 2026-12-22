/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Perturbation
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
import scripts.DocRoles

set_option doc.verso true

/-!
# The perturbation lemma for complete filtered contractions

The basic perturbation lemma ({name}`TauCeti.LinearSpecialContraction.perturb`) applies to a special
contraction $`(i, p, h)` of $`(M, d_M)` onto $`(N, d_N)` and a perturbation $`\delta` as soon as
$`1 + \delta h` is invertible. Its perturbation operator $`X = (1 + \delta h)^{-1} \delta` is the
geometric series $`\sum_n (-1)^n (\delta h)^n \delta`, and there are two standard regimes in which
that series makes sense:

* it is _pointwise finite_ when $`\delta h` is locally nilpotent, for instance when $`\delta` lowers
  an exhaustive increasing filtration preserved by $`h`; this is
  {name}`Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero`;
* it is _convergent_ when $`M` carries a complete separated descending filtration
  $`M = F 0 \supseteq F 1 \supseteq \cdots` which $`h` preserves and $`\delta` raises,
  $`\delta(F(n)) \subseteq F(n + 1)`.

This file treats the second, complete filtered, regime. There $`1 + \delta h` is invertible, the
perturbation operator raises the filtration and is the limit of the partial sums of its geometric
series, and the perturbed homotopy again preserves the filtration, so that the perturbed contraction
satisfies the same hypotheses and perturbations can be iterated. The typical example is a
contraction of a bar construction completed with respect to tensor length, whose filtration is
complete by
{name (scope := "TauCeti.LinearAlgebra.TensorCoalgebra.Completed.Basic")}`TauCeti.CompletedTensorWords.isCompleteFiltration_filtration`.
Completeness is only used to invert $`1 + \delta h`; the other results assume a descending
filtration and invertibility.

## Main results

* {forward}`TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_isCompleteFiltration`:
  $`1 + \delta h` is invertible, so the basic perturbation lemma applies.
* {forward}`TauCeti.LinearSpecialContraction.perturbationSeries_apply_sub_sum_mem`: the perturbation
  operator is the limit of the partial sums of $`\sum_n (-1)^n (\delta h)^n \delta`.
* {forward}`TauCeti.LinearSpecialContraction.perturbationSeries_apply_mem`: the perturbation
  operator raises the filtration.
* {forward}`TauCeti.LinearSpecialContraction.map_perturb_homotopy_le`: the perturbed homotopy
  $`h - h X h` preserves the filtration.

## References

* V. K. A. M. Gugenheim, L. A. Lambe, and J. D. Stasheff, *Perturbation theory in differential
  homological algebra II*, Illinois Journal of Mathematics 35 (1991), 357--373.
* M. Crainic, _On the perturbation lemma, and deformations_, Section 2.
-/

public section

namespace TauCeti.LinearSpecialContraction

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN)
  (δ : Module.End R M) {F : ℕ → Submodule R M}

/-- If $`h` preserves a filtration and {lean}`δ` raises it, then $`\delta h` raises it. -/
private theorem map_mul_homotopy_le (hh : ∀ n, (F n).map c.homotopy ≤ F n)
    (hδ : ∀ n, (F n).map δ ≤ F (n + 1)) (n : ℕ) : (F n).map (δ * c.homotopy) ≤ F (n + 1) := by
  rw [Module.End.mul_eq_comp, Submodule.map_comp]
  exact (Submodule.map_mono (hh n)).trans (hδ n)

variable (hF0 : F 0 = ⊤) (hh : ∀ n, (F n).map c.homotopy ≤ F n)
  (hδ : ∀ n, (F n).map δ ≤ F (n + 1))
include hF0 hh hδ

/-- *Invertibility in the complete filtered regime.* If {lean}`M` carries a complete separated
filtration with {lean}`F 0 = ⊤`, preserved by the homotopy $`h` and raised by the perturbation
{lean}`δ`, then $`1 + \delta h` is invertible, so the basic perturbation lemma
{name}`LinearSpecialContraction.perturb` applies to {lean}`δ`. -/
theorem isUnit_one_add_mul_homotopy_of_isCompleteFiltration (hF : IsCompleteFiltration F) :
    IsUnit (1 + δ * c.homotopy) :=
  hF.isUnit_one_add hF0 (c.map_mul_homotopy_le δ hh hδ)

variable (hanti : Antitone F) (hU : IsUnit (1 + δ * c.homotopy))
include hanti hU

/-- *The perturbation operator is the sum of its geometric series.* If $`1 + \delta h` is invertible
(on a complete filtration, by {name}`isUnit_one_add_mul_homotopy_of_isCompleteFiltration`), then on
{lean}`z ∈ F m` the perturbation operator $`X = (1 + \delta h)^{-1} \delta` differs from the partial
sum $`\sum_{j < n} (-1)^j (\delta h)^j \delta z` by an element of {lean}`F (m + 1 + n)`. -/
theorem perturbationSeries_apply_sub_sum_mem {m : ℕ} {z : M} (hz : z ∈ F m) (n : ℕ) :
    c.perturbationSeries δ z - ∑ j ∈ Finset.range n, ((-(δ * c.homotopy)) ^ j) (δ z) ∈
      F (m + 1 + n) := by
  rw [perturbationSeries_def, mul_apply_eq_comp]
  exact Module.End.ringInverse_one_add_apply_sub_sum_mem hanti hF0
    (c.map_mul_homotopy_le δ hh hδ) hU (hδ m ⟨z, hz, rfl⟩) n

omit hU in
/-- The perturbation operator $`X = (1 + \delta h)^{-1} \delta` raises the filtration. -/
theorem perturbationSeries_apply_mem {m : ℕ} {z : M} (hz : z ∈ F m) :
    c.perturbationSeries δ z ∈ F (m + 1) := by
  rw [perturbationSeries_def, mul_apply_eq_comp]
  exact Module.End.ringInverse_one_add_apply_mem hanti hF0 (c.map_mul_homotopy_le δ hh hδ)
    (hδ m ⟨z, hz, rfl⟩)

/-- The perturbed homotopy $`h - h X h` preserves the filtration, so the perturbed contraction again
satisfies the hypotheses of the complete filtered perturbation lemma. -/
theorem map_perturb_homotopy_le (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) (n : ℕ) :
    (F n).map (c.perturb δ hsq hU).homotopy ≤ F n := by
  rintro _ ⟨z, hz, rfl⟩
  have hhz : c.homotopy z ∈ F n := hh n ⟨z, hz, rfl⟩
  have hX : c.perturbationSeries δ (c.homotopy z) ∈ F n :=
    hanti (Nat.le_succ n) (c.perturbationSeries_apply_mem δ hF0 hh hδ hanti hhz)
  rw [perturb_homotopy, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact sub_mem hhz (hh n ⟨_, hX, rfl⟩)

end TauCeti.LinearSpecialContraction
