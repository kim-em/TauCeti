/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Algebra
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.Wkp.CompactSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior products in $`W^{k,p}(\Omega)` for $`k p > \dim E`

Let $`E` be a finite-dimensional real inner product space of dimension $`n`, let
$`\Omega \subseteq E` be open, and let $`k p > n`. On an arbitrary open set $`\Omega` the space
$`W^{k,p}(\Omega)` need not be closed under multiplication, since nothing controls the behaviour of
its elements near $`\partial\Omega`. Away from the boundary it is: if $`u, v \in W^{k,p}(\Omega)`
and $`Q` is open with compact closure inside $`\Omega`, then the pointwise product $`u v` restricted
to $`Q` lies in $`W^{k,p}(Q)` ({forward}`TauCeti.Wkp.exists_value_ae_eq_mul_of_isCompact_closure`).

This is the interior form of the algebra property of $`W^{k,p}(E)`
({name}`TauCeti.Wkp.mulOfFinrankLtL`), and it is what the algebra property of Sobolev sections on a
compact manifold, read in finitely many charts, needs.

## The argument

On $`Q`, each of $`u` and $`v` agrees with an element of $`W^{k,p}(E)`, its product with a smooth
cutoff equal to $`1` near $`\operatorname{closure}(Q)`, extended by zero
({name}`TauCeti.Wkp.exists_value_ae_eq_of_isCompact_closure`). The product of the two extensions is
in $`W^{k,p}(E)`, and its restriction to $`Q` has value $`u v` there.

## Main results

* {forward}`TauCeti.Wkp.exists_value_ae_eq_mul_of_isCompact_closure`: the interior algebra property.
* {forward}`TauCeti.Wkp.exists_value_ae_eq_prod_of_isCompact_closure`: its form for finite products.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- *Interior products in $`W^{k,p}(\Omega)`.* Let $`k p > \dim E`, let {lean}`Ω` be open and let
{lean}`Q` be open with compact closure inside {lean}`Ω`. For $`u, v \in W^{k,p}(\Omega)`, the
pointwise product of their values restricted to {lean}`Q` is the value of an element of
$`W^{k,p}(Q)`. No regularity of $`\partial\Omega` is assumed. -/
theorem exists_value_ae_eq_mul_of_isCompact_closure (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    {Ω Q : Opens E} (hQc : IsCompact (closure (Q : Set E))) (hQΩ : closure (Q : Set E) ⊆ Ω)
    (u v : Wkp (volume : Measure E) Ω p k) :
    ∃ w : Wkp (volume : Measure E) Q p k,
      (value k w : E → ℝ) =ᵐ[volume.restrict (Q : Set E)] fun x ↦ value k u x * value k v x := by
  obtain ⟨_, -, hext⟩ := exists_value_ae_eq_of_isCompact_closure (mu := volume) (p := p) hQc hQΩ k
  obtain ⟨g, hg, -⟩ := hext u
  obtain ⟨g', hg', -⟩ := hext v
  refine ⟨restrictL le_top k (mulOfFinrankLtL hk g g'), ?_⟩
  filter_upwards [value_restrictL_ae le_top k (mulOfFinrankLtL hk g g'),
    ae_restrict_of_ae (value_mulOfFinrankLtL_ae hk g g'), hg, hg'] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

/-- *Interior finite products in $`W^{k,p}(\Omega)`.* Let $`k p > \dim E`, let {lean}`Ω` be open,
let {lean}`Q` be open with compact closure inside {lean}`Ω`, and let {lean}`s` be a nonempty finite
set of indices. For $`u l \in W^{k,p}(\Omega)`, the pointwise product of the values of the $`u(l)`,
$`l \in s`, restricted to {lean}`Q` is the value of an element of $`W^{k,p}(Q)`. No regularity of
$`\partial\Omega` is assumed. -/
theorem exists_value_ae_eq_prod_of_isCompact_closure (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    {Ω Q : Opens E} (hQc : IsCompact (closure (Q : Set E))) (hQΩ : closure (Q : Set E) ⊆ Ω)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (u : ι → Wkp (volume : Measure E) Ω p k) :
    ∃ w : Wkp (volume : Measure E) Q p k,
      (value k w : E → ℝ) =ᵐ[volume.restrict (Q : Set E)] fun x ↦ ∏ l ∈ s, value k (u l) x := by
  obtain ⟨_, -, hext⟩ := exists_value_ae_eq_of_isCompact_closure (mu := volume) (p := p) hQc hQΩ k
  -- Extend each `u l` from `Q` to an element of `W^{k,p}(E)`, and multiply the extensions.
  choose g hg _ using fun l ↦ hext (u l)
  obtain ⟨w, hw⟩ := exists_value_ae_eq_prod_of_finrank_lt_mul hk hs g
  refine ⟨restrictL le_top k w, ?_⟩
  filter_upwards [value_restrictL_ae le_top k w, ae_restrict_of_ae hw,
    (Filter.eventually_all_finset s).2 fun l _ ↦ hg l] with x h₁ h₂ h₃
  rw [h₁, h₂]
  exact Finset.prod_congr rfl h₃

end Wkp

end TauCeti
