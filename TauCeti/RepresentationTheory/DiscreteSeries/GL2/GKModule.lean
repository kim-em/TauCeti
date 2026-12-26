/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.Irreducible
public import TauCeti.RepresentationTheory.GKModule.Irreducible
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The discrete series of $`\operatorname{GL}_2(\mathbb{R})` as a
$`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module

The weights $`|\mathcal{l}| \ge k`, $`\ell \equiv k \pmod 2` of the discrete series $`D_k(\mu)` form
a symmetric set, so $`D_k(\mu)` is stable under the action
{name}`TauCeti.CompactWeightModule.orthogonalRep` of $`O(2)` on the compact weights: a rotation
$`r_{\theta}` acts on $`v_{\mathcal{l}}` by $`e^{i\ell\theta}`, and a reflection interchanges the
two rays. This makes $`D_k(\mu)` a $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-submodule of the module of
all compact weights, hence a $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module. For $`k \ge 1` it is
irreducible: a $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-submodule is a Lie submodule stable under the
reflection $`A = \operatorname{diag}(1, -1)`, so {name}`TauCeti.eq_bot_or_eq_discreteSeries`
applies. Hence it is finitely generated over $`\mathfrak{gl}_2(\mathbb{C})`.

## Main definitions

* {forward_lean}`TauCeti.discreteSeriesGKSubmodule k μ`: $`D_k(\mu)` as a
  $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-submodule of
  {forward_lean}`TauCeti.CompactWeightModule.gkModule k μ`.
* {forward_lean}`TauCeti.discreteSeriesGKModule k μ`: the
  $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module $`D_k(\mu)`, on which $`O(2)` acts by
  {name}`TauCeti.CompactWeightModule.orthogonalRep`
  ({forward}`TauCeti.discreteSeriesGKModule_ρ_apply_coe`).

## Main statements

* {forward}`TauCeti.isIrreducible_discreteSeriesGKModule`: for $`k \ge 1`, $`D_k(\mu)` is an
  irreducible $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module.
* {forward}`TauCeti.exists_lieSpan_eq_top_discreteSeries`: for $`k \ge 1`, $`D_k(\mu)` is generated
  over $`\mathfrak{gl}_2(\mathbb{C})` by a finite set.

## References

* A. W. Knapp, _Local Langlands correspondence: the Archimedean case_, in _Motives_, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- *The discrete series $`D_k(\mu)` as a $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-submodule* of the
module of all compact weights: $`O(2)` preserves its symmetric set of weights. -/
def discreteSeriesGKSubmodule (k : ℕ) (μ : ℂ) :
    GKSubmodule (CompactWeightModule.gkModule (k : ℂ) μ) where
  toLieSubmodule := discreteSeries k μ
  apply_mem g _ hv := mem_discreteSeries_iff.2 <| by
    rw [CompactWeightModule.gkModule_ρ]
    exact CompactWeightModule.equivFinsupp_orthogonalRep_mem_supported
      (fun _ ↦ neg_mem_discreteSeriesWeights_iff) g (mem_discreteSeries_iff.1 hv)

/-- The underlying Lie submodule of {lean}`TauCeti.discreteSeriesGKSubmodule k μ` is $`D_k(\mu)`. -/
@[simp]
theorem toLieSubmodule_discreteSeriesGKSubmodule (k : ℕ) (μ : ℂ) :
    (discreteSeriesGKSubmodule k μ).toLieSubmodule = discreteSeries k μ :=
  (rfl)

/-- *The $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module $`D_k(\mu)`*: the discrete series with the
action of $`O(2)` by $`r_{\theta} v_{\ell} = e^{i\ell\theta} v_{\ell}` and
$`A v_{\mathcal{l}} = v_{-\mathcal{l}}`, covariant for the conjugation action of $`O(2)` on
$`\mathfrak{gl}_2(\mathbb{C})`. -/
def discreteSeriesGKModule (k : ℕ) (μ : ℂ) :
    GKModule (orthogonalAd (Fin 2)) (discreteSeries k μ) :=
  (CompactWeightModule.gkModule (k : ℂ) μ).submodule (discreteSeriesGKSubmodule k μ)

/-- $`O(2)` acts on {lean}`TauCeti.discreteSeriesGKModule k μ` by
{name}`TauCeti.CompactWeightModule.orthogonalRep`. -/
@[simp]
theorem discreteSeriesGKModule_ρ_apply_coe (k : ℕ) (μ : ℂ) (g : Matrix.orthogonalGroup (Fin 2) ℝ)
    (v : discreteSeries k μ) :
    ((discreteSeriesGKModule k μ).ρ g v : CompactWeightModule (k : ℂ) μ) =
      CompactWeightModule.orthogonalRep (k : ℂ) μ g v :=
  (GKModule.submodule_ρ_apply_coe (M := CompactWeightModule.gkModule (k : ℂ) μ)
    (N := discreteSeriesGKSubmodule k μ) g v).trans (by rw [CompactWeightModule.gkModule_ρ])

/-- *$`D_k(\mu)` is an irreducible $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module* for $`k \ge 1`:
its only $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-submodules are $`\bot` and $`\top`. -/
theorem isIrreducible_discreteSeriesGKModule {k : ℕ} (hk : 1 ≤ k) (μ : ℂ) :
    (discreteSeriesGKModule k μ).IsIrreducible := by
  rw [discreteSeriesGKModule]
  have : Nontrivial (discreteSeriesGKSubmodule k μ).toLieSubmodule := by
    rw [toLieSubmodule_discreteSeriesGKSubmodule]
    exact nontrivial_discreteSeries k μ
  refine CompactWeightModule.isIrreducible_submodule_of_reflection fun _ hN hrefl ↦ ?_
  rw [toLieSubmodule_discreteSeriesGKSubmodule] at hN ⊢
  exact eq_bot_or_eq_discreteSeries hk hN hrefl

/-- *$`D_k(\mu)` is finitely generated over $`\mathfrak{gl}_2(\mathbb{C})`* for $`k \ge 1`, since it
is an irreducible $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module. -/
theorem exists_lieSpan_eq_top_discreteSeries {k : ℕ} (hk : 1 ≤ k) (μ : ℂ) :
    ∃ s : Finset (discreteSeries k μ),
      LieSubmodule.lieSpan ℂ (Matrix (Fin 2) (Fin 2) ℂ) (s : Set (discreteSeries k μ)) = ⊤ :=
  (isIrreducible_discreteSeriesGKModule hk μ).exists_lieSpan_eq_top

end TauCeti
