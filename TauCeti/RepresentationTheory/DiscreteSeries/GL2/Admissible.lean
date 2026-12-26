/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.GKModule
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Admissible
import scripts.DocRoles

set_option doc.verso true

/-!
# Admissibility of the discrete series of $`\operatorname{GL}_2(\mathbb{R})`

The discrete series $`D_k(\mu)` is a $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-submodule of the module
of all compact weights, whose $`O(2)`-action has finite multiplicities
({name}`TauCeti.CompactWeightModule.hasFiniteMultiplicities_orthogonalRep`). Hence $`D_k(\mu)` is an
admissible $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module. For $`k \ge 1` it is moreover irreducible
({name}`TauCeti.isIrreducible_discreteSeriesGKModule`), hence finitely generated over
$`\mathfrak{gl}_2(\mathbb{C})`, so it is a Harish-Chandra module.

## Main results

* {forward}`TauCeti.hasFiniteMultiplicities_discreteSeriesGKModule`: $`D_k(\mu)` is an admissible
  $`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-module.
* {forward}`TauCeti.isHarishChandraModule_discreteSeriesGKModule`: for $`k \ge 1`, $`D_k(\mu)` is a
  Harish-Chandra module: admissible and finitely generated over $`\mathfrak{gl}_2(\mathbb{C})`.

## References

* A. W. Knapp, _Local Langlands correspondence: the Archimedean case_, in _Motives_, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

open Representation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- *$`D_k(\mu)` is admissible*: its $`O(2)`-action has finite multiplicities, as a
$`(\mathfrak{gl}_2(\mathbb{C}), O(2))`-submodule of the compact weights. -/
theorem hasFiniteMultiplicities_discreteSeriesGKModule (k : ℕ) (μ : ℂ) :
    (discreteSeriesGKModule k μ).ρ.HasFiniteMultiplicities := by
  -- `discreteSeriesGKModule` is not exposed, so its action is identified with that of the
  -- compact weights through `discreteSeriesGKModule_ρ_apply_coe` rather than by unfolding.
  let ι : IntertwiningMap (discreteSeriesGKModule k μ).ρ
      (CompactWeightModule.orthogonalRep (k : ℂ) μ) :=
    ⟨(discreteSeries k μ).incl.toLinearMap, fun g ↦ LinearMap.ext fun v ↦
      discreteSeriesGKModule_ρ_apply_coe k μ g v⟩
  exact CompactWeightModule.hasFiniteMultiplicities_orthogonalRep.of_injective ι
    Subtype.val_injective

/-- *$`D_k(\mu)` is a Harish-Chandra module* for $`k \ge 1`: it is admissible and, being
irreducible, finitely generated over $`\mathfrak{gl}_2(\mathbb{C})`. -/
theorem isHarishChandraModule_discreteSeriesGKModule {k : ℕ} (hk : 1 ≤ k) (μ : ℂ) :
    (discreteSeriesGKModule k μ).IsHarishChandraModule :=
  (isIrreducible_discreteSeriesGKModule hk μ).isHarishChandraModule_iff.2
    (hasFiniteMultiplicities_discreteSeriesGKModule k μ)

end TauCeti
