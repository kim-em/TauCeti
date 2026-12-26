/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Compact.Intertwiner.CompactOperator
import scripts.DocRoles

set_option doc.verso true

/-!
# The equivariant index of averaged approximations

Let a compact group $`G` act on Hilbert spaces $`E` and $`F` by strongly continuous unitary
representations $`\pi` and $`\rho`, and let $`T_0`, a continuous intertwiner from $`\pi` to $`\rho`,
be an equivariant Fredholm operator. An operator $`T`, a continuous $`\Bbbk`-linear map from $`E` to
$`F`, that approximates $`T_0` need not commute with the actions, so it has no equivariant index of
its own. Its Haar average {name}`ContRepresentation.averageIntertwiner` applied to π, hπ, ρ, hρ and
T, $`v \mapsto \int \rho(g^{-1})(T(\pi(g)(v)))\, dg`, does. This file shows that the average
inherits the equivariant index of $`T_0` in the two ways $`T` can be close to $`T_0`:

* *In operator norm.* Averaging over unitary representations is a contraction that fixes $`T_0`
  ({name}`ContRepresentation.norm_averageOperator_sub_le_of_isUnitary`), so the average of $`T` is
  at least as close to $`T_0` as $`T` is. By the local constancy of the equivariant index
  ({name}`ContIntertwiningMap.exists_pos_equivariantIndex_eq_of_norm_sub_lt`), there is an
  $`\varepsilon > 0` such that the average of every $`T` with $`\|T - T_0\| < \varepsilon` is
  Fredholm with the equivariant index of $`T_0`
  ({forward}`ContIntertwiningMap.exists_pos_equivariantIndex_averageIntertwiner_eq_of_norm_sub_lt`).
* *Up to a compact operator.* If $`T - T_0` is compact, then the average of $`T` is $`T_0` plus the
  average of $`T - T_0`, which is a compact intertwining map
  ({name}`ContRepresentation.isCompactOperator_averageOperator`). Compact equivariant perturbations
  keep the equivariant index
  ({name}`ContIntertwiningMap.equivariantIndex_add_of_isCompactOperator`), so the average of $`T`
  has the equivariant index of $`T_0`
  ({forward}`ContIntertwiningMap.exists_equivariantIndex_averageIntertwiner_eq_of_isCompactOperator_sub`).

For an elliptic operator $`T_0` commuting with a compact group action on bundles over a compact
manifold, realized from the Sobolev space $`H^m` to $`L^2` with the invariant metrics and density,
the first statement is how non-equivariant approximations of $`T_0` are made equivariant without
changing the index, as in the proof of the multiplicativity of the index for external products. The
operators are bounded between fixed Hilbert spaces, for instance a graph space of $`T_0` and $`L^2`,
on which the action is unitary.

## Main statements

* {forward}`ContIntertwiningMap.exists_pos_equivariantIndex_averageIntertwiner_eq_of_norm_sub_lt`:
  averages of operators close to $`T_0` in operator norm have the equivariant index of $`T_0`.
* {forward}`ContIntertwiningMap.exists_equivariantIndex_averageIntertwiner_eq_of_isCompactOperator_sub`:
  averages of compact perturbations of $`T_0` are Fredholm with the equivariant index of $`T_0`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §5, for averaging operators over a compact group in the closure of the calculus.
-/

public section

open ContRepresentation

namespace ContIntertwiningMap

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}
  (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)
  (hπu : π.IsUnitary) (hρu : ρ.IsUnitary)

include hπu hρu

/-- *Averages of norm approximations keep the equivariant index.* For an equivariant Fredholm
operator {lean}`T₀` between strongly continuous unitary representations of a compact group on
Hilbert spaces, there is an $`\varepsilon > 0` such that the Haar average of every operator $`T`
with $`\|T - T_0\| < \varepsilon` is Fredholm with the equivariant index of {lean}`T₀`. -/
theorem exists_pos_equivariantIndex_averageIntertwiner_eq_of_norm_sub_lt (T₀ : π →ⁱL ρ)
    (h₀ : T₀.toContinuousLinearMap.IsFredholm) :
    ∃ ε > 0, ∀ T : E →L[𝕜] F, ‖T - T₀.toContinuousLinearMap‖ < ε →
      ∃ hT : (averageIntertwiner π hπ ρ hρ T).toContinuousLinearMap.IsFredholm,
        (averageIntertwiner π hπ ρ hρ T).equivariantIndex hT hπ hρ =
          T₀.equivariantIndex h₀ hπ hρ := by
  obtain ⟨ε, hε, h⟩ := exists_pos_equivariantIndex_eq_of_norm_sub_lt hπ hρ hπu hρu T₀ h₀
  refine ⟨ε, hε, fun T hT ↦ h _ ?_⟩
  rw [toContinuousLinearMap_averageIntertwiner]
  exact (norm_averageOperator_sub_le_of_isUnitary π hπ ρ hρ hπu hρu T T₀).trans_lt hT

/-- *Averages of compact perturbations keep the equivariant index.* For an equivariant Fredholm
operator {lean}`T₀` between strongly continuous unitary representations of a compact group on
Hilbert spaces, the Haar average of every operator {lean}`T` with $`T - T_0` compact is Fredholm
with the equivariant index of {lean}`T₀`. -/
theorem exists_equivariantIndex_averageIntertwiner_eq_of_isCompactOperator_sub (T₀ : π →ⁱL ρ)
    (h₀ : T₀.toContinuousLinearMap.IsFredholm) {T : E →L[𝕜] F}
    (hT : IsCompactOperator (T - T₀.toContinuousLinearMap)) :
    ∃ hT' : (averageIntertwiner π hπ ρ hρ T).toContinuousLinearMap.IsFredholm,
      (averageIntertwiner π hπ ρ hρ T).equivariantIndex hT' hπ hρ =
        T₀.equivariantIndex h₀ hπ hρ := by
  -- The average of `T` is `T₀` plus the compact intertwining map `C`, the average of `T - T₀`.
  set C := averageIntertwiner π hπ ρ hρ (T - T₀.toContinuousLinearMap)
  have hC : IsCompactOperator C.toContinuousLinearMap := by
    rw [toContinuousLinearMap_averageIntertwiner]
    exact isCompactOperator_averageOperator π hπ ρ hρ hT
  have hsum : averageIntertwiner π hπ ρ hρ T = T₀ + C := by
    ext v
    simp [C, averageOperator_sub]
  have hF : (T₀ + C).toContinuousLinearMap.IsFredholm := h₀.add_of_isCompactOperator hC
  refine ⟨by rw [hsum]; exact hF, ?_⟩
  rw [equivariantIndex_congr hsum _ hF]
  exact equivariantIndex_add_of_isCompactOperator hπ hρ hπu hρu h₀ hC

end ContIntertwiningMap
