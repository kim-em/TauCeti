/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.DyadicCoordinate
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ProcyclicProdCoordinate
public import TauCeti.Topology.Algebra.Module.ModuleTopology

set_option doc.verso true

/-!
# Topology of the power-series coordinates with finite group-ring coefficients

For a finite discrete group $`C` and an infinite procyclic pro-$`p` group $`\Gamma`, the coordinate
a $`\mathbb{Z}_p`-algebra isomorphism
$`\mathbb{Z}_p[C][\![X]\!] \simeq \mathbb{Z}_p[[C \times \Gamma]]` is a homeomorphism. Give the
finite free coefficient module $`\mathbb{Z}_p[C]` its module topology and the power-series ring its
coefficientwise topology. These are identified with the inverse-limit topology on the completed
group algebra. No commutativity assumption on $`C` is needed. The same holds for the two-variable
coordinate a $`\mathbb{Z}_p`-algebra isomorphism
$`\mathbb{Z}_p[C][\![X_0, X_1]\!] \simeq \mathbb{Z}_p[[C \times (G \times H)]]` of a product of two
infinite procyclic pro-$`p` groups.

The dyadic coordinate for a group topologically isomorphic to $`C_2 \times \mathbb{Z}_2` has the
same property. This permits transport of compact modules between the completed group algebra and the
power-series model over $`\mathbb{Z}_2[C_2]`, retaining their topology as well as their algebraic
structure.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), Section 4.
-/

public section

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

namespace TauCeti.completedGroupAlgebra

section Product

variable {p : ℕ} [Fact p.Prime] (C : Type*) [Group C] [TopologicalSpace C] [DiscreteTopology C]
  [Finite C] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [IsMulCommutative Γ] [TotallyDisconnectedSpace Γ] [Infinite Γ] (hΓ : IsProP p Γ) {γ : Γ}
  (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)
  [TopologicalSpace (MonoidAlgebra ℤ_[p] C)] [IsModuleTopology ℤ_[p] (MonoidAlgebra ℤ_[p] C)]

/-- Applying a continuous coordinate a $`\mathbb{Z}_p`-algebra isomorphism
$`\mathbb{Z}_p[\![\sigma]\!] \simeq \mathbb{Z}_p[[K]]` to the coefficient series of
$`\mathbb{Z}_p[C][\![\sigma]\!] \cong \mathbb{Z}_p[\![\sigma]\!][C]` and identifying
$`\mathbb{Z}_p[[K]][C]` with $`\mathbb{Z}_p[[C \times K]]` gives a continuous map, for the module
topology on $`\mathbb{Z}_p[C]` and the coefficientwise topology on its power series. -/
private theorem continuous_mvPowerSeriesAlgEquiv_symm_trans {σ K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (f : MvPowerSeries σ ℤ_[p] ≃ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] K)
    (hf : Continuous f) :
    Continuous ((MonoidAlgebra.mvPowerSeriesAlgEquiv ℤ_[p] ℤ_[p] C σ).symm.trans
      ((MonoidAlgebra.mapAlgEquiv ℤ_[p] C f).trans (monoidAlgebraProdEquiv ℤ_[p] C K))) := by
  classical
  let := Fintype.ofFinite C
  let s := (MonoidAlgebra.mvPowerSeriesAlgEquiv ℤ_[p] ℤ_[p] C σ).symm
  have hc (c : C) : Continuous fun ψ : MvPowerSeries σ (MonoidAlgebra ℤ_[p] C) ↦
      (s ψ).coeff c := by
    rw [continuous_iff_continuousAt]
    intro ψ
    apply (MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).mpr
    intro n
    let l : MonoidAlgebra ℤ_[p] C →ₗ[ℤ_[p]] ℤ_[p] :=
      (FunLike.evalLinearMap _ _ c).comp (MonoidAlgebra.coeffLinearEquiv ℤ_[p]).toLinearMap
    have hl (a : MonoidAlgebra ℤ_[p] C) : l a = a.coeff c := rfl
    simpa only [s, MonoidAlgebra.coeff_coeff_mvPowerSeriesAlgEquiv_symm, ContinuousAt,
      Function.comp_def, hl] using
      ((IsModuleTopology.continuous_of_linearMap l).comp
        (MvPowerSeries.WithPiTopology.continuous_coeff (MonoidAlgebra ℤ_[p] C) n)).continuousAt
  have hs (ψ : MvPowerSeries σ (MonoidAlgebra ℤ_[p] C)) :
      s ψ = ∑ c : C, MonoidAlgebra.single c ((s ψ).coeff c) := by
    rw [← Finsupp.sum_fintype _ _ (fun c ↦ MonoidAlgebra.single_zero c),
      MonoidAlgebra.sum_coeff_single]
  have he (ψ : MvPowerSeries σ (MonoidAlgebra ℤ_[p] C)) :
      (s.trans ((MonoidAlgebra.mapAlgEquiv ℤ_[p] C f).trans (monoidAlgebraProdEquiv ℤ_[p] C K)))
          ψ =
        ∑ c : C, map ℤ_[p] (MonoidHom.inr C K) (continuous_inr C K) (f ((s ψ).coeff c)) *
          of ℤ_[p] (C × K) (c, 1) := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    conv_lhs => rw [hs ψ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [MonoidAlgebra.mapAlgEquiv_single, coe_monoidAlgebraProdEquiv, monoidAlgebraProdHom_single]
  have hcont : Continuous fun ψ : MvPowerSeries σ (MonoidAlgebra ℤ_[p] C) ↦
      ∑ c : C, map ℤ_[p] (MonoidHom.inr C K) (continuous_inr C K) (f ((s ψ).coeff c)) *
        of ℤ_[p] (C × K) (c, 1) :=
    continuous_finsetSum _ fun c _ ↦
      ((continuous_map ℤ_[p] (MonoidHom.inr C K) (continuous_inr C K)).comp
        (hf.comp (hc c))).mul continuous_const
  exact hcont.congr fun ψ ↦ (he ψ).symm

/-- The product power-series coordinate is continuous for the module topology on $`\mathbb{Z}_p[C]`,
the coefficientwise topology on its power series, and the inverse-limit topology on
$`\mathbb{Z}_p[[C \times \Gamma]]`. The finite group {lean}`C` may be noncommutative. -/
theorem continuous_prodPowerSeriesCoordinate :
    Continuous (prodPowerSeriesCoordinate C hΓ hγ) := by
  rw [prodPowerSeriesCoordinate_def, MonoidAlgebra.powerSeriesAlgEquiv_def]
  exact continuous_mvPowerSeriesAlgEquiv_symm_trans C _ (continuous_powerSeriesCoordinate hΓ hγ)

/-- The inverse product coordinate is continuous. Thus the algebraic identification with power
series over the finite group ring is a homeomorphism for the coefficientwise topology. -/
theorem continuous_prodPowerSeriesCoordinate_symm :
    Continuous (prodPowerSeriesCoordinate C hΓ hγ).symm := by
  have : CompactSpace (MonoidAlgebra ℤ_[p] C) :=
    (TauCeti.ModuleTopology.equivFunHomeomorph (MonoidAlgebra.basis C ℤ_[p])).symm.compactSpace
  have : CompactSpace (PowerSeries (MonoidAlgebra ℤ_[p] C)) :=
    inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → MonoidAlgebra ℤ_[p] C))
  exact (Continuous.homeoOfEquivCompactToT2 (f := (prodPowerSeriesCoordinate C hΓ hγ).toEquiv)
    (continuous_prodPowerSeriesCoordinate C hΓ hγ)).symm.continuous

end Product

section ProductProd

variable {p : ℕ} [Fact p.Prime] (C : Type*) [Group C] [TopologicalSpace C] [DiscreteTopology C]
  [Finite C] {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] [Infinite H]
  (hG : IsProP p G) (hH : IsProP p H) {a : G} {b : H}
  (ha : (Subgroup.closure {a}).topologicalClosure = ⊤)
  (hb : (Subgroup.closure {b}).topologicalClosure = ⊤)
  [TopologicalSpace (MonoidAlgebra ℤ_[p] C)] [IsModuleTopology ℤ_[p] (MonoidAlgebra ℤ_[p] C)]

/-- The two-variable product coordinate is continuous for the module topology on $`\mathbb{Z}_p[C]`,
the coefficientwise topology on $`\mathbb{Z}_p[C][\![X_0, X_1]\!]`, and the inverse-limit topology
on $`\mathbb{Z}_p[[C \times (G \times H)]]`. The finite group {lean}`C` may be noncommutative. -/
theorem continuous_prodPowerSeriesCoordinateProd :
    Continuous (prodPowerSeriesCoordinateProd ℤ_[p] C hG hH ha hb) := by
  rw [prodPowerSeriesCoordinateProd_def, powerSeriesCoordinateProdBaseChange_self]
  exact continuous_mvPowerSeriesAlgEquiv_symm_trans C _
    (continuous_powerSeriesCoordinateProd hG hH ha hb)

/-- The inverse two-variable product coordinate is continuous. Thus the algebraic identification of
$`\mathbb{Z}_p[[C \times (G \times H)]]` with power series in two variables over the finite group
ring is a homeomorphism for the coefficientwise topology. -/
theorem continuous_prodPowerSeriesCoordinateProd_symm :
    Continuous (prodPowerSeriesCoordinateProd ℤ_[p] C hG hH ha hb).symm := by
  have : CompactSpace (MonoidAlgebra ℤ_[p] C) :=
    (TauCeti.ModuleTopology.equivFunHomeomorph (MonoidAlgebra.basis C ℤ_[p])).symm.compactSpace
  have : CompactSpace (MvPowerSeries (Fin 2) (MonoidAlgebra ℤ_[p] C)) :=
    inferInstanceAs (CompactSpace ((Fin 2 →₀ ℕ) → MonoidAlgebra ℤ_[p] C))
  exact (Continuous.homeoOfEquivCompactToT2
    (f := (prodPowerSeriesCoordinateProd ℤ_[p] C hG hH ha hb).toEquiv)
    (continuous_prodPowerSeriesCoordinateProd C hG hH ha hb)).symm.continuous

end ProductProd

section Dyadic

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  (e : Γ ≃ₜ* Multiplicative (ZMod 2) × Multiplicative ℤ_[2])
  {coefficientTopology : TopologicalSpace (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)))}

/-- The dyadic coordinate is continuous for the module topology on $`\mathbb{Z}_2[C_2]`, the
coefficientwise topology on $`\mathbb{Z}_2[C_2][\![X]\!]`, and the inverse-limit topology on
$`\mathbb{Z}_2[[\Gamma]]`. -/
theorem continuous_dyadicCoordinate
    [hTopology : letI := coefficientTopology;
      IsModuleTopology ℤ_[2] (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)))] :
    letI := coefficientTopology;
    Continuous (dyadicCoordinate e) := by
  let := coefficientTopology
  rw [dyadicCoordinate_def, AlgEquiv.coe_trans, coe_domCongr]
  exact (continuous_map ℤ_[2] (e.symm : _ →* Γ) e.symm.continuous).comp
    (continuous_prodPowerSeriesCoordinate (Multiplicative (ZMod 2))
      (isProP_multiplicative_padicInt 2) (topologicallyGenerates_ofAdd_one_padicInt 2))

/-- The inverse dyadic coordinate is continuous, completing its identification of
$`\mathbb{Z}_2[[\Gamma]]` with the topological power-series algebra $`\mathbb{Z}_2[C_2][\![X]\!]`.
-/
theorem continuous_dyadicCoordinate_symm
    [hTopology : letI := coefficientTopology;
      IsModuleTopology ℤ_[2] (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)))] :
    letI := coefficientTopology;
    Continuous (dyadicCoordinate e).symm := by
  let := coefficientTopology
  have : CompactSpace (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2))) :=
    (TauCeti.ModuleTopology.equivFunHomeomorph
      (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ_[2])).symm.compactSpace
  have : CompactSpace (PowerSeries (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)))) :=
    inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2))))
  exact (Continuous.homeoOfEquivCompactToT2 (f := (dyadicCoordinate e).toEquiv)
    (continuous_dyadicCoordinate e)).symm.continuous

end Dyadic

end TauCeti.completedGroupAlgebra
