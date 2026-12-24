/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Fredholm
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian variations along the input-exchange family capped at $`0` detect the cokernel

The pair-of-pants product is unital on the left because gluing the negative PSS plane of $`H_0` into
the input at $`0` of the pair of pants gives a cylinder whose counts compare with continuation maps.
The comparison counts the members of the input-exchange family capped at $`0`, $`K_c` =
{name}`TauCeti.Floer.cappedExchangePerturbation` applied to $`H`, $`L` and $`c` for
$`0 \le c \le 1`, on a finite-dimensional symplectic vector space $`(V, \omega)`. Its domain is the
capped surface $`\mathbb{C} \setminus \{1\}`: the input end at $`1` carries $`H_1`, the output end,
recentred at $`c`, carries $`H_{\infty}`, and the capped puncture $`0` is an interior point. Away
from the two ends the perturbation of a member is free, and the moduli spaces of the family are made
regular by varying it there.

This file proves that these variations detect the whole cokernel of the linearized operator
$`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, V) \to L^2(\mathbb{C} \setminus \{1\}, V)` of any
member, the realization {name}`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the
cylindrical weight of the capped surface {name}`TauCeti.Floer.cappedCylindricalWeight`: for any
nonempty open set $`O \subseteq \mathbb{C} \setminus \{1\}` and any neighbourhood $`W` of the graph
of $`u` over $`O`, the range of $`D_u` and the Hamiltonian variations supported in $`W`
({name}`TauCeti.SymplecticForm.hamiltonianVariationsOn`) span a dense subspace of
$`L^2(\mathbb{C} \setminus \{1\}, V)`
({forward (full := TauCeti.SymplecticForm.topologicalClosure_range_sup_span_hamiltonianVariationsOn_cappedExchangePerturbation_eq_top)}`topologicalClosure_range_sup_span_hamiltonianVariationsOn_cappedExchangePerturbation_eq_top`,
in the namespace {name}`TauCeti.SymplecticForm`).

This is the cokernel detection of
{module}`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal` on the connected set
$`\mathbb{C} \setminus \{1\}` ({name}`TauCeti.isConnected_setOf_equivRealProdCLM_symm_ne`), with the
essential boundedness of the coefficient field of $`D_u` on conformal jets
({name}`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_cappedExchangePerturbation`). No
hypothesis is placed on $`u` over $`O`, which may be constant there; in particular $`O` may contain
the capped puncture $`0`.

Where $`D_u` is Fredholm, for compatible structures along nondegenerate asymptotic orbits
({name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchangePerturbation`),
its closed range of finite codimension turns density into surjectivity. Finitely many Hamiltonian
variations $`y_1, \ldots, y_N` supported in $`W` make the universal operator
$`(\xi, a) \mapsto D_u \xi + \sum_i a_i y_i` onto
({forward (full := TauCeti.SymplecticForm.exists_surjective_floerConformalSobolevOperator_coprod_cappedExchangePerturbation)}`exists_surjective_floerConformalSobolevOperator_coprod_cappedExchangePerturbation`,
in the namespace {name}`TauCeti.SymplecticForm`). If $`y_i` is the class of $`-X_{\delta K_i}(u)`,
this operator is the linearization at $`(u, 0)` of the Floer operator of the perturbations
$`K_c + \sum_i a_i \, \delta K_i`, the form in which parametric transversality makes the moduli
spaces of the member $`c` regular.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.1.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *Hamiltonian variations make the linearized operator along the input-exchange family capped at
$`0` dense.* Let $`H_q` be jointly $`C^3` period-one Hamiltonians, let $`L > 4`, and let $`K_c` =
{name}`TauCeti.Floer.cappedExchangePerturbation` applied to $`H`, $`L` and $`c` be the member
$`c \in [0, 1]` of the input-exchange family capped at $`0`, on the capped surface
$`\mathbb{C} \setminus \{1\}`. Let {lean}`J` be a family of almost complex structures on
$`\mathbb{C} \setminus \{1\}`, $`C^2` along {lean}`u`, which far out on the two ends, beyond a
height {lean}`R₁`, is a $`C^1` family $`J_q(t)` in the positive end chart $`\varphi'_1` of the input
end at $`1` and in the recentred end chart $`c + \varphi'_{\infty}` of the output end. Let {lean}`u`
be $`C^2` on $`\mathbb{C} \setminus \{1\}`, solve the Floer equation for $`(J, K_c)` beyond
{lean}`R₁` on both ends, and have loops, read in these end charts, converging uniformly on $`[0, 1]`
to loops $`x_q` continuous on $`[0, 1]`, while the slice defects tend uniformly to zero. Then for
every nonempty open set $`O \subseteq \mathbb{C} \setminus \{1\}` and every neighbourhood {lean}`W`
of the graph of {lean}`u` over {lean}`O`, the range of the linearized operator
$`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, V) \to L^2(\mathbb{C} \setminus \{1\}, V)` of
$`(J, K_c)` and the Hamiltonian variations supported in {lean}`W` span a dense subspace of
$`L^2(\mathbb{C} \setminus \{1\}, V)`. -/
theorem topologicalClosure_range_sup_span_hamiltonianVariationsOn_cappedExchangePerturbation_eq_top
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : Puncture → ℝ → V} (hx : ∀ q, q ≠ zero → ContinuousOn (x q) (Icc 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 2 u z)
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOS : O ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ((ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        u).range ⊔
      Submodule.span ℝ (ω.hamiltonianVariationsOn {z | Complex.equivRealProdCLM.symm z ≠ 1} u
        W)).topologicalClosure = ⊤ :=
  topologicalClosure_range_floerConformalSobolevOperator_sup_span_hamiltonianVariationsOn_eq_top
    isWeight_cappedCylindricalWeight (isConnected_setOf_equivRealProdCLM_symm_ne 1).isPreconnected
    hJ (fun z _ ↦ ContinuousLinearMap.ext fun v ↦ by simp)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz (u z) Complex.I) hu
    (ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁ hx hJe hJeq hJeq_inf
      (fun z hz ↦ (hJ z hz).of_le one_le_two) (fun z hz ↦ (hu z hz).of_le one_le_two) hF hF_inf
      hux hux_inf hδ hδ_inf)
    hO hOne hOS hW

/-- *The universal linearized operator along the input-exchange family capped at $`0` is onto.* Let
$`H_q` be jointly $`C^4` period-one Hamiltonians, let $`L > 4` and $`c \in [0, 1]`, and let $`K_c` =
{name}`TauCeti.Floer.cappedExchangePerturbation` applied to $`H`, $`L` and $`c` be the member
{lean}`c` of the input-exchange family capped at $`0`, on the capped surface
$`\mathbb{C} \setminus \{1\}`. Suppose that on the input end at $`1` and on the output end the
positive end Hamiltonians $`H'_q` have globally Lipschitz suspended vector fields, and let $`x_q` be
orbits of $`H'_q` starting at nondegenerate fixed points of the time-one maps. Let {lean}`J` be
almost complex structures on $`\mathbb{C} \setminus \{1\}` that far out on these two ends, beyond a
height {lean}`R₁`, are $`C^2` families $`J_q(t)` compatible along $`x_q`, read in the positive end
chart $`\varphi'_1` of the input end and in the recentred end chart $`c + \varphi'_{\infty}` of the
output end. Let {lean}`u` and {lean}`J` along {lean}`u` be $`C^3` on $`\mathbb{C} \setminus \{1\}`,
with {lean}`J` compatible along {lean}`u` there, let {lean}`u` solve the Floer equation for
$`(J, K_c)` beyond {lean}`R₁` on the two ends, and let its ends, read in these end charts, converge
uniformly to the orbits $`x_q` while the slice defects tend uniformly to zero. Then for every
nonempty open set $`O \subseteq \mathbb{C} \setminus \{1\}` and every neighbourhood {lean}`W` of the
graph of {lean}`u` over {lean}`O`, there are finitely many Hamiltonian variations
$`y_1, \ldots, y_N` supported in {lean}`W` such that the operator
$`(\xi, a) \mapsto D_u \xi + \sum_i a_i y_i` from
$`W^{1,2}_0(\mathbb{C} \setminus \{1\}, V) \times \mathbb{R}^N` to
$`L^2(\mathbb{C} \setminus \{1\}, V)` is onto, where $`D_u` is the linearized operator of
$`(J, K_c)`. -/
theorem exists_surjective_floerConformalSobolevOperator_coprod_cappedExchangePerturbation
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOS : O ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1})
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (N : ℕ) (y : Fin N → Lp V 2 (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1})),
      (∀ i, y i ∈ ω.hamiltonianVariationsOn {z | Complex.equivRealProdCLM.symm z ≠ 1} u W) ∧
      Function.Surjective ((ω.floerConformalSobolevOperator
        {z | Complex.equivRealProdCLM.symm z ≠ 1} cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).coprod
          (Fintype.linearCombination ℝ y).toContinuousLinearMap) := by
  -- `D_u` is Fredholm, so its range is closed and of finite codimension.
  have hD := ω.isFredholm_floerConformalSobolevOperator_cappedExchangePerturbation hH hHs hL hc₀
    hc₁ hX hx hnd hJe hJex hJeq hJeq_inf hJ hu hc hF hF_inf hux hux_inf hδ hδ_inf
  -- The range of `D_u` and the Hamiltonian variations span a dense subspace, so finitely many
  -- variations already span a complement of the range.
  refine hD.exists_surjective_coprod_fintypeLinearCombination_of_dense ?_
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact topologicalClosure_range_sup_span_hamiltonianVariationsOn_cappedExchangePerturbation_eq_top
    ω hH (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁
    (fun q hq ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q hq t).continuousAt).continuousOn)
    (fun q hq ↦ (hJe q hq).of_le one_le_two) hJeq hJeq_inf
    (fun z hz ↦ (hJ z hz).of_le (by norm_num)) (fun z hz ↦ (hu z hz).of_le (by norm_num)) hF
    hF_inf hux hux_inf hδ hδ_inf hO hOne hOS hW

end TauCeti.SymplecticForm
