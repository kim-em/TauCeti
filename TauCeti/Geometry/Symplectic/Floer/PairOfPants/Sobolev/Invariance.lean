/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Invariance
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fredholm property and index of the pair-of-pants operator do not depend on the core data

Let $`u` be a $`C^1` map on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` into a
finite-dimensional symplectic inner product space $`(V, \omega)`, and let $`(J, K_s, K_t)` and
$`(J', K'_s, K'_t)` be two sets of Floer data on $`S` which agree far out on the ends: beyond some
height of every end $`q`, read in the positive end chart $`\varphi'_q`, both are a $`C^1` family
$`J_q(t)` of almost complex structures, compatible along the limit orbits $`x_q`, together with the
pair-of-pants perturbation of the same period-one Hamiltonians $`H_q`, and $`u` solves the Floer
equation there and converges to nondegenerate one-periodic orbits $`x_q` of the end-chart
Hamiltonians $`H'_q` along the ends. Over the compact core of $`S` the two sets of data are
arbitrary: $`\omega`-tame almost complex structures, compatible with $`\omega` along the graph of
$`u`, and $`C^1` (with $`C^2` Hamiltonians) along it. This file proves that the realizations
$`D_u : W^{1,2}_0(S, V) \to L^2(S, V)` of the linearized Floer operators of the two sets of data
({name}`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight) are
Fredholm together
({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data`),
and then have the same index
({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`).

The same holds for the map over the core. Let $`u'` be a map equal to $`u` far out on the ends, with
$`u' - u` of class $`C^3` on $`S`, along which the data are regular and $`J` is compatible with
$`\omega`; it need not solve the Floer equation over the core. Then $`D_{u'}` is Fredholm exactly
when $`D_u` is
({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_map`),
and then with the same index
({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_map`). So
the Fredholm property and the index of the pair-of-pants operator only depend on the data and the
map on the ends, and they may be computed for any convenient choice of both over the core.

This is the pair-of-pants counterpart of the invariance under the data for cylinders
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm")}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`).
Pair-of-pants data are the data of the input-exchange family whose output end is recentred at
$`c = 0`, so the invariance under the data is the case $`c = 0` of the invariance for a recentred
output end
({name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_data`,
{name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_recentered_data`). The two
sets of data are joined by the path of data $`(J_{\mu}, K_{s,\mu}, K_{t,\mu})`, $`0 \le \mu \le 1`,
whose almost complex structures run along the path of Cayley coordinates relative to a fixed
compatible structure ({name}`TauCeti.Floer.pathAlmostComplex`) and whose Hamiltonians run along the
segment ({name}`TauCeti.Floer.pathHamiltonian`); every member of the path is the end data on the
ends, so its operator has finite-dimensional kernel and closed range, and along this continuous path
of operators the Fredholm property and the index are constant
({name}`ContinuousOn.isFredholm_of_isPreconnected`,
{name}`ContinuousOn.index_eq_of_isPreconnected`).

The invariance under the map is likewise the case $`c = 0` of the invariance under the map for a
recentred output end
({name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_recentered_map`,
{name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_recentered_map`), where
moving the map is reduced to moving the data.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of $`\partial s + J \partial t + S(s, t)`,
  which depends only on the asymptotic operators.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Metric Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]


/-- *The Fredholm property of the pair-of-pants operator does not depend on the data over the core.*
Let $`H_q` be jointly $`C^2` period-one Hamiltonians on the three ends of
$`S = \mathbb{C} \setminus \{0, 1\}`, on a finite-dimensional symplectic inner product space
$`(V, \omega)`, and $`J_q(t)` a $`C^1` family of almost complex structures for each end $`q`. Let
$`(J, K_s, K_t)` and $`(J', K'_s, K'_t)` be Floer data on $`S` with {lean}`ω`-tame almost complex
structures, $`C^1` (with $`C^2` Hamiltonians) along the graph of a map {lean}`u` which is $`C^1` on
$`S`, and {lean}`ω`-compatible along it. Suppose that beyond the heights {lean}`R₁` and {lean}`R₁'`
of every end both sets of data are the end data: in the positive end chart $`\varphi'_q` the
structures are $`J_q(t)` and the perturbation is the pair-of-pants perturbation of {lean}`H`.
Suppose also that beyond the height {lean}`R₁` the map {lean}`u` solves the Floer equation, and that
its loops in each end chart converge uniformly to a nondegenerate one-periodic orbit $`x_q` of the
end-chart Hamiltonian $`H'_q(t, x) = \pm H_q(\pm t, x)`
({name}`TauCeti.Floer.positiveEndHamiltonian`), along which $`J_q` is compatible, with slice defects
tending uniformly to zero. Then the realization $`D_u : W^{1,2}_0(S, V) \to L^2(S, V)` of the
linearized Floer operator of the first data is Fredholm if and only if that of the second data is.
-/
theorem isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq' : ∀ q (ζ : ℝ × ℝ), R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J' z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).IsFredholm := by
  -- The end data are recentred at `c = 0`, read beyond the positive heights `max R₁ 1` and
  -- `max R₁' 1`.
  obtain ⟨hJeq, hJeq_inf⟩ := forall_positiveEndChart_eq_recentered_zero hJeq
  obtain ⟨hJeq', hJeq_inf'⟩ := forall_positiveEndChart_eq_recentered_zero hJeq'
  obtain ⟨hK, hK_inf⟩ := forall_eq_and_eq_recentered_zero hK
  obtain ⟨hK', hK_inf'⟩ := forall_eq_and_eq_recentered_zero hK'
  obtain ⟨hF, hF_inf⟩ := forall_positiveEndCoord_recentered_zero hF
  obtain ⟨hux, hux_inf⟩ := tendstoUniformlyOn_positiveEndChart_recentered_zero hux
  obtain ⟨hδ, hδ_inf⟩ := tendstoUniformlyOn_sliceDefect_recentered_zero hδ
  exact isFredholm_floerConformalSobolevOperator_iff_of_recentered_data ω hH hHs (c := 0) le_rfl
    zero_le_one hX hx hnd hJe hJex hJeq hJeq_inf hJeq' hJeq_inf' hK hK_inf hK' hK_inf' hJ hJ' hKs
    hKt hKs' hKt' hJt hJ't hc hc' hu hF hF_inf hux hux_inf hδ hδ_inf

/-- *The index of the pair-of-pants operator does not depend on the data over the core.* Under the
hypotheses of
{name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data`, if
the realization $`D_u : W^{1,2}_0(S, V) \to L^2(S, V)` of the linearized Floer operator of the first
data is Fredholm, then that of the second data has the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_pairOfPants_data (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R₁' : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq' : ∀ q (ζ : ℝ × ℝ), R₁' ≤ ζ.1 → J' (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁' ≤ (positiveEndCoord q z).1 →
      Ks' z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt' z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J' z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  -- The end data are recentred at `c = 0`, read beyond the positive heights `max R₁ 1` and
  -- `max R₁' 1`.
  obtain ⟨hJeq, hJeq_inf⟩ := forall_positiveEndChart_eq_recentered_zero hJeq
  obtain ⟨hJeq', hJeq_inf'⟩ := forall_positiveEndChart_eq_recentered_zero hJeq'
  obtain ⟨hK, hK_inf⟩ := forall_eq_and_eq_recentered_zero hK
  obtain ⟨hK', hK_inf'⟩ := forall_eq_and_eq_recentered_zero hK'
  obtain ⟨hF, hF_inf⟩ := forall_positiveEndCoord_recentered_zero hF
  obtain ⟨hux, hux_inf⟩ := tendstoUniformlyOn_positiveEndChart_recentered_zero hux
  obtain ⟨hδ, hδ_inf⟩ := tendstoUniformlyOn_sliceDefect_recentered_zero hδ
  exact index_floerConformalSobolevOperator_eq_of_recentered_data ω hH hHs (c := 0) le_rfl
    zero_le_one hX hx hnd hJe hJex hJeq hJeq_inf hJeq' hJeq_inf' hK hK_inf hK' hK_inf' hJ hJ' hKs
    hKt hKs' hKt' hJt hJ't hc hc' hu hF hF_inf hux hux_inf hδ hδ_inf h

end TauCeti.SymplecticForm

/-! ### Changing the map over the core -/

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The Fredholm property of the pair-of-pants operator does not depend on the map over the core.*
Let {lean}`u` satisfy the hypotheses of
{name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_data` for
the Floer data $`(J, K_s, K_t)`: far out on the ends the data are the end data, {lean}`u` solves the
Floer equation there and converges to nondegenerate orbits. Let {lean}`u'` be a map equal to
{lean}`u` on $`S` beyond the height {lean}`R₀` of every end, with $`u' - u` of class $`C^3` on $`S`,
along which {lean}`J` is $`C^1` and compatible with {lean}`ω` and the Hamiltonians are $`C^2`. The
map {lean}`u'` need not solve the Floer equation over the core. Then the realization
$`D_{u'} : W^{1,2}_0(S, V) \to L^2(S, V)` of the linearized Floer operator along {lean}`u'` is
Fredholm if and only if $`D_u` is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_map (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 → u' z = u z)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u' z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u' z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u' z))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u' z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hd : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (fun w ↦ u' w - u w) z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u').IsFredholm ↔
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm := by
  -- The end hypotheses are recentred at `c = 0`, read beyond the positive heights `max R₁ 1` and
  -- `max R₀ 1`.
  obtain ⟨hJeq, hJeq_inf⟩ := forall_positiveEndChart_eq_recentered_zero hJeq
  obtain ⟨hK, hK_inf⟩ := forall_eq_and_eq_recentered_zero hK
  obtain ⟨huu', huu'_inf⟩ := forall_positiveEndCoord_recentered_zero huu'
  obtain ⟨hF, hF_inf⟩ := forall_positiveEndCoord_recentered_zero hF
  obtain ⟨hux, hux_inf⟩ := tendstoUniformlyOn_positiveEndChart_recentered_zero hux
  obtain ⟨hδ, hδ_inf⟩ := tendstoUniformlyOn_sliceDefect_recentered_zero hδ
  exact isFredholm_floerConformalSobolevOperator_iff_of_recentered_map ω hH hHs (c := 0) le_rfl
    zero_le_one hX hx hnd hJe hJex hJeq hJeq_inf hK hK_inf huu' huu'_inf hJ hJ' hKs hKt hKs' hKt'
    hJt hc hc' hu hd hF hF_inf hux hux_inf hδ hδ_inf

/-- *The index of the pair-of-pants operator does not depend on the map over the core.* Under the
hypotheses of
{name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_pairOfPants_map`, if
the realization $`D_u : W^{1,2}_0(S, V) \to L^2(S, V)` of the linearized Floer operator along
{lean}`u` is Fredholm, then the realization $`D_{u'}` along any map {lean}`u'` equal to {lean}`u` on
the ends has the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_pairOfPants_map (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ q (ζ : ℝ × ℝ), R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u u' : ℝ × ℝ → V} {R₀ : ℝ}
    (huu' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 → u' z = u z)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u' z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKs' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u' z))
    (hKt' : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u' z))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hc' : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u' z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hd : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (fun w ↦ u' w - u w) z)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u').index =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  -- The end hypotheses are recentred at `c = 0`, read beyond the positive heights `max R₁ 1` and
  -- `max R₀ 1`.
  obtain ⟨hJeq, hJeq_inf⟩ := forall_positiveEndChart_eq_recentered_zero hJeq
  obtain ⟨hK, hK_inf⟩ := forall_eq_and_eq_recentered_zero hK
  obtain ⟨huu', huu'_inf⟩ := forall_positiveEndCoord_recentered_zero huu'
  obtain ⟨hF, hF_inf⟩ := forall_positiveEndCoord_recentered_zero hF
  obtain ⟨hux, hux_inf⟩ := tendstoUniformlyOn_positiveEndChart_recentered_zero hux
  obtain ⟨hδ, hδ_inf⟩ := tendstoUniformlyOn_sliceDefect_recentered_zero hδ
  exact index_floerConformalSobolevOperator_eq_of_recentered_map ω hH hHs (c := 0) le_rfl
    zero_le_one hX hx hnd hJe hJex hJeq hJeq_inf hK hK_inf huu' huu'_inf hJ hJ' hKs hKt hKs' hKt'
    hJt hc hc' hu hd hF hF_inf hux hux_inf hδ hδ_inf h

end TauCeti.SymplecticForm
