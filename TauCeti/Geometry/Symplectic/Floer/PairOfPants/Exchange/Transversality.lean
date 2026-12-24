/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Fredholm
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian variations along the input-exchange family detect the cokernel

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
$`K_c`, given by {name}`TauCeti.Floer.exchangePerturbation` applied to $`H` and $`c`,
$`0 \le c \le 1`, on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, on a finite-dimensional
symplectic vector space $`(V, \omega)`. Each member is the pair-of-pants datum far out on the two
input ends, and on the output end it is the pair-of-pants datum translated by $`c`. Away from the
ends the perturbation of a member is free, and the moduli spaces of the family are made regular by
varying it there. This file proves that these variations detect the whole cokernel of the linearized
operator $`D_u : W^{1,2}_0(S, V) \to L^2(S, V)` of any member, the realization
{name}`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
{name}`TauCeti.Floer.cylindricalWeight`: for any nonempty open set $`O \subseteq S` and any
neighbourhood $`W` of the graph of $`u` over $`O`, the range of $`D_u` and the Hamiltonian
variations supported in $`W` ({name}`TauCeti.SymplecticForm.hamiltonianVariationsOn`) span a dense
subspace of $`L^2(S, V)`.

* *Data with a recentred output end.* The statement holds for all Floer data that are the
  pair-of-pants data far out on the input ends and their translate by $`c`, $`|c| \le 1`, far out on
  the output end, read in the recentred end chart $`c + \varphi'_{\infty}`
  ({forward (full := TauCeti.SymplecticForm.topologicalClosure_range_sup_span_hamiltonianVariationsOn_eq_top_of_recentered)}`topologicalClosure_range_sup_span_hamiltonianVariationsOn_eq_top_of_recentered`).
* *The input-exchange family.* Every member $`K_c` is such a datum
  ({forward (full := TauCeti.SymplecticForm.topologicalClosure_range_sup_span_hamiltonianVariationsOn_exchangePerturbation_eq_top)}`topologicalClosure_range_sup_span_hamiltonianVariationsOn_exchangePerturbation_eq_top`).

Both density theorems are the cokernel detection of
{module}`TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal` on the connected set $`S`
({name}`TauCeti.Floer.isConnected_thricePuncturedSphereReal`), with the essential boundedness of the
coefficient field of $`D_u` on conformal jets
({name}`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_recentered`). No hypothesis is placed
on $`u` over $`O`, which may be constant there.

On a complex inner product space with $`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`,
where $`D_u` is Fredholm
({name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_recentered`), its closed
range of finite codimension turns density into surjectivity. Finitely many Hamiltonian variations
$`y_1, \ldots, y_N` supported in $`W` make the universal operator
$`(\xi, a) \mapsto D_u \xi + \sum_i a_i y_i` onto, for data with a recentred output end
({forward (full := TauCeti.SymplecticForm.exists_surjective_floerConformalSobolevOperator_coprod_of_recentered)}`exists_surjective_floerConformalSobolevOperator_coprod_of_recentered`)
and along the input-exchange family
({forward (full := TauCeti.SymplecticForm.exists_surjective_floerConformalSobolevOperator_coprod_exchangePerturbation)}`exists_surjective_floerConformalSobolevOperator_coprod_exchangePerturbation`).
If $`y_i` is the class of $`-X_{\delta K_i}(u)`, this operator is the linearization at $`(u, 0)` of
the Floer operator of the perturbations $`K + \sum_i a_i \delta K_i` of the datum $`K`, which is
$`K_c` along the input-exchange family.

All four theorems are in the namespace {name}`TauCeti.SymplecticForm`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.1.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants and their
  graded commutativity.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *Hamiltonian variations make the linearized operator with a recentred output end dense.* Let
$`H_q` be jointly $`C^2` period-one Hamiltonians on the three ends of
$`S = \mathbb{C} \setminus \{0, 1\}`, let $`|c| \le 1`, and let $`(J, K_s, K_t)` be Floer data on
$`S`, with {lean}`J` $`C^2` and $`K_s`, $`K_t` $`C^3` along {lean}`u`, which far out on each end,
beyond a height {lean}`R₁`, are cylindrical: on the input ends $`q = 0, 1` they are $`C^1` families
$`J_q(t)` and the pair-of-pants perturbation of {lean}`H` in the positive end charts $`\varphi'_q`,
and on the output end they are a $`C^1` family $`J_{\infty}(t)` and the pair-of-pants perturbation
translated by {lean}`c`, in the recentred end chart $`c + \varphi'_{\infty}`. Let {lean}`u` be
$`C^2` on $`S`, solve the Floer equation beyond {lean}`R₁` on each end, and have loops, read in
these end charts, converging uniformly on $`[0, 1]` to loops $`x_q` continuous on $`[0, 1]`, while
the slice defects tend uniformly to zero. Then for every nonempty open set $`O \subseteq S` and
every neighbourhood {lean}`W` of the graph of {lean}`u` over {lean}`O`, the range of
$`D_u : W^{1,2}_0(S, V) \to L^2(S, V)` and the Hamiltonian variations supported in {lean}`W` span a
dense subspace of $`L^2(S, V)`. -/
theorem topologicalClosure_range_sup_span_hamiltonianVariationsOn_eq_top_of_recentered
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {c : ℝ} (hc : |c| ≤ 1) {x : Puncture → ℝ → V}
    (hx : ∀ q, ContinuousOn (x q) (Icc 0 1)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 u z)
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).range ⊔
      Submodule.span ℝ (ω.hamiltonianVariationsOn thricePuncturedSphereReal u W)).topologicalClosure
      = ⊤ :=
  topologicalClosure_range_floerConformalSobolevOperator_sup_span_hamiltonianVariationsOn_eq_top
    isWeight_cylindricalWeight isConnected_thricePuncturedSphereReal.isPreconnected hJ
    (fun z _ ↦ ContinuousLinearMap.ext fun v ↦ by simp) hKs hKt hu
    (ω.memLp_floerConformalJetCoeff_of_recentered hH hHs hc hx hJe hJeq hJeq_inf hK hK_inf
      (fun z hz ↦ (hJ z hz).of_le one_le_two) (fun z hz ↦ (hKs z hz).of_le (by norm_num))
      (fun z hz ↦ (hKt z hz).of_le (by norm_num)) (fun z hz ↦ (hu z hz).of_le one_le_two) hF
      hF_inf hux hux_inf hδ hδ_inf)
    hO hOne hOS hW

/-- *Hamiltonian variations make the linearized operator along the input-exchange family dense.* Let
$`H_q` be jointly $`C^3` period-one Hamiltonians on the three ends of
$`S = \mathbb{C} \setminus \{0, 1\}`, and let $`K_c`, given by
{name}`TauCeti.Floer.exchangePerturbation` applied to $`H` and $`c` be the member $`c \in [0, 1]` of
the input-exchange family. Let {lean}`J` be a family of almost complex structures on $`S`, $`C^2`
along {lean}`u`, which far out on each end, beyond a height {lean}`R₁`, is a $`C^1` family $`J_q(t)`
in the positive end chart $`\varphi'_q` of an input end and in the recentred end chart
$`c + \varphi'_{\infty}` of the output end. Let {lean}`u` be $`C^2` on $`S`, solve the Floer
equation for $`(J, K_c)` beyond {lean}`R₁` on each end, and have loops, read in these end charts,
converging uniformly on $`[0, 1]` to loops $`x_q` continuous on $`[0, 1]`, while the slice defects
tend uniformly to zero. Then for every nonempty open set $`O \subseteq S` and every neighbourhood
{lean}`W` of the graph of {lean}`u` over {lean}`O`, the range of the linearized operator
$`D_u : W^{1,2}_0(S, V) \to L^2(S, V)` of $`(J, K_c)` and the Hamiltonian variations supported in
{lean}`W` span a dense subspace of $`L^2(S, V)`. -/
theorem topologicalClosure_range_sup_span_hamiltonianVariationsOn_exchangePerturbation_eq_top
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : Puncture → ℝ → V} (hx : ∀ q, ContinuousOn (x q) (Icc 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 u z)
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).range ⊔
      Submodule.span ℝ (ω.hamiltonianVariationsOn thricePuncturedSphereReal u W)).topologicalClosure
      = ⊤ := by
  -- Beyond the height `max R₁ 2`, `K_c` is the pair-of-pants datum on the input ends and its
  -- translate by `c` on the output end.
  have hR₁ : R₁ ≤ max R₁ 2 := le_max_left _ _
  have h1 {r : ℝ} (hr : max R₁ 2 ≤ r) : 1 < r := by linarith [le_max_right R₁ 2]
  exact ω.topologicalClosure_range_sup_span_hamiltonianVariationsOn_eq_top_of_recentered hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (abs_le.2 ⟨by linarith, hc₁⟩) hx hJe
    (fun q hq ζ hζ ↦ hJeq q hq ζ (hR₁.trans hζ)) (fun ζ hζ ↦ hJeq_inf ζ (hR₁.trans hζ))
    (fun _ hq _ _ hz ↦
      exchangePerturbation_components_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ hq
        (zero_lt_one.trans (h1 hz)))
    (fun _ hz ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (h1 hz)) hJ
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz (u z) Complex.I) hu
    (fun q hq z hz hzR ↦ hF q hq z hz (hR₁.trans hzR)) (fun z hz ↦ hF_inf z (hR₁.trans hz)) hux
    hux_inf hδ hδ_inf hO hOne hOS hW

section Surjective

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The universal linearized operator with a recentred output end is onto.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, let $`H_q` be jointly $`C^3` period-one
Hamiltonians on the three ends of $`S = \mathbb{C} \setminus \{0, 1\}` whose positive end
Hamiltonians have globally Lipschitz suspended vector fields and periodic orbits $`x_q` starting at
nondegenerate fixed points of the time-one maps, and let $`0 \le c \le 1`. Let $`(J, K_s, K_t)` be
Floer data on $`S`, with {lean}`J` $`C^2` and $`K_s`, $`K_t` $`C^3` along {lean}`u`, which far out
on each end, beyond a height {lean}`R₁`, are cylindrical: on the input ends they are $`C^1` families
$`J_q(t)` and the pair-of-pants perturbation of {lean}`H` in the positive end charts $`\varphi'_q`,
and on the output end they are a $`C^1` family $`J_{\infty}(t)` and the pair-of-pants perturbation
translated by {lean}`c`, in the recentred end chart $`c + \varphi'_{\infty}`; the structures
$`J_q(t)` are compatible with {lean}`ω` and $`C^2` in $`t` along $`x_q`. Let {lean}`u` be $`C^2` on
$`S`, with $`J(z, u(z))` compatible with {lean}`ω`, solve the Floer equation beyond {lean}`R₁` on
each end, and have loops, read in these end charts, converging uniformly to $`x_q` while the slice
defects tend uniformly to zero.

Then for every nonempty open set $`O \subseteq S` and every neighbourhood {lean}`W` of the graph of
{lean}`u` over {lean}`O`, there are finitely many Hamiltonian variations $`y_1, \ldots, y_N`
supported in {lean}`W` such that the operator $`(\xi, a) \mapsto D_u \xi + \sum_i a_i y_i` from
$`W^{1,2}_0(S, F) \times \mathbb{R}^N` to $`L^2(S, F)` is onto. -/
theorem exists_surjective_floerConformalSobolevOperator_coprod_of_recentered
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hK : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hK_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      Ks (z + (c, 0)) = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (z + (c, 0)) =
          fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv Ks Kt u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal)
    {W : Set ((ℝ × ℝ) × F)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (N : ℕ) (y : Fin N → Lp F 2 (volume.restrict thricePuncturedSphereReal)),
      (∀ i, y i ∈ ω.hamiltonianVariationsOn thricePuncturedSphereReal u W) ∧
      Function.Surjective ((ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).coprod
          (Fintype.linearCombination ℝ y).toContinuousLinearMap) := by
  -- `L²(S, F)` is a real Hilbert space for the real part of the inner product of `F`.
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  -- `D_u` is Fredholm, so its range is closed and of finite codimension.
  have hD := ω.isFredholm_floerConformalSobolevOperator_of_recentered hω hH hHs hc₀ hc₁ hX hx hxp
    hnd hJe hJex hJx hJeq hJeq_inf hK hK_inf (fun z hz ↦ (hJ z hz).of_le one_le_two)
    (fun z hz ↦ (hKs z hz).of_le (by norm_num)) (fun z hz ↦ (hKt z hz).of_le (by norm_num))
    (fun z hz ↦ (hu z hz).of_le one_le_two) hc hF hF_inf hux hux_inf hδ hδ_inf
  -- The range of `D_u` and the Hamiltonian variations span a dense subspace, so finitely many
  -- variations already span a complement of the range.
  refine hD.exists_surjective_coprod_fintypeLinearCombination_of_dense ?_
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact ω.topologicalClosure_range_sup_span_hamiltonianVariationsOn_eq_top_of_recentered hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (abs_le.2 ⟨by linarith, hc₁⟩)
    (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn) hJe hJeq
    hJeq_inf hK hK_inf hJ hKs hKt hu hF hF_inf hux hux_inf hδ hδ_inf hO hOne hOS hW

/-- *The universal linearized operator along the input-exchange family is onto.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, let $`H_q` be jointly $`C^3` period-one
Hamiltonians on the three ends of $`S = \mathbb{C} \setminus \{0, 1\}` whose positive end
Hamiltonians have globally Lipschitz suspended vector fields and periodic orbits $`x_q` starting at
nondegenerate fixed points of the time-one maps, and let $`K_c`, given by
{name}`TauCeti.Floer.exchangePerturbation` applied to $`H` and $`c` be the member $`c \in [0, 1]` of
the input-exchange family. Let {lean}`J` be a family of almost complex structures on $`S`, $`C^2`
along {lean}`u`, which far out on each end, beyond a height {lean}`R₁`, is a $`C^1` family $`J_q(t)`
in the positive end chart $`\varphi'_q` of an input end and in the recentred end chart
$`c + \varphi'_{\infty}` of the output end, compatible with {lean}`ω` and $`C^2` in $`t` along
$`x_q`. Let {lean}`u` be $`C^2` on $`S`, with $`J(z, u(z))` compatible with {lean}`ω`, solve the
Floer equation for $`(J, K_c)` beyond {lean}`R₁` on each end, and have loops, read in these end
charts, converging uniformly to $`x_q` while the slice defects tend uniformly to zero.

Then for every nonempty open set $`O \subseteq S` and every neighbourhood {lean}`W` of the graph of
{lean}`u` over {lean}`O`, there are finitely many Hamiltonian variations $`y_1, \ldots, y_N`
supported in {lean}`W` such that the operator $`(\xi, a) \mapsto D_u \xi + \sum_i a_i y_i` from
$`W^{1,2}_0(S, F) \times \mathbb{R}^N` to $`L^2(S, F)` is onto, where $`D_u` is the linearized
operator of $`(J, K_c)`. -/
theorem exists_surjective_floerConformalSobolevOperator_coprod_exchangePerturbation
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {L : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (L q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → F}
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q) 0 1) (x q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Je : Puncture → ℝ → F → AlmostComplexStructure F} {R₁ : ℝ}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (x q t)).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ q, q ≠ inf → ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 u z)
    (hc : ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J z (u z)))
    (hF : ∀ q, q ≠ inf → ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] F))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] F))
    (hux : ∀ q, q ≠ inf →
      TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : ∀ q, q ≠ inf → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (u ∘ positiveEndChart q)
        (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal)
    {W : Set ((ℝ × ℝ) × F)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (N : ℕ) (y : Fin N → Lp F 2 (volume.restrict thricePuncturedSphereReal)),
      (∀ i, y i ∈ ω.hamiltonianVariationsOn thricePuncturedSphereReal u W) ∧
      Function.Surjective ((ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).coprod (Fintype.linearCombination ℝ y).toContinuousLinearMap) := by
  -- `L²(S, F)` is a real Hilbert space for the real part of the inner product of `F`.
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  -- `D_u` is Fredholm, so its range is closed and of finite codimension.
  have hD := ω.isFredholm_floerConformalSobolevOperator_exchangePerturbation hω hH hHs hc₀ hc₁ hX
    hx hxp hnd hJe hJex hJx hJeq hJeq_inf (fun z hz ↦ (hJ z hz).of_le one_le_two)
    (fun z hz ↦ (hu z hz).of_le one_le_two) hc hF hF_inf hux hux_inf hδ hδ_inf
  -- The range of `D_u` and the Hamiltonian variations span a dense subspace, so finitely many
  -- variations already span a complement of the range.
  refine hD.exists_surjective_coprod_fintypeLinearCombination_of_dense ?_
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact ω.topologicalClosure_range_sup_span_hamiltonianVariationsOn_exchangePerturbation_eq_top hH
    hHs hc₀ hc₁ (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q t).continuousAt).continuousOn)
    hJe hJeq hJeq_inf hJ hu hF hF_inf hux hux_inf hδ hδ_inf hO hOne hOS hW

end Surjective

end TauCeti.SymplecticForm
