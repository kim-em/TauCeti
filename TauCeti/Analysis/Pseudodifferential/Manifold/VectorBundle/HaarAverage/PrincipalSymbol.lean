/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Action
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Square
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal symbol of an average of operators between bundles

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`n \ne 0`, and $`E`, $`F` smooth
complex vector bundles of finite rank over $`M`. Let $`G` be a compact boundaryless manifold with a
group structure, for instance a compact Lie group, acting on $`M` by diffeomorphisms $`\rho g` with
$`(g, x) \mapsto (\rho g)^{-1} x` smooth, and let $`\Phi_g(x) : F_{(\rho g)^{-1} x} \to F_x` and
$`\Psi_g(y) : E_y \to E_{(\rho g)^{-1} y}` be fibre maps that are smooth in trivializations jointly
in $`g` and the base point. They move an operator $`P : \Gamma(E) \to \Gamma(F)` to

$`(g \cdot P) s (x) = \Phi_g(x) (P (\sigma_g s) ((\rho g)^{-1} x))`,

where $`(\sigma_g s) ((\rho g)^{-1} y) = \Psi_g(y) (s y)`. For a smooth action of $`G` on $`E` and
$`F` by linear maps of the fibres covering $`\rho`, $`\Phi_g` is the action of $`g` on $`F` and
$`\Psi_g` that of $`g^{-1}` on $`E`, so that $`g \cdot P = g \circ P \circ g^{-1}`. For a finite
measure $`\nu` on $`G`, an operator $`Q` is an *average* of $`P` when
$`\varphi(Q(s)(x)) = \int \varphi((g \cdot P)(s)(x)) \, d\nu(g)` for every smooth section $`s` and
every continuous linear functional $`\varphi` on $`F_x`. When $`\Phi` and $`\Psi` come from an
action of $`G` on the bundles and $`\nu` is a Haar measure, this is the Haar average of $`P`; its
equivariance is not proved here.

This file shows that the average of a classical pseudodifferential operator $`P` of order $`m` is
classical of order $`m`, and that its principal symbol is the average of the principal symbol of
$`P` moved by the action of $`G` on the cotangent bundle and on the fibres:

$`\sigma_m(Q)(x, \xi) = \int \Phi_g(x) \circ \sigma_m(P)((\rho g)^{-1} x, \xi \circ d\rho_g) \circ \Psi_g(x) \, d\nu(g)`,

read through linear functionals on $`F_x`, since the fibres carry no norm. In particular averaging
fixes invariant principal symbols, up to the total mass $`\nu(G)`, and changes an operator with
invariant principal symbol only by an operator of order $`m - 1`: if $`\sigma_m(P)` is invariant,
then $`\sigma_m(Q) = \nu(G) \sigma_m(P)` and $`Q - \nu(G) P` has order $`m - 1`. These are the
bundle forms of the scalar statements, in the namespace TauCeti,
{name (full := TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral)}`integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`
and
{name (full := TauCeti.sub_smul_mem_classicalPseudodifferentialOperators_of_apply_eq_integral_pushforwardOperator)}`sub_smul_mem_classicalPseudodifferentialOperators_of_apply_eq_integral_pushforwardOperator`.
For finite groups, where the average is a finite sum, the corresponding statements are in
{module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Averaging`. Over a
compact group, an average $`Q` of a classical operator between bundles, to which these results
apply, exists by
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Classical")}`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral`;
the average of an operator of order $`-\infty` is constructed in
{module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage`.

## Main results

* {forward}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`:
  the average of a classical pseudodifferential operator of order $`m` is one.
* {forward (full := TauCeti.integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral)}`integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral`,
  in the namespace TauCeti: its principal symbol is the average of the moved principal symbols.
* {forward}`TauCeti.sectionClassicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_eq`:
  averaging fixes invariant principal symbols, up to the factor $`\nu(G)`.
* {forward}`TauCeti.sub_smul_mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`:
  if the principal symbol of $`P` is invariant, the average $`Q` differs from $`\nu(G) P` by an
  operator of order $`m - 1`.

## The argument

Fix cut-off frames $`e_q` of $`E` and $`e'_p` of $`F`, with coefficients $`c_q` and $`c'_p`, from
square partitions of unity, so that every section $`h` of $`E` is $`\sum c_q(h) e_q`, and likewise
for $`F`. The frame coefficients of a moved section are
$`c_q(\sigma_g (f s)) = (f \circ \rho g) c_q(\sigma_g s)`. So, read through a cut-off frame
coefficient $`\chi \mathcal{l}(t' \cdot)` of $`F`, the moved operator applied to $`f s` is a finite
sum

$`\chi(y) \mathcal{l}(t'_y ((g \cdot P) (f s) (y))) = \sum c_p(g, y) ((\rho g)_* B_{pq}) (D_q(g) f) (y)`

of pushforwards of the matrix entries $`B_{pq} = c'_p \circ P \circ (\cdot e_q)` of $`P`
({name}`TauCeti.sectionEntry`), classical of order $`m`, with the output weights
$`c_p(g, y) = \chi(y) \mathcal{l}(t'_y (\Phi_g(y) e'_p((\rho g)^{-1} y)))`
({name}`TauCeti.movedCutoffFrameCoeff`) and the input weights
$`D_q(g)(y) = c_q(\sigma_g s)((\rho g)^{-1} y)`, both smooth on $`G \times M` by the hypotheses on
$`\Phi` and $`\Psi`. The scalar operator $`f \mapsto \chi \mathcal{l}(t' (Q (f s)))` is therefore a
finite sum of weighted Haar averages of the $`B_{pq}`, which are classical of order $`m` with the
averaged principal symbols, by
{name}`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`
and
{name}`TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`.
The first fact makes $`Q` classical by its scalar readings
({name}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum`).
For the second, the principal symbol of $`B_{pq}` at $`(z, \eta)` is the frame coefficient $`c'_p`
of $`\sigma_m(P)(z, \eta) e_q(z)`, by {name}`TauCeti.classicalPrincipalSymbol_sectionEntry`, and
summing the frame expansions back at $`z = (\rho g)^{-1} x`, where
$`\sum D_q(g)(x) e_q(z) = \Psi_g(x) (s(x))`, gives the reading of
$`\Phi_g(x) (\sigma_m(P)(z, \xi \circ d\rho_g) (\Psi_g(x) (s(x))))`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1
  (pseudodifferential operators between sections of vector bundles and their principal symbols).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-! ### The moved operator in cut-off frames -/

section Expansion

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ιE κE : Type*} [Fintype ιE] [Fintype κE] {tE : ιE → Trivialization V (π V E)}
  [∀ a, MemTrivializationAtlas (tE a)] {χE : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hχE : ∀ a, tsupport (χE a) ⊆ (tE a).baseSet) (bE : Module.Basis κE ℂ V)
  {ιF κF : Type*} [Fintype ιF] [Fintype κF] {tF : ιF → Trivialization W (π W F)}
  [∀ k, MemTrivializationAtlas (tF k)] {χF : ιF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hχF : ∀ k, tsupport (χF k) ⊆ (tF k).baseSet) (bF : Module.Basis κF ℂ W)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- Moving a section $`f s` multiplies the moved section $`\sigma_g s` by {lean}`f ∘ ρ g`. -/
private theorem smul_moved (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) (g : G)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    σ g (f • s) = (ρ g).compRightComplexAlgEquiv f • σ g s := by
  ext z
  obtain ⟨y, rfl⟩ : ∃ y, (ρ g).symm y = z := ⟨ρ g z, (ρ g).symm_apply_apply z⟩
  rw [ContMDiffSection.smul_apply_of_normedAlgebra, hσ, hσ,
    Diffeomorph.compRightComplexAlgEquiv_apply, (ρ g).apply_symm_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, map_smul]

variable (ρ σ) in
/-- The input weight
$`D_q(g) : y \mapsto \chi_i((\rho g)^{-1} y) b_j^*(t_i (\sigma_g s ((\rho g)^{-1} y)))`, the frame
coefficient of index $`q = (i, j)` of the moved section $`\sigma_g s`, read at $`(\rho g)^{-1} y`.
-/
private def inputWeight (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (q : ιE × κE) (g : G) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (ρ g).compRightComplexAlgEquiv.symm (cutoffFrameCoord tE hχE bE q (σ g s))

/-- *The moved operator in cut-off frames.* At {lean}`y`, a functional {lean}`φ` of the moved value
$`\Phi_g(y) (P (\sigma_g (f s)) ((\rho g)^{-1} y))` is a finite sum of the terms
$`\varphi(\Phi_g(y) e'_p((\rho g)^{-1} y)) ((\rho g)_* B_{pq}) (D_q(g) f) (y)`, where the matrix
entry $`B_{pq} = c'_p \circ P \circ (\cdot e_q)` of {lean}`P` pairs the cut-off frame section $`e_q`
of {lean}`E` with the cut-off frame coefficient $`c'_p` of {lean}`F`. -/
private theorem apply_apply_smul_eq_sum (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1) (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (g : G) (y : M) (φ : F y →L[ℂ] ℂ) :
    φ (Φ g y (P (σ g (f • s)) ((ρ g).symm y))) = ∑ p, ∑ q,
      φ (Φ g y (cutoffFrame tF hχF bF p ((ρ g).symm y))) *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF p.1)
          (χF p.1) (hχF p.1) (bF.coord p.2).toContinuousLinearMap P)
          (inputWeight ρ σ hχE bE s q g * f) y := by
  rw [apply_eq_sum_cutoffFrameCoord_smul_cutoffFrame hχF hχF1 bF (P (σ g (f • s))) ((ρ g).symm y)]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => rw [eq_sum_cutoffFrameCoord_smul_cutoffFrame hχE hχE1 bE (σ g (f • s))]
  simp only [map_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Diffeomorph.pushforwardOperator_apply_apply, map_mul, inputWeight, AlgEquiv.apply_symm_apply,
    smul_moved hσ]
  simp only [cutoffFrameCoord_apply, Bundle.Trivialization.cutoffFrameCoeff_smul_of_normedAlgebra,
    sectionEntry_apply_eq_cutoffFrameCoeff, cutoffFrame_def]
  ring_nf

omit [Fintype κE] in
/-- *The input weights are smooth.* For a smooth section {lean}`s`, the input weight
$`(g, y) \mapsto D_q(g)(y)` is smooth on $`G \times M`. -/
private theorem contMDiff_inputWeight [Finite κE] [TopologicalSpace G] [ChartedSpace HG G]
    (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (q : ιE × κE) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : G × M ↦ inputWeight ρ σ hχE bE s q p.1 p.2 := by
  have := Fintype.ofFinite κE
  -- The input weight is the combination of the frame coefficients of `s` whose coefficients are
  -- the input weights of the cut-off frame vectors, which are smooth.
  refine (contMDiff_finsetSum (t := Finset.univ) fun q₃ _ ↦
    (contMDiff_movedCutoffFrameCoord hρ hΨ tE hχE bE q q₃).mul
      ((cutoffFrameCoord tE hχE bE q₃ s).contMDiff.comp contMDiff_snd)).congr fun p ↦ ?_
  simp only [inputWeight, cutoffFrameCoord_eq_compRightComplexAlgEquiv hρ hΨ tE hχE bE hχE1 hσ,
    AlgEquiv.symm_apply_apply, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, Function.comp_apply]

/-- *The reading of an average as a sum of weighted Haar averages.* Let {lean}`Q` be the average of
{lean}`P`. If the scalar operators $`A_{pq}` are the weighted Haar averages, with the output weights
$`c_p` and the input weights $`D_q`, of the operators $`B_{pq} = c'_p \circ P \circ (\cdot e_q)`
pairing the cut-off frames of {lean}`E` and {lean}`F`, then the reading
$`f \mapsto \chi \mathcal{l}(t' (Q (f s)))` of {lean}`Q` is $`\sum A_{pq}`. -/
private theorem cutoffFrameCoeff_comp_comp_toSpanSingleton_eq_sum [MeasurableSpace G]
    {ν : Measure G} (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1) (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ),
      φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    {A : ιF × κF → ιE × κE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ p q u y, Integrable (fun g ↦
        movedCutoffFrameCoeff Φ t' χ ℓ (cutoffFrame tF hχF bF p) g y *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF p.1)
          (χF p.1) (hχF p.1) (bF.coord p.2).toContinuousLinearMap P)
          (inputWeight ρ σ hχE bE s q g * u) y) ν ∧
      A p q u y = ∫ g, movedCutoffFrameCoeff Φ t' χ ℓ (cutoffFrame tF hχF bF p) g y *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF p.1)
          (χF p.1) (hχF p.1) (bF.coord p.2).toContinuousLinearMap P)
          (inputWeight ρ σ hχE bE s q g * u) y ∂ν) :
    t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ Q ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ =
      ∑ p, ∑ q, A p q := by
  refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun y ↦ ?_
  -- Read `Q` at `y` through the functional `φ = χ(y) ℓ(t'_y ·)`, and expand the moved operators.
  have hφ := hQ (f • s) y (χ y • (ℓ.comp (t'.continuousLinearMapAt ℂ y)))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hφ
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, Bundle.Trivialization.cutoffFrameCoeff_apply, hφ,
    LinearMap.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
  have hexp (g : G) := apply_apply_smul_eq_sum (Φ := Φ) hχE bE hχF bF hχE1 hχF1 hσ P s f g y
    (χ y • (ℓ.comp (t'.continuousLinearMapAt ℂ y)))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hexp
  simp only [movedCutoffFrameCoeff_def] at hA
  simp_rw [hexp]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hA p q f y).1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ (hA p q f y).1]
  exact Finset.sum_congr rfl fun q _ ↦ (hA p q f y).2.symm

/-- *Recombining the frame expansions.* For a linear map $`L : E_z \to F_z` at
$`z = (\rho g)^{-1} x`, the sum over the cut-off frames of the output weights, the matrix entries
$`\chi'_p(z) \chi_q(z) b'^*_p(t'_{p,z} (L (t_{q,z}^{-1} b_q)))` of {lean}`L` and the input weights
is the reading $`\chi(x) \mathcal{l}(t'_x (\Phi_g(x) (L (\Psi_g(x) (s x)))))`. -/
private theorem sum_sum_movedCutoffFrameCoeff_mul_mul_inputWeight (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1) (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (ℓ : W →L[ℂ] ℂ) (g : G) (x : M)
    (L : E ((ρ g).symm x) →ₗ[ℂ] F ((ρ g).symm x)) :
    ∑ p, ∑ q, movedCutoffFrameCoeff Φ t' χ ℓ (cutoffFrame tF hχF bF p) g x *
        (((χF p.1 ((ρ g).symm x) * χE q.1 ((ρ g).symm x) : ℝ) : ℂ) *
          (bF.coord p.2).toContinuousLinearMap ((tF p.1).continuousLinearMapAt ℂ ((ρ g).symm x)
            (L ((tE q.1).symm ((ρ g).symm x) (bE q.2))))) *
        inputWeight ρ σ hχE bE s q g x =
      χ x • ℓ (t'.continuousLinearMapAt ℂ x (Φ g x (L (Ψ g x (s x))))) := by
  -- The matrix entries of `L` are the frame coefficients of its values on the cut-off frame
  -- vectors of `E`; off the base set of `t_q` both vanish with `χ_q`.
  have hL (p : ιF × κF) (q : ιE × κE) :
      ((χF p.1 ((ρ g).symm x) * χE q.1 ((ρ g).symm x) : ℝ) : ℂ) *
          (bF.coord p.2).toContinuousLinearMap ((tF p.1).continuousLinearMapAt ℂ ((ρ g).symm x)
            (L ((tE q.1).symm ((ρ g).symm x) (bE q.2)))) =
        (χF p.1 ((ρ g).symm x) : ℂ) * (bF.coord p.2).toContinuousLinearMap
          ((tF p.1).continuousLinearMapAt ℂ ((ρ g).symm x)
            (L (cutoffFrame tE hχE bE q ((ρ g).symm x)))) := by
    by_cases hz : (ρ g).symm x ∈ (tE q.1).baseSet
    · rw [cutoffFrame_apply, (tE q.1).cutoffFrameSection_apply_eq_symmL _ _ _ hz]
      simp only [map_smul, smul_eq_mul]
      rw [(tE q.1).symmL_apply (R := ℂ) hz, Complex.ofReal_mul]
      ring
    · have h0 : χE q.1 ((ρ g).symm x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχE q.1 h)
      simp [h0]
  simp only [hL]
  -- Expand `Ψ_g(x) (s x) = σ_g s ((ρ g)⁻¹ x)` in the cut-off frames of `E`, with the input
  -- weights as coefficients.
  have hin : Ψ g x (s x) = ∑ q, inputWeight ρ σ hχE bE s q g x •
      cutoffFrame tE hχE bE q ((ρ g).symm x) := by
    rw [← hσ, apply_eq_sum_cutoffFrameCoord_smul_cutoffFrame hχE hχE1 bE (σ g s) ((ρ g).symm x)]
    simp [inputWeight]
  rw [hin]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  -- Expand the image under `L` of each frame vector of `E` in the cut-off frames of `F`.
  conv_rhs => rw [Bundle.Trivialization.eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply tF χF
    hχF bF (L (cutoffFrame tE hχE bE q ((ρ g).symm x))) fun _ ↦ hχF1 _]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.smul_sum,
    movedCutoffFrameCoeff_def, Fintype.sum_prod_type, cutoffFrame_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.real_smul]
  ring

end Expansion

/-! ### The principal symbol of the average -/

section Average

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ EG]
  [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G)
  [IsFiniteMeasure ν] {m : ℝ}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
    fun p : G × M ↦ (ρ p.1).symm p.2)
  (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
          (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
        {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
  (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
          (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
  (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν)
include hρ hΦ hΨ hσ hP hQ

/-- *Reading the average along a section.* Let {lean}`Q` be the average of a classical
pseudodifferential operator {lean}`P` of order {lean}`m`. For a smooth section {lean}`s` of
{lean}`E` and a cut-off frame coefficient $`\chi \mathcal{l}(t' \cdot)` of {lean}`F`, the scalar
operator $`f \mapsto \chi \mathcal{l}(t' (Q (f s)))` is a classical pseudodifferential operator of
order {lean}`m`, whose principal symbol at $`(x, \xi)` is the average of the readings
$`\chi(x) \mathcal{l}(t'_x (\Phi_g(x) (\sigma_m(P)((\rho g)^{-1} x, \xi \circ d\rho_g) (\Psi_g(x) (s(x))))))`.
-/
private theorem mem_and_classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) :
    t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ Q ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ ∈
        classicalPseudodifferentialOperators m ∧
      ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        Integrable (fun g ↦ χ x • ℓ (t'.continuousLinearMapAt ℂ x (Φ g x
          (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
            (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
              ((ρ g).symm x))) (Ψ g x (s x)))))) ν ∧
        classicalPrincipalSymbol m (t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ Q ∘ₗ
            (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) x ξ =
          ∫ g, χ x • ℓ (t'.continuousLinearMapAt ℂ x (Φ g x
            (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
              (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
                ((ρ g).symm x))) (Ψ g x (s x))))) ∂ν := by
  -- Cut-off frames of `E` and `F` from square partitions of unity subordinate to the base sets of
  -- trivializations.
  obtain ⟨ιE, _, cE, χE, hχE, hχE1⟩ :=
    isCompact_univ.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) V E
  obtain ⟨ιF, _, cF, χF, hχF, hχF1⟩ :=
    isCompact_univ.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) W F
  set tE := fun a ↦ trivializationAt V E (cE a)
  set tF := fun k ↦ trivializationAt W F (cF k)
  have hχE' (a : ιE) : tsupport (χE a) ⊆ (tE a).baseSet := (hχE a).2
  have hχF' (k : ιF) : tsupport (χF k) ⊆ (tF k).baseSet := (hχF k).2
  simp only [mem_univ, forall_const] at hχE1 hχF1
  set bE := Module.finBasis ℂ V
  set bF := Module.finBasis ℂ W
  -- The reading of `Q` is the sum of the weighted Haar averages `A p q` of the scalar operators
  -- `B p q` pairing the cut-off frames, with the output and input weights, which are smooth.
  have hB (p : ιF × Fin (Module.finrank ℂ W)) (q : ιE × Fin (Module.finrank ℂ V)) :=
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 (tE q.1) (χE q.1) (hχE' q.1)
      (bE q.2) (tF p.1) (χF p.1) (hχF' p.1) (bF.coord p.2).toContinuousLinearMap
  have hc := contMDiff_movedCutoffFrameCoeff_cutoffFrame hρ hΦ t' hχ ℓ tF hχF' bF
  have hD (q : ιE × Fin (Module.finrank ℂ V)) := contMDiff_inputWeight hχE' bE hχE1 hρ hΨ hσ s q
  choose A hA hAeq using fun p q ↦
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
      (c := movedCutoffFrameCoeff Φ t' χ ℓ (cutoffFrame tF hχF' bF p)) (hc p) (hD q) (hB p q)
  have heq := cutoffFrameCoeff_comp_comp_toSpanSingleton_eq_sum hχE' bE hχF' bF hχE1 hχF1 hσ hQ
    s t' hχ ℓ hAeq
  refine ⟨heq ▸ sum_mem fun p _ ↦ sum_mem fun q _ ↦ hA p q, fun x ξ ↦ ?_⟩
  -- The principal symbol of each `A p q` is the weighted average of that of `B p q`.
  have hσA (p q) :=
    integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral ν hρ
      (hc p) (hD q) (hB p q) (fun u y ↦ (hAeq p q u y).2) x ξ
  -- Recombined, the integrands are the readings of the moved principal symbols.
  have hrec (g : G) := sum_sum_movedCutoffFrameCoeff_mul_mul_inputWeight (Φ := Φ) hχE' bE hχF' bF
    hχE1 hχF1 hσ s t' (χ := χ) ℓ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x))))
  simp only [classicalPrincipalSymbol_sectionEntry hP] at hσA
  have hint (p) := integrable_finsetSum Finset.univ fun q _ ↦ (hσA p q).1
  refine ⟨(integrable_finsetSum Finset.univ fun p _ ↦ hint p).congr (.of_forall hrec), ?_⟩
  rw [heq, classicalPrincipalSymbol_sum _ fun p _ ↦ sum_mem fun q _ ↦ hA p q,
    ← integral_congr_ae (.of_forall hrec), integral_finsetSum _ fun p _ ↦ hint p]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [classicalPrincipalSymbol_sum _ fun q _ ↦ hA p q, integral_finsetSum _ fun q _ ↦ (hσA p q).1]
  exact Finset.sum_congr rfl fun q _ ↦ (hσA p q).2

/-- *The average of a classical pseudodifferential operator between bundles is classical.* Let
{lean}`M` be a compact manifold of positive dimension and {lean}`G` a compact boundaryless manifold
with a group structure acting on {lean}`M` by diffeomorphisms $`\rho g`, with
$`(g, x) \mapsto (\rho g)^{-1} x` smooth. Let $`\Phi_g(x) : F_{(\rho g)^{-1} x} \to F_x` and
$`\Psi_g(y) : E_y \to E_{(\rho g)^{-1} y}` be fibre maps that are smooth in trivializations jointly
in $`g` and the base point, and let $`\sigma_g` move sections of {lean}`E` by
$`(\sigma_g s) ((\rho g)^{-1} y) = \Psi_g(y) (s y)`. If {lean}`P` is a classical pseudodifferential
operator of order {lean}`m` and {lean}`Q` is its average for a finite measure {lean}`ν` on
{lean}`G`, read through every continuous linear functional $`\varphi` on $`F_x`,

$`\varphi(Q(s)(x)) = \int \varphi(\Phi_g(x) (P (\sigma_g s) ((\rho g)^{-1} x))) \, d\nu(g)`,

then {lean}`Q` is a classical pseudodifferential operator of order {lean}`m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral :
    Q ∈ sectionClassicalPseudodifferentialOperators m :=
  mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum
    (IsSectionProperlySupported.of_compactSpace Q) fun s _ _ _ t' _ χ hχ ℓ ↦
      ⟨1, fun _ ↦ 1, fun _ ↦ t'.cutoffFrameCoeff χ hχ ℓ, fun _ ↦
        (mem_and_classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton ν hρ hΦ hΨ hσ
          hP hQ s t' hχ ℓ).1,
        fun _ r x hr ↦ by simp [Bundle.Trivialization.cutoffFrameCoeff_apply, hr],
        fun r x _ ↦ by simp⟩

/-- *The principal symbol of an average of operators between bundles.* In the setting of
{name}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`, the
principal symbol of the average {lean}`Q` of {lean}`P` is the average of the principal symbol of
{lean}`P` moved by the action of {lean}`G` on the cotangent bundle and on the fibres: for every
covector $`\xi \in T^*_x M`, every $`w \in E_x` and every linear functional {lean}`φ` on $`F_x`, the
integrand below is integrable and

$`\varphi(\sigma_m(Q)(x, \xi) w) = \int \varphi(\Phi_g(x) (\sigma_m(P)((\rho g)^{-1} x, \xi \circ d\rho_g) (\Psi_g(x) w))) \, d\nu(g)`.

This is the bundle form of
{name}`TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`.
-/
theorem integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x) (φ : F x →L[ℂ] ℂ) :
    Integrable (fun g ↦ φ (Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        (Ψ g x w)))) ν ∧
      φ (sectionClassicalPrincipalSymbol m Q x ξ w) =
        ∫ g, φ (Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
          (Ψ g x w))) ∂ν := by
  -- Read the principal symbols along a section `s` through `w`, with the cut-off frame
  -- coefficient `χ φ(t'⁻¹ ·)` of the trivialization `t'` of `F` at `x`, where `χ = 1` near `x`.
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, CoordinateSpace n) V ∞ w
  set t' := trivializationAt W F x
  have hx : x ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x
  obtain ⟨χ, hχ, hχx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (t'.open_baseSet.mem_nhds hx)
  obtain ⟨-, h⟩ := mem_and_classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton ν
    hρ hΦ hΨ hσ hP hQ ⟨s, hs⟩ t' hχ (φ.comp (t'.symmL ℂ x))
  obtain ⟨hint, heq⟩ := h x ξ
  rw [classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton
    (mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral ν hρ hΦ hΨ hσ hP
      hQ)] at heq
  simp only [ContMDiffSection.coeFn_mk, hsx, ContinuousLinearMap.comp_apply,
    t'.symmL_continuousLinearMapAt hx, hχx.self_of_nhds, one_smul, Complex.ofReal_one, one_mul]
    at hint heq
  exact ⟨hint, heq⟩

/-- *Averaging fixes invariant principal symbols.* In the setting of
{name}`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`, if the
principal symbol of {lean}`P` is invariant under the actions,
$`\Phi_g(x) \circ \sigma_m(P)((\rho g)^{-1} x, \xi \circ d\rho_g) \circ \Psi_g(x) = \sigma_m(P)(x, \xi)`,
then the principal symbol of the average {lean}`Q` of {lean}`P` is $`\nu(G) \sigma_m(P)`. For a
probability measure {lean}`ν`, such as the normalized Haar measure, {lean}`Q` has the same principal
symbol as {lean}`P`. -/
theorem sectionClassicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_eq
    (hinv : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        (Ψ g x w)) = sectionClassicalPrincipalSymbol m P x ξ w)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m Q x ξ =
      (ν.real univ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ := by
  -- Compare the two sides through the functionals `ℓ ∘ t'ₓ`, for the trivialization `t'` at `x`.
  set t' := trivializationAt W F x
  have hx : x ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x
  have hinj : Function.Injective (t'.continuousLinearMapAt ℂ x) := by
    rw [← t'.coe_continuousLinearEquivAt_eq (R := ℂ) hx]
    exact (t'.continuousLinearEquivAt ℂ x hx).injective
  refine LinearMap.ext fun w ↦ hinj ((SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_)
  have h :=
    (integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral ν
      hρ hΦ hΨ hσ hP hQ x ξ w (ℓ.comp (t'.continuousLinearMapAt ℂ x))).2
  simp only [ContinuousLinearMap.comp_apply, hinv, integral_const] at h
  rw [h, LinearMap.smul_apply, map_smul, map_smul, Complex.real_smul, smul_eq_mul]

/-- *Averaging changes an operator with invariant principal symbol only in lower order.* In the
setting of {name}`TauCeti.sectionClassicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_eq`,
the average {lean}`Q` of {lean}`P` differs from $`\nu(G) P` by an operator of order $`m - 1`. In
particular, for a probability measure {lean}`ν`, {lean}`Q` has the same principal symbol as
{lean}`P`. -/
theorem sub_smul_mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral
    (hinv : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        (Ψ g x w)) = sectionClassicalPrincipalSymbol m P x ξ w) :
    Q - (ν.real univ : ℂ) • P ∈ sectionClassicalPseudodifferentialOperators (m - 1) :=
  sub_mem_sectionClassicalPseudodifferentialOperators_of_sectionClassicalPrincipalSymbol_eq
    (mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral ν hρ hΦ hΨ hσ hP
      hQ) (Submodule.smul_mem _ _ hP) fun x ξ ↦ by
    rw [sectionClassicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_eq ν hρ hΦ hΨ hσ hP hQ
      hinv, sectionClassicalPrincipalSymbol_smul hP]

end Average

end TauCeti
