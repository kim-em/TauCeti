/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.SymmetricPower.Transition
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Complex
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.SymmetricPower.Manifold
import TauCeti.LinearAlgebra.TotallyReal.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of curves in the symmetric power: total reality and transversality

Let $`\alpha` be a Hausdorff complex curve, so that its $`n`-th symmetric power
$`\operatorname{Sym} \alpha n` is a complex manifold for its elementary-symmetric charts
({name}`TauCeti.isManifold_symChartedSpace`). Given real curves $`\gamma_1, \ldots, \gamma_n` in
$`\alpha`, immersed at parameters $`t_1, \ldots, t_n` whose points $`\gamma_i(t_i)` are pairwise
distinct, the map

$`\Gamma : \mathbb{R}^n \to \operatorname{Sym} \alpha n`,
$`(s_1, \ldots, s_n) \mapsto \{\gamma_1(s_1), \ldots, \gamma_n(s_n)\}`

is an immersion at $`(t_1, \ldots, t_n)` in every chart of $`\operatorname{Sym} \alpha n`, and its
tangent space there is a _maximal totally real_ subspace of the complex coordinate space: it meets
its image under multiplication by $`i` only in $`0`, and spans with it. When $`\gamma_i` locally
parametrizes the $`i`-th attaching curve $`\alpha_i` of a Heegaard diagram, $`\Gamma` locally
parametrizes the torus $`T_{\alpha} = \alpha_1 \times \cdots \times \alpha_n`
({name (scope := "TauCeti.Data.Sym.Pi")}`Sym.pi`,
{name (scope := "TauCeti.Data.Sym.Pi")}`Sym.ofFn_mem_pi`), whose points are always such tuples of
distinct points because attaching curves are pairwise disjoint. Thus, after supplying those local
parametrizations, the result gives the tangent-space criterion needed for the tori in the
holomorphic-disk boundary conditions of Ozsváth–Szabó. The global statement, that the product of
pairwise disjoint embedded circles is a totally real embedding of the torus, is
{name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.HeegaardTorus")}`Sym.isTotallyRealEmbedding_ofFn_map`.

In every chart at a tuple $`p` of distinct points, the derivative of every such product through $`p`
is one complex-linear isomorphism $`T`, depending only on $`p` and the chart, applied to the
diagonal map $`\tau \mapsto (\tau_i v_i)_i` of the velocities $`v_i`. Two products $`\Gamma` and
$`\Delta` through the same unordered tuple, the second through the same points in another order,
therefore have complementary tangent spaces exactly when the two diagonal maps do, that is, exactly
when at each point the two curves through it have real-independent velocities
({forward}`TauCeti.isCompl_range_fderiv_symChartAt_ofFn_iff`). This is the transversality of the
tori $`T_{\alpha}` and $`T_{\beta}` at a generator, read in a chart; its global form is
{name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.HeegaardTorus")}`Sym.isCompl_range_mfderiv_ofFn_map_iff`.

## Main declarations

* {forward}`TauCeti.differentiableAt_symChartAt_ofFn`: the product of the curves, read in a chart of
  the symmetric power, is real-differentiable.
* {forward}`TauCeti.contDiffAt_symChartAt_ofFn`: it is as smooth as the curves.
* {forward}`TauCeti.fderiv_symChartAt_ofFn_injective`: it is an immersion.
* {forward}`TauCeti.isMaximalTotallyReal_range_fderiv_symChartAt_ofFn`: its tangent space is maximal
  totally real.
* {forward}`TauCeti.isCompl_range_fderiv_symChartAt_ofFn_iff`: two such products through the same
  unordered tuple have complementary tangent spaces exactly when the curves meet transversally at
  each of its points.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.
-/

public section

open Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Products of curves in the symmetric power -/

section Curves

variable {α : Type*} [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α]
  [IsManifold 𝓘(ℂ) 1 α] {n : ℕ}

/-- The real-linear map $`\tau \mapsto (\tau i \cdot v i)_i`, the derivative of a product of curves
with velocities $`v i` read in product coordinates. -/
private noncomputable def diagonalSmulRight (v : Fin n → ℂ) : (Fin n → ℝ) →L[ℝ] Fin n → ℂ :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (v i)

private theorem diagonalSmulRight_apply (v : Fin n → ℂ) (τ : Fin n → ℝ) (i : Fin n) :
    diagonalSmulRight v τ i = τ i • v i :=
  rfl

private theorem coe_diagonalSmulRight (v : Fin n → ℂ) :
    (diagonalSmulRight v : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℂ) =
      LinearMap.pi fun i => (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (v i) :=
  LinearMap.ext fun _ => rfl

/-- The core computation: in every chart of the symmetric power at a tuple {lean}`p` of distinct
points, every product of real curves through {lean}`p` is differentiable, and its derivative is one
fixed complex-linear injection, depending only on {lean}`p` and the chart, applied to the diagonal
map of the velocity vectors. -/
private theorem exists_forall_hasFDerivAt_symChartAt_ofFn {p : Fin n → α}
    (hinj : Function.Injective p) (s : Sym α n)
    (hs : Sym.ofFn p ∈ (symChartAt (K := ℂ) s).source) :
    ∃ T' : (Fin n → ℂ) →L[ℂ] Fin n → ℂ, Function.Injective T' ∧
      ∀ {γ : Fin n → ℝ → α} {t₀ : Fin n → ℝ} {v : Fin n → ℂ}, (∀ i, γ i (t₀ i) = p i) →
        (∀ i, ContinuousAt (γ i) (t₀ i)) →
        (∀ i, HasDerivAt (fun t => chartAt ℂ (p i) (γ i t)) (v i) (t₀ i)) →
        HasFDerivAt (fun t => symChartAt (K := ℂ) s (Sym.ofFn fun i => γ i (t i)))
          ((T'.restrictScalars ℝ).comp (diagonalSmulRight v)) t₀ := by
  obtain ⟨T, T', -, hT'inj, hT', hT⟩ := exists_injective_hasFDerivAt_symChartAt_ofFn hinj s hs
  refine ⟨T', hT'inj, fun {γ t₀ v} hp hγ hv => ?_⟩
  obtain rfl : p = fun i => γ i (t₀ i) := funext fun i => (hp i).symm
  -- the product coordinates of the curves, with the diagonal derivative of the velocities
  have hG : HasFDerivAt (fun t : Fin n → ℝ => fun j => chartAt ℂ (γ j (t₀ j)) (γ j (t j)))
      (diagonalSmulRight v) t₀ := by
    refine hasFDerivAt_pi.2 fun i => ?_
    refine (HasFDerivAt.comp (f := fun t : Fin n → ℝ => t i) t₀ (hv i).hasFDerivAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt)).congr_fderiv
      ?_
    ext τ
    simp
  refine ((hT'.restrictScalars ℝ).comp t₀ hG).congr_of_eventuallyEq ?_
  exact Tendsto.eventually (continuousAt_pi.2 fun i =>
    ContinuousAt.comp (f := fun t : Fin n → ℝ => t i) (hγ i) (continuous_apply i).continuousAt) hT

/-- In every chart of the symmetric power at a tuple of distinct points on immersed curves, the
product of the curves is differentiable, and its derivative is a complex-linear injection applied
to the diagonal map of the velocity vectors. -/
private theorem exists_hasFDerivAt_symChartAt_ofFn {γ : Fin n → ℝ → α} {t₀ : Fin n → ℝ}
    {v : Fin n → ℂ} (hinj : Function.Injective fun i => γ i (t₀ i))
    (hγ : ∀ i, ContinuousAt (γ i) (t₀ i))
    (hv : ∀ i, HasDerivAt (fun t => chartAt ℂ (γ i (t₀ i)) (γ i t)) (v i) (t₀ i)) (s : Sym α n)
    (hs : Sym.ofFn (fun i => γ i (t₀ i)) ∈ (symChartAt (K := ℂ) s).source) :
    ∃ T' : (Fin n → ℂ) →L[ℂ] Fin n → ℂ, Function.Injective T' ∧
      HasFDerivAt (fun t => symChartAt (K := ℂ) s (Sym.ofFn fun i => γ i (t i)))
        ((T'.restrictScalars ℝ).comp (diagonalSmulRight v)) t₀ :=
  let ⟨T', hT', hD⟩ := exists_forall_hasFDerivAt_symChartAt_ofFn hinj s hs
  ⟨T', hT', hD (fun _ => rfl) hγ hv⟩

/-- A complex-linear injection applied to the diagonal map of nonzero vectors is injective, with
totally real range. -/
private theorem injective_and_isTotallyReal_comp_pi_smulRight
    {T' : (Fin n → ℂ) →L[ℂ] Fin n → ℂ} (hT' : Function.Injective T') {v : Fin n → ℂ}
    (hv0 : ∀ i, v i ≠ 0) :
    Function.Injective ((T'.restrictScalars ℝ).comp (diagonalSmulRight v)) ∧
      IsTotallyReal (AlmostComplexStructure.ofComplexModule (Fin n → ℂ)).toLinearMap
        (LinearMap.range ((T'.restrictScalars ℝ).comp (diagonalSmulRight v) :
          (Fin n → ℝ) →ₗ[ℝ] Fin n → ℂ)) := by
  refine ⟨hT'.comp fun τ τ' h => funext fun i => ?_, ?_⟩
  · exact smul_left_injective ℝ (hv0 i) <| (diagonalSmulRight_apply v τ i).symm.trans
      ((congrFun h i).trans (diagonalSmulRight_apply v τ' i))
  · rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, coe_diagonalSmulRight]
    refine (isTotallyReal_range_pi_smulRight).map hT' ?_
    refine LinearMap.ext fun c => ?_
    simp

variable {γ : Fin n → ℝ → α} {t₀ : Fin n → ℝ} {v : Fin n → ℂ}

/-- The product of real curves in a complex curve, read in a chart of the symmetric power, is
real-differentiable at a parameter where the curves are differentiable and pass through pairwise
distinct points. -/
theorem differentiableAt_symChartAt_ofFn (hinj : Function.Injective fun i => γ i (t₀ i))
    (hγ : ∀ i, ContinuousAt (γ i) (t₀ i))
    (hv : ∀ i, HasDerivAt (fun t => chartAt ℂ (γ i (t₀ i)) (γ i t)) (v i) (t₀ i)) (s : Sym α n)
    (hs : Sym.ofFn (fun i => γ i (t₀ i)) ∈ (symChartAt (K := ℂ) s).source) :
    DifferentiableAt ℝ (fun t => symChartAt (K := ℂ) s (Sym.ofFn fun i => γ i (t i))) t₀ :=
  let ⟨_, _, hD⟩ := exists_hasFDerivAt_symChartAt_ofFn hinj hγ hv s hs
  hD.differentiableAt

/-- The product of real curves in a complex curve, read in a chart of the symmetric power, is $`C^k`
at a parameter where the curves, read in charts of {lean}`α`, are $`C^k` and pass through pairwise
distinct points: near such a tuple the chart is an analytic function of the coordinates of the
points. -/
theorem contDiffAt_symChartAt_ofFn {k : ℕ∞ω} (hinj : Function.Injective fun i => γ i (t₀ i))
    (hγ : ∀ i, ContinuousAt (γ i) (t₀ i))
    (hk : ∀ i, ContDiffAt ℝ k (fun t => chartAt ℂ (γ i (t₀ i)) (γ i t)) (t₀ i)) (s : Sym α n)
    (hs : Sym.ofFn (fun i => γ i (t₀ i)) ∈ (symChartAt (K := ℂ) s).source) :
    ContDiffAt ℝ k (fun t => symChartAt (K := ℂ) s (Sym.ofFn fun i => γ i (t i))) t₀ := by
  obtain ⟨T, -, hTa, -, -, hT⟩ := exists_injective_hasFDerivAt_symChartAt_ofFn hinj s hs
  -- the product coordinates of the curves are `C^k`, and the chart is analytic in them
  have hG : ContDiffAt ℝ k (fun t : Fin n → ℝ => fun j => chartAt ℂ (γ j (t₀ j)) (γ j (t j)))
      t₀ :=
    contDiffAt_pi.2 fun j => ContDiffAt.comp (g := fun t => chartAt ℂ (γ j (t₀ j)) (γ j t)) t₀
      (hk j) (contDiffAt_apply ℝ (fun _ : Fin n => ℝ) j t₀)
  refine ((hTa.contDiffAt.restrict_scalars ℝ).comp t₀ hG).congr_of_eventuallyEq ?_
  exact Tendsto.eventually (continuousAt_pi.2 fun i =>
    ContinuousAt.comp (f := fun t : Fin n → ℝ => t i) (hγ i) (continuous_apply i).continuousAt) hT

/-- *The product of immersed curves is an immersion into the symmetric power.* If real curves
$`\gamma i` in a complex curve have nonzero velocity at $`t_0 i` and pass there through pairwise
distinct points, then $`t \mapsto \{\gamma_1(t_1), \ldots, \gamma_n(t_n)\}`, read in any chart of
the symmetric power, has injective derivative at {lean}`t₀`. -/
theorem fderiv_symChartAt_ofFn_injective (hinj : Function.Injective fun i => γ i (t₀ i))
    (hγ : ∀ i, ContinuousAt (γ i) (t₀ i))
    (hv : ∀ i, HasDerivAt (fun t => chartAt ℂ (γ i (t₀ i)) (γ i t)) (v i) (t₀ i))
    (hv0 : ∀ i, v i ≠ 0) (s : Sym α n)
    (hs : Sym.ofFn (fun i => γ i (t₀ i)) ∈ (symChartAt (K := ℂ) s).source) :
    Function.Injective
      (fderiv ℝ (fun t => symChartAt (K := ℂ) s (Sym.ofFn fun i => γ i (t i))) t₀) := by
  obtain ⟨T', hT', hD⟩ := exists_hasFDerivAt_symChartAt_ofFn hinj hγ hv s hs
  rw [hD.fderiv]
  exact (injective_and_isTotallyReal_comp_pi_smulRight hT' hv0).1

/-- *Products of immersed curves are maximal totally real in the symmetric power.* If real curves
$`\gamma i` in a complex curve have nonzero velocity at $`t_0 i` and pass there through pairwise
distinct points, then in every chart of the symmetric power the tangent space of
$`t \mapsto \{\gamma_1(t_1), \ldots, \gamma_n(t_n)\}` at {lean}`t₀` is a maximal totally real
subspace of {lean}`Fin n → ℂ`: it is complementary to its image under multiplication by $`i`.
Applied to local parametrizations of pairwise disjoint attaching curves, this supplies the required
tangent-space criterion for the corresponding torus in $`\operatorname{Sym}^g(\Sigma)`. -/
theorem isMaximalTotallyReal_range_fderiv_symChartAt_ofFn
    (hinj : Function.Injective fun i => γ i (t₀ i))
    (hγ : ∀ i, ContinuousAt (γ i) (t₀ i))
    (hv : ∀ i, HasDerivAt (fun t => chartAt ℂ (γ i (t₀ i)) (γ i t)) (v i) (t₀ i))
    (hv0 : ∀ i, v i ≠ 0) (s : Sym α n)
    (hs : Sym.ofFn (fun i => γ i (t₀ i)) ∈ (symChartAt (K := ℂ) s).source) :
    IsMaximalTotallyReal (AlmostComplexStructure.ofComplexModule (Fin n → ℂ)).toLinearMap
      (LinearMap.range
        (fderiv ℝ (fun t => symChartAt (K := ℂ) s (Sym.ofFn fun i => γ i (t i))) t₀ :
          (Fin n → ℝ) →ₗ[ℝ] Fin n → ℂ)) := by
  obtain ⟨T', hT', hD⟩ := exists_hasFDerivAt_symChartAt_ofFn hinj hγ hv s hs
  obtain ⟨hinjD, hreal⟩ := injective_and_isTotallyReal_comp_pi_smulRight hT' hv0
  rw [hD.fderiv]
  refine hreal.isMaximalTotallyReal ?_ ?_
  · exact (AlmostComplexStructure.ofComplexModule (Fin n → ℂ)).injective.comp Subtype.val_injective
  · rw [LinearMap.finrank_range_of_inj hinjD]
    simp [Module.finrank_pi_fintype, mul_comm]

/-! ### Transverse products of curves -/

/-- *Products of transverse curves are transverse in the symmetric power.* Let $`\gamma i` and
$`\delta j` be real curves in a complex curve, such that the points $`\gamma(i, t_0(i))` are
pairwise distinct and are the points $`\delta(j, u_0(j))` up to the permutation {lean}`σ`:
{lean}`∀ i, δ (σ i) (u₀ (σ i)) = γ i (t₀ i)`. In every chart of the symmetric power, the tangent
spaces at their common unordered tuple of $`t \mapsto \{\gamma_1(t_1), \ldots, \gamma_n(t_n)\}` and
of $`u \mapsto \{\delta_1(u_1), \ldots, \delta_n(u_n)\}` are complementary exactly when, at every
point $`\gamma(i, t_0(i))`, the velocities of $`\gamma i` and $`\delta(\sigma(i))` are linearly
independent over $`\mathbb{R}`. Applied to local parametrizations of the attaching curves of a
Heegaard diagram, this says that the tori $`T_{\alpha}` and $`T_{\beta}` meet transversally at a
generator exactly when each of its points is a transverse intersection of an {lean}`α`-curve and a
$`\beta`-curve. -/
theorem isCompl_range_fderiv_symChartAt_ofFn_iff {γ δ : Fin n → ℝ → α} {t₀ u₀ : Fin n → ℝ}
    {v w : Fin n → ℂ} {σ : Equiv.Perm (Fin n)} (hinj : Function.Injective fun i => γ i (t₀ i))
    (hσ : ∀ i, δ (σ i) (u₀ (σ i)) = γ i (t₀ i))
    (hγ : ∀ i, ContinuousAt (γ i) (t₀ i)) (hδ : ∀ j, ContinuousAt (δ j) (u₀ j))
    (hv : ∀ i, HasDerivAt (fun t => chartAt ℂ (γ i (t₀ i)) (γ i t)) (v i) (t₀ i))
    (hw : ∀ j, HasDerivAt (fun t => chartAt ℂ (δ j (u₀ j)) (δ j t)) (w j) (u₀ j)) (s : Sym α n)
    (hs : Sym.ofFn (fun i => γ i (t₀ i)) ∈ (symChartAt (K := ℂ) s).source) :
    IsCompl
        (LinearMap.range
          (fderiv ℝ (fun t => symChartAt (K := ℂ) s (Sym.ofFn fun i => γ i (t i))) t₀ :
            (Fin n → ℝ) →ₗ[ℝ] Fin n → ℂ))
        (LinearMap.range
          (fderiv ℝ (fun u => symChartAt (K := ℂ) s (Sym.ofFn fun j => δ j (u j))) u₀ :
            (Fin n → ℝ) →ₗ[ℝ] Fin n → ℂ)) ↔
      ∀ i, LinearIndependent ℝ ![v i, w (σ i)] := by
  obtain ⟨T', hT', hD⟩ := exists_forall_hasFDerivAt_symChartAt_ofFn hinj s hs
  -- reindexing by `σ`, the second family passes through the same ordered tuple as the first
  set P : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)
  have hδσ : HasFDerivAt (fun u : Fin n → ℝ => symChartAt (K := ℂ) s (Sym.ofFn fun j => δ j (u j)))
      (((T'.restrictScalars ℝ).comp (diagonalSmulRight (w ∘ σ))).comp P) u₀ := by
    have h := hD (γ := fun i => δ (σ i)) (t₀ := u₀ ∘ σ) (v := w ∘ σ) hσ (fun i => hδ (σ i))
      fun i => by
        have hwi := hw (σ i)
        rw [hσ i] at hwi
        exact hwi
    refine (h.comp u₀ P.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    exact congrArg _ (Sym.ofFn_comp_perm σ fun j => δ j (u j)).symm
  have hP : LinearMap.range (P : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 fun u => ⟨u ∘ σ.symm, funext fun i => by simp [P]⟩
  -- `T'` is an injective endomorphism of the finite-dimensional space `Fin n → ℂ`, so it is
  -- bijective, and so is its real restriction, which has the same underlying function
  have hsurj : Function.Surjective T' := by
    rw [← ContinuousLinearMap.coe_coe] at hT' ⊢
    exact LinearMap.injective_iff_surjective.1 hT'
  have hbij : Function.Bijective (T'.restrictScalars ℝ : (Fin n → ℂ) →ₗ[ℝ] Fin n → ℂ) := by
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrictScalars']
    exact ⟨hT', hsurj⟩
  simp only [(hD (fun _ => rfl) hγ hv).fderiv, hδσ.fderiv, ContinuousLinearMap.toLinearMap_comp]
  rw [LinearMap.range_comp_of_range_eq_top _ hP, LinearMap.range_comp, LinearMap.range_comp,
    ← Submodule.orderIsoMapComapOfBijective_apply _ hbij,
    ← Submodule.orderIsoMapComapOfBijective_apply _ hbij, ← OrderIso.isCompl_iff,
    coe_diagonalSmulRight, coe_diagonalSmulRight, isCompl_range_pi_smulRight_iff]
  simp only [Function.comp_apply]

end Curves

end TauCeti
