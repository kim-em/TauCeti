/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Mixed.Basic
public import TauCeti.Analysis.PDE.Spectrum.MinMax
public import TauCeti.Analysis.PDE.Spectrum.Operator.Mixed
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import scripts.DocRoles

set_option doc.verso true

/-!
# The min–max principle for the mixed eigenvalues

Let $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` be a divergence-form operator
on an open set $`\Omega \subseteq \mathbb{R}^n` with energy form $`a(u, v)`, and let $`\Gamma` be a
set disjoint from $`\Omega`, typically a part of its boundary. Write $`H^1_{\Gamma}(\Omega)` for the
space {name}`TauCeti.W1pVanishingOn` (applied to mu, Ω, 2 and Γ) of Sobolev functions vanishing on
$`\Gamma`. For $`k \in \mathbb{N}` the *$`k`-th mixed eigenvalue* $`\lambda_k(\Gamma)`, counted from
$`k = 0` with multiplicity, is defined by the Courant–Fischer min–max principle
({forward}`TauCeti.PDE.mixedEigenvalue`): it is the infimum of the constants $`C` for which some
subspace $`W` of $`H^1_{\Gamma}(\Omega)`, whose values span a subspace of $`L^2(\Omega)` of
dimension at least $`k + 1`, satisfies $`a(v, v) \le C \|v\|^2_{L^2(\Omega)}` for every $`v \in W`.
This is the Dirichlet condition on $`\Gamma` and the natural (conormal) condition on the rest of the
boundary; at $`\Gamma = \partial\Omega` it is the Dirichlet eigenvalue
{name}`TauCeti.PDE.dirichletEigenvalue` ({forward}`TauCeti.PDE.mixedEigenvalue_frontier`), and for
$`\Gamma = \emptyset` on a domain where $`H^1_{\emptyset}(\Omega) = H^1(\Omega)` it is the $`k`-th
Neumann eigenvalue.

Unlike the Dirichlet case the energy form need not be coercive on $`H^1_{\Gamma}(\Omega)`: for
$`-\Delta` and $`\Gamma = \emptyset` the constants have zero energy. It is enough that the form is
symmetric and that the shifted form $`a + \omega \langle \cdot, \cdot \rangle_{L^2}`
({name}`TauCeti.PDE.mixedForm`) is coercive on $`H^1_{\Gamma}(\Omega)` for some $`\omega`, which is
a Gårding inequality ({name}`TauCeti.PDE.isCoercive_mixedForm`). Under the *Rellich property*, that
the value map $`H^1(\Omega) \to L^2(\Omega)` is compact, as on a bounded Lipschitz domain
({name}`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain`):

* the abstract eigenbasis of the coercive shifted form along the compact value map, listed in
  nondecreasing order of its eigenvalues $`\kappa + \omega`
  ({name}`IsCoercive.exists_hilbertBasis_nat_monotone`), gives an orthonormal basis $`(e_k)` of
  $`L^2(\Omega)` with $`e_k` the value of some $`u_k \in H^1_{\Gamma}(\Omega)`,
  $`a(u_k, v) = \lambda_k \langle u_k, v \rangle_{L^2}` for every $`v \in H^1_{\Gamma}(\Omega)`
  ({forward}`TauCeti.PDE.exists_hilbertBasis_mixedEigenvalue`);
* the min–max infimum is attained ({forward}`TauCeti.PDE.isLeast_mixedEigenvalue`), the $`\lambda_k`
  are nondecreasing and tend to infinity ({forward}`TauCeti.PDE.monotone_mixedEigenvalue`,
  {forward}`TauCeti.PDE.tendsto_mixedEigenvalue_atTop`), and they are exactly the mixed eigenvalues
  ({forward}`TauCeti.PDE.isMixedEigenvalue_iff_exists_mixedEigenvalue_eq`), that is, the spectrum of
  the mixed realization ({forward}`TauCeti.PDE.spectrum_mixedOperator_eq_range`).

The min–max value is identified with the eigenbasis by the abstract min–max principle
{name}`TauCeti.isLeast_minMax_of_hilbertBasis`, applied to the nonnegative shifted form, whose
eigenvalues are $`\lambda_k + \omega` ({forward}`TauCeti.PDE.mixedEigenvalue_eq_of_hilbertBasis`).

Under the Rellich property, on a nonempty domain, the eigenvalues are *monotone in the boundary
part*. Let the form be symmetric on $`H^1_{\Gamma}(\Omega)` and coercive there after a shift, let
$`\Gamma \subseteq \Gamma'` and let $`\Gamma'` miss $`\Omega`. Then $`H^1_{\Gamma'}(\Omega)` is a
subspace of $`H^1_{\Gamma}(\Omega)`, so every subspace admissible in the min–max for $`\Gamma'` is
admissible for $`\Gamma`, and since both infima are attained,
$`\lambda_k(\Gamma) \le \lambda_k(\Gamma')` ({forward}`TauCeti.PDE.mixedEigenvalue_mono`). For
$`-\Delta`, again under the Rellich property on a nonempty domain, the eigenvalues for $`\Gamma` and
for $`\partial\Omega` are therefore ordered: $`\lambda_k(\Gamma) \le \lambda_k(\partial\Omega)` for
every $`\Gamma \subseteq \partial\Omega`
({forward}`TauCeti.PDE.mixedEigenvalue_laplacian_le_dirichletEigenvalue`), while
$`\lambda_0(\emptyset) = 0` on every nonempty bounded $`\Omega`
({name (scope := "TauCeti.Analysis.PDE.Spectrum.Mixed.ZeroEnergy")}`TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`,
in {module -checked}`TauCeti.Analysis.PDE.Spectrum.Mixed.ZeroEnergy`). For instance, on $`(0, 1)`
with $`\Gamma = \{0\}` the least Neumann, mixed and Dirichlet eigenvalues are $`0`, $`\pi^2 / 4` and
$`\pi^2`. The Neumann eigenvalues and the mixed eigenvalues with Dirichlet part $`\{a\}` of an
interval $`(a, b)` are computed in {module -checked}`TauCeti.Analysis.PDE.Spectrum.Mixed.Interval`,
from a complete family of eigenfunctions
({forward}`TauCeti.PDE.mixedEigenvalue_laplacian_eq_of_complete`).

The *bottom of the mixed spectrum* is identified as well. Under the Rellich property, on a nonempty
domain and for $`\Gamma` missing $`\Omega`, when the form is symmetric and coercive on
$`H^1_{\Gamma}(\Omega)` with no shift, $`\lambda_0(\Gamma)` is the first mixed eigenvalue
{name}`TauCeti.PDE.firstMixedEigenvalue`
({forward}`TauCeti.PDE.mixedEigenvalue_zero_eq_firstMixedEigenvalue`). So for $`-\Delta` on a
bounded connected Lipschitz domain, and $`\Gamma` missing $`\Omega` and meeting the boundary in a
set of positive surface measure, $`\lambda_0(\Gamma) > 0` and $`1 / \sqrt{\lambda_0(\Gamma)}` is the
optimal Poincaré–Friedrichs constant. Under the Rellich property, on a nonempty preconnected
$`\Omega` of finite measure and for every $`\Gamma` missing $`\Omega`, $`\lambda_1(\Gamma) > 0`
({name (scope := "TauCeti.Analysis.PDE.Spectrum.Mixed.ZeroEnergy")}`TauCeti.PDE.mixedEigenvalue_laplacian_one_pos`,
in {module -checked}`TauCeti.Analysis.PDE.Spectrum.Mixed.ZeroEnergy`): the functions of zero energy
are the constants, which span a single line. For $`\Gamma = \emptyset` on a bounded $`\Omega` this
gives $`\lambda_0(\emptyset) = 0 < \lambda_1(\emptyset)`, so $`0` occurs once in the min–max
sequence; the identification of $`\lambda_1(\emptyset)` with the least Rayleigh quotient of mean
zero is in {module -checked}`TauCeti.Analysis.PDE.Neumann.SecondEigenvalue`.

On a nonempty bounded Lipschitz domain the Rellich property holds
({name}`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain`), so there the eigenbasis of
$`-\Delta_{\Gamma}`, its attained min–max and its spectrum
$`0 \le \lambda_0(\Gamma) \le \lambda_1(\Gamma) \le \cdots \to \infty` hold for every $`\Gamma`
missing $`\Omega` with no further hypothesis
({forward}`TauCeti.PDE.exists_hilbertBasis_mixedEigenvalue_laplacian_of_isLipschitzDomain`,
{forward}`TauCeti.PDE.isLeast_mixedEigenvalue_laplacian_of_isLipschitzDomain` and
{forward}`TauCeti.PDE.mixedEigenvalue_laplacian_spectrum_of_isLipschitzDomain`).

## Main declarations

* {forward}`TauCeti.PDE.mixedEigenvalue`: the $`k`-th mixed eigenvalue, by min–max.
* {forward}`TauCeti.PDE.mixedEigenvalue_eq_of_hilbertBasis`: it is the $`k`-th term of every
  nondecreasing listing of the eigenvalues with an orthonormal eigenbasis.
* {forward}`TauCeti.PDE.mixedEigenvalue_frontier`: at $`\Gamma = \partial\Omega` it is the Dirichlet
  eigenvalue.
* {forward}`TauCeti.PDE.exists_hilbertBasis_mixedEigenvalue`,
  {forward}`TauCeti.PDE.isLeast_mixedEigenvalue`, {forward}`TauCeti.PDE.monotone_mixedEigenvalue`,
  {forward}`TauCeti.PDE.tendsto_mixedEigenvalue_atTop`,
  {forward}`TauCeti.PDE.isMixedEigenvalue_iff_exists_mixedEigenvalue_eq` and
  {forward}`TauCeti.PDE.spectrum_mixedOperator_eq_range`: under the Rellich property, the
  $`\lambda_k(\Gamma)` are the mixed spectrum, listed with multiplicity in nondecreasing order, with
  an orthonormal eigenbasis.
* {forward}`TauCeti.PDE.mixedEigenvalue_mono`: monotonicity in $`\Gamma`.
* {forward}`TauCeti.PDE.exists_hilbertBasis_mixedEigenvalue_laplacian`,
  {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_nonneg`,
  {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_mono`,
  {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_le_dirichletEigenvalue`,
  {forward}`TauCeti.PDE.monotone_mixedEigenvalue_laplacian` and
  {forward}`TauCeti.PDE.spectrum_mixedOperator_laplacian_eq_range`: the mixed Laplacian
  $`-\Delta_{\Gamma}`.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_eq_of_complete`: the mixed eigenvalues of
  $`-\Delta` are the eigenvalues of any complete orthogonal family of weak eigenfunctions, listed in
  nondecreasing order.
* {forward}`TauCeti.PDE.mixedEigenvalue_zero_eq_firstMixedEigenvalue`: $`\lambda_0(\Gamma)` is the
  first mixed eigenvalue when the form is coercive on $`H^1_{\Gamma}(\Omega)`.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_zero_pos_of_isLipschitzDomain` and
  {forward (full := TauCeti.PDE.isLeast_norm_value_le_mul_norm_gradient_inv_sqrt_mixedEigenvalue_zero_of_isLipschitzDomain)}`isLeast_norm_value_le_mul_norm_gradient_inv_sqrt_mixedEigenvalue_zero_of_isLipschitzDomain`:
  for $`\Gamma` of positive surface measure, $`\lambda_0(\Gamma) > 0` is the reciprocal of the
  square of the optimal Poincaré–Friedrichs constant.
* {forward}`TauCeti.PDE.exists_hilbertBasis_mixedEigenvalue_laplacian_of_isLipschitzDomain`,
  {forward}`TauCeti.PDE.isLeast_mixedEigenvalue_laplacian_of_isLipschitzDomain` and
  {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_spectrum_of_isLipschitzDomain`: the mixed
  Laplacian on a nonempty bounded Lipschitz domain, where the Rellich property holds outright.

## References

* R. Courant and D. Hilbert, _Methods of Mathematical Physics_, Vol. I, Chapter VI, §1–§2
  (min–max with natural boundary conditions, and the comparison of boundary conditions).
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Theorem 9.31 (the Dirichlet eigenbasis, whose proof carries over to $`H^1_{\Gamma}(\Omega)`).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ Γ' : Set (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

variable (mu Omega Γ a b c) in
/-- *The {lean}`k`-th mixed eigenvalue* of the divergence-form operator with coefficients $`a, b, c`
on $`\Omega`, with the Dirichlet condition on {lean}`Γ` and the natural condition on the rest of the
boundary, counted from $`k = 0` with multiplicity, by the Courant–Fischer min–max principle: the
infimum of the constants $`C` such that $`a(v, v) \le C \|v\|^2_{L^2(\Omega)}` for every $`v` in
some subspace $`W` of $`H^1_{\Gamma}(\Omega)` whose values span a subspace of $`L^2(\Omega)` of
dimension at least $`k + 1`.

For a symmetric form, coercive on $`H^1_{\Gamma}(\Omega)` after a shift, on a nonempty domain with
the Rellich property and for {lean}`Γ` missing $`\Omega`, the infimum is attained
({forward}`TauCeti.PDE.isLeast_mixedEigenvalue`) and equals the {lean}`k`-th term of the
nondecreasing listing of the mixed eigenvalues
({forward}`TauCeti.PDE.mixedEigenvalue_eq_of_hilbertBasis`). Otherwise the infimum may be over an
empty or unbounded set, and the value carries no information. -/
def mixedEigenvalue (k : ℕ) : ℝ :=
  sInf {C : ℝ | ∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
    k + 1 ≤ Module.finrank ℝ
      (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap) ∧
      ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
        C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2}

/-- The definition of the {lean}`k`-th mixed eigenvalue as an infimum. -/
theorem mixedEigenvalue_def (k : ℕ) :
    mixedEigenvalue mu Omega Γ a b c k =
      sInf {C : ℝ | ∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
        k + 1 ≤ Module.finrank ℝ
          (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)
            (Γ := Γ)).toLinearMap) ∧
          ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
            C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2} :=
  (rfl)

/-- *At the whole frontier the mixed eigenvalues are the Dirichlet eigenvalues*, since
$`H^1_{\partial\Omega}(\Omega) = H^1_0(\Omega)` ({name}`TauCeti.w1pVanishingOnSubmodule_frontier`).
-/
theorem mixedEigenvalue_frontier (k : ℕ) :
    mixedEigenvalue mu Omega (frontier (Omega : Set (EuclideanSpace ℝ ι))) a b c k =
      dirichletEigenvalue mu Omega a b c k := by
  -- `H¹_{∂Ω}(Ω)` and `H¹₀(Ω)` are the same subspace of `H¹(Ω)`, so the identity of `H¹(Ω)`
  -- matches the admissible subspaces of the two infima.
  let e : W1pVanishingOn mu Omega 2 (frontier (Omega : Set (EuclideanSpace ℝ ι))) ≃ₗ[ℝ]
      W1p0 mu Omega 2 :=
    LinearEquiv.ofEq _ _ (congrArg ClosedSubmodule.toSubmodule w1pVanishingOnSubmodule_frontier)
  have hval : (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap ∘ₗ e.toLinearMap =
      (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap :=
    LinearMap.ext fun v ↦ by
      simp [e, W1p0.valueL_apply, W1pVanishingOn.valueL_apply, LinearEquiv.coe_ofEq_apply]
  have hval' : (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap ∘ₗ
      e.symm.toLinearMap = (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap := by
    rw [← hval, LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
  rw [mixedEigenvalue_def, dirichletEigenvalue_def]
  congr 1
  ext C
  constructor
  · rintro ⟨W, hW, hC⟩
    refine ⟨W.map e.toLinearMap, by rwa [← Submodule.map_comp, hval], ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hC v hv
  · rintro ⟨W, hW, hC⟩
    refine ⟨W.map e.symm.toLinearMap, by rwa [← Submodule.map_comp, hval'], ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hC v hv

/-! ### The min–max principle -/

/-- The min–max principle {name}`TauCeti.isLeast_minMax_of_hilbertBasis` for the energy form on
$`H^1_{\Gamma}(\Omega)` and the value map $`H^1_{\Gamma}(\Omega) \to L^2(\Omega)`, applied to the
energy form shifted by $`\omega`, which is nonnegative, with eigenvalues shifted by $`\omega`. -/
private theorem isLeast_of_hilbertBasis {omega : ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hbdd : ∀ v : W1pVanishingOn mu Omega 2 Γ,
      -omega * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 ≤
        energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) {kappa : ℕ → ℝ}
    (hkappa : Monotone kappa) {u : ℕ → W1pVanishingOn mu Omega 2 Γ}
    (hvalue : ∀ j, W1p.value (u j : W1p mu Omega 2) = basis j)
    (heq : ∀ (j : ℕ) (v : W1pVanishingOn mu Omega 2 Γ),
      energyFormH1 a b c (u j : W1p mu Omega 2) (v : W1p mu Omega 2) =
        kappa j * ⟪W1p.value (u j : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (k : ℕ) :
    IsLeast {C : ℝ | ∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
      k + 1 ≤ Module.finrank ℝ
        (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2} (kappa k) := by
  have h := isLeast_minMax_of_hilbertBasis (B := (mixedForm hcoeff Γ omega).toLinearMap₁₂)
    (J := (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap)
    (kappa := fun j ↦ kappa j + omega)
    (fun v w ↦ by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, mixedForm_apply, hsymm v w,
        real_inner_comm (W1p.value (w : W1p mu Omega 2))])
    (fun v ↦ by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, mixedForm_apply,
        real_inner_self_eq_norm_sq]
      linarith [hbdd v])
    basis (fun i j hij ↦ by dsimp only; linarith [hkappa hij])
    (by simpa only [ContinuousLinearMap.coe_coe, W1pVanishingOn.valueL_apply] using hvalue)
    (fun j v ↦ by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, mixedForm_apply, heq,
        ContinuousLinearMap.coe_coe, W1pVanishingOn.valueL_apply]
      ring) k
  -- A constant `C` is admissible for the energy form exactly when `C + ω` is admissible for the
  -- shifted form.
  have hmem (C : ℝ) :
      (∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
        k + 1 ≤ Module.finrank ℝ (W.map
          (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap) ∧
          ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
            C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2) ↔
        C + omega ∈ {C : ℝ | ∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
          k + 1 ≤ Module.finrank ℝ (W.map
            (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap) ∧
            ∀ v ∈ W, (mixedForm hcoeff Γ omega).toLinearMap₁₂ v v ≤
              C * ‖(W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)
                (Γ := Γ)).toLinearMap v‖ ^ 2} := by
    simp only [mem_ofPred_eq, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      mixedForm_apply, real_inner_self_eq_norm_sq, ContinuousLinearMap.coe_coe,
      W1pVanishingOn.valueL_apply, add_mul, add_le_add_iff_right]
  exact ⟨(hmem _).2 h.1, fun C hC ↦ le_of_add_le_add_right (h.2 ((hmem C).1 hC))⟩

/-- *The Courant–Fischer min–max principle for the mixed eigenvalues.* Let the energy form {lean}`a`
be symmetric on $`H^1_{\Gamma}(\Omega)` and bounded below there,
$`a(v, v) \ge -\omega \|v\|^2_{L^2}`, and let $`\kappa_0 \le \kappa_1 \le \cdots` be eigenvalues
with eigenfunctions $`u_j \in H^1_{\Gamma}(\Omega)`,
$`a(u_j, v) = \kappa_j \langle u_j, v \rangle_{L^2}` for every $`v \in H^1_{\Gamma}(\Omega)`, whose
values form an orthonormal basis of $`L^2(\Omega)`. Then $`\kappa_k` is the {lean}`k`-th mixed
eigenvalue $`\lambda_k(\Gamma)`. In particular any two such listings agree.
-/
theorem mixedEigenvalue_eq_of_hilbertBasis {omega : ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hbdd : ∀ v : W1pVanishingOn mu Omega 2 Γ,
      -omega * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 ≤
        energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) {kappa : ℕ → ℝ}
    (hkappa : Monotone kappa) {u : ℕ → W1pVanishingOn mu Omega 2 Γ}
    (hvalue : ∀ j, W1p.value (u j : W1p mu Omega 2) = basis j)
    (heq : ∀ (j : ℕ) (v : W1pVanishingOn mu Omega 2 Γ),
      energyFormH1 a b c (u j : W1p mu Omega 2) (v : W1p mu Omega 2) =
        kappa j * ⟪W1p.value (u j : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (k : ℕ) :
    mixedEigenvalue mu Omega Γ a b c k = kappa k :=
  (isLeast_of_hilbertBasis hcoeff hsymm hbdd basis hkappa hvalue heq k).csInf_eq

/-- A form coercive after the shift by $`\omega` is bounded below by $`-\omega \|v\|^2_{L^2}`. -/
private theorem neg_mul_norm_sq_le_energyFormH1 {omega : ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hB : IsCoercive (mixedForm hcoeff Γ omega)) (v : W1pVanishingOn mu Omega 2 Γ) :
    -omega * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  have h := hB.apply_self_nonneg v
  rw [mixedForm_apply, real_inner_self_eq_norm_sq] at h
  linarith

/-! ### The mixed eigenvalues under the Rellich property -/

section Rellich

variable [Nonempty ι] {omega : ℝ}
  (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hB : IsCoercive (mixedForm hcoeff Γ omega)) (hΓ : Disjoint Γ Omega)
  (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
  (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
  (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
include hB hΓ hsymm hK hOmega

/-- The eigenbasis of the shifted form along the value map, listed with its eigenvalues in
nondecreasing order. The eigenvalues have finite sublevel sets and exhaust the mixed spectrum. -/
private theorem exists_hilbertBasis_nat_monotone :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) (kappa : ℕ → ℝ)
      (u : ℕ → W1pVanishingOn mu Omega 2 Γ),
      Monotone kappa ∧ Tendsto kappa atTop atTop ∧
      (∀ k, W1p.value (u k : W1p mu Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1pVanishingOn mu Omega 2 Γ),
        energyFormH1 a b c (u k : W1p mu Omega 2) (v : W1p mu Omega 2) =
          kappa k * ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
      ∀ kappa' : ℝ, IsMixedEigenvalue mu Omega Γ a b c kappa' ↔
        ∃ k, kappa k = kappa' := by
  obtain ⟨basis, nu, u, hmono, htendsto, -, hvalue, heq, hiff, -⟩ :=
    hB.exists_hilbertBasis_nat_monotone (W1pVanishingOn.isCompactOperator_valueL hK)
      (W1pVanishingOn.denseRange_valueL_two hΓ)
      (fun v w ↦ by rw [mixedForm_apply, mixedForm_apply, hsymm, real_inner_comm])
      (L2.not_finiteDimensional_restrict_of_isOpen mu Omega.isOpen hOmega)
  -- The eigenvalues of the energy form are those of the shifted form, shifted back by `ω`.
  have hshift (kappa : ℝ) (w : W1pVanishingOn mu Omega 2 Γ) :
      (∀ v, mixedForm hcoeff Γ omega w v =
        (kappa + omega) * ⟪W1pVanishingOn.valueL w, W1pVanishingOn.valueL v⟫_ℝ) ↔
        ∀ v : W1pVanishingOn mu Omega 2 Γ,
          energyFormH1 a b c (w : W1p mu Omega 2) (v : W1p mu Omega 2) =
            kappa * ⟪W1p.value (w : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ :=
    forall_congr' fun v ↦ by
      rw [mixedForm_apply, W1pVanishingOn.valueL_apply, W1pVanishingOn.valueL_apply, add_mul,
        add_left_inj]
  refine ⟨basis, fun k ↦ nu k - omega, u, fun i j hij ↦ sub_le_sub_right (hmono hij) _,
    by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-omega) htendsto,
    fun k ↦ by rw [← W1pVanishingOn.valueL_apply, hvalue],
    fun k ↦ (hshift _ _).1 (by simpa only [sub_add_cancel] using heq k), fun kappa' ↦ ?_⟩
  have h := hiff (kappa' + omega)
  simp only [hshift] at h
  simpa only [isMixedEigenvalue_iff, sub_eq_iff_eq_add] using h

/-- *The mixed eigenvalues with an eigenbasis.* For a symmetric energy form, coercive on
$`H^1_{\Gamma}(\Omega)` after the shift by $`\omega`, on a nonempty domain with the Rellich property
and for {lean}`Γ` missing $`\Omega`, there is an orthonormal basis $`(e_k)` of $`L^2(\Omega)` such
that $`e_k` is the value of some $`u_k \in H^1_{\Gamma}(\Omega)` with
$`a(u_k, v) = \lambda_k(\Gamma) \langle u_k, v \rangle_{L^2}` for every
$`v \in H^1_{\Gamma}(\Omega)`, where $`\lambda_k(\Gamma)` is the min–max eigenvalue
{name}`TauCeti.PDE.mixedEigenvalue`. In this basis the solution operator $`S` of the shifted mixed
problem is diagonal, $`S e_k = (\lambda_k(\Gamma) + \omega)^{-1} e_k`, so
$`S f = \sum_k (\lambda_k(\Gamma) + \omega)^{-1} \langle e_k, f \rangle e_k`. -/
theorem exists_hilbertBasis_mixedEigenvalue :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega)))
      (u : ℕ → W1pVanishingOn mu Omega 2 Γ),
      (∀ k, W1p.value (u k : W1p mu Omega 2) = basis k) ∧
      (∀ (k : ℕ) (v : W1pVanishingOn mu Omega 2 Γ),
        energyFormH1 a b c (u k : W1p mu Omega 2) (v : W1p mu Omega 2) =
          mixedEigenvalue mu Omega Γ a b c k *
            ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
      (∀ k, mixedSolutionOperator hcoeff Γ hB (basis k) =
        (mixedEigenvalue mu Omega Γ a b c k + omega)⁻¹ • basis k) ∧
      ∀ f : Lp ℝ 2 (mu.restrict Omega),
        HasSum (fun k ↦ (mixedEigenvalue mu Omega Γ a b c k + omega)⁻¹ • basis.repr f k • basis k)
          (mixedSolutionOperator hcoeff Γ hB f) := by
  obtain ⟨basis, kappa, u, hmono, -, hvalue, heq, -⟩ :=
    exists_hilbertBasis_nat_monotone hcoeff hB hΓ hsymm hK hOmega
  have hk := mixedEigenvalue_eq_of_hilbertBasis hcoeff hsymm
    (neg_mul_norm_sq_le_energyFormH1 hcoeff hB) basis hmono hvalue heq
  -- Each basis vector is an eigenvector of `S` with eigenvalue `(λₖ + ω)⁻¹`.
  have hS (k : ℕ) : mixedSolutionOperator hcoeff Γ hB (basis k) =
      (mixedEigenvalue mu Omega Γ a b c k + omega)⁻¹ • basis k := by
    rw [hk]
    -- `kappa k + ω` is an eigenvalue of the coercive shifted form, hence positive.
    have hpos : kappa k + omega ≠ 0 :=
      (hB.pos_of_forall_apply_eq_smul_inner W1pVanishingOn.valueL (u := u k)
        (fun h0 ↦ basis.orthonormal.ne_zero k (by
          rw [← hvalue k, h0, ZeroMemClass.coe_zero, map_zero]))
        fun v ↦ by
          rw [mixedForm_apply, W1pVanishingOn.valueL_apply, W1pVanishingOn.valueL_apply, heq,
            add_mul]).ne'
    refine (mixedSolutionOperator_apply_eq hcoeff hB (f := basis k)
      (u := (kappa k + omega)⁻¹ • u k) fun v ↦ ?_).trans ?_
    · rw [Submodule.coe_smul, energyFormH1_smul_left, heq, map_smul, real_inner_smul_left,
        hvalue]
      field_simp
    · rw [Submodule.coe_smul, map_smul, hvalue]
  exact ⟨basis, u, hvalue, fun k v ↦ by rw [hk, heq], hS,
    (mixedSolutionOperator hcoeff Γ hB).hasSum_smul_repr_of_apply_eq_smul basis _ hS⟩

/-- *The min–max principle is attained.* For a symmetric energy form, coercive on
$`H^1_{\Gamma}(\Omega)` after a shift, on a nonempty domain with the Rellich property and for
{lean}`Γ` missing $`\Omega`, $`\lambda_k(\Gamma)` is the least $`C` for which some subspace $`W` of
$`H^1_{\Gamma}(\Omega)`, whose values span a subspace of $`L^2(\Omega)` of dimension at least
$`k + 1`, satisfies $`a(v, v) \le C \|v\|^2_{L^2(\Omega)}` for every $`v \in W`. -/
theorem isLeast_mixedEigenvalue (k : ℕ) :
    IsLeast {C : ℝ | ∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
      k + 1 ≤ Module.finrank ℝ
        (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2} (mixedEigenvalue mu Omega Γ a b c k) := by
  obtain ⟨basis, kappa, u, hmono, -, hvalue, heq, -⟩ :=
    exists_hilbertBasis_nat_monotone hcoeff hB hΓ hsymm hK hOmega
  have hbdd := neg_mul_norm_sq_le_energyFormH1 hcoeff hB
  rw [mixedEigenvalue_eq_of_hilbertBasis hcoeff hsymm hbdd basis hmono hvalue heq]
  exact isLeast_of_hilbertBasis hcoeff hsymm hbdd basis hmono hvalue heq k

/-- Under the Rellich property the mixed eigenvalues $`\lambda_k(\Gamma)` have the properties of the
nondecreasing listing of the mixed spectrum given by the eigenbasis. -/
private theorem mixedEigenvalue_properties :
    Monotone (mixedEigenvalue mu Omega Γ a b c) ∧
      Tendsto (mixedEigenvalue mu Omega Γ a b c) atTop atTop ∧
      ∀ kappa' : ℝ, IsMixedEigenvalue mu Omega Γ a b c kappa' ↔
        ∃ k, mixedEigenvalue mu Omega Γ a b c k = kappa' := by
  obtain ⟨basis, kappa, u, hmono, htendsto, hvalue, heq, hiff⟩ :=
    exists_hilbertBasis_nat_monotone hcoeff hB hΓ hsymm hK hOmega
  obtain rfl : mixedEigenvalue mu Omega Γ a b c = kappa :=
    funext <| mixedEigenvalue_eq_of_hilbertBasis hcoeff hsymm
      (neg_mul_norm_sq_le_energyFormH1 hcoeff hB) basis hmono hvalue heq
  exact ⟨hmono, htendsto, hiff⟩

/-- The mixed eigenvalues are nondecreasing: $`\lambda_0(\Gamma) \le \lambda_1(\Gamma) \le \cdots`.
-/
theorem monotone_mixedEigenvalue : Monotone (mixedEigenvalue mu Omega Γ a b c) :=
  (mixedEigenvalue_properties hcoeff hB hΓ hsymm hK hOmega).1

/-- $`\lambda_0(\Gamma)` is the least of the mixed eigenvalues $`\lambda_k(\Gamma)`. -/
theorem isLeast_range_mixedEigenvalue :
    IsLeast (range (mixedEigenvalue mu Omega Γ a b c)) (mixedEigenvalue mu Omega Γ a b c 0) :=
  ⟨mem_range_self 0, forall_mem_range.2 fun k ↦
    monotone_mixedEigenvalue hcoeff hB hΓ hsymm hK hOmega k.zero_le⟩

/-- The mixed eigenvalues tend to infinity. -/
theorem tendsto_mixedEigenvalue_atTop : Tendsto (mixedEigenvalue mu Omega Γ a b c) atTop atTop :=
  (mixedEigenvalue_properties hcoeff hB hΓ hsymm hK hOmega).2.1

/-- *The mixed eigenvalues $`\lambda_k(\Gamma)` are exactly the mixed spectrum*: $`\kappa` is a
mixed eigenvalue, $`a(w, v) = \kappa \langle w, v \rangle_{L^2}` for some nonzero
$`w \in H^1_{\Gamma}(\Omega)` and every $`v \in H^1_{\Gamma}(\Omega)`, exactly when
$`\kappa = \lambda_k(\Gamma)` for some $`k`. -/
theorem isMixedEigenvalue_iff_exists_mixedEigenvalue_eq (kappa' : ℝ) :
    IsMixedEigenvalue mu Omega Γ a b c kappa' ↔
      ∃ k, mixedEigenvalue mu Omega Γ a b c k = kappa' :=
  (mixedEigenvalue_properties hcoeff hB hΓ hsymm hK hOmega).2.2 kappa'

/-- *The spectrum of the mixed realization is the sequence of mixed eigenvalues*
$`\{\lambda_0(\Gamma), \lambda_1(\Gamma), \ldots\}`. -/
theorem spectrum_mixedOperator_eq_range :
    (mixedOperator hcoeff Γ).spectrum = range (mixedEigenvalue mu Omega Γ a b c) := by
  obtain ⟨theta, htheta, hgarding⟩ := hB
  ext kappa'
  rw [mem_spectrum_mixedOperator_iff hcoeff hΓ htheta (omega := omega) (fun v ↦ by
      have h := hgarding v
      rwa [mixedForm_apply, real_inner_self_eq_norm_sq, mul_assoc, ← sq] at h) hK,
    isMixedEigenvalue_iff_exists_mixedEigenvalue_eq hcoeff
      ⟨theta, htheta, hgarding⟩ hΓ hsymm hK hOmega, mem_range]

end Rellich

/-- *The least mixed eigenvalue is the first mixed eigenvalue.* For a symmetric energy form,
coercive on $`H^1_{\Gamma}(\Omega)` itself with no shift, on a nonempty domain with the Rellich
property and for {lean}`Γ` missing $`\Omega`, the min–max value $`\lambda_0(\Gamma)` is the first
mixed eigenvalue {name}`TauCeti.PDE.firstMixedEigenvalue`, the reciprocal of the norm of the mixed
solution operator: both are the least point of the spectrum of the mixed realization. -/
theorem mixedEigenvalue_zero_eq_firstMixedEigenvalue [Nonempty ι]
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hB : IsCoercive (mixedForm hcoeff Γ 0)) (hΓ : Disjoint Γ Omega)
    (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    mixedEigenvalue mu Omega Γ a b c 0 = firstMixedEigenvalue hcoeff Γ hB := by
  refine IsLeast.unique ?_
    (isLeast_spectrum_mixedOperator_firstMixedEigenvalue hcoeff hB hΓ hsymm hK hOmega)
  rw [spectrum_mixedOperator_eq_range hcoeff hB hΓ hsymm hK hOmega]
  exact isLeast_range_mixedEigenvalue hcoeff hB hΓ hsymm hK hOmega

/-! ### Monotonicity in the boundary part -/

/-- *Monotonicity of the mixed eigenvalues in {lean}`Γ`.* If $`\Gamma \subseteq \Gamma'` and
{lean}`Γ'` misses $`\Omega`, then $`\lambda_k(\Gamma) \le \lambda_k(\Gamma')` for every {lean}`k`:
the Dirichlet condition on the larger set {lean}`Γ'` raises every eigenvalue. The hypotheses are on
the larger space $`H^1_{\Gamma}(\Omega) \supseteq H^1_{\Gamma'}(\Omega)`, a symmetric energy form
coercive there after the shift by $`\omega`, on a nonempty domain with the Rellich property. -/
theorem mixedEigenvalue_mono [Nonempty ι] {omega : ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hB : IsCoercive (mixedForm hcoeff Γ omega)) (hΓΓ' : Γ ⊆ Γ') (hΓ' : Disjoint Γ' Omega)
    (hsymm : ∀ u v : W1pVanishingOn mu Omega 2 Γ,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (k : ℕ) :
    mixedEigenvalue mu Omega Γ a b c k ≤ mixedEigenvalue mu Omega Γ' a b c k := by
  have hle : (w1pVanishingOnSubmodule mu Omega 2 Γ').toSubmodule ≤
      (w1pVanishingOnSubmodule mu Omega 2 Γ).toSubmodule :=
    ClosedSubmodule.toSubmodule_le_toSubmodule.2 (w1pVanishingOnSubmodule_antitone hΓΓ')
  let i := Submodule.inclusion hle
  -- The hypotheses pass to the subspace `H¹_{Γ'}(Ω)`.
  have hB' : IsCoercive (mixedForm hcoeff Γ' omega) := by
    obtain ⟨C, hC, hbound⟩ := hB
    refine ⟨C, hC, fun v ↦ ?_⟩
    have hn : ‖i v‖ = ‖v‖ := by
      rw [← Submodule.norm_coe, ← Submodule.norm_coe v, Submodule.coe_inclusion]
    simpa only [mixedForm_apply, hn, i, Submodule.coe_inclusion] using hbound (i v)
  have hsymm' (u v : W1pVanishingOn mu Omega 2 Γ') :
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2) :=
    hsymm (i u) (i v)
  have hvalue : (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap
      ∘ₗ i = (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ')).toLinearMap :=
    LinearMap.ext fun v ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
        W1pVanishingOn.valueL_apply, i, Submodule.coe_inclusion]
  -- A subspace admissible for `Γ'` is admissible for `Γ`, with the same constant.
  refine csInf_le_csInf
    (isLeast_mixedEigenvalue hcoeff hB (hΓ'.mono_left hΓΓ') hsymm hK hOmega k).bddBelow
    (isLeast_mixedEigenvalue hcoeff hB' hΓ' hsymm' hK hOmega k).nonempty ?_
  rintro C ⟨W, hW, hC⟩
  refine ⟨W.map i, by rwa [← Submodule.map_comp, hvalue], ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hC v hv

/-! ### The mixed Laplacian -/

section Laplacian

variable [DecidableEq ι]

/-- The mixed form of $`-\Delta` shifted by $`1` is the inner product of $`H^1(\Omega)`, hence
coercive. -/
theorem isCoercive_mixedForm_laplacian_one :
    IsCoercive (mixedForm (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ 1) :=
  isCoercive_mixedForm _ (lt_min one_pos one_pos)
    fun v ↦ min_mul_norm_sq_le_energyFormH1_one_zero_zero_add 1 (v : W1p mu Omega 2)

/-- *The mixed eigenvalues of $`-\Delta` with an eigenbasis.* On a nonempty domain with the Rellich
property, for {lean}`Γ` missing $`\Omega`, there is an orthonormal basis $`(e_k)` of $`L^2(\Omega)`
such that $`e_k` is the value of some $`u_k \in H^1_{\Gamma}(\Omega)` with
$`\int_{\Omega} \nabla u_k \cdot \nabla v = \lambda_k(\Gamma) \int_{\Omega} u_k v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem exists_hilbertBasis_mixedEigenvalue_laplacian [Nonempty ι] (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega)))
      (u : ℕ → W1pVanishingOn mu Omega 2 Γ),
      (∀ k, W1p.value (u k : W1p mu Omega 2) = basis k) ∧
      ∀ (k : ℕ) (v : W1pVanishingOn mu Omega 2 Γ),
        ⟪W1p.gradient (u k : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
          mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k *
            ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  obtain ⟨basis, u, hvalue, heq, -⟩ := exists_hilbertBasis_mixedEigenvalue _
    isCoercive_mixedForm_laplacian_one hΓ (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK
    hOmega
  exact ⟨basis, u, hvalue, fun k v ↦ by rw [← energyFormH1_one_zero_zero_eq_inner, heq]⟩

/-- Every constant {lean}`C` admissible in the min–max of $`-\Delta` is nonnegative: an admissible
subspace contains a function $`v` with nonzero value, and $`0 \le \|\nabla v\|^2 \le C \|v\|^2`. -/
theorem nonneg_of_mem_mixedEigenvalue_laplacian_set {k : ℕ} {C : ℝ}
    (hC : ∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
      k + 1 ≤ Module.finrank ℝ
        (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2) :
    0 ≤ C := by
  obtain ⟨W, hW, hCW⟩ := hC
  have hne : W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)
      (Γ := Γ)).toLinearMap ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hW
    omega
  obtain ⟨_, ⟨v, hv, rfl⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (by simpa [W1pVanishingOn.valueL_apply] using hv0)) 2
  have h := hCW v hv
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] at h
  exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) hpos

/-- *The mixed eigenvalues of $`-\Delta` are nonnegative*, for every open set $`\Omega`, every
{lean}`Γ` and every {lean}`k`, with no Rellich property: every admissible constant is nonnegative
({name}`TauCeti.PDE.nonneg_of_mem_mixedEigenvalue_laplacian_set`), and an empty infimum is $`0`. -/
theorem mixedEigenvalue_laplacian_nonneg (k : ℕ) :
    0 ≤ mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k := by
  rw [mixedEigenvalue_def]
  exact Real.sInf_nonneg fun _ hC ↦ nonneg_of_mem_mixedEigenvalue_laplacian_set hC

/-- The mixed eigenvalues of $`-\Delta` are nondecreasing:
$`\lambda_0(\Gamma) \le \lambda_1(\Gamma) \le \cdots`. -/
theorem monotone_mixedEigenvalue_laplacian [Nonempty ι] (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    Monotone (mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0) :=
  monotone_mixedEigenvalue _ isCoercive_mixedForm_laplacian_one hΓ
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK hOmega

/-- *The spectrum of the mixed Laplacian $`-\Delta_{\Gamma}` is the sequence of its mixed
eigenvalues* $`\{\lambda_0(\Gamma), \lambda_1(\Gamma), \ldots\}`, on a nonempty domain with the
Rellich property, for {lean}`Γ` missing $`\Omega`. -/
theorem spectrum_mixedOperator_laplacian_eq_range [Nonempty ι] (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ).spectrum = range (mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0) :=
  spectrum_mixedOperator_eq_range _ isCoercive_mixedForm_laplacian_one hΓ
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK hOmega

/-- *Monotonicity of the mixed eigenvalues of $`-\Delta` in {lean}`Γ`.* On a nonempty domain with
the Rellich property, if $`\Gamma \subseteq \Gamma'` and {lean}`Γ'` misses $`\Omega`, then
$`\lambda_k(\Gamma) \le \lambda_k(\Gamma')`. -/
theorem mixedEigenvalue_laplacian_mono [Nonempty ι] (hΓΓ' : Γ ⊆ Γ') (hΓ' : Disjoint Γ' Omega)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (k : ℕ) :
    mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k ≤ mixedEigenvalue mu Omega Γ' (fun _ ↦ 1) 0 0 k :=
  mixedEigenvalue_mono _ isCoercive_mixedForm_laplacian_one hΓΓ' hΓ'
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK hOmega k

/-- *The mixed eigenvalues of $`-\Delta` lie below the Dirichlet eigenvalues.* On a nonempty domain
with the Rellich property, for every $`\Gamma \subseteq \partial\Omega`, $`\lambda_k(\Gamma)` is at
most the {lean}`k`-th Dirichlet eigenvalue. -/
theorem mixedEigenvalue_laplacian_le_dirichletEigenvalue [Nonempty ι]
    (hΓ : Γ ⊆ frontier (Omega : Set (EuclideanSpace ℝ ι)))
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (k : ℕ) :
    mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k ≤ dirichletEigenvalue mu Omega (fun _ ↦ 1) 0 0 k :=
  (mixedEigenvalue_laplacian_mono hΓ (disjoint_frontier_iff_isOpen.2 Omega.isOpen) hK hOmega
    k).trans_eq (mixedEigenvalue_frontier k)

/-- *The mixed eigenvalues of $`-\Delta` from a complete family of eigenfunctions.* Let
$`w k \in H^1_{\Gamma}(\Omega)`, $`k \in \mathbb{N}`, be nonzero, pairwise orthogonal in
$`L^2(\Omega)`, with values the functions {lean}`F k`, and weak mixed eigenfunctions of $`-\Delta`,
$`\int \nabla w_k \cdot \nabla v = \kappa_k \int w_k v` for every $`v \in H^1_{\Gamma}(\Omega)`,
with $`\kappa_0 \le \kappa_1 \le \cdots`. If the family {lean}`F` is complete in $`L^2(\Omega)`,
only $`0` being orthogonal to every {lean}`F k`, then $`\kappa_k` is the {lean}`k`-th mixed
eigenvalue $`\lambda_k(\Gamma)`. The normalized values of the {lean}`w k` form an orthonormal basis
of $`L^2(\Omega)`, so this is the min–max principle
{name}`TauCeti.PDE.mixedEigenvalue_eq_of_hilbertBasis`. No Rellich property is needed.
Eigenfunctions for distinct eigenvalues are automatically orthogonal
({name (scope := "TauCeti.Analysis.PDE.Spectrum.CompleteFamily")}`TauCeti.PDE.inner_value_eq_zero_of_forall_inner_gradient_eq`).
-/
theorem mixedEigenvalue_laplacian_eq_of_complete {kappas : ℕ → ℝ} (hkappa : Monotone kappas)
    (F : ℕ → EuclideanSpace ℝ ι → ℝ) (w : ℕ → W1pVanishingOn mu Omega 2 Γ)
    (hwv : ∀ k, W1p.value (w k : W1p mu Omega 2) =ᵐ[mu.restrict Omega] F k)
    (hw0 : ∀ k, W1p.value (w k : W1p mu Omega 2) ≠ 0)
    (horth : Pairwise fun j k ↦
      ⟪W1p.value (w j : W1p mu Omega 2), W1p.value (w k : W1p mu Omega 2)⟫_ℝ = 0)
    (hw : ∀ k, ∀ v : W1pVanishingOn mu Omega 2 Γ,
      ⟪W1p.gradient (w k : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
        kappas k * ⟪W1p.value (w k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (hc : ∀ f : Lp ℝ 2 (mu.restrict Omega),
      (∀ k, ∫ x in Omega, f x * F k x ∂mu = 0) → f = 0)
    (k : ℕ) :
    mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k = kappas k := by
  classical
  -- The eigenfunctions normalized in `L²(Ω)`.
  set r : ℕ → ℝ := fun j ↦ ‖W1p.value (w j : W1p mu Omega 2)‖⁻¹
  have hr0 (j : ℕ) : r j ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hw0 j))
  have he : Orthonormal ℝ fun j ↦ r j • W1p.value (w j : W1p mu Omega 2) :=
    (orthonormal_inv_norm_smul_of_pairwise_inner_eq_zero horth).comp (fun j ↦ ⟨j, hw0 j⟩)
      fun _ _ h ↦ congrArg Subtype.val h
  have hspan : (Submodule.span ℝ (range fun j ↦ r j • W1p.value (w j : W1p mu Omega 2)))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ hc f fun j ↦ ?_
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self j)) hf
    rw [real_inner_smul_left, mul_eq_zero] at h
    rw [← h.resolve_left (hr0 j), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hwv j] with x hx
    simp [hx, mul_comm]
  refine mixedEigenvalue_eq_of_hilbertBasis (omega := 0)
    (memLp_energyIntegrand_const_zero_zero (1 : Matrix ι ι ℝ))
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) (fun v ↦ ?_)
    (HilbertBasis.mkOfOrthogonalEqBot he hspan) hkappa (u := fun j ↦ r j • w j)
    (fun j ↦ ?_) (fun j v ↦ ?_) k
  · rw [energyFormH1_one_zero_zero_eq_inner, neg_zero, zero_mul]
    exact real_inner_self_nonneg
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot, Submodule.coe_smul, map_smul]
  · rw [energyFormH1_one_zero_zero_eq_inner, Submodule.coe_smul, map_smul, map_smul,
      real_inner_smul_left, real_inner_smul_left, hw j v]
    ring

section LipschitzDomainPositive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under the hypotheses of
{name}`TauCeti.PDE.exists_firstMixedEigenvalue_laplacian_of_isLipschitzDomain`, $`\lambda_0(\Gamma)`
is the first mixed eigenvalue of $`-\Delta_{\Gamma}`. -/
private theorem exists_mixedEigenvalue_laplacian_zero_eq_of_isLipschitzDomain
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[Module.finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (hΓΩ : Disjoint Γ Omega) :
    ∃ hB : IsCoercive (mixedForm (memLp_energyIntegrand_const_zero_zero (mu := volume)
        (Omega := Omega) (1 : Matrix ι ι ℝ)) Γ 0),
      mixedEigenvalue volume Omega Γ (fun _ ↦ 1) 0 0 0 = firstMixedEigenvalue _ Γ hB := by
  -- `Ω` is nonempty, since `Γ` meets its frontier in a set of positive measure, and so is `ι`.
  have hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty := by
    refine ne_empty_iff_nonempty.mp fun h ↦ hΓ ?_
    rw [h, frontier_empty, inter_empty, measure_empty]
  have : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.1 h
    -- With no coordinates the space is a point, so `Ω` is everything and has no frontier.
    have : Subsingleton (EuclideanSpace ℝ ι) := ⟨fun _ _ ↦ PiLp.ext fun i ↦ isEmptyElim i⟩
    refine hΓ ?_
    rw [Subsingleton.eq_univ_of_nonempty hOmega, frontier_univ, inter_empty, measure_empty]
  have hB := isCoercive_mixedForm_laplacian_of_isLipschitzDomain hΩ hb hconn hΓ
  exact ⟨hB, mixedEigenvalue_zero_eq_firstMixedEigenvalue _ hB hΓΩ
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _)
    (W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hb) hOmega⟩

/-- *The least mixed eigenvalue of $`-\Delta_{\Gamma}` is positive for a boundary part of positive
measure.* Let $`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` be a bounded
connected Lipschitz domain, and let {lean}`Γ`, disjoint from $`\Omega`, meet the frontier of
$`\Omega` in a set of positive surface measure. Then $`\lambda_0(\Gamma) > 0`; it is the first mixed
eigenvalue of {name}`TauCeti.PDE.exists_firstMixedEigenvalue_laplacian_of_isLipschitzDomain`.
-/
theorem mixedEigenvalue_laplacian_zero_pos_of_isLipschitzDomain
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[Module.finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (hΓΩ : Disjoint Γ Omega) :
    0 < mixedEigenvalue volume Omega Γ (fun _ ↦ 1) 0 0 0 := by
  obtain ⟨hB, h⟩ :=
    exists_mixedEigenvalue_laplacian_zero_eq_of_isLipschitzDomain hΩ hb hconn hΓ hΓΩ
  obtain ⟨_, hpos, -⟩ :=
    exists_firstMixedEigenvalue_laplacian_of_isLipschitzDomain hΩ hb hconn hΓ hΓΩ
  rw [h]
  exact hpos

/-- *The optimal Poincaré–Friedrichs constant is $`1 / \sqrt{\lambda_0(\Gamma)}`.* Let
$`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` be a bounded connected
Lipschitz domain, and let {lean}`Γ`, disjoint from $`\Omega`, meet the frontier of $`\Omega` in a
set of positive surface measure. Then the least $`P \ge 0` with
$`\|u\|_{L^2(\Omega)} \le P \|\nabla u\|_{L^2(\Omega)}` for every $`u \in H^1_{\Gamma}(\Omega)` is
$`1 / \sqrt{\lambda_0(\Gamma)}`: the least mixed eigenvalue of $`-\Delta_{\Gamma}` is the reciprocal
of the square of the optimal constant. -/
theorem
    isLeast_norm_value_le_mul_norm_gradient_inv_sqrt_mixedEigenvalue_zero_of_isLipschitzDomain
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[Module.finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (hΓΩ : Disjoint Γ Omega) :
    IsLeast {P : ℝ | 0 ≤ P ∧ ∀ u ∈ w1pVanishingOnSubmodule volume Omega 2 Γ,
        ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖}
      (√(mixedEigenvalue volume Omega Γ (fun _ ↦ 1) 0 0 0))⁻¹ := by
  obtain ⟨hB, h⟩ :=
    exists_mixedEigenvalue_laplacian_zero_eq_of_isLipschitzDomain hΩ hb hconn hΓ hΓΩ
  obtain ⟨_, -, -, hP, -⟩ :=
    exists_firstMixedEigenvalue_laplacian_of_isLipschitzDomain hΩ hb hconn hΓ hΓΩ
  rw [h]
  exact hP

end LipschitzDomainPositive

/-! ### The mixed Laplacian on a bounded Lipschitz domain -/

variable [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
  (hb : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
  (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (hΓ : Disjoint Γ Omega)
include hΩ hb hOmega hΓ

/-- *The mixed eigenbasis of $`-\Delta` on a bounded Lipschitz domain.* On a nonempty bounded
Lipschitz domain $`\Omega \subseteq \mathbb{R}^n` and for {lean}`Γ` missing $`\Omega`, for instance
$`\Gamma \subseteq \partial\Omega`, there is an orthonormal basis $`(e_k)` of $`L^2(\Omega)` such
that $`e_k` is the value of some $`u_k \in H^1_{\Gamma}(\Omega)` with
$`\int_{\Omega} \nabla u_k \cdot \nabla v = \lambda_k(\Gamma) \int_{\Omega} u_k v` for every
$`v \in H^1_{\Gamma}(\Omega)`. The Rellich property holds by
{name}`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain`. -/
theorem exists_hilbertBasis_mixedEigenvalue_laplacian_of_isLipschitzDomain :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega)))
      (u : ℕ → W1pVanishingOn mu Omega 2 Γ),
      (∀ k, W1p.value (u k : W1p mu Omega 2) = basis k) ∧
      ∀ (k : ℕ) (v : W1pVanishingOn mu Omega 2 Γ),
        ⟪W1p.gradient (u k : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
          mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k *
            ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ :=
  exists_hilbertBasis_mixedEigenvalue_laplacian hΓ
    (W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hb) hOmega

/-- *The min–max principle for $`-\Delta` on a bounded Lipschitz domain is attained.* On a nonempty
bounded Lipschitz domain and for {lean}`Γ` missing $`\Omega`, $`\lambda_k(\Gamma)` is the least $`C`
for which some subspace $`W` of $`H^1_{\Gamma}(\Omega)`, whose values span a subspace of
$`L^2(\Omega)` of dimension at least $`k + 1`, satisfies
$`\int_{\Omega} |\nabla v|^2 \le C \int_{\Omega} v^2` for every $`v \in W`. -/
theorem isLeast_mixedEigenvalue_laplacian_of_isLipschitzDomain (k : ℕ) :
    IsLeast {C : ℝ | ∃ W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ),
      k + 1 ≤ Module.finrank ℝ
        (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2}
      (mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k) :=
  isLeast_mixedEigenvalue _ isCoercive_mixedForm_laplacian_one hΓ
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _)
    (W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hb) hOmega k

/-- *The mixed spectrum of $`-\Delta` on a bounded Lipschitz domain.* On a nonempty bounded
Lipschitz domain and for {lean}`Γ` missing $`\Omega`, the mixed eigenvalues of $`-\Delta` satisfy
$`0 \le \lambda_0 \le \lambda_1 \le \cdots \to \infty`, and they exhaust the mixed eigenvalues:
$`\int_{\Omega} \nabla w \cdot \nabla v = \kappa \int_{\Omega} w v` for some nonzero
$`w \in H^1_{\Gamma}(\Omega)` and every $`v \in H^1_{\Gamma}(\Omega)` exactly when $`\kappa` is some
$`\lambda_k(\Gamma)`. -/
theorem mixedEigenvalue_laplacian_spectrum_of_isLipschitzDomain :
    0 ≤ mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 0 ∧
      Monotone (mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0) ∧
      Tendsto (mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0) atTop atTop ∧
      ∀ kappa : ℝ, IsMixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 kappa ↔
        ∃ k, mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k = kappa := by
  have hK := W1p.isCompactOperator_value_of_isLipschitzDomain (mu := mu) (p := 2) hΩ hb
  have hsymm (u v : W1pVanishingOn mu Omega 2 Γ) :=
    energyFormH1_one_zero_zero_comm (u : W1p mu Omega 2) v
  exact ⟨mixedEigenvalue_laplacian_nonneg 0,
    monotone_mixedEigenvalue _ isCoercive_mixedForm_laplacian_one hΓ hsymm hK hOmega,
    tendsto_mixedEigenvalue_atTop _ isCoercive_mixedForm_laplacian_one hΓ hsymm hK hOmega,
    isMixedEigenvalue_iff_exists_mixedEigenvalue_eq _
      isCoercive_mixedForm_laplacian_one hΓ hsymm hK hOmega⟩

end Laplacian

end PDE

end TauCeti
