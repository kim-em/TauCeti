/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.MinMax
public import TauCeti.Analysis.PDE.Spectrum.Sequence
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.DirichletProblem.Poincare
import scripts.DocRoles

set_option doc.verso true

/-!
# The min–max principle for the Dirichlet eigenvalues

Let $`\Omega \subseteq \mathbb{R}^n` be open and let $`a(u, v)` be the energy form of a
divergence-form operator $`L` on $`H^1_0(\Omega)`. For $`k \in \mathbb{N}` the *$`k`-th Dirichlet
eigenvalue* $`\lambda_k(\Omega)`, counted from $`k = 0` with multiplicity, is defined here by the
Courant–Fischer min–max principle ({forward}`TauCeti.PDE.dirichletEigenvalue`): it is the infimum of
the constants $`C` for which some subspace $`W` of $`H^1_0(\Omega)`, whose values span a subspace of
$`L^2(\Omega)` of dimension at least $`k + 1`, satisfies $`a(v, v) \le C \|v\|^2_{L^2(\Omega)}` for
every $`v \in W`. The definition needs no eigenfunctions, so it makes sense on every open set.

When the energy form is symmetric and nonnegative, the infimum is attained by any nondecreasing
listing $`\kappa_0 \le \kappa_1 \le \cdots` of eigenvalues with eigenfunctions in $`H^1_0(\Omega)`
whose values form an orthonormal basis of $`L^2(\Omega)`, and $`\lambda_k(\Omega) = \kappa_k`
({forward}`TauCeti.PDE.dirichletEigenvalue_eq_of_hilbertBasis`). This is the min–max principle for a
form and an embedding, {name}`TauCeti.isLeast_minMax_of_hilbertBasis`, applied to the energy form
and the inclusion $`H^1_0(\Omega) \to L^2(\Omega)`. On a nonempty bounded open set with a symmetric
coercive form such a listing exists
({name}`TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_monotone`), so
$`(\lambda_k(\Omega))_k` is _the_ sequence $`0 < \lambda_0 \le \lambda_1 \le \cdots \to \infty` of
Dirichlet eigenvalues, and every such listing is this one.

The variational definition makes the eigenvalues *monotone in the domain*: for open
$`U \subseteq \Omega`, extension by zero maps $`H^1_0(U)` into $`H^1_0(\Omega)` preserving the
energy and the $`L^2` norm, so every subspace admissible for $`U` gives one admissible for $`\Omega`
with the same constant, and

$`\lambda_k(\Omega) \le \lambda_k(U)` ({forward}`TauCeti.PDE.dirichletEigenvalue_le_of_domain_le`).

No regularity of the boundaries and no connectedness is needed. For $`-\Delta` this is
{forward}`TauCeti.PDE.dirichletEigenvalue_laplacian_le_of_domain_le`. For instance, the eigenvalues
$`4 (k + 1)^2` of the interval $`(0, \pi / 2)` dominate the eigenvalues $`(k + 1)^2` of $`(0, \pi)`.

## Main declarations

* {forward}`TauCeti.PDE.dirichletEigenvalue`: the $`k`-th Dirichlet eigenvalue, by min–max.
* {forward}`TauCeti.PDE.dirichletEigenvalue_eq_of_hilbertBasis`: it is the $`k`-th term of every
  nondecreasing listing of the eigenvalues with an orthonormal eigenbasis.
* {forward}`TauCeti.PDE.isLeast_dirichletEigenvalue`: on a nonempty bounded domain the infimum
  defining it is attained.
* {forward}`TauCeti.PDE.exists_hilbertBasis_dirichletEigenvalue`,
  {forward}`TauCeti.PDE.monotone_dirichletEigenvalue`,
  {forward}`TauCeti.PDE.tendsto_dirichletEigenvalue_atTop`,
  {forward}`TauCeti.PDE.dirichletEigenvalue_zero`, {forward}`TauCeti.PDE.dirichletEigenvalue_pos`
  and {forward}`TauCeti.PDE.isDirichletEigenvalue_iff_exists_dirichletEigenvalue_eq`: on a nonempty
  bounded domain the $`\lambda_k(\Omega)` are the Dirichlet spectrum, listed with multiplicity in
  nondecreasing order, with an orthonormal eigenbasis.
* {forward}`TauCeti.PDE.dirichletEigenvalue_le_of_domain_le` and
  {forward}`TauCeti.PDE.dirichletEigenvalue_laplacian_le_of_domain_le`: domain monotonicity.

## References

* R. Courant and D. Hilbert, _Methods of Mathematical Physics_, Vol. I, Chapter VI, §1–§2.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 6.5.1.
* D. Gilbarg and N. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 8.12.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {U Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable (mu Omega a b c) in
/-- *The {lean}`k`-th Dirichlet eigenvalue* of the divergence-form operator with coefficients
$`a, b, c` on $`\Omega`, counted from $`k = 0` with multiplicity, by the Courant–Fischer min–max
principle: the infimum of the constants $`C` such that $`a(v, v) \le C \|v\|^2_{L^2(\Omega)}` for
every $`v` in some subspace $`W` of $`H^1_0(\Omega)` whose values span a subspace of $`L^2(\Omega)`
of dimension at least $`k + 1`.

For a symmetric nonnegative form with an orthonormal eigenbasis, for instance a symmetric coercive
form on a nonempty bounded open set, the infimum is attained and equals the {lean}`k`-th term of the
nondecreasing listing of the eigenvalues
({forward}`TauCeti.PDE.dirichletEigenvalue_eq_of_hilbertBasis`). Otherwise the infimum may be over
an empty or unbounded set, and the value carries no information. -/
def dirichletEigenvalue (k : ℕ) : ℝ :=
  sInf {C : ℝ | ∃ W : Submodule ℝ (W1p0 mu Omega 2),
    k + 1 ≤ Module.finrank ℝ
      (W.map (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap) ∧
      ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
        C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2}

/-- The definition of the {lean}`k`-th Dirichlet eigenvalue as an infimum. -/
theorem dirichletEigenvalue_def (k : ℕ) :
    dirichletEigenvalue mu Omega a b c k =
      sInf {C : ℝ | ∃ W : Submodule ℝ (W1p0 mu Omega 2),
        k + 1 ≤ Module.finrank ℝ
          (W.map (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap) ∧
          ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
            C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2} :=
  (rfl)

/-- The min–max principle {name}`TauCeti.isLeast_minMax_of_hilbertBasis` for the energy form on
$`H^1_0(\Omega)` and the inclusion of $`H^1_0(\Omega)` in $`L^2(\Omega)`. -/
private theorem isLeast_of_hilbertBasis
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hnonneg : ∀ v : W1p0 mu Omega 2,
      0 ≤ energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) {kappa : ℕ → ℝ}
    (hkappa : Monotone kappa) {u : ℕ → W1p0 mu Omega 2}
    (hvalue : ∀ j, W1p.value (u j : W1p mu Omega 2) = basis j)
    (heq : ∀ (j : ℕ) (v : W1p0 mu Omega 2),
      energyFormH1 a b c (u j : W1p mu Omega 2) (v : W1p mu Omega 2) =
        kappa j * ⟪W1p.value (u j : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (k : ℕ) :
    IsLeast {C : ℝ | ∃ W : Submodule ℝ (W1p0 mu Omega 2),
      k + 1 ≤ Module.finrank ℝ
        (W.map (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2} (kappa k) := by
  simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.coe_coe,
    energyFormH1L0_apply, W1p0.valueL_apply] using
    isLeast_minMax_of_hilbertBasis (B := (energyFormH1L0 hcoeff).toLinearMap₁₂)
      (J := (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap)
      (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
        energyFormH1L0_apply] using hsymm)
      (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
        energyFormH1L0_apply] using hnonneg)
      basis hkappa (by simpa only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply] using hvalue)
      (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, energyFormH1L0_apply,
        ContinuousLinearMap.coe_coe, W1p0.valueL_apply] using heq) k

/-- *The Courant–Fischer min–max principle for the Dirichlet eigenvalues.* Let the energy form
{lean}`a` be symmetric and nonnegative on $`H^1_0(\Omega)`, and let
$`\kappa_0 \le \kappa_1 \le \cdots` be eigenvalues with eigenfunctions $`u_j \in H^1_0(\Omega)`,
$`a(u_j, v) = \kappa_j \langle u_j, v\rangle_{L^2}` for every $`v \in H^1_0(\Omega)`, whose values
form an orthonormal basis of $`L^2(\Omega)`. Then $`\kappa_k` is the {lean}`k`-th Dirichlet
eigenvalue $`\lambda_k(\Omega)`. In particular any two such listings agree. -/
theorem dirichletEigenvalue_eq_of_hilbertBasis
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hnonneg : ∀ v : W1p0 mu Omega 2,
      0 ≤ energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) {kappa : ℕ → ℝ}
    (hkappa : Monotone kappa) {u : ℕ → W1p0 mu Omega 2}
    (hvalue : ∀ j, W1p.value (u j : W1p mu Omega 2) = basis j)
    (heq : ∀ (j : ℕ) (v : W1p0 mu Omega 2),
      energyFormH1 a b c (u j : W1p mu Omega 2) (v : W1p mu Omega 2) =
        kappa j * ⟪W1p.value (u j : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (k : ℕ) :
    dirichletEigenvalue mu Omega a b c k = kappa k :=
  (isLeast_of_hilbertBasis hcoeff hsymm hnonneg basis hkappa hvalue heq k).csInf_eq

/-- A coercive energy form is nonnegative on the diagonal. -/
private theorem energyFormH1_self_nonneg
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (v : W1p0 mu Omega 2) :
    0 ≤ energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  simpa only [energyFormH1L0_apply] using hcoercive.apply_self_nonneg v

section Bounded

variable [Nonempty ι]
  (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
  (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
  (hsymm : ∀ u v : W1p0 mu Omega 2,
    energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
  (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
include hcoercive hOmega hsymm hOmega_nonempty

/-- *The Dirichlet eigenvalues with an eigenbasis.* On a nonempty bounded open set, for a symmetric
coercive energy form, there is an orthonormal basis $`(e_k)` of $`L^2(\Omega)` such that $`e_k` is
the value of some $`u_k \in H^1_0(\Omega)` with
$`a(u_k, v) = \lambda_k(\Omega) \langle u_k, v\rangle_{L^2}` for every $`v \in H^1_0(\Omega)`, where
$`\lambda_k(\Omega)` is the min–max eigenvalue {name}`TauCeti.PDE.dirichletEigenvalue`. -/
theorem exists_hilbertBasis_dirichletEigenvalue :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (mu.restrict Omega))) (u : ℕ → W1p0 mu Omega 2),
      (∀ k, W1p.value (u k : W1p mu Omega 2) = basis k) ∧
      ∀ (k : ℕ) (v : W1p0 mu Omega 2),
        energyFormH1 a b c (u k : W1p mu Omega 2) (v : W1p mu Omega 2) =
          dirichletEigenvalue mu Omega a b c k *
            ⟪W1p.value (u k : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  obtain ⟨basis, kappa, u, hmono, -, -, hvalue, heq, -, -⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoercive hOmega hsymm
      hOmega_nonempty
  refine ⟨basis, u, hvalue, fun k v ↦ ?_⟩
  rw [dirichletEigenvalue_eq_of_hilbertBasis hcoeff hsymm
    (energyFormH1_self_nonneg hcoeff hcoercive) basis hmono hvalue heq k, heq]

/-- *The min–max principle is attained.* On a nonempty bounded open set, for a symmetric coercive
energy form, $`\lambda_k(\Omega)` is the least $`C` for which some subspace $`W` of
$`H^1_0(\Omega)`, whose values span a subspace of $`L^2(\Omega)` of dimension at least $`k + 1`,
satisfies $`a(v, v) \le C \|v\|^2_{L^2(\Omega)}` for every $`v \in W`. -/
theorem isLeast_dirichletEigenvalue (k : ℕ) :
    IsLeast {C : ℝ | ∃ W : Submodule ℝ (W1p0 mu Omega 2),
      k + 1 ≤ Module.finrank ℝ
        (W.map (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2} (dirichletEigenvalue mu Omega a b c k) := by
  obtain ⟨basis, kappa, u, hmono, -, -, hvalue, heq, -, -⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoercive hOmega hsymm
      hOmega_nonempty
  have hnonneg := energyFormH1_self_nonneg hcoeff hcoercive
  rw [dirichletEigenvalue_eq_of_hilbertBasis hcoeff hsymm hnonneg basis hmono hvalue heq]
  exact isLeast_of_hilbertBasis hcoeff hsymm hnonneg basis hmono hvalue heq k

/-- On a nonempty bounded open set, for a symmetric coercive energy form, the Dirichlet eigenvalues
$`\lambda_k(\Omega)` have the properties of the nondecreasing listing of the Dirichlet spectrum
given by {name}`TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_monotone`. -/
private theorem dirichletEigenvalue_properties :
    Monotone (dirichletEigenvalue mu Omega a b c) ∧
      Tendsto (dirichletEigenvalue mu Omega a b c) atTop atTop ∧
      dirichletEigenvalue mu Omega a b c 0 = firstDirichletEigenvalue hcoeff hcoercive ∧
      ∀ kappa' : ℝ, IsDirichletEigenvalue mu Omega a b c kappa' ↔
        ∃ k, dirichletEigenvalue mu Omega a b c k = kappa' := by
  obtain ⟨basis, kappa, u, hmono, htendsto, hzero, hvalue, heq, hiff, -⟩ :=
    exists_hilbertBasis_nat_isDirichletEigenvalue_monotone hcoeff hcoercive hOmega hsymm
      hOmega_nonempty
  obtain rfl : dirichletEigenvalue mu Omega a b c = kappa :=
    funext <| dirichletEigenvalue_eq_of_hilbertBasis hcoeff hsymm
      (energyFormH1_self_nonneg hcoeff hcoercive) basis hmono hvalue heq
  exact ⟨hmono, htendsto, hzero, hiff⟩

/-- The Dirichlet eigenvalues are nondecreasing:
$`\lambda_0(\Omega) \le \lambda_1(\Omega) \le \cdots`. -/
theorem monotone_dirichletEigenvalue : Monotone (dirichletEigenvalue mu Omega a b c) :=
  (dirichletEigenvalue_properties hcoeff hcoercive hOmega hsymm hOmega_nonempty).1

/-- The Dirichlet eigenvalues tend to infinity. -/
theorem tendsto_dirichletEigenvalue_atTop :
    Tendsto (dirichletEigenvalue mu Omega a b c) atTop atTop :=
  (dirichletEigenvalue_properties hcoeff hcoercive hOmega hsymm hOmega_nonempty).2.1

/-- The least Dirichlet eigenvalue $`\lambda_0(\Omega)` is the first Dirichlet eigenvalue, the
minimum of the Rayleigh quotient. -/
theorem dirichletEigenvalue_zero :
    dirichletEigenvalue mu Omega a b c 0 = firstDirichletEigenvalue hcoeff hcoercive :=
  (dirichletEigenvalue_properties hcoeff hcoercive hOmega hsymm hOmega_nonempty).2.2.1

/-- The Dirichlet eigenvalues are positive. -/
theorem dirichletEigenvalue_pos (k : ℕ) : 0 < dirichletEigenvalue mu Omega a b c k :=
  (dirichletEigenvalue_zero hcoeff hcoercive hOmega hsymm hOmega_nonempty ▸
    firstDirichletEigenvalue_pos hcoeff hcoercive hOmega hsymm hOmega_nonempty).trans_le
      (monotone_dirichletEigenvalue hcoeff hcoercive hOmega hsymm hOmega_nonempty k.zero_le)

/-- The Dirichlet eigenvalues $`\lambda_k(\Omega)` are exactly the Dirichlet spectrum. -/
theorem isDirichletEigenvalue_iff_exists_dirichletEigenvalue_eq (kappa' : ℝ) :
    IsDirichletEigenvalue mu Omega a b c kappa' ↔
      ∃ k, dirichletEigenvalue mu Omega a b c k = kappa' :=
  (dirichletEigenvalue_properties hcoeff hcoercive hOmega hsymm hOmega_nonempty).2.2.2 kappa'

end Bounded

/-! ### Domain monotonicity -/

/-- Extension by zero from {lean}`U` to $`\Omega` turns a subspace admissible in the min–max
principle on {lean}`U` into one admissible on $`\Omega` with the same constant. -/
private theorem mem_setOf_dirichletEigenvalue_of_domain_le (hU : U ≤ Omega) {k : ℕ} {C : ℝ}
    (h : ∃ W : Submodule ℝ (W1p0 mu U 2),
      k + 1 ≤ Module.finrank ℝ (W.map (W1p0.valueL (mu := mu) (Omega := U) (p := 2)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 a b c (v : W1p mu U 2) (v : W1p mu U 2) ≤
          C * ‖W1p.value (v : W1p mu U 2)‖ ^ 2) :
    ∃ W : Submodule ℝ (W1p0 mu Omega 2),
      k + 1 ≤ Module.finrank ℝ
        (W.map (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap) ∧
        ∀ v ∈ W, energyFormH1 a b c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          C * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 := by
  obtain ⟨W, hW, hC⟩ := h
  let E := extendByZeroLpₗᵢ ℝ mu U.isOpen.nullMeasurableSet (F := ℝ) (p := 2)
    (SetLike.coe_subset_coe.mpr hU)
  refine ⟨W.map (W1p0.extendByZeroL (mu := mu) (p := 2) hU).toLinearMap, ?_, ?_⟩
  · -- The values of the extensions are the extensions of the values, and `E` is injective.
    have hcomp : (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap ∘ₗ
        (W1p0.extendByZeroL (mu := mu) (p := 2) hU).toLinearMap =
          E.toLinearMap ∘ₗ (W1p0.valueL (mu := mu) (Omega := U) (p := 2)).toLinearMap := by
      ext v
      simp [E, W1p0.value_extendByZeroL]
    rw [← Submodule.map_comp, hcomp, Submodule.map_comp,
      ← (Submodule.equivMapOfInjective E.toLinearMap E.injective _).finrank_eq]
    exact hW
  · rintro _ ⟨v, hv, rfl⟩
    simpa only [ContinuousLinearMap.coe_coe, energyFormH1_extendByZeroL,
      W1p0.norm_value_extendByZeroL] using hC v hv

/-- *Domain monotonicity of the Dirichlet eigenvalues.* For open sets $`U \subseteq \Omega` with
{lean}`U` nonempty and $`\Omega` bounded, and a symmetric coercive energy form on $`\Omega`, every
Dirichlet eigenvalue of {lean}`U` is at least the corresponding one of $`\Omega`:
$`\lambda_k(\Omega) \le \lambda_k(U)`. The coefficients are the same on both domains, and no
regularity of the boundaries is needed. -/
theorem dirichletEigenvalue_le_of_domain_le [Nonempty ι] (hU : U ≤ Omega)
    (hU_nonempty : (U : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (k : ℕ) :
    dirichletEigenvalue mu Omega a b c k ≤ dirichletEigenvalue mu U a b c k := by
  have hUO : (U : Set (EuclideanSpace ℝ ι)) ⊆ Omega := SetLike.coe_subset_coe.mpr hU
  -- The hypotheses pass to `U` through extension by zero.
  have hcoeffU : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict U) :=
    hcoeff.mono_measure (Measure.restrict_mono hUO le_rfl)
  have hcoerciveU : IsCoercive (energyFormH1L0 hcoeffU) := by
    obtain ⟨C, hC, hbound⟩ := hcoercive
    refine ⟨C, hC, fun v ↦ ?_⟩
    simpa only [W1p0.norm_extendByZeroL, energyFormH1L0_apply, energyFormH1_extendByZeroL]
      using hbound (W1p0.extendByZeroL hU v)
  have hsymmU (v w : W1p0 mu U 2) :
      energyFormH1 a b c (v : W1p mu U 2) (w : W1p mu U 2) =
        energyFormH1 a b c (w : W1p mu U 2) (v : W1p mu U 2) := by
    rw [← energyFormH1_extendByZeroL a b c hU v w, ← energyFormH1_extendByZeroL a b c hU w v]
    exact hsymm _ _
  -- On both domains the infimum defining `λₖ` is attained.
  exact csInf_le_csInf
    (isLeast_dirichletEigenvalue hcoeff hcoercive hOmega hsymm (hU_nonempty.mono hUO) k).bddBelow
    (isLeast_dirichletEigenvalue hcoeffU hcoerciveU (hOmega.subset hUO) hsymmU hU_nonempty
      k).nonempty
    fun C hC ↦ mem_setOf_dirichletEigenvalue_of_domain_le hU hC


/-- *Domain monotonicity of the Dirichlet eigenvalues of $`-\Delta`.* For open sets
$`U \subseteq \Omega` in $`\mathbb{R}^{n+1}` with {lean}`U` nonempty and $`\Omega` bounded,
$`\lambda_k(\Omega) \le \lambda_k(U)` for every {lean}`k`. -/
theorem dirichletEigenvalue_laplacian_le_of_domain_le {n : ℕ}
    {U Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hU : U ≤ Omega)
    (hU_nonempty : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) (k : ℕ) :
    dirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0 k ≤
      dirichletEigenvalue volume U (fun _ ↦ 1) 0 0 k :=
  (exists_isCoercive_laplacian_of_isBounded hOmega).elim fun hcoeff hcoercive ↦
    dirichletEigenvalue_le_of_domain_le hU hU_nonempty hcoeff hcoercive hOmega
      (fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _) k

end PDE

end TauCeti
