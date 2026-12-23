/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.System
public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# $`H^2` regularity up to the boundary for weakly coupled elliptic systems

Let $`a` be uniformly elliptic and Lipschitz, let $`b_{\alpha\beta}` and $`c_{\alpha\beta}` be
essentially bounded on an open set $`\Omega` of Euclidean space, for indices $`\alpha, \beta` in a
finite type, and let $`f_{\beta} \in L^2(\Omega)`. A family $`u_{\beta} \in H^1(\Omega)` is a weak
solution of the weakly coupled system

$`-\partial_i(a^{ij} \partial_j u_{\beta}) = f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha} \rangle + c_{\alpha\beta} u_{\alpha})`
in $`\Omega`

if
$`\int_{\Omega} \langle \nabla v, a \nabla u_{\beta} \rangle = \int_{\Omega} (f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha} \rangle + c_{\alpha\beta} u_{\alpha})) v`
for every $`\beta` and every $`v \in H^1_0(\Omega)`. This is the form taken by
$`\nabla\cdot\nabla + K` on the sections of a vector bundle, read in a chart and a local orthonormal
frame: the principal part is the same scalar operator for every component, and the components are
coupled only through lower-order terms.

Since $`u_{\alpha} \in H^1(\Omega)` and the coefficients are bounded, the coupling terms lie in
$`L^2(\Omega)` ({name}`TauCeti.PDE.exists_forcing_energyFormH1_principal_eq_of_system`), so each
component solves a scalar equation with an $`L^2` right-hand side, and the scalar boundary
regularity theory applies to it. The imported {module}`TauCeti.Analysis.PDE.EnergyForm.System` also
supplies the first-order energy estimate. In namespace
{name (full := TauCeti.PDE.UniformlyEllipticOn)}`UniformlyEllipticOn`, this file proves:

* {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace_of_system)}`exists_lowerOrder_eq_restrictL_of_halfSpace_of_system`:
  every component is $`H^2` up to a flat boundary portion on which it vanishes;
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph_of_system)}`exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph_of_system`:
  every component is $`H^2` near a $`C^{1,1}` boundary portion on which all components vanish, on a
  common neighbourhood;
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph_of_system)}`exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph_of_system`:
  on a bounded domain with $`C^{1,1}` boundary, every component of a solution with
  $`u_{\beta} \in H^1_0(\Omega)` lies in $`H^2(\Omega)`;
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph_of_system)}`exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph_of_system`:
  the estimate
  $`\|u_{\beta}\|_{H^2(\Omega)} \le C (\sum_{\alpha} \|u_{\alpha}\|_{H^1(\Omega)} + \|f_{\beta}\|_{L^2(\Omega)})`,
  with $`C` depending only on $`\Omega` and the coefficients;
* {forward (full := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_system)}`exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_system`:
  the two combined,
  $`\|u_{\beta}\|_{H^2(\Omega)} \le C (\sum_{\alpha} \|u_{\alpha}\|_{L^2(\Omega)} + \sum_{\alpha} \|f_{\alpha}\|_{L^2(\Omega)})`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.3.2, Theorem 4.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace NNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {κ : Type*} [Fintype κ]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0}
  {b : κ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : κ → κ → EuclideanSpace ℝ ι → ℝ}
  {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2}

variable [DecidableEq ι]

/-- *Local $`H^2` regularity of a weakly coupled system near a flat part of the boundary.* Let
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0`, and let $`\Omega` and {lean}`U` be
open with $`\Omega \cap U = H \cap U`. Let {lean}`a` be uniformly elliptic and Lipschitz on
$`\Omega \cap U`, let $`b_{\alpha\beta}, c_{\alpha\beta} \in L^{\infty}(\Omega)` and
$`f_{\beta} \in L^2(\Omega)`, and let $`u_{\beta} \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u_{\beta}) = f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha} \rangle + c_{\alpha\beta} u_{\alpha})`
weakly in $`\Omega`. If the component $`u_{\beta}` vanishes on $`\partial\Omega \cap U`, in the
sense that $`\psi u_{\beta} \in H^1_0(\Omega)` for every smooth $`\psi` compactly supported in
{lean}`U`, then on every open {lean}`V` whose closure is compact and contained in {lean}`U`, the
restriction of $`u_{\beta}` to $`\Omega \cap V` lies in $`W^{2,2}(\Omega \cap V)`. No boundary
condition on the other components is needed. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace_of_system
    {H U V : Opens (EuclideanSpace ℝ ι)} {ν : EuclideanSpace ℝ ι} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x))
      ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U))
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {β : κ} (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x ↦ ψ x * W1p.value (u β) x)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U) :
    ∃ W : Wkp mu (Omega ⊓ V) 2 2,
      Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) (u β) := by
  obtain ⟨g, hg, -⟩ := exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β
  exact ha.exists_lowerOrder_eq_restrictL_of_halfSpace hν hH hΩU hK MemLp.zero MemLp.zero hg hu0
    hV hVU

namespace UniformlyEllipticOn

/-- *Local $`H^2` regularity of a weakly coupled system near a $`C^{1,1}` boundary portion.* Suppose
that in rigid coordinates {lean}`e` centred at $`x_0 = e^{-1} 0`, inside the normal cylinder of
half-height {lean}`h₀` and radius {lean}`r₀`, the open set $`\Omega` is the region above the graph
of a $`C^{1,1}` function {lean}`γ` with {lean}`γ 0 = 0`. Let {lean}`W` be an open neighbourhood of
$`x_0`, let {lean}`a` be uniformly elliptic and Lipschitz on $`\Omega \cap W`, let
$`b_{\alpha\beta}, c_{\alpha\beta} \in L^{\infty}(\Omega)` and $`f_{\beta} \in L^2(\Omega)`, and let
$`u_{\beta} \in H^1(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u_{\beta}) = f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha} \rangle + c_{\alpha\beta} u_{\alpha})`
weakly in $`\Omega`, every component vanishing on $`\partial\Omega \cap W`. Then there is one open
neighbourhood $`V` of $`x_0` such that the restriction of every $`u_{\beta}` to $`\Omega \cap V`
lies in $`W^{2,2}(\Omega \cap V)`. -/
theorem exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph_of_system
    {W : Opens (EuclideanSpace ℝ ι)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : Differentiable ℝ γ)
    (hDγ : LocallyLipschitz (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x))
      ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W))
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu0 : ∀ β (ψ : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x ↦ ψ x * W1p.value (u β) x) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∀ β,
      ∃ w : Wkp mu (Omega ⊓ V) 2 2, Wkp.lowerOrder 1 w = W1p.restrictL inf_le_left (u β) := by
  choose V hV w hw using fun β ↦
    ha.exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph hh₀ hr₀ hγ0
    hγ hDγ hgraph hW hK MemLp.zero MemLp.zero
    (exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β).choose_spec.1
    (hu0 β)
  refine ⟨Finset.univ.inf V, ?_, fun β ↦ ?_⟩
  · rw [← SetLike.mem_coe, Opens.coe_finset_inf]
    simp [hV]
  · have hle : Omega ⊓ Finset.univ.inf V ≤ Omega ⊓ V β :=
      inf_le_inf_left _ (Finset.inf_le (Finset.mem_univ β))
    refine ⟨Wkp.restrictL hle 2 (w β), ?_⟩
    rw [Wkp.lowerOrder_restrictL, hw, Wkp.restrictL_one]
    exact W1p.restrictL_restrictL _ _ _

/-- *$`H^2` regularity up to a $`C^{1,1}` boundary for weakly coupled systems.* Let $`\Omega` be a
bounded open set such that at every $`x \in \partial\Omega`, rigid coordinates $`e` with $`e(x) = 0`
identify $`\Omega` inside a normal cylinder with the region above the graph of a $`C^{1,1}` function
$`\gamma` with $`\gamma 0 = 0`. Let {lean}`a` be uniformly elliptic and Lipschitz on $`\Omega`, let
$`b_{\alpha\beta}, c_{\alpha\beta} \in L^{\infty}(\Omega)` and $`f_{\beta} \in L^2(\Omega)`, and let
$`u_{\beta} \in H^1_0(\Omega)` solve the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u_{\beta}) = f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha} \rangle + c_{\alpha\beta} u_{\alpha})`
in $`\Omega`, $`u_{\beta} = 0` on $`\partial\Omega`.

Then every $`u_{\beta}` lies in $`H^2(\Omega)`. -/
theorem exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph_of_system
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu0 : ∀ β, u β ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (β : κ) :
    ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u β := by
  exact ha.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph hΩ
    hbdry hK MemLp.zero MemLp.zero (hu0 β)
    (exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β).choose_spec.1

/-- With a single component and no coupling,
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph_of_system`
recovers the scalar theorem
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph` with
`b = c = 0`, at the same `C¹,¹` boundary regularity. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    {g : Lp ℝ 2 (mu.restrict Omega)} {w : W1p mu Omega 2} (hw0 : w ∈ w1p0Submodule mu Omega 2)
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) =
      ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ W : Wkp mu Omega 2 2, Wkp.lowerOrder 1 W = w :=
  ha.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph_of_system (κ := Unit) (b := 0) (c := 0)
    (f := fun _ ↦ g) (u := fun _ ↦ w) hΩ hbdry hK (fun _ _ ↦ MemLp.zero)
    (fun _ _ ↦ MemLp.zero) (fun _ ↦ hw0) (fun _ v ↦ by simpa using hw v) ()

/-- *The $`H^2` estimate up to a $`C^{1,1}` boundary for weakly coupled systems.* Under the
hypotheses of
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph_of_system`,
there is a constant $`C`, depending only on $`\Omega` and the coefficients, such that for every
family $`f_{\beta} \in L^2(\Omega)` and every weak solution $`u_{\beta} \in H^1_0(\Omega)` of the
Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u_{\beta}) = f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha} \rangle + c_{\alpha\beta} u_{\alpha})`
in $`\Omega`, $`u_{\beta} = 0` on $`\partial\Omega`,

every $`u_{\beta}` is the first-order part of some $`w_{\beta} \in W^{2,2}(\Omega)` with

$`\|w_{\beta}\|_{W^{2,2}(\Omega)} \le C (\sum_{\alpha} \|u_{\alpha}\|_{H^1(\Omega)} + \|f_{\beta}\|_{L^2(\Omega)})`.
-/
theorem exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph_of_system
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2},
      (∀ β, u β ∈ w1p0Submodule mu Omega 2) →
      (∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
          c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ β, ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u β ∧
        ‖w‖ ≤ C * (∑ α, ‖u α‖ + ‖f β‖) := by
  obtain ⟨C, hC⟩ := exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph (mu := mu)
    hΩ hbdry lam Lam K 0 0
  set M := ∑ α, ∑ β, ‖lowerOrderL (hb α β) (hc α β)‖
  refine ⟨max C 0 * (1 + M), fun {f u} hu0 hu β ↦ ?_⟩
  obtain ⟨g, hg, hgle⟩ := exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β
  obtain ⟨w, hw, hwle⟩ := hC ha hK aestronglyMeasurable_zero aestronglyMeasurable_zero
    (ae_of_all _ fun _ ↦ by simp) (ae_of_all _ fun _ ↦ by simp) (hu0 β) hg
  refine ⟨w, hw, ?_⟩
  have hM := sum_norm_lowerOrderL_mul_le hb hc u β
  have huβ : ‖u β‖ ≤ ∑ α, ‖u α‖ :=
    Finset.single_le_sum (fun α _ ↦ norm_nonneg (u α)) (Finset.mem_univ β)
  have hM0 : 0 ≤ M := by positivity
  calc ‖w‖ ≤ C * (‖u β‖ + ‖g‖) := hwle
    _ ≤ max C 0 * (‖u β‖ + ‖g‖) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (∑ α, ‖u α‖ + (‖f β‖ + M * ∑ α, ‖u α‖)) := by
      gcongr
      exact hgle.trans (add_le_add le_rfl hM)
    _ ≤ max C 0 * (1 + M) * (∑ α, ‖u α‖ + ‖f β‖) := by
      rw [mul_assoc]
      gcongr
      nlinarith [norm_nonneg (f β)]

/-- *The global $`H^2` estimate up to a $`C^{1,1}` boundary for weakly coupled systems* (Evans,
§6.3.2, Theorem 4, for systems coupled in lower order). Let $`\Omega` be a bounded open set such
that at every $`x \in \partial\Omega`, rigid coordinates $`e` with $`e(x) = 0` identify $`\Omega`
inside a normal cylinder with the region above the graph of a $`C^{1,1}` function $`\gamma` with
$`\gamma 0 = 0`. Let {lean}`a` be uniformly elliptic and Lipschitz on $`\Omega`, and let
$`b_{\alpha\beta}, c_{\alpha\beta} \in L^{\infty}(\Omega)`. There is a constant $`C`, depending only
on $`\Omega` and the coefficients, such that for every family $`f_{\beta} \in L^2(\Omega)` and every
weak solution $`u_{\beta} \in H^1_0(\Omega)` of the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u_{\beta}) = f_{\beta} + \sum_{\alpha} (\langle b_{\alpha\beta}, \nabla u_{\alpha} \rangle + c_{\alpha\beta} u_{\alpha})`
in $`\Omega`, $`u_{\beta} = 0` on $`\partial\Omega`,

every $`u_{\beta}` is the first-order part of some $`w_{\beta} \in W^{2,2}(\Omega)` with

$`\|w_{\beta}\|_{W^{2,2}(\Omega)} \le C (\sum_{\alpha} \|u_{\alpha}\|_{L^2(\Omega)} + \sum_{\alpha} \|f_{\alpha}\|_{L^2(\Omega)})`.
-/
theorem exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_system
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2},
      (∀ β, u β ∈ w1p0Submodule mu Omega 2) →
      (∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
          c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ β, ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u β ∧
        ‖w‖ ≤ C * (∑ α, ‖W1p.value (u α)‖ + ∑ α, ‖f α‖) := by
  obtain ⟨C₁, hC₁⟩ :=
    ha.exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph_of_system hΩ hbdry hK hb hc
  obtain ⟨C₂, hC₂⟩ := ha.exists_sum_norm_le_of_system
    ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      Omega.isOpen.measurableSet) hb hc
  refine ⟨max C₁ 0 * (max C₂ 0 + 1), fun {f u} hu0 hu β ↦ ?_⟩
  obtain ⟨w, hw, hwle⟩ := hC₁ hu0 hu β
  refine ⟨w, hw, ?_⟩
  have hS := hC₂ hu0 hu
  have hT0 : 0 ≤ ∑ α, ‖W1p.value (u α)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hfβ : ‖f β‖ ≤ ∑ α, ‖f α‖ :=
    Finset.single_le_sum (fun α _ ↦ norm_nonneg (f α)) (Finset.mem_univ β)
  calc ‖w‖ ≤ C₁ * (∑ α, ‖u α‖ + ‖f β‖) := hwle
    _ ≤ max C₁ 0 * (∑ α, ‖u α‖ + ‖f β‖) := by
      gcongr
      exact le_max_left _ _
    _ ≤ max C₁ 0 * (max C₂ 0 * (∑ α, ‖W1p.value (u α)‖ + ∑ α, ‖f α‖) + ∑ α, ‖f α‖) := by
      gcongr
      exact hS.trans (by gcongr; exact le_max_left _ _)
    _ ≤ max C₁ 0 * (max C₂ 0 + 1) * (∑ α, ‖W1p.value (u α)‖ + ∑ α, ‖f α‖) := by
      rw [mul_assoc]
      gcongr
      nlinarith [le_max_right C₂ 0]

end UniformlyEllipticOn

end TauCeti.PDE
