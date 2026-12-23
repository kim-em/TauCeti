/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Weak
public import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Invariance
import TauCeti.Analysis.Sobolev.Local.ChainRule.Higher
import TauCeti.Data.ENNReal.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior elliptic bootstrapping for the nonlinear Cauchy–Riemann equation

Let $`\Omega \subseteq \mathbb{C}` be open, write $`z = s + i t`, and let $`V` be a
finite-dimensional real normed space. Let
$`J : \mathbb{C} \to V \to (V \to_{L[\mathbb{R}]} V)` and
$`\eta : \mathbb{C} \to V \to V` be of class $`C^{\mathcal{l}}` jointly in $`(z, x)` on an open set
containing the graph of $`u`, with $`J(z, u z)^2 = -1`. A weak solution
{forward_lean (ns := TauCeti)}`IsWeakCauchyRiemannOn p Ω J η u` of the nonlinear Cauchy–Riemann
equation

$`\partial_s u + J(z, u)\, \partial_t u = \eta(z, u)`

with finite $`p > 2` gains $`\mathcal{l}` derivatives:
$`u \in W^{\mathcal{l}+1,p}_{\mathrm{loc}}(\Omega)`
({forward}`TauCeti.memWkpLoc_of_isWeakCauchyRiemannOn`). By Morrey's embedding $`u` is then of class
$`C^{\mathcal{l}}` on $`\Omega`, and smooth when $`J` and $`\eta` are smooth; this holds for every
$`p > 2`, including $`p = \infty` ({forward}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`). This is
the interior case of McDuff–Salamon, Theorem B.4.1 and Remark B.4.3, for domain-dependent $`J` and
inhomogeneous terms, in the planar coordinates to which the statement for maps from Riemann surfaces
reduces.

The proof freezes the solution in the coefficients. The map $`u` solves the linear equation
$`\partial_s u + A\, \partial_t u = f` with $`A(z) = J(z, u(z))` and $`f(z) = \eta(z, u z)`. If
$`u \in W^{m,p}_{\mathrm{loc}}` with $`1 \le m \le \mathcal{l}`, then
$`A, f \in W^{m,p}_{\mathrm{loc}}` by the composition theorem
{name}`TauCeti.MemWkpLoc.contDiffOn_comp_graph_succ` (which uses $`p > 2` and the continuity of
$`u`), and interior regularity for real Cauchy–Riemann equations with Sobolev coefficients
({name}`TauCeti.IsWeakCRSolution.memWkpLoc_succ`, McDuff–Salamon, Proposition B.4.9, with $`S = 0`
and $`q = p`) gives $`u \in W^{m+1,p}_{\mathrm{loc}}`. The linear theory needs an inner product on
the target, so a finite-dimensional normed $`V` is first identified with a Euclidean space.

The exponent $`p = \infty` is excluded from the Sobolev conclusion: a $`W^{1,\infty}` solution for a
$`C^1` structure need not be $`W^{2,\infty}`
({name (scope := "TauCeti.Analysis.Complex.CauchyRiemann.LogLog.Sobolev")}`TauCeti.not_memWkpLoc_two_top_graph_logLogExample`).

## Main results

* {forward}`TauCeti.IsWeakCauchyRiemannOn.isWeakCRSolution`: a weak solution of the equation with
  frozen coefficients $`\partial_s u + A\, \partial_t u = f` is a weak solution of the real
  Cauchy–Riemann equation with coefficients $`(A, DA, 0)`, to which the linear theory applies.
* {forward}`TauCeti.memWkpLoc_of_isWeakCauchyRiemannOn`: a weak solution for $`C^{\mathcal{l}}` data
  and finite $`p > 2` lies in $`W^{\mathcal{l}+1,p}_{\mathrm{loc}}(\Omega)`.
* {forward}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`: a weak solution for $`C^{\mathcal{l}}`
  data, $`\mathcal{l} \le \infty`, and any $`p > 2` is of class $`C^{\mathcal{l}}` on $`\Omega`.
* {forward}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one`: for a structure $`J`
  depending only on the target, with $`J(u)^2 = -1` along the image, a weak solution of
  $`\partial_s u + J(u)\, \partial_t u = 0` is of class $`C^{\mathcal{l}}` when $`J` is.
* {forward}`TauCeti.contDiffOn_of_fderiv_apply_I_eq`: a $`C^1` solution of
  $`\partial_t u = J(u)\, \partial_s u` for such a structure is of class $`C^{\mathcal{l}}` when
  $`J` is.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.4 (Theorem B.4.1, Remark B.4.3 and Proposition B.4.9).
-/

public section

open Complex MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The linear step -/

/-- *The frozen equation as a real Cauchy–Riemann equation.* Let $`p \ge 2` be finite. If {lean}`u`
solves $`\partial_s u + A\, \partial_t u = f` weakly on {lean}`Ω`, with
$`A \in W^{1,p}_{\mathrm{loc}}` of weak derivative {lean}`DA` and {lean}`f` locally $`L^p`, then
{lean}`u` is a weak solution of the real Cauchy–Riemann equation with coefficients
{lean}`(A, DA, 0)` and right side {lean}`f`, in the sense of {name}`TauCeti.IsWeakCRSolution`. -/
theorem IsWeakCauchyRiemannOn.isWeakCRSolution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Ω : Opens ℂ} {p : ℝ≥0} (hp : 2 ≤ p)
    {A : ℂ → V →L[ℝ] V} {DA : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {f u : ℂ → V}
    (h : IsWeakCauchyRiemannOn p Ω (fun z _ => A z) (fun z _ => f z) u)
    (hc : IsSobolevCRCoefficients p Ω A DA 0) (hf : MemLpLoc p Ω f) :
    IsWeakCRSolution p Ω A DA 0 u f := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨-, hu, D, hD, hDp, hae⟩ := isWeakCauchyRiemannOn_iff_of_isOpen.1 h
  have hp' : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hpp : (p : ℝ≥0∞)⁻¹ + (p : ℝ≥0∞)⁻¹ ≤ 1 := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact add_le_add (ENNReal.inv_le_inv.2 hp') (ENNReal.inv_le_inv.2 hp')
  exact (hc.isWeakCRSolution_iff_ae hpp ENNReal.coe_ne_top ENNReal.coe_ne_top hD hu hDp
    (hf.locallyIntegrableOn (by exact_mod_cast one_le_two.trans hp)
      Ω.isOpen.isLocallyClosed)).2 (by simpa using hae)

/-- *The linear step on an inner product space.* If {lean}`u` solves
$`\partial_s u + A\, \partial_t u = f` weakly on {lean}`Ω` for $`p > 2`, with
$`A, f \in W^{k+1,p}_{\mathrm{loc}}` and $`A^2 = -1`, then $`u \in W^{k+2,p}_{\mathrm{loc}}`. -/
private theorem memWkpLoc_add_two_of_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Ω : Opens ℂ} {p : ℝ≥0} (hp : 2 < p)
    {k : ℕ} {A : ℂ → V →L[ℝ] V} {f u : ℂ → V}
    (h : IsWeakCauchyRiemannOn p Ω (fun z _ => A z) (fun z _ => f z) u)
    (hA : MemWkpLoc p Ω (k + 1) A) (hA2 : ∀ᵐ z ∂volume.restrict Ω, A z * A z = -1)
    (hf : MemWkpLoc p Ω (k + 1) f) : MemWkpLoc p Ω (k + 2) u := by
  obtain ⟨DA, hDA, hDAk⟩ := hA.exists_weakFDeriv_of_isOpen
  have hc : IsSobolevCRCoefficients p Ω A DA 0 :=
    ⟨hDA, hA.memLpLoc, hDAk.memLpLoc, memLpLoc_zero⟩
  exact (h.isWeakCRSolution hp.le hc hf.memLpLoc).memWkpLoc_succ hc hp hA2
    (ENNReal.inv_add_inv_lt_one_of_two_lt (by exact_mod_cast hp)) le_rfl hA memWkpLoc_zero_fun hf

/-- *The linear step.* If {lean}`u` solves $`\partial_s u + A\, \partial_t u = f` weakly on
{lean}`Ω` for $`p > 2`, with $`A, f \in W^{k+1,p}_{\mathrm{loc}}` and $`A^2 = -1`, then
$`u \in W^{k+2,p}_{\mathrm{loc}}`. The target is read in a Euclidean model, where the linear theory
applies. -/
private theorem memWkpLoc_add_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Ω : Opens ℂ} {p : ℝ≥0} (hp : 2 < p) {k : ℕ}
    {A : ℂ → V →L[ℝ] V} {f u : ℂ → V}
    (h : IsWeakCauchyRiemannOn p Ω (fun z _ => A z) (fun z _ => f z) u)
    (hA : MemWkpLoc p Ω (k + 1) A) (hA2 : ∀ᵐ z ∂volume.restrict Ω, A z * A z = -1)
    (hf : MemWkpLoc p Ω (k + 1) f) : MemWkpLoc p Ω (k + 2) u := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : V ≃L[ℝ] E := toEuclidean
  let A' : ℂ → E →L[ℝ] E := fun z => (e : V →L[ℝ] E) ∘L A z ∘L (e.symm : E →L[ℝ] V)
  have hA' : MemWkpLoc p Ω (k + 1) A' := by
    simpa [A', ← ContinuousLinearEquiv.conjContinuousAlgEquiv_apply] using
      hA.clm_comp (e.conjContinuousAlgEquiv.toContinuousLinearEquiv :
        (V →L[ℝ] V) ≃L[ℝ] (E →L[ℝ] E)).toContinuousLinearMap
  have hA2' : ∀ᵐ z ∂volume.restrict Ω, A' z * A' z = -1 := by
    filter_upwards [hA2] with z hz
    simp only [A', ← ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, ← map_mul, hz, map_neg,
      map_one]
  have h' := memWkpLoc_add_two_of_inner hp (h.continuousLinearEquiv_comp e) hA' hA2'
    (hf.clm_comp (e : V →L[ℝ] E))
  simpa using h'.clm_comp (e.symm : E →L[ℝ] V)

/-! ### Bootstrapping -/

section Bootstrapping

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {W : Set (ℂ × V)} {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}

/-- *Interior elliptic bootstrapping* (McDuff–Salamon, Theorem B.4.1 and Remark B.4.3, interior
case). Let $`2 < p < \infty` and $`\mathcal{l} : \mathbb{N}`, and let {lean}`J` and {lean}`η` be of
class $`C^{\mathcal{l}}` jointly in $`(z, x)` on an open set {lean}`W` containing the graph of
{lean}`u` over {lean}`Ω`, with $`J(z, u z)^2 = -1` for almost every $`z \in \Omega`. A weak solution
{lean}`u` of $`\partial_s u + J(z, u)\, \partial_t u = \eta(z, u)` on {lean}`Ω` then lies in
$`W^{\mathcal{l}+1,p}_{\mathrm{loc}}(\Omega)`. -/
theorem memWkpLoc_of_isWeakCauchyRiemannOn {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) {ℓ : ℕ}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) W)
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) W) (huW : ∀ z ∈ Ω, (z, u z) ∈ W)
    (hJ2 : ∀ᵐ z ∂volume.restrict Ω, J z (u z) * J z (u z) = -1)
    (h : IsWeakCauchyRiemannOn p Ω J η u) : MemWkpLoc p Ω (ℓ + 1) u := by
  lift p to ℝ≥0 using hp'
  have hp2 : 2 < p := by exact_mod_cast hp
  -- `u` solves the linear equation with the coefficients frozen along its graph.
  have hlin : IsWeakCauchyRiemannOn p Ω (fun z _ => J z (u z)) (fun z _ => η z (u z)) u :=
    (isWeakCauchyRiemannOn_congr_ae (J' := fun z _ => J z (u z)) (η' := fun z _ => η z (u z))
      (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)).1 h
  suffices ∀ m ≤ ℓ, MemWkpLoc p Ω (m + 1) u from this ℓ le_rfl
  intro m hm
  induction m with
  | zero => exact h.memWkpLoc_one
  | succ m ih =>
    -- The frozen coefficients are as regular as `u`, which gains one derivative.
    have hu := ih (by omega)
    have hmℓ : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hm
    exact memWkpLoc_add_two hp2 hlin
      (hu.contDiffOn_comp_graph_succ hp2 h.continuousOn hW (hJ.of_le hmℓ) huW) hJ2
      (hu.contDiffOn_comp_graph_succ hp2 h.continuousOn hW (hη.of_le hmℓ) huW)

/-- *Interior regularity of weak solutions* (McDuff–Salamon, Remark B.4.3, interior case). Let
$`p > 2`, possibly $`p = \infty`, and $`\mathcal{l} \le \infty`, and let {lean}`J` and {lean}`η` be
of class $`C^{\mathcal{l}}` jointly in $`(z, x)` on an open set {lean}`W` containing the graph of
{lean}`u` over {lean}`Ω`, with $`J(z, u z)^2 = -1` for almost every $`z \in \Omega`. A weak solution
{lean}`u` of $`\partial_s u + J(z, u)\, \partial_t u = \eta(z, u)` on {lean}`Ω` is then of class
$`C^{\mathcal{l}}` on {lean}`Ω`; in particular it is smooth when {lean}`J` and {lean}`η` are smooth.
-/
theorem contDiffOn_of_isWeakCauchyRiemannOn {p : ℝ≥0∞} (hp : 2 < p) {ℓ : ℕ∞}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) W)
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) W) (huW : ∀ z ∈ Ω, (z, u z) ∈ W)
    (hJ2 : ∀ᵐ z ∂volume.restrict Ω, J z (u z) * J z (u z) = -1)
    (h : IsWeakCauchyRiemannOn p Ω J η u) : ContDiffOn ℝ ℓ u Ω := by
  -- Pass to the finite exponent `q = min p 3 > 2`.
  have hq : 2 < min p 3 := lt_min hp (by norm_num)
  have hq' : min p 3 ≠ ⊤ := ((min_le_right _ _).trans_lt (by norm_num)).ne
  have hC (n : ℕ) (hn : (n : ℕ∞) ≤ ℓ) : ContDiffOn ℝ n u Ω := by
    have hnℓ : (n : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hn
    exact (memWkpLoc_of_isWeakCauchyRiemannOn hq hq' hW (hJ.of_le hnℓ) (hη.of_le hnℓ) huW hJ2
      (h.mono_exponent (min_le_left _ _))).contDiffOn_of_continuousOn hq h.continuousOn
      (Filter.EventuallyEq.refl _ _)
  induction ℓ using ENat.recTopCoe with
  | top => exact contDiffOn_infty.2 fun n => hC n le_top
  | coe n => exact_mod_cast hC n le_rfl

/-- *Regularity of classical solutions.* Let {lean}`J` and {lean}`η` be of class $`C^{\mathcal{l}}`,
$`\mathcal{l} \le \infty`, jointly in $`(z, x)` on an open set {lean}`W` containing the graph of
{lean}`u` over {lean}`Ω`, with $`J(z, u z)^2 = -1` on {lean}`Ω` (stated pointwise,
$`J(z, u(z))(J(z, u(z))(v)) = -v`). A map {lean}`u` of class $`C^1` on {lean}`Ω` solving
$`\partial_s u + J(z, u)\, \partial_t u = \eta(z, u)` pointwise on {lean}`Ω` is of class
$`C^{\mathcal{l}}` on {lean}`Ω`. -/
theorem contDiffOn_of_cauchyRiemann {ℓ : ℕ∞} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) W)
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) W) (huW : ∀ z ∈ Ω, (z, u z) ∈ W)
    (hJ2 : ∀ z ∈ Ω, ∀ v, J z (u z) (J z (u z) v) = -v) (hu : ContDiffOn ℝ 1 u Ω)
    (h : ∀ z ∈ (Ω : Set ℂ), fderiv ℝ u z 1 + J z (u z) (fderiv ℝ u z I) = η z (u z)) :
    ContDiffOn ℝ ℓ u Ω :=
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  contDiffOn_of_isWeakCauchyRiemannOn (p := ⊤) (by simp) hW hJ hη huW
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2
      (.of_forall fun z hz ↦ ContinuousLinearMap.ext fun v ↦ by simp [hJ2 z hz v]))
    (isWeakCauchyRiemannOn_of_contDiffOn hu h)

end Bootstrapping

/-! ### Structures depending only on the target -/

section Autonomous

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *Regularity of weak pseudoholomorphic maps.* Let $`p > 2` and let {lean}`J` be of class
$`C^{\mathcal{l}}` on an open set $`W \subseteq V`, as a map into {lean}`V →L[ℝ] V`. A weak solution
{lean}`u` of $`\partial_s u + J(u)\, \partial_t u = 0` on an open set
$`\Omega \subseteq \mathbb{C}`, with values in {lean}`W` and such that $`J(u(z))` is a complex
structure at every point of {lean}`Ω`, is of class $`C^{\mathcal{l}}` on {lean}`Ω`. -/
theorem contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one {p : ℝ≥0∞} (hp : 2 < p)
    {J : V → V →L[ℝ] V} {Ω : Opens ℂ} {W : Set V} {u : ℂ → V} {ℓ : ℕ∞} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ J W) (huW : MapsTo u Ω W)
    (hJsq : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (h : IsWeakCauchyRiemannOn p Ω (fun _ ↦ J) 0 u) : ContDiffOn ℝ ℓ u Ω :=
  contDiffOn_of_isWeakCauchyRiemannOn (J := fun _ ↦ J) (η := 0) hp (isOpen_univ.prod hW)
    (hJ.comp contDiff_snd.contDiffOn fun q hq ↦ (mem_prod.1 hq).2) contDiffOn_const
    (fun z hz ↦ ⟨mem_univ _, huW hz⟩)
    ((ae_restrict_iff' Ω.isOpen.measurableSet).2 <| .of_forall fun z hz ↦
      ContinuousLinearMap.ext fun v ↦ by simp [hJsq z hz])
    h

/-- *Regularity of $`C^1` pseudoholomorphic maps, in the complex coordinate.* Let {lean}`J` be of
class $`C^{\mathcal{l}}` on an open set $`W \subseteq V`, as a map into {lean}`V →L[ℝ] V`. A map
{lean}`u` of class $`C^1` on an open set $`\Omega \subseteq \mathbb{C}`, with values in {lean}`W`,
such that $`J(u(z))` is a complex structure and $`\partial_t u = J(u)\, \partial_s u` at every point
of {lean}`Ω`, is of class $`C^{\mathcal{l}}` on {lean}`Ω`. -/
theorem contDiffOn_of_fderiv_apply_I_eq {J : V → V →L[ℝ] V} {Ω : Set ℂ} {W : Set V}
    {u : ℂ → V} {ℓ : ℕ∞} (hΩ : IsOpen Ω) (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W)
    (hu : ContDiffOn ℝ 1 u Ω) (huW : MapsTo u Ω W)
    (hJsq : ∀ z ∈ Ω, ∀ v, J (u z) (J (u z) v) = -v)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) :
    ContDiffOn ℝ ℓ u Ω := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  -- With `J² = -1`, the equation `∂ₜu = J(u) ∂ₛu` is `∂ₛu + J(u) ∂ₜu = 0`.
  have hweak := isWeakCauchyRiemannOn_of_contDiffOn (Ω := ⟨Ω, hΩ⟩) (p := ⊤)
    (J := fun _ ↦ J) (η := fun _ _ ↦ 0) hu fun z hz ↦ by simp [hCR z hz, hJsq z hz]
  exact contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one (Ω := ⟨Ω, hΩ⟩) (by simp) hW hJ huW
    hJsq hweak


end Autonomous

end TauCeti
