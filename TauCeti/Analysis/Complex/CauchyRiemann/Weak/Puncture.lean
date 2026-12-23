/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of the nonlinear Cauchy–Riemann equation across a point

Let $`J : \mathbb{C} \to V \to (V \to V)`, a family of continuous $`\mathbb{R}`-linear maps of $`V`,
and $`\eta : \mathbb{C} \to V \to V` be of class $`C^{\mathcal{l}}` jointly in $`(z, x)` on an open
set containing the graph of $`u` over a disc $`B(z_0, R)`, with $`J(z, u z)^2 = -1`. Suppose that
$`u` is a $`C^1` solution of

$`\partial_s u + J(z, u) \partial_t u = \eta(z, u)`

on the punctured disc $`B(z_0, R) \setminus \{z_0\}`, and a weak solution in the sense of
{name}`TauCeti.IsWeakCauchyRiemannOn` with an exponent $`p > 2` on a smaller disc
$`B(z_0, \varepsilon)`. Then $`u` is of class $`C^{\mathcal{l}}` on the whole disc
({forward}`TauCeti.contDiffOn_ball_of_isWeakCauchyRiemannOn`): near $`z_0` by interior bootstrapping
({name}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`) and off $`z_0` because classical solutions are
regular ({name}`TauCeti.contDiffOn_of_cauchyRiemann`). For $`\mathcal{l} \ge 1` the classical
equation then holds at $`z_0` as well, since both of its sides are continuous and agree off $`z_0`
({forward}`TauCeti.fderiv_apply_one_add_eq_of_forall_ne`); the two conclusions together are
{forward}`TauCeti.contDiffOn_ball_and_fderiv_apply_one_add_eq_of_isWeakCauchyRiemannOn`.

This is the analytic step of removal of singularities: the filling of a finite-energy puncture of
a pseudoholomorphic curve, or of a Floer solution, is a continuous weak solution across the
puncture with weak derivative in $`L^p` for some $`p > 2`, and these results make it a classical
solution of the same regularity as the data.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed.,
  Section 4.5 (removal of singularities) and Appendix B.4 (elliptic bootstrapping).
-/

public section

open Complex Metric Set TopologicalSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set (ℂ × V)}
  {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V} {z₀ : ℂ} {R ε : ℝ}

/-- *Regularity across a point.* Let {lean}`J` and {lean}`η` be of class $`C^{\mathcal{l}}`,
$`\mathcal{l} \le \infty`, jointly in $`(z, x)` on an open set {lean}`W` containing the graph of
{lean}`u` over $`B(z_0, R)`, with $`J(z, u z)^2 = -1` there. If {lean}`u` is a $`C^1` solution of
$`\partial_s u + J(z, u) \partial_t u = \eta(z, u)` on $`B(z_0, R) \setminus \{z_0\}` and a weak
solution with an exponent $`p > 2` on a disc $`B(z_0, \varepsilon)`, $`0 < \varepsilon \le R`, then
{lean}`u` is of class $`C^{\mathcal{l}}` on $`B(z_0, R)`. -/
theorem contDiffOn_ball_of_isWeakCauchyRiemannOn [FiniteDimensional ℝ V] {ℓ : ℕ∞} {p : ENNReal}
    (hp : 2 < p) (hε : 0 < ε) (hεR : ε ≤ R) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) W)
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) W) (huW : ∀ z ∈ ball z₀ R, (z, u z) ∈ W)
    (hJ2 : ∀ z ∈ ball z₀ R, ∀ v, J z (u z) (J z (u z) v) = -v)
    (hu : ContDiffOn ℝ 1 u (ball z₀ R \ {z₀}))
    (h : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z 1 + J z (u z) (fderiv ℝ u z I) = η z (u z))
    (hweak : IsWeakCauchyRiemannOn p (ball z₀ ε) J η u) :
    ContDiffOn ℝ ℓ u (ball z₀ R) := by
  have hεR' : ball z₀ ε ⊆ ball z₀ R := ball_subset_ball hεR
  -- Near `z₀`, bootstrapping of the weak solution.
  have hnear : ContDiffOn ℝ ℓ u (ball z₀ ε) :=
    contDiffOn_of_isWeakCauchyRiemannOn (Ω := ⟨ball z₀ ε, isOpen_ball⟩) hp hW hJ hη
      (fun z hz ↦ huW z (hεR' hz))
      ((MeasureTheory.ae_restrict_iff' measurableSet_ball).2
        (.of_forall fun z hz ↦ ContinuousLinearMap.ext fun v ↦ by simp [hJ2 z (hεR' hz) v]))
      hweak
  -- Off `z₀`, regularity of the classical solution.
  have hoff : ContDiffOn ℝ ℓ u (ball z₀ R \ {z₀}) :=
    contDiffOn_of_cauchyRiemann (Ω := ⟨ball z₀ R \ {z₀}, isOpen_ball.sdiff isClosed_singleton⟩)
      hW hJ hη (fun z hz ↦ huW z hz.1) (fun z hz ↦ hJ2 z hz.1) hu h
  refine contDiffOn_of_locally_contDiffOn fun z _ ↦ ?_
  by_cases hzz : z = z₀
  · exact ⟨ball z₀ ε, isOpen_ball, hzz ▸ mem_ball_self hε, hnear.mono inter_subset_right⟩
  · exact ⟨{z₀}ᶜ, isOpen_compl_singleton, hzz, hoff.mono fun w hw ↦ ⟨hw.1, hw.2⟩⟩

/-- *The classical equation across a point.* If {lean}`u` is $`C^1` on an open set {lean}`Ω`, the
fields $`z \mapsto J(z, u z)` and $`z \mapsto \eta(z, u z)` are continuous on {lean}`Ω`, and
{lean}`u` solves $`\partial_s u + J(z, u) \partial_t u = \eta(z, u)` at every point of {lean}`Ω`
other than {lean}`z₀`, then it solves it at {lean}`z₀` as well. -/
theorem fderiv_apply_one_add_eq_of_forall_ne {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (hJ : ContinuousOn (fun z ↦ J z (u z)) Ω)
    (hη : ContinuousOn (fun z ↦ η z (u z)) Ω)
    (h : ∀ z ∈ Ω \ {z₀}, fderiv ℝ u z 1 + J z (u z) (fderiv ℝ u z I) = η z (u z)) :
    ∀ z ∈ Ω, fderiv ℝ u z 1 + J z (u z) (fderiv ℝ u z I) = η z (u z) := by
  have hdu : ContinuousOn (fderiv ℝ u) Ω := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  refine EqOn.of_subset_closure h
    ((hdu.clm_apply continuousOn_const).add (hJ.clm_apply (hdu.clm_apply continuousOn_const))) hη
    sdiff_subset ?_
  rw [Set.sdiff_eq]
  exact (dense_compl_singleton z₀).open_subset_closure_inter hΩ

/-- *Removal of a point for the nonlinear Cauchy–Riemann equation.* Under the hypotheses of
{name}`TauCeti.contDiffOn_ball_of_isWeakCauchyRiemannOn`, with $`1 \le \mathcal{l}`, the map
{lean}`u` is of class $`C^{\mathcal{l}}` on $`B(z_0, R)` and solves
$`\partial_s u + J(z, u) \partial_t u = \eta(z, u)` at every point of $`B(z_0, R)`, {lean}`z₀`
included. -/
theorem contDiffOn_ball_and_fderiv_apply_one_add_eq_of_isWeakCauchyRiemannOn
    [FiniteDimensional ℝ V] {ℓ : ℕ∞} {p : ENNReal} (hℓ : 1 ≤ ℓ) (hp : 2 < p) (hε : 0 < ε)
    (hεR : ε ≤ R) (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ (fun x : ℂ × V => J x.1 x.2) W)
    (hη : ContDiffOn ℝ ℓ (fun x : ℂ × V => η x.1 x.2) W) (huW : ∀ z ∈ ball z₀ R, (z, u z) ∈ W)
    (hJ2 : ∀ z ∈ ball z₀ R, ∀ v, J z (u z) (J z (u z) v) = -v)
    (hu : ContDiffOn ℝ 1 u (ball z₀ R \ {z₀}))
    (h : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z 1 + J z (u z) (fderiv ℝ u z I) = η z (u z))
    (hweak : IsWeakCauchyRiemannOn p (ball z₀ ε) J η u) :
    ContDiffOn ℝ ℓ u (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, fderiv ℝ u z 1 + J z (u z) (fderiv ℝ u z I) = η z (u z) := by
  have hu' := contDiffOn_ball_of_isWeakCauchyRiemannOn hp hε hεR hW hJ hη huW hJ2 hu h hweak
  have hgraph : ContinuousOn (fun z ↦ (z, u z)) (ball z₀ R) :=
    continuousOn_id.prodMk hu'.continuousOn
  exact ⟨hu', fderiv_apply_one_add_eq_of_forall_ne isOpen_ball (hu'.of_le (mod_cast hℓ))
    (hJ.continuousOn.comp hgraph huW) (hη.continuousOn.comp hgraph huW) h⟩

end TauCeti
