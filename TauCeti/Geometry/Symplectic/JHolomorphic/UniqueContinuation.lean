/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Similarity
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.RealBoundary.DifferentialInequality
import TauCeti.Analysis.Complex.CauchyRiemann.RealBoundary.VariableStructure
import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation.VariableStructure
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.HalfPlane
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Sobolev.Local.HalfPlane
import TauCeti.Topology.Codiscrete
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Unique continuation and isolated point preimages of J-holomorphic curves

Let $`E` be a finite-dimensional real normed space, $`J`, a map from $`E` to the continuous
$`\mathbb{R}`-linear maps from $`E` to $`E`, a field of endomorphisms, and $`u : \mathbb{C} \to E` a
map of class $`C^1` on an open set $`\Omega \subseteq \mathbb{C}` solving the Cauchy–Riemann
equation $`\partial_t u = J(u)\,\partial_s u` on $`\Omega` in the coordinate $`z = s + i t`. This
file shows that the preimages of points under $`u` behave like the zeros of a holomorphic function
(McDuff–Salamon, Lemma 2.4.1, the part about point preimages). For the preimage of a point $`x_0`
only the identity $`J(x_0)^2 = -1` at that point and a Lipschitz bound for $`J` near that point are
used (for instance, $`J` of class $`C^1` near $`x_0`), and the theorems assume nothing more about
$`J`:

* *unique continuation*: if $`\Omega` is connected and $`u` equals $`x_0` near one point of
  $`\Omega`, or agrees with $`x_0` to infinite order there, then $`u \equiv x_0` on $`\Omega`
  ({forward}`TauCeti.eqOn_const_of_cauchyRiemann_of_eventually_eq`,
  {forward}`TauCeti.eqOn_const_of_cauchyRiemann_of_forall_isBigO`);
* *isolated preimages*: otherwise the preimage $`u^{-1}(x_0)` is a discrete subset of $`\Omega`
  ({forward}`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann`), so it meets every compact
  subset of $`\Omega` in finitely many points
  ({forward}`TauCeti.finite_inter_preimage_singleton_of_cauchyRiemann`);
* *local multiplicity*: each point $`z_0` of $`u^{-1}(x_0)` has a finite positive order $`m`, with
  $`\|u(z) - x_0\| \asymp \|z - z_0\|^m` near $`z_0`
  ({forward}`TauCeti.exists_isTheta_pow_of_cauchyRiemann`).

The proof freezes the complex structure at the value $`x_0 = u z_0`. Since $`J(x_0)^2 = -1`, a
real-linear isomorphism $`\Psi : \mathbb{C}^n \to E` turns $`J(x_0)` into multiplication by $`i`
({name}`ContinuousLinearMap.exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul`), and
$`\eta = \Psi^{-1} (u - x_0)` satisfies

$`\partial_s \eta + i\,\partial_t \eta = \Psi^{-1}(J(x_0)(J(u) - J(x_0))\,\partial_s u)`.

As $`J` is Lipschitz near $`x_0`, the right-hand side is bounded by a multiple of
$`\|\partial_s u\|\,\|\eta\|`, so it equals $`-C \eta` for a rank-one coefficient $`C` which is
measurable and locally bounded. Carleman's similarity principle for the constant structure $`i`, in
its form for this differential inequality ({name}`TauCeti.hasSimilarityFactorizationAt_of_norm_le`),
then factors $`\eta` near each of its zeros, and the zero structure of such factorizations
({module}`TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation`) gives the results above. No
variable-structure similarity principle is needed for point preimages: the term
$`(J(u) - J(x_0))\,\partial_s u` vanishes to first order in $`u - x_0`. The corresponding statement
for the critical points of $`u`, where the differentiated equation has a genuinely varying
structure, is not proved here.

*Totally real boundary values.* The same statements hold up to the boundary for a half-disc with
totally real boundary values: $`u` of class $`C^1` up to the real axis on the closed upper part
$`\Omega \cap \{0 \le \operatorname{im}\}` of an open set, solving
$`\partial_t u = J(u)\,\partial_s u` off the axis, with $`u x \in x_0 + L` on
$`\Omega \cap \mathbb{R}` for a subspace $`L` that is maximal totally real for $`J(x_0)`. This is
the local model of a pseudoholomorphic strip or disc with boundary on a totally real submanifold, in
coordinates flattening the submanifold near $`x_0`. Here the frame $`\Psi` is chosen to carry also
$`\mathbb{R}^n` onto $`L`
({name}`TauCeti.IsMaximalTotallyReal.exists_continuousLinearEquiv_pi_comp_eq_comp_I_smul_and_mem_iff`),
so that $`\eta = \Psi^{-1} (u - x_0)` is real on the axis, and the frozen equation becomes the
differential inequality $`\|\bar\partial \eta\| \le g\,\|\eta\|` with $`g` locally bounded up to the
axis. The boundary similarity principle in that form
({module}`TauCeti.Analysis.Complex.CauchyRiemann.RealBoundary.DifferentialInequality`), proved by
reflection across the axis, gives unique continuation, isolated preimages and positive orders up to
the boundary, also at the points $`z_0` of the axis where $`u z_0 = x_0`. The reflection needs a
conjugation-invariant domain, so $`\Omega` is first replaced by
$`\{z \mid \operatorname{re} z + i\,|\operatorname{im} z| \in \Omega\}`, which has the same closed
upper part.

*Boundary values fixed by a reflection.* The critical-point theorems of
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.CriticalPoint` state the totally real
boundary condition differently: $`u` solves $`\partial_t u = A\,\partial_s u` off the axis for a
$`C^1` field $`A(z)` of complex structures up to the axis, and a real-linear automorphism $`R` fixes
the boundary values $`u(s)` and anticommutes with $`A(s)` on $`\Omega \cap \mathbb{R}`. In this form
the preimage of every value $`x_0` is still discrete in $`\Omega \cap \{0 \le \operatorname{im}\}`
unless $`u \equiv x_0`
({forward}`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg`), whether or not
$`x_0` is a boundary value. If $`R x_0 = x_0`, then $`u - x_0` also satisfies the boundary condition
and solves the linear equation $`\partial_s \xi + A\,\partial_t \xi = 0`, so the similarity
principle for a variable structure up to a totally real boundary
({module}`TauCeti.Analysis.Complex.CauchyRiemann.RealBoundary.VariableStructure`) applies to it. If
$`R x_0 \ne x_0`, then $`u` does not take the value $`x_0` on the axis, and the interior similarity
principle for a variable structure applies to $`u - x_0` on the connected components of
$`\Omega \cap \{0 < \operatorname{im}\}`.

## Main results

* {forward}`TauCeti.eqOn_const_of_cauchyRiemann_of_eventually_eq`: a solution equal to $`x_0` near
  one point of a connected domain equals $`x_0` on the domain.
* {forward}`TauCeti.eqOn_const_of_cauchyRiemann_of_forall_isBigO`: a solution agreeing with $`x_0`
  to infinite order at one point of a connected domain equals $`x_0` on the domain.
* {forward}`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann`: a solution not identically
  equal to $`x_0` on a connected domain takes the value $`x_0` on a discrete set.
* {forward}`TauCeti.finite_inter_preimage_singleton_of_cauchyRiemann`: such a solution takes the
  value $`x_0` at finitely many points of each compact subset of the domain.
* {forward}`TauCeti.exists_isTheta_pow_of_cauchyRiemann`: at each such point it has a positive order
  of contact with $`x_0`.
* {forward}`TauCeti.eqOn_const_of_cauchyRiemann_of_isMaximalTotallyReal_of_eqOn` and
  {forward}`TauCeti.eqOn_const_of_cauchyRiemann_of_isMaximalTotallyReal_of_forall_isBigO`: unique
  continuation up to a totally real boundary.
* {forward}`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_of_isMaximalTotallyReal` and
  {forward}`TauCeti.finite_inter_preimage_singleton_of_cauchyRiemann_of_isMaximalTotallyReal`:
  isolated, and locally finitely many, preimages up to a totally real boundary.
* {forward}`TauCeti.exists_isTheta_pow_of_cauchyRiemann_of_isMaximalTotallyReal`: positive orders of
  contact up to a totally real boundary.
* {forward}`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg` and
  {forward}`TauCeti.finite_inter_preimage_singleton_of_cauchyRiemann_inter_im_nonneg`: isolated, and
  locally finitely many, preimages of any value for boundary values fixed by a reflection.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Lemma 2.4.1 and its proof via the similarity principle, Theorem 2.3.5, and Section 2.3 for its
  boundary version with totally real boundary conditions.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E →L[ℝ] E} {u : ℂ → E} {Ω : Set ℂ} {x₀ : E} {z₀ : ℂ}

section Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {Ψ : V ≃L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- *The frozen equation at one point.* If {lean}`D` satisfies $`D(i) = J(y)\,D(1)`, then in the
frame {lean}`Ψ` the operator $`\partial_s + i\,\partial_t` with the frozen structure $`J(x_0)` sees
only the difference $`J(y) - J(x_0)`:
$`\Psi^{-1} D 1 + i \Psi^{-1} D i = \Psi^{-1} (J(x_0) (J(y) - J(x_0)) D 1)`. -/
private theorem symm_apply_one_add_I_smul_symm_apply_I
    (hΨ : J x₀ ∘L (Ψ : V →L[ℝ] E) =
      (Ψ : V →L[ℝ] E) ∘L (I • ContinuousLinearMap.id ℝ V))
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) {y : E} {D : ℂ →L[ℝ] E}
    (hD : D I = J y (D 1)) :
    Ψ.symm (D 1) + I • Ψ.symm (D I) = Ψ.symm (J x₀ ((J y - J x₀) (D 1))) := by
  have hJ₀' : J x₀ (J x₀ (D 1)) = -D 1 := congr($hJ₀ (D 1))
  rw [hD, ← Ψ.symm_apply_eq_I_smul_symm_of_comp_eq hΨ, sub_apply, map_sub, map_sub, hJ₀', map_neg]
  abel

omit [FiniteDimensional ℝ E] in
/-- *The size of the frozen error term.* If $`\|J(y) - J(x_0)\| \le K \|y - x_0\|`, the error term
of the frozen equation is bounded by a multiple of $`\|v\| \|\Psi^{-1} (y - x_0)\|`. -/
private theorem norm_symm_apply_le {K : ℝ≥0} {y : E} (hy : ‖J y - J x₀‖ ≤ K * ‖y - x₀‖)
    (v : E) :
    ‖Ψ.symm (J x₀ ((J y - J x₀) v))‖ ≤
      ‖(Ψ.symm : E →L[ℝ] V)‖ * ‖J x₀‖ * K *
        ‖(Ψ : V →L[ℝ] E)‖ * ‖v‖ * ‖Ψ.symm (y - x₀)‖ := by
  have hyx : ‖y - x₀‖ ≤ ‖(Ψ : V →L[ℝ] E)‖ * ‖Ψ.symm (y - x₀)‖ := by
    simpa using (Ψ : V →L[ℝ] E).le_opNorm (Ψ.symm (y - x₀))
  calc ‖Ψ.symm (J x₀ ((J y - J x₀) v))‖
      ≤ ‖(Ψ.symm : E →L[ℝ] V)‖ * (‖J x₀‖ * (‖J y - J x₀‖ * ‖v‖)) := by
        refine ((Ψ.symm : E →L[ℝ] V).le_opNorm _).trans ?_
        gcongr
        exact ((J x₀).le_opNorm _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
    _ ≤ ‖(Ψ.symm : E →L[ℝ] V)‖ * (‖J x₀‖ *
          (K * (‖(Ψ : V →L[ℝ] E)‖ * ‖Ψ.symm (y - x₀)‖) * ‖v‖)) := by
        gcongr
        exact hy.trans (by gcongr)
    _ = _ := by ring

end Frozen

omit [FiniteDimensional ℝ E] in
/-- *Localization near a point preimage.* If {lean}`J` is Lipschitz near {lean}`x₀ = u z₀`, then on
some disc about {lean}`z₀` inside {lean}`Ω` the difference $`J(u) - J(x_0)` is bounded by a multiple
of $`u - x_0`. -/
private theorem exists_ball_norm_sub_le (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω) (hz₀ : z₀ ∈ Ω) (hu₀ : u z₀ = x₀) :
    ∃ K : ℝ≥0, ∃ r > 0, ball z₀ r ⊆ Ω ∧
      ∀ z ∈ ball z₀ r, ‖J (u z) - J x₀‖ ≤ K * ‖u z - x₀‖ := by
  obtain ⟨K, t, ht, hK⟩ := hJ
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 (inter_mem (hΩ.mem_nhds hz₀)
    ((hu.continuousAt (hΩ.mem_nhds hz₀)).preimage_mem_nhds (hu₀ ▸ ht)))
  refine ⟨K, r, hr, fun z hz ↦ (hrB hz).1, fun z hz ↦ ?_⟩
  simpa only [dist_eq_norm] using
    lipschitzOnWith_iff_dist_le_mul.1 hK _ (hrB hz).2 _ (mem_of_mem_nhds ht)

omit [FiniteDimensional ℝ E] in
/-- *The frozen equation.* Let $`\Psi : \mathbb{C}^n \to E` turn the structure $`J(x_0)` at the
value {lean}`x₀ = u z₀` into multiplication by $`i`. Then $`\eta = \Psi^{-1} (u - x_0)` solves a
linear Cauchy–Riemann equation $`\partial_s \eta + i\,\partial_t \eta + C\eta = 0` near {lean}`z₀`
for a measurable, locally bounded coefficient $`C`, so it has a similarity factorization at
{lean}`z₀`. -/
private theorem hasSimilarityFactorizationAt_symm_sub {n : ℕ}
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t) (Ψ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E)
    (hΨ : J x₀ ∘L (Ψ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) =
      (Ψ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) ∘L (I • ContinuousLinearMap.id ℝ _))
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hz₀ : z₀ ∈ Ω) (hu₀ : u z₀ = x₀) :
    HasSimilarityFactorizationAt (fun z ↦ Ψ.symm (u z - x₀)) z₀ := by
  obtain ⟨K, r, hr, hBΩ, hJd⟩ := exists_ball_norm_sub_le hJ hΩ hu.continuousOn hz₀ hu₀
  have hDu : ContinuousOn (fderiv ℝ u) Ω := hu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  -- The error term of the frozen equation is bounded by `M ‖η‖`, with `M` a multiple of `‖∂ₛu‖`.
  refine hasSimilarityFactorizationAt_of_norm_le (η := fun z ↦ Ψ.symm (u z - x₀)) (M := fun w ↦
      ‖(Ψ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n))‖ * ‖J x₀‖ * K *
        ‖(Ψ : EuclideanSpace ℂ (Fin n) →L[ℝ] E)‖ * ‖fderiv ℝ u w 1‖) isOpen_ball
    ((Ψ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n)).contDiff.comp_contDiffOn
      ((hu.sub contDiffOn_const).mono hBΩ)) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (mem_ball_self hr)
  · -- `M` is continuous, hence locally bounded.
    have hz' : ContinuousAt (fun w ↦ ‖(Ψ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n))‖ * ‖J x₀‖ *
        K * ‖(Ψ : EuclideanSpace ℂ (Fin n) →L[ℝ] E)‖ * ‖fderiv ℝ u w 1‖) z :=
      continuousAt_const.mul (((hDu.clm_apply continuousOn_const).continuousAt
        (hΩ.mem_nhds (hBΩ hz))).norm)
    exact ⟨_, (hz'.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le⟩
  · have hDη : fderiv ℝ (fun z ↦ Ψ.symm (u z - x₀)) z =
        (Ψ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n)) ∘L fderiv ℝ u z :=
      ((Ψ.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n)).hasFDerivAt.comp z
        (((hu.differentiableOn one_ne_zero z (hBΩ hz)).differentiableAt
          (hΩ.mem_nhds (hBΩ hz))).hasFDerivAt.sub_const x₀)).fderiv
    rw [hDη, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, symm_apply_one_add_I_smul_symm_apply_I hΨ hJ₀
      (hCR z (hBΩ hz))]
    exact norm_symm_apply_le (hJd z hz) _

/-- A frame $`\Psi` turning $`J(x_0)` into $`i` makes $`\eta = \Psi^{-1} (u - x_0)` continuous on
{lean}`Ω`, with a similarity factorization at each of its zeros in {lean}`Ω`. -/
private theorem exists_hasSimilarityFactorizationAt
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) :
    ∃ (n : ℕ) (Ψ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E),
      ContinuousOn (fun z ↦ Ψ.symm (u z - x₀)) Ω ∧
      ∀ z ∈ Ω, Ψ.symm (u z - x₀) = 0 →
        HasSimilarityFactorizationAt (fun z ↦ Ψ.symm (u z - x₀)) z := by
  obtain ⟨n, Ψ, hΨ⟩ :=
    ContinuousLinearMap.exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul _ hJ₀
  refine ⟨n, Ψ, Ψ.symm.continuous.comp_continuousOn (hu.continuousOn.sub continuousOn_const),
    fun z hz h0 ↦ hasSimilarityFactorizationAt_symm_sub hJ Ψ hΨ hJ₀ hΩ hu hCR hz ?_⟩
  simpa [sub_eq_zero] using h0

omit [FiniteDimensional ℝ E] in
/-- $`\Psi^{-1} (y - x_0)` vanishes exactly when $`y = x_0`. -/
private theorem symm_sub_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ψ : V ≃L[ℝ] E) (y : E) :
    Ψ.symm (y - x₀) = 0 ↔ y = x₀ := by
  simp [sub_eq_zero]

/-- *Unique continuation for J-holomorphic curves.* A $`C^1` solution of the Cauchy–Riemann equation
$`\partial_t u = J(u)\,\partial_s u` on a connected open set {lean}`Ω`, for a field {lean}`J`
Lipschitz near {lean}`x₀` with $`J(x_0)^2 = -1`, that equals {lean}`x₀` near one point of {lean}`Ω`
equals {lean}`x₀` on {lean}`Ω`. -/
theorem eqOn_const_of_cauchyRiemann_of_eventually_eq
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 1 u Ω)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) (hz₀ : z₀ ∈ Ω)
    (h₀ : ∀ᶠ z in 𝓝 z₀, u z = x₀) : EqOn u (fun _ ↦ x₀) Ω := by
  obtain ⟨n, Ψ, hc, hfac⟩ := exists_hasSimilarityFactorizationAt hJ hJ₀ hΩ hu hCR
  intro z hz
  exact (symm_sub_eq_zero_iff Ψ _).1
    (eqOn_zero_of_hasSimilarityFactorizationAt_of_eventually_eq_zero hΩ hΩc hc hfac hz₀
      (h₀.mono fun w hw ↦ (symm_sub_eq_zero_iff Ψ _).2 hw) hz)

/-- *Unique continuation from infinite-order contact.* A $`C^1` solution of the Cauchy–Riemann
equation $`\partial_t u = J(u)\,\partial_s u` on a connected open set {lean}`Ω`, for a field
{lean}`J` Lipschitz near {lean}`x₀` with $`J(x_0)^2 = -1`, with $`u(z) - x_0 = O(\|z - z_0\|^n)` at
a point $`z_0 \in \Omega` for every $`n`, is constant equal to {lean}`x₀` on {lean}`Ω`. -/
theorem eqOn_const_of_cauchyRiemann_of_forall_isBigO
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 1 u Ω)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) (hz₀ : z₀ ∈ Ω)
    (h₀ : ∀ n : ℕ, (fun z ↦ u z - x₀) =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n) :
    EqOn u (fun _ ↦ x₀) Ω := by
  obtain ⟨n, Ψ, hc, hfac⟩ := exists_hasSimilarityFactorizationAt hJ hJ₀ hΩ hu hCR
  intro z hz
  exact (symm_sub_eq_zero_iff Ψ _).1 (eqOn_zero_of_hasSimilarityFactorizationAt_of_forall_isBigO
    hΩ hΩc hc hfac hz₀ (fun k ↦ (Ψ.symm.isBigO_comp _ _).trans (h₀ k)) hz)

/-- *Isolated point preimages of J-holomorphic curves.* A $`C^1` solution of the Cauchy–Riemann
equation $`\partial_t u = J(u)\,\partial_s u` on a connected open set {lean}`Ω`, for a field
{lean}`J` Lipschitz near {lean}`x₀` with $`J(x_0)^2 = -1`, that is not identically equal to
{lean}`x₀` on {lean}`Ω` takes the value {lean}`x₀` on a discrete subset of {lean}`Ω`. -/
theorem setOf_ne_mem_codiscreteWithin_of_cauchyRiemann
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 1 u Ω)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) (hne : ∃ z ∈ Ω, u z ≠ x₀) :
    {z | u z ≠ x₀} ∈ codiscreteWithin Ω := by
  obtain ⟨n, Ψ, hc, hfac⟩ := exists_hasSimilarityFactorizationAt hJ hJ₀ hΩ hu hCR
  have hset : {z | u z ≠ x₀} = {z | Ψ.symm (u z - x₀) ≠ 0} := by
    ext z
    simp only [mem_ofPred_eq, ne_eq, symm_sub_eq_zero_iff Ψ]
  obtain ⟨z, hz, hzne⟩ := hne
  rw [hset]
  exact setOf_ne_zero_mem_codiscreteWithin_of_hasSimilarityFactorizationAt hΩ hΩc hc hfac
    ⟨z, hz, mt (symm_sub_eq_zero_iff Ψ _).1 hzne⟩

/-- *Finite point preimages on compact sets.* A $`C^1` solution of the Cauchy–Riemann equation
$`\partial_t u = J(u)\,\partial_s u` on a connected open set {lean}`Ω`, for a field {lean}`J`
Lipschitz near {lean}`x₀` with $`J(x_0)^2 = -1`, that is not identically equal to {lean}`x₀` on
{lean}`Ω` takes the value {lean}`x₀` at finitely many points of each compact subset of {lean}`Ω`. -/
theorem finite_inter_preimage_singleton_of_cauchyRiemann
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 1 u Ω)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) (hne : ∃ z ∈ Ω, u z ≠ x₀)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) : (K ∩ u ⁻¹' {x₀}).Finite := by
  have h := hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono hKΩ
    (setOf_ne_mem_codiscreteWithin_of_cauchyRiemann hJ hJ₀ hΩ hΩc hu hCR hne))
  convert h using 1
  ext z
  simp

/-- *The order of a point preimage.* For a $`C^1` solution of the Cauchy–Riemann equation
$`\partial_t u = J(u)\,\partial_s u` on a connected open set {lean}`Ω`, for a field {lean}`J`
Lipschitz near {lean}`x₀` with $`J(x_0)^2 = -1`, that is not identically equal to {lean}`x₀` on
{lean}`Ω`, each point $`z_0 \in \Omega` with {lean}`u z₀ = x₀` has a positive order $`m`:
$`\|u(z) - x_0\| \asymp \|z - z_0\|^m` near {lean}`z₀`. -/
theorem exists_isTheta_pow_of_cauchyRiemann
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hu : ContDiffOn ℝ 1 u Ω)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) (hne : ∃ z ∈ Ω, u z ≠ x₀)
    (hz₀ : z₀ ∈ Ω) (hu₀ : u z₀ = x₀) :
    ∃ m : ℕ, 0 < m ∧ (fun z ↦ u z - x₀) =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ m := by
  obtain ⟨n, Ψ, hc, hfac⟩ := exists_hasSimilarityFactorizationAt hJ hJ₀ hΩ hu hCR
  exact exists_isTheta_pow_of_continuousLinearEquiv_of_hasSimilarityFactorizationAt Ψ.symm hΩ hΩc
    hc hfac (hne.imp fun _ ↦ .imp_right sub_ne_zero.2) hz₀ (sub_eq_zero.2 hu₀)

/-! ### Totally real boundary values -/

section TotallyRealBoundary

variable {L : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
/-- Off the real axis, the conjugate Wirtinger derivative of $`\eta = \Psi^{-1} (u - x_0)` is
$`\tfrac{1}{2}(\Psi^{-1}\partial_s u + i\,\Psi^{-1}\partial_t u)`. -/
private theorem conjWirtingerDeriv_symm_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ψ : V ≃L[ℝ] E) {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    conjWirtingerDeriv (fun w ↦ Ψ.symm (u w - x₀)) z 1 =
      (2 : ℂ)⁻¹ • (Ψ.symm (fderiv ℝ u z 1) + I • Ψ.symm (fderiv ℝ u z I)) := by
  have hD : fderiv ℝ (fun w ↦ Ψ.symm (u w - x₀)) z = (Ψ.symm : E →L[ℝ] V) ∘L fderiv ℝ u z :=
    ((Ψ.symm : E →L[ℝ] V).hasFDerivAt.comp z (hu.hasFDerivAt.sub_const x₀)).fderiv
  rw [conjWirtingerDeriv_apply, hD]
  simp

omit [FiniteDimensional ℝ E] in
/-- Off the real axis, the conjugate Wirtinger derivative of $`\eta = \Psi^{-1} (u - x_0)` is
bounded by $`\|\Psi^{-1}\| \|du\|`. -/
private theorem norm_conjWirtingerDeriv_symm_sub_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (Ψ : V ≃L[ℝ] E) {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    ‖conjWirtingerDeriv (fun w ↦ Ψ.symm (u w - x₀)) z 1‖ ≤
      ‖(Ψ.symm : E →L[ℝ] V)‖ * ‖fderiv ℝ u z‖ := by
  have hv (v : ℂ) (hv : ‖v‖ = 1) :
      ‖Ψ.symm (fderiv ℝ u z v)‖ ≤ ‖(Ψ.symm : E →L[ℝ] V)‖ * ‖fderiv ℝ u z‖ :=
    ((Ψ.symm : E →L[ℝ] V).le_opNorm _).trans
      (by gcongr; simpa [hv] using (fderiv ℝ u z).le_opNorm v)
  rw [conjWirtingerDeriv_symm_sub Ψ hu, norm_smul, norm_inv, Complex.norm_two]
  calc (2 : ℝ)⁻¹ * ‖Ψ.symm (fderiv ℝ u z 1) + I • Ψ.symm (fderiv ℝ u z I)‖
      ≤ (2 : ℝ)⁻¹ * (‖Ψ.symm (fderiv ℝ u z 1)‖ + ‖Ψ.symm (fderiv ℝ u z I)‖) := by
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_smul, Complex.norm_I, one_mul])
    _ ≤ _ := by linarith [hv 1 norm_one, hv I Complex.norm_I]

omit [FiniteDimensional ℝ E] in
/-- A map $`C^1` up to the real axis on $`\Omega \cap \{0 \le \operatorname{im}\}` is differentiable
off the axis. -/
private theorem differentiableAt_of_mem_inter_setOf_lt_im (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im})) {z : ℂ} (hz : z ∈ Ω ∩ {z | 0 < z.im}) :
    DifferentiableAt ℝ u z :=
  (hu.contDiffAt (mem_interior_iff_mem_nhds.1 ((interior_inter_setOf_im_nonneg hΩ).ge hz))
    ).differentiableAt_one

omit [FiniteDimensional ℝ E] in
/-- *Local bounds for the frozen coefficient.* Let $`\eta = \Psi^{-1} (u - x_0)` for a frame
{lean}`Ψ` turning $`J(x_0)` into $`i`, and $`G` its conjugate Wirtinger derivative. Near each point
of $`\Omega \cap \{0 \le \operatorname{im}\}` the quotient $`\|G\| / \|\eta\|` is bounded off the
real axis: near a zero of $`\eta` because {lean}`J` is Lipschitz near {lean}`x₀`, elsewhere because
$`\eta` stays away from zero. -/
private theorem exists_eventually_norm_conjWirtingerDeriv_div_le {n : ℕ}
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t) (Ψ : (Fin n → ℂ) ≃L[ℝ] E)
    (hΨ : J x₀ ∘L (Ψ : (Fin n → ℂ) →L[ℝ] E) =
      (Ψ : (Fin n → ℂ) →L[ℝ] E) ∘L (I • ContinuousLinearMap.id ℝ (Fin n → ℂ)))
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) {z₁ : ℂ}
    (hz₁ : z₁ ∈ Ω ∩ {z | 0 ≤ z.im}) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ w in 𝓝[Ω ∩ {z | 0 ≤ z.im}] z₁, w ∈ Ω ∩ {z | 0 < z.im} →
      ‖conjWirtingerDeriv (fun w ↦ Ψ.symm (u w - x₀)) w 1‖ / ‖Ψ.symm (u w - x₀)‖ ≤ M := by
  obtain ⟨B, hB0, hB⟩ := hu.exists_eventually_norm_fderiv_le
    hΩ.uniqueDiffOn_inter_setOf_im_nonneg le_rfl hz₁
  by_cases h₀ : u z₁ = x₀
  · -- near a zero of `η`: the frozen error term is a multiple of `‖∂ₛu‖ ‖η‖`
    obtain ⟨K, t, ht, hK⟩ := hJ
    have hut : ∀ᶠ w in 𝓝[Ω ∩ {z | 0 ≤ z.im}] z₁, u w ∈ t :=
      hu.continuousOn.continuousWithinAt hz₁ (h₀ ▸ ht)
    refine ⟨(2 : ℝ)⁻¹ * (‖(Ψ.symm : E →L[ℝ] (Fin n → ℂ))‖ * ‖J x₀‖ * K *
      ‖(Ψ : (Fin n → ℂ) →L[ℝ] E)‖ * B), by positivity, ?_⟩
    filter_upwards [hB, hut] with w hwB hwt hw
    obtain ⟨hwd, hwB⟩ := hwB ((interior_inter_setOf_im_nonneg hΩ).ge hw)
    have hJw : ‖J (u w) - J x₀‖ ≤ K * ‖u w - x₀‖ := by
      simpa only [dist_eq_norm] using
        lipschitzOnWith_iff_dist_le_mul.1 hK _ hwt _ (mem_of_mem_nhds ht)
    refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
    rw [conjWirtingerDeriv_symm_sub Ψ hwd,
      symm_apply_one_add_I_smul_symm_apply_I hΨ hJ₀ (hCR w hw.1 hw.2), norm_smul, norm_inv,
      Complex.norm_two]
    calc (2 : ℝ)⁻¹ * ‖Ψ.symm (J x₀ ((J (u w) - J x₀) (fderiv ℝ u w 1)))‖
        ≤ (2 : ℝ)⁻¹ * (‖(Ψ.symm : E →L[ℝ] (Fin n → ℂ))‖ * ‖J x₀‖ * K *
          ‖(Ψ : (Fin n → ℂ) →L[ℝ] E)‖ * ‖fderiv ℝ u w 1‖ * ‖Ψ.symm (u w - x₀)‖) := by
          gcongr
          exact norm_symm_apply_le hJw _
      _ ≤ (2 : ℝ)⁻¹ * (‖(Ψ.symm : E →L[ℝ] (Fin n → ℂ))‖ * ‖J x₀‖ * K *
          ‖(Ψ : (Fin n → ℂ) →L[ℝ] E)‖ * B * ‖Ψ.symm (u w - x₀)‖) := by
          gcongr
          exact ((fderiv ℝ u w).le_opNorm 1).trans (by simpa using hwB)
      _ = _ := by ring
  · -- away from the zeros of `η`: `‖η‖` stays above half its value at `z₁`
    have hη₁ : 0 < ‖Ψ.symm (u z₁ - x₀)‖ := norm_pos_iff.2 (by simpa [sub_eq_zero] using h₀)
    have hη : ∀ᶠ w in 𝓝[Ω ∩ {z | 0 ≤ z.im}] z₁,
        ‖Ψ.symm (u z₁ - x₀)‖ / 2 < ‖Ψ.symm (u w - x₀)‖ :=
      ((Ψ.symm.continuous.comp_continuousOn (hu.continuousOn.sub continuousOn_const)).norm
        z₁ hz₁).eventually (lt_mem_nhds (half_lt_self hη₁))
    refine ⟨‖(Ψ.symm : E →L[ℝ] (Fin n → ℂ))‖ * B / (‖Ψ.symm (u z₁ - x₀)‖ / 2), by positivity,
      ?_⟩
    filter_upwards [hB, hη] with w hwB hwη hw
    obtain ⟨hwd, hwB⟩ := hwB ((interior_inter_setOf_im_nonneg hΩ).ge hw)
    exact div_le_div₀ (by positivity)
      ((norm_conjWirtingerDeriv_symm_sub_le Ψ hwd).trans (by gcongr)) (by positivity) hwη.le

/-- *The frozen equation up to a totally real boundary.* Let {lean}`u` be $`C^1` up to the real axis
on $`\Omega \cap \{0 \le \operatorname{im}\}`, solving $`\partial_t u = J(u)\,\partial_s u` off the
axis, with boundary values in $`x_0 + L` for a subspace {lean}`L` that is maximal totally real for
$`J(x_0)`. In a frame $`\Psi : \mathbb{C}^n \to E` turning $`J(x_0)` into $`i` and $`\mathbb{R}^n`
into {lean}`L`, the map $`\eta = \Psi^{-1} (u - x_0)` is continuous up to the axis, real on it, and
its conjugate Wirtinger derivative $`G` satisfies $`\|G\| \le g \|\eta\|` almost everywhere on
$`\Omega \cap \{0 \le \operatorname{im}\}` for a function $`g` locally bounded up to the axis. -/
private theorem exists_frame_realBoundary (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E)
    (hL : IsMaximalTotallyReal (J x₀ : E →ₗ[ℝ] E) L) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → u x - x₀ ∈ L) :
    ∃ (n : ℕ) (Ψ : (Fin n → ℂ) ≃L[ℝ] E) (g : ℂ → ℝ),
      ContinuousOn (fun z ↦ Ψ.symm (u z - x₀)) (Ω ∩ {z | 0 ≤ z.im}) ∧
      (∀ x : ℝ, (x : ℂ) ∈ Ω → star (Ψ.symm (u x - x₀)) = Ψ.symm (u x - x₀)) ∧
      MemLpLoc 3 (Ω ∩ {z | 0 ≤ z.im}) g ∧
      HasWeakConjWirtingerDerivRealBoundaryOn ⟨Ω, hΩ⟩ (fun z ↦ Ψ.symm (u z - x₀))
        (fun z ↦ conjWirtingerDeriv (fun w ↦ Ψ.symm (u w - x₀)) z 1) ∧
      ∀ᵐ z ∂volume.restrict (Ω ∩ {z | 0 ≤ z.im}),
        ‖conjWirtingerDeriv (fun w ↦ Ψ.symm (u w - x₀)) z 1‖ ≤ g z * ‖Ψ.symm (u z - x₀)‖ := by
  obtain ⟨n, Ψ, hΨ, hmem⟩ := hL.exists_continuousLinearEquiv_pi_comp_eq_comp_I_smul_and_mem_iff hJ₀
  set S := Ω ∩ {z | 0 ≤ z.im}
  set S' := Ω ∩ {z | 0 < z.im}
  set η : ℂ → Fin n → ℂ := fun z ↦ Ψ.symm (u z - x₀) with hη_def
  set G : ℂ → Fin n → ℂ := fun z ↦ conjWirtingerDeriv η z 1 with hG_def
  have hS' : IsOpen S' := hΩ.inter (isOpen_lt continuous_const continuous_im)
  have hS'S : S' ⊆ S := fun w hw ↦ ⟨hw.1, hw.2.out.le⟩
  have hSm : MeasurableSet S := hΩ.measurableSet.inter (measurableSet_le measurable_const
    Complex.measurable_im)
  have hηC : ContDiffOn ℝ 1 η S :=
    (Ψ.symm : E →L[ℝ] (Fin n → ℂ)).contDiff.comp_contDiffOn (hu.sub contDiffOn_const)
  have hreal (x : ℝ) (hx : (x : ℂ) ∈ Ω) : star (η x) = η x :=
    (hmem (η x)).1 (by simpa [hη_def] using hbd x hx)
  -- off the axis, `G` is continuous, and vanishes where `η` does
  have hGeq {z : ℂ} (hz : z ∈ S') : G z = (2 : ℂ)⁻¹ • Ψ.symm (J x₀ ((J (u z) - J x₀)
      (fderiv ℝ u z 1))) := by
    rw [hG_def, hη_def]
    beta_reduce
    rw [conjWirtingerDeriv_symm_sub Ψ (differentiableAt_of_mem_inter_setOf_lt_im hΩ hu hz),
      symm_apply_one_add_I_smul_symm_apply_I hΨ hJ₀ (hCR z hz.1 hz.2)]
  have hGc : ContinuousOn G S' := by
    have hDc := (hu.mono hS'S).continuousOn_fderiv_of_isOpen hS' le_rfl
    refine ContinuousOn.congr (f := fun z ↦ (2 : ℂ)⁻¹ • ((Ψ.symm : E →L[ℝ] (Fin n → ℂ))
      (fderiv ℝ u z 1) + I • (Ψ.symm : E →L[ℝ] (Fin n → ℂ)) (fderiv ℝ u z I)))
      (by fun_prop) fun z hz ↦ ?_
    rw [hG_def, hη_def]
    exact conjWirtingerDeriv_symm_sub Ψ (differentiableAt_of_mem_inter_setOf_lt_im hΩ hu hz)
  set g : ℂ → ℝ := S'.indicator fun z ↦ ‖G z‖ / ‖η z‖ with hg_def
  refine ⟨n, Ψ, g, hηC.continuousOn, hreal, memLpLoc_indicator_of_forall_eventually_norm_le
      hS'.measurableSet hS'S
      (((hGc.aestronglyMeasurable hS'.measurableSet).norm.aemeasurable.div ((hηC.continuousOn.mono
        hS'S).aestronglyMeasurable hS'.measurableSet).norm.aemeasurable).aestronglyMeasurable)
      fun z₁ hz₁ ↦ (exists_eventually_norm_conjWirtingerDeriv_div_le hJ Ψ hΨ hJ₀ hΩ hu hCR
        hz₁).imp fun _ hM ↦ hM.2.mono fun _ hw hwS' ↦
          (Real.norm_of_nonneg (by positivity)).trans_le (hw hwS'),
    hasWeakConjWirtingerDerivRealBoundaryOn_of_contDiffOn (Ω := ⟨Ω, hΩ⟩) hηC
      (fun _ _ _ ↦ rfl) hreal, ?_⟩
  · -- off the axis, a null set, `‖G‖ = (‖G‖ / ‖η‖) ‖η‖`, both sides vanishing where `η` does
    filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae Complex.ae_im_ne_zero] with z hz hz0
    have hzS' : z ∈ S' := ⟨hz.1, lt_of_le_of_ne hz.2 (Ne.symm hz0)⟩
    rw [hg_def, indicator_of_mem hzS']
    by_cases hη0 : η z = 0
    · have hu0 : u z = x₀ := by simpa [hη_def, sub_eq_zero] using hη0
      have hG0 : G z = 0 := by
        rw [hGeq hzS', hu0, sub_self]
        simp
      rw [hG0, norm_zero, zero_div, zero_mul]
      exact (norm_eq_zero.2 hG0).le
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hη0)]

omit [FiniteDimensional ℝ E] in
/-- *A conjugation-invariant domain with the same upper part.* The equation and the boundary
condition pass from {lean}`Ω` to the conjugation-invariant open set $`\Omega'` with the same closed
upper part given by {name}`TauCeti.exists_isOpen_mapsTo_conj_inter_setOf_im_nonneg_eq`. -/
private theorem exists_mapsTo_conj_realBoundary (hΩ : IsOpen Ω)
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → u x - x₀ ∈ L) :
    ∃ Ω' : Set ℂ, IsOpen Ω' ∧ MapsTo (starRingEnd ℂ) Ω' Ω' ∧
      Ω' ∩ {z | 0 ≤ z.im} = Ω ∩ {z | 0 ≤ z.im} ∧
      (∀ z ∈ Ω', 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) ∧
      ∀ x : ℝ, (x : ℂ) ∈ Ω' → u x - x₀ ∈ L := by
  obtain ⟨Ω', hΩ', hΩs, heq⟩ := exists_isOpen_mapsTo_conj_inter_setOf_im_nonneg_eq hΩ
  have hsub {z : ℂ} (hz : z ∈ Ω') (h : 0 ≤ z.im) : z ∈ Ω :=
    (heq.subset (show z ∈ Ω' ∩ {z | 0 ≤ z.im} from ⟨hz, h⟩)).1
  exact ⟨Ω', hΩ', hΩs, heq, fun z hz h ↦ hCR z (hsub hz h.le) h,
    fun x hx ↦ hbd x (hsub hx (by simp))⟩

/-- *Unique continuation up to a totally real boundary.* Let {lean}`Ω` be an open set with
$`\Omega \cap \{0 \le \operatorname{im}\}` connected, and {lean}`u` a map of class $`C^1` up to the
real axis on $`\Omega \cap \{0 \le \operatorname{im}\}` solving the Cauchy–Riemann equation
$`\partial_t u = J(u)\,\partial_s u` off the axis, for a field {lean}`J` Lipschitz near {lean}`x₀`
with $`J(x_0)^2 = -1`, with boundary values $`u x \in x_0 + L` on $`\Omega \cap \mathbb{R}` for a
subspace {lean}`L` maximal totally real for $`J(x_0)`. If {lean}`u` equals {lean}`x₀` on a nonempty
open subset of $`\Omega \cap \{0 \le \operatorname{im}\}`, it equals {lean}`x₀` on
$`\Omega \cap \{0 \le \operatorname{im}\}`. -/
theorem eqOn_const_of_cauchyRiemann_of_isMaximalTotallyReal_of_eqOn
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E)
    (hL : IsMaximalTotallyReal (J x₀ : E →ₗ[ℝ] E) L) (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → u x - x₀ ∈ L) {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUΩ : U ⊆ Ω ∩ {z | 0 ≤ z.im}) (h₀ : EqOn u (fun _ ↦ x₀) U) :
    EqOn u (fun _ ↦ x₀) (Ω ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨Ω', hΩ', hΩs, heq, hCR', hbd'⟩ := exists_mapsTo_conj_realBoundary hΩ hCR hbd
  rw [← heq] at hΩc hu hUΩ ⊢
  obtain ⟨n, Ψ, g, hc, hr, hg, hw, hle⟩ := exists_frame_realBoundary hJ hJ₀ hL hΩ' hu hCR' hbd'
  intro z hz
  exact (symm_sub_eq_zero_iff Ψ _).1
    (eqOn_zero_of_hasWeakConjWirtingerDerivRealBoundaryOn_of_norm_le_of_eqOn_zero (Ω := ⟨Ω', hΩ'⟩)
      (by norm_num) hΩs hΩc hg hc hr hw hle hU hUne hUΩ
      (fun w hw ↦ (symm_sub_eq_zero_iff Ψ _).2 (h₀ hw)) hz)

/-- *Unique continuation from infinite-order contact, up to a totally real boundary.* Let {lean}`Ω`
be an open set with $`\Omega \cap \{0 \le \operatorname{im}\}` connected, and {lean}`u` a map of
class $`C^1` up to the real axis on $`\Omega \cap \{0 \le \operatorname{im}\}` solving the
Cauchy–Riemann equation $`\partial_t u = J(u)\,\partial_s u` off the axis, for a field {lean}`J`
Lipschitz near {lean}`x₀` with $`J(x_0)^2 = -1`, with boundary values $`u x \in x_0 + L` on
$`\Omega \cap \mathbb{R}` for a subspace {lean}`L` maximal totally real for $`J(x_0)`. If
$`u(z) - x_0 = O(\|z - z_0\|^n)` within $`\{0 \le \operatorname{im}\}` for every $`n`, at a point
$`z_0 \in \Omega \cap \{0 \le \operatorname{im}\}` possibly on the axis, then {lean}`u` equals
{lean}`x₀` on $`\Omega \cap \{0 \le \operatorname{im}\}`. -/
theorem eqOn_const_of_cauchyRiemann_of_isMaximalTotallyReal_of_forall_isBigO
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E)
    (hL : IsMaximalTotallyReal (J x₀ : E →ₗ[ℝ] E) L) (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → u x - x₀ ∈ L) (hz₀ : z₀ ∈ Ω ∩ {z | 0 ≤ z.im})
    (h₀ : ∀ n : ℕ, (fun z ↦ u z - x₀) =O[𝓝[{z | 0 ≤ z.im}] z₀] fun z ↦ (z - z₀) ^ n) :
    EqOn u (fun _ ↦ x₀) (Ω ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨Ω', hΩ', hΩs, heq, hCR', hbd'⟩ := exists_mapsTo_conj_realBoundary hΩ hCR hbd
  rw [← heq] at hΩc hu hz₀ ⊢
  obtain ⟨n, Ψ, g, hc, hr, hg, hw, hle⟩ := exists_frame_realBoundary hJ hJ₀ hL hΩ' hu hCR' hbd'
  intro z hz
  exact (symm_sub_eq_zero_iff Ψ _).1
    (eqOn_zero_of_hasWeakConjWirtingerDerivRealBoundaryOn_of_norm_le_of_forall_isBigO
      (Ω := ⟨Ω', hΩ'⟩) (by norm_num) hΩs hΩc hg hc hr hw hle hz₀
      (fun k ↦ (Ψ.symm.isBigO_comp _ _).trans (h₀ k)) hz)

/-- *Isolated boundary point preimages.* Let {lean}`Ω` be an open set with
$`\Omega \cap \{0 \le \operatorname{im}\}` connected, and {lean}`u` a map of class $`C^1` up to the
real axis on $`\Omega \cap \{0 \le \operatorname{im}\}` solving the Cauchy–Riemann equation
$`\partial_t u = J(u)\,\partial_s u` off the axis, for a field {lean}`J` Lipschitz near {lean}`x₀`
with $`J(x_0)^2 = -1`, with boundary values $`u x \in x_0 + L` on $`\Omega \cap \mathbb{R}` for a
subspace {lean}`L` maximal totally real for $`J(x_0)`. If {lean}`u` is not identically {lean}`x₀` on
$`\Omega \cap \{0 \le \operatorname{im}\}`, it takes the value {lean}`x₀` on a discrete subset of
$`\Omega \cap \{0 \le \operatorname{im}\}`, also near the real axis. -/
theorem setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_of_isMaximalTotallyReal
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E)
    (hL : IsMaximalTotallyReal (J x₀ : E →ₗ[ℝ] E) L) (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → u x - x₀ ∈ L) (hne : ∃ z ∈ Ω ∩ {z | 0 ≤ z.im}, u z ≠ x₀) :
    {z | u z ≠ x₀} ∈ codiscreteWithin (Ω ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨Ω', hΩ', hΩs, heq, hCR', hbd'⟩ := exists_mapsTo_conj_realBoundary hΩ hCR hbd
  rw [← heq] at hΩc hu hne ⊢
  obtain ⟨n, Ψ, g, hc, hr, hg, hw, hle⟩ := exists_frame_realBoundary hJ hJ₀ hL hΩ' hu hCR' hbd'
  have hset : {z | u z ≠ x₀} = {z | Ψ.symm (u z - x₀) ≠ 0} := by
    ext z
    simp only [mem_ofPred_eq, ne_eq, symm_sub_eq_zero_iff Ψ]
  obtain ⟨z, hz, hzne⟩ := hne
  rw [hset]
  exact setOf_ne_zero_mem_codiscreteWithin_of_hasWeakConjWirtingerDerivRealBoundaryOn_of_norm_le
    (Ω := ⟨Ω', hΩ'⟩) (by norm_num) hΩs hΩc hg hc hr hw hle
    ⟨z, hz, mt (symm_sub_eq_zero_iff Ψ _).1 hzne⟩

/-- *Finite boundary point preimages on compact sets.* Let {lean}`Ω` be an open set with
$`\Omega \cap \{0 \le \operatorname{im}\}` connected, and {lean}`u` a map of class $`C^1` up to the
real axis on $`\Omega \cap \{0 \le \operatorname{im}\}` solving the Cauchy–Riemann equation
$`\partial_t u = J(u)\,\partial_s u` off the axis, for a field {lean}`J` Lipschitz near {lean}`x₀`
with $`J(x_0)^2 = -1`, with boundary values $`u x \in x_0 + L` on $`\Omega \cap \mathbb{R}` for a
subspace {lean}`L` maximal totally real for $`J(x_0)`. If {lean}`u` is not identically {lean}`x₀` on
$`\Omega \cap \{0 \le \operatorname{im}\}`, it takes the value {lean}`x₀` at finitely many points of
each compact subset of $`\Omega \cap \{0 \le \operatorname{im}\}`, which may meet the real axis. -/
theorem finite_inter_preimage_singleton_of_cauchyRiemann_of_isMaximalTotallyReal
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E)
    (hL : IsMaximalTotallyReal (J x₀ : E →ₗ[ℝ] E) L) (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → u x - x₀ ∈ L) (hne : ∃ z ∈ Ω ∩ {z | 0 ≤ z.im}, u z ≠ x₀)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω ∩ {z | 0 ≤ z.im}) :
    (K ∩ u ⁻¹' {x₀}).Finite := by
  have h := hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono hKΩ
    (setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_of_isMaximalTotallyReal hJ hJ₀ hL hΩ hΩc hu
      hCR hbd hne))
  convert h using 1
  ext z
  simp

/-- *The order of a boundary point preimage.* Let {lean}`Ω` be an open set with
$`\Omega \cap \{0 \le \operatorname{im}\}` connected, and {lean}`u` a map of class $`C^1` up to the
real axis on $`\Omega \cap \{0 \le \operatorname{im}\}` solving the Cauchy–Riemann equation
$`\partial_t u = J(u)\,\partial_s u` off the axis, for a field {lean}`J` Lipschitz near {lean}`x₀`
with $`J(x_0)^2 = -1`, with boundary values $`u x \in x_0 + L` on $`\Omega \cap \mathbb{R}` for a
subspace {lean}`L` maximal totally real for $`J(x_0)`, and not identically {lean}`x₀` on
$`\Omega \cap \{0 \le \operatorname{im}\}`. Each point
$`z_0 \in \Omega \cap \{0 \le \operatorname{im}\}` with {lean}`u z₀ = x₀`, possibly on the axis, has
a positive order $`m`: $`\|u(z) - x_0\| \asymp \|z - z_0\|^m` for $`z` near {lean}`z₀` in
$`\{0 \le \operatorname{im}\}`. -/
theorem exists_isTheta_pow_of_cauchyRiemann_of_isMaximalTotallyReal
    (hJ : ∃ K, ∃ t ∈ 𝓝 x₀, LipschitzOnWith K J t)
    (hJ₀ : J x₀ ∘L J x₀ = -ContinuousLinearMap.id ℝ E)
    (hL : IsMaximalTotallyReal (J x₀ : E →ₗ[ℝ] E) L) (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → u x - x₀ ∈ L) (hne : ∃ z ∈ Ω ∩ {z | 0 ≤ z.im}, u z ≠ x₀)
    (hz₀ : z₀ ∈ Ω ∩ {z | 0 ≤ z.im}) (hu₀ : u z₀ = x₀) :
    ∃ m : ℕ, 0 < m ∧
      (fun z ↦ u z - x₀) =Θ[𝓝[{z | 0 ≤ z.im}] z₀] fun z ↦ (z - z₀) ^ m := by
  obtain ⟨Ω', hΩ', hΩs, heq, hCR', hbd'⟩ := exists_mapsTo_conj_realBoundary hΩ hCR hbd
  rw [← heq] at hΩc hu hne hz₀
  obtain ⟨n, Ψ, g, hc, hr, hg, hw, hle⟩ := exists_frame_realBoundary hJ hJ₀ hL hΩ' hu hCR' hbd'
  obtain ⟨m, hm, hθ, -⟩ :=
    exists_analyticOrderAt_eq_of_hasWeakConjWirtingerDerivRealBoundaryOn_of_norm_le
      (Ω := ⟨Ω', hΩ'⟩) (by norm_num) hΩs hΩc hg hc hr hw hle
      (hne.imp fun _ ↦ .imp_right fun h ↦ mt (symm_sub_eq_zero_iff Ψ _).1 h) hz₀
      ((symm_sub_eq_zero_iff Ψ _).2 hu₀)
  exact ⟨m, hm, ⟨by simpa using (Ψ.isBigO_comp _ _).trans hθ.1,
    by simpa using hθ.2.trans (Ψ.isBigO_comp_rev _ _)⟩⟩

end TotallyRealBoundary

/-! ### Boundary values fixed by a reflection -/

section Reflection

variable {A : ℂ → E →L[ℝ] E} {R : E ≃L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- A solution of $`\partial_t u = A\,\partial_s u` with $`A^2 = -1` solves
$`\partial_s u + A\,\partial_t u = 0`, the linear Cauchy–Riemann equation with structure {lean}`A`
and no zeroth-order term. -/
private theorem fderiv_apply_one_add_apply_fderiv_apply_I_eq_zero {z : ℂ}
    (hAA : A z ∘L A z = -ContinuousLinearMap.id ℝ E)
    (hCR : fderiv ℝ u z I = A z (fderiv ℝ u z 1)) :
    fderiv ℝ u z 1 + A z (fderiv ℝ u z I) = 0 := by
  rw [hCR, ← ContinuousLinearMap.comp_apply, hAA]
  simp

/-- The boundary case of
{forward}`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg` for a value
{lean}`x₀` fixed by {lean}`R`: then $`u - x_0` satisfies the boundary condition, and is a solution
of the linear equation $`\partial_s \xi + A\,\partial_t \xi = 0` to which the similarity principle
up to a totally real boundary applies. -/
private theorem setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg_of_apply_eq
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hA : ContDiffOn ℝ 1 A (Ω ∩ {z | 0 ≤ z.im}))
    (hAA : ∀ z ∈ Ω ∩ {z | 0 ≤ z.im}, A z ∘L A z = -ContinuousLinearMap.id ℝ E)
    (hAR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (A x v) = -A x (R v))
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = A z (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (u x) = u x) (hx₀ : R x₀ = x₀)
    (hne : ∃ z ∈ Ω ∩ {z | 0 ≤ z.im}, u z ≠ x₀) :
    {z | u z ≠ x₀} ∈ codiscreteWithin (Ω ∩ {z | 0 ≤ z.im}) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- pass to a conjugation-invariant open set with the same closed upper part
  obtain ⟨Ω', hΩ', hΩs, heq⟩ := exists_isOpen_mapsTo_conj_inter_setOf_im_nonneg_eq hΩ
  have hsub {z : ℂ} (hz : z ∈ Ω') (h : 0 ≤ z.im) : z ∈ Ω := (heq.subset ⟨hz, h⟩).1
  rw [← heq] at hΩc hA hAA hu hne ⊢
  -- `ξ = u - x₀` is a weak solution of `∂ₛξ + A ∂ₜξ = 0` up to the axis
  have hξ : IsWeakLinearCauchyRiemannOn 3 (Ω' ∩ {z | 0 ≤ z.im}) A 0 (fun z ↦ u z - x₀) :=
    isWeakCauchyRiemannOn_inter_setOf_im_nonneg_of_contDiffOn (Ω := ⟨Ω', hΩ'⟩)
      (J := fun z _ ↦ A z) (hu.sub contDiffOn_const) fun z hz ↦ by
        obtain ⟨hz, hz'⟩ := TopologicalSpace.Opens.mem_upperHalf.1 hz
        simpa [fderiv_sub_const] using fderiv_apply_one_add_apply_fderiv_apply_I_eq_zero
          (hAA z ⟨hz, hz'.le⟩) (hCR z (hsub hz hz'.le) hz')
  refine Filter.mem_of_superset
    (setOf_ne_zero_mem_codiscreteWithin_of_isWeakLinearCauchyRiemannOn_inter_im_nonneg
      (Ω := ⟨Ω', hΩ'⟩) (by norm_num) hΩs hΩc (hA.memWkpLoc_inter_setOf_im_nonneg hΩ')
      hA.continuousOn hAA (fun x hx ↦ hAR x (hsub hx (by simp))) continuousOn_const.memLpLoc hξ
      (fun x hx ↦ by simp [hbd x (hsub hx (by simp)), hx₀])
      (hne.imp fun _ ↦ .imp_right sub_ne_zero.2)) fun z hz ↦ sub_ne_zero.1 hz

/-- The interior case of
{forward}`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg` for a value
{lean}`x₀` not fixed by {lean}`R`: then {lean}`u` does not take the value {lean}`x₀` on the axis,
and the interior similarity principle applies to $`u - x_0` on the connected component of
$`\Omega \cap \{0 < \operatorname{im}\}` containing a given point of $`u^{-1}(x_0)`. That component
is relatively closed in $`\Omega \cap \{0 \le \operatorname{im}\}` wherever $`u = x_0` on it, so
$`u - x_0` does not vanish identically on it. -/
private theorem setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg_of_apply_ne
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hA : ContDiffOn ℝ 1 A (Ω ∩ {z | 0 ≤ z.im}))
    (hAA : ∀ z ∈ Ω ∩ {z | 0 ≤ z.im}, A z ∘L A z = -ContinuousLinearMap.id ℝ E)
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = A z (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (u x) = u x) (hx₀ : R x₀ ≠ x₀)
    (hne : ∃ z ∈ Ω ∩ {z | 0 ≤ z.im}, u z ≠ x₀) :
    {z | u z ≠ x₀} ∈ codiscreteWithin (Ω ∩ {z | 0 ≤ z.im}) := by
  have hOo : IsOpen (Ω ∩ {z | 0 < z.im}) := hΩ.inter (isOpen_lt continuous_const continuous_im)
  have hOS : Ω ∩ {z | 0 < z.im} ⊆ Ω ∩ {z | 0 ≤ z.im} := fun w hw ↦ ⟨hw.1, hw.2.out.le⟩
  -- `u` does not take the value `x₀` on the axis
  have hax {z : ℂ} (hz : z ∈ Ω ∩ {z | 0 ≤ z.im}) (hz₀ : u z = x₀) :
      z ∈ Ω ∩ {z | 0 < z.im} := by
    have him : 0 ≤ z.im := hz.2
    refine ⟨hz.1, (him.lt_of_ne fun h ↦ hx₀ ?_ : 0 < z.im)⟩
    have hre : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [← h])
    simpa [hre, hz₀] using hbd z.re (hre ▸ hz.1)
  refine eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.2 fun z hz ↦ ?_
  by_cases hz₀ : u z = x₀
  swap
  · -- near a point where `u ≠ x₀`, by continuity
    filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1
      (Filter.Tendsto.eventually_ne (hu.continuousOn z hz) hz₀))] with w hw using hw
  -- otherwise `z` lies off the axis, in a component `C` of `Ω ∩ {0 < im}`
  have hzO := hax hz hz₀
  have hCo : IsOpen (connectedComponentIn (Ω ∩ {z | 0 < z.im}) z) := hOo.connectedComponentIn
  have hCS : connectedComponentIn (Ω ∩ {z | 0 < z.im}) z ⊆ Ω ∩ {z | 0 ≤ z.im} :=
    (connectedComponentIn_subset _ _).trans hOS
  have hzC : z ∈ connectedComponentIn (Ω ∩ {z | 0 < z.im}) z := mem_connectedComponentIn hzO
  -- `u - x₀` does not vanish identically on `C`
  have hneC : ∃ w ∈ connectedComponentIn (Ω ∩ {z | 0 < z.im}) z, u w - x₀ ≠ 0 := by
    by_contra! hC
    obtain ⟨w, hw, hwx⟩ := hne
    refine hwx (sub_eq_zero.1 (hC w ?_))
    -- otherwise `C` contains its limit points in `Ω ∩ {0 ≤ im}`, so it is all of it
    refine hΩc.subset_of_closure_inter_subset hCo ⟨z, hz, hzC⟩ ?_ hw
    rintro y ⟨hyc, hyS⟩
    have hy : u y = x₀ := by
      have hsub : u '' connectedComponentIn (Ω ∩ {z | 0 < z.im}) z ⊆ {x₀} := by
        rintro _ ⟨v, hv, rfl⟩
        exact sub_eq_zero.1 (hC v hv)
      simpa using closure_mono hsub (((hu.continuousOn y hyS).mono hCS).mem_closure_image hyc)
    have hyO := hax hyS hy
    obtain ⟨v, hv, hvC⟩ := mem_closure_iff_nhds.1 hyc _
      (connectedComponentIn_mem_nhds (hOo.mem_nhds hyO))
    rw [connectedComponentIn_eq hvC, ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hyO
  -- so the zeros of `u - x₀` are isolated in `C`, a neighbourhood of `z`
  have h := setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn_of_complexStructure (C := 0) hCo
    isPreconnected_connectedComponentIn (hA.mono hCS) (fun w hw ↦ hAA w (hCS hw))
    ((hu.sub contDiffOn_const).mono hCS) aestronglyMeasurable_zero
    (fun _ _ ↦ ⟨0, by simp⟩) (fun w hw ↦ by
      have hwO := connectedComponentIn_subset _ _ hw
      simpa [fderiv_sub_const] using fderiv_apply_one_add_apply_fderiv_apply_I_eq_zero
        (hAA w (hOS hwO)) (hCR w hwO.1 hwO.2)) hneC
  filter_upwards [TauCeti.inter_mem_nhdsNE_of_mem_codiscreteWithin (hCo.mem_nhds hzC) h]
    with w hw using fun _ ↦ sub_ne_zero.1 hw.2

/-- *Isolated point preimages, with boundary values fixed by a reflection.* Let {lean}`R` be a
real-linear automorphism of a finite-dimensional real normed space {lean}`E`, such as complex
conjugation on $`\mathbb{C}^n`. Let {lean}`Ω` be open with
$`\Omega \cap \{0 \le \operatorname{im}\}` preconnected, and {lean}`u` a map of class $`C^1` up to
the real axis on $`\Omega \cap \{0 \le \operatorname{im}\}`, solving
$`\partial_t u = A\,\partial_s u` off the axis, for a field {lean}`A` of class $`C^1` up to the axis
with $`A(z)^2 = -1`. Assume that {lean}`R` fixes the boundary values $`u(s)` and anticommutes with
$`A(s)` on $`\Omega \cap \mathbb{R}`. If {lean}`u` is not identically equal to {lean}`x₀` on
$`\Omega \cap \{0 \le \operatorname{im}\}`, it takes the value {lean}`x₀` on a discrete subset of
$`\Omega \cap \{0 \le \operatorname{im}\}`, also near the real axis. The value {lean}`x₀` is
arbitrary: it need not be a boundary value of {lean}`u`, nor fixed by {lean}`R`.
-/
theorem setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hA : ContDiffOn ℝ 1 A (Ω ∩ {z | 0 ≤ z.im}))
    (hAA : ∀ z ∈ Ω ∩ {z | 0 ≤ z.im}, A z ∘L A z = -ContinuousLinearMap.id ℝ E)
    (hAR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (A x v) = -A x (R v))
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = A z (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (u x) = u x) (hne : ∃ z ∈ Ω ∩ {z | 0 ≤ z.im}, u z ≠ x₀) :
    {z | u z ≠ x₀} ∈ codiscreteWithin (Ω ∩ {z | 0 ≤ z.im}) := by
  by_cases hx₀ : R x₀ = x₀
  · exact setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg_of_apply_eq hΩ hΩc hA
      hAA hAR hu hCR hbd hx₀ hne
  · exact setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg_of_apply_ne hΩ hΩc hA
      hAA hu hCR hbd hx₀ hne

/-- *Finite point preimages on compact sets, with boundary values fixed by a reflection.* Let
{lean}`Ω`, {lean}`u`, {lean}`A` and {lean}`R` be as in
{name}`TauCeti.setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg`, with {lean}`u` not
identically equal to {lean}`x₀` on $`\Omega \cap \{0 \le \operatorname{im}\}`. Then {lean}`u` takes
the value {lean}`x₀` at finitely many points of each compact subset of
$`\Omega \cap \{0 \le \operatorname{im}\}`, which may meet the real axis. -/
theorem finite_inter_preimage_singleton_of_cauchyRiemann_inter_im_nonneg
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected (Ω ∩ {z | 0 ≤ z.im}))
    (hA : ContDiffOn ℝ 1 A (Ω ∩ {z | 0 ≤ z.im}))
    (hAA : ∀ z ∈ Ω ∩ {z | 0 ≤ z.im}, A z ∘L A z = -ContinuousLinearMap.id ℝ E)
    (hAR : ∀ x : ℝ, (x : ℂ) ∈ Ω → ∀ v, R (A x v) = -A x (R v))
    (hu : ContDiffOn ℝ 1 u (Ω ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ z ∈ Ω, 0 < z.im → fderiv ℝ u z I = A z (fderiv ℝ u z 1))
    (hbd : ∀ x : ℝ, (x : ℂ) ∈ Ω → R (u x) = u x) (hne : ∃ z ∈ Ω ∩ {z | 0 ≤ z.im}, u z ≠ x₀)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω ∩ {z | 0 ≤ z.im}) :
    (K ∩ u ⁻¹' {x₀}).Finite :=
  hK.finite_inter_of_compl_mem_codiscreteWithin hKΩ
    (setOf_ne_mem_codiscreteWithin_of_cauchyRiemann_inter_im_nonneg hΩ hΩc hA hAA hAR hu hCR hbd
      hne)

end Reflection

end TauCeti
