/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.RegularPoint.Coordinate
public import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation.Manifold
import TauCeti.Analysis.Calculus.LocalPotentials
import TauCeti.Dynamics.Flow.Translation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Vanishing
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Slice
import TauCeti.Topology.Codiscrete
import TauCeti.Topology.Connected.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular points of Floer cylinders in a manifold

Let $`M` be a boundaryless manifold with a two-form $`\omega`, such as a closed symplectic manifold,
and let $`u : \mathbb{R} \times \mathbb{R} \to M` be a Floer cylinder: a solution of
$`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0` for a time-dependent family $`J_t` of almost
complex structures and a time-dependent Hamiltonian $`H_t`, with $`u(s, t) \to xm(t)` as
$`s \to -\infty` and $`u(s, t) \to xp(t)` as $`s \to +\infty`. Its _regular points_, in the sense of
Floer, Hofer and Salamon, are the points $`(s, t)` with

* $`\partial_s u(s, t) \ne 0`,
* $`u(s, t) \ne xm(t)` and $`u(s, t) \ne xp(t)`, and
* $`u(s', t) \ne u(s, t)` for every $`s' \ne s`

({forward}`TauCeti.Floer.mregularPoints`). Transversality for the moduli spaces of Floer cylinders,
with respect to variations of $`J_t`, is proved at these points, and rests on the theorem that the
regular points of a nonstationary cylinder form an open dense set. This file proves it for cylinders
in a manifold; {name}`TauCeti.Floer.isOpen_regularPoints` and
{name}`TauCeti.Floer.dense_regularPoints` are the statements for a symplectic vector space.

* *Openness* ({forward}`TauCeti.Floer.isOpen_mregularPoints`). For a $`C^1` map $`u` whose ends
  converge locally uniformly in $`t`, in the sense that $`u(s, t') \to xm(t)` as $`s \to -\infty`
  and $`t' \to t`, and similarly at $`+\infty`, the regular points form an open set. This is the
  topological argument of {name}`TauCeti.eventually_forall_slice_eq_imp_eq_of_tendsto`, which needs
  only a Hausdorff target; the local injectivity of $`(s, t) \mapsto (u(s, t), t)` near a point
  where $`\partial_s u \ne 0` is read in a chart.
* *The zeros of $`\partial_s u`*
  ({forward}`TauCeti.Floer.setOf_mfderiv_apply_ne_zero_mem_codiscrete`). In the chart at a point of
  $`M`, the coordinate expression of $`u` solves the cylindrical coordinate Floer equation
  $`\partial_t v - X(t, v) = J(t, v) \partial_s v`, whose data are $`J` and the Hamiltonian vector
  field read in the chart; its derivative $`\partial_s v` obeys a Cauchy–Riemann inequality, so its
  zeros are isolated unless it vanishes identically near the point
  ({name (full := TauCeti.Floer.setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub)}`Floer.setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub`).
  On the connected plane, $`\partial_s u` therefore vanishes identically as soon as it vanishes near
  one point ({name}`TauCeti.eq_zero_of_eventually_eq_zero_of_forall_eventually`). So if $`u` is not
  stationary, the zeros of $`\partial_s u` are isolated in the plane.
* *Density* ({forward}`TauCeti.Floer.dense_mregularPoints`). The argument of Floer, Hofer and
  Salamon, as for {name}`TauCeti.Floer.dense_regularPoints`. If an open set contains no regular
  point, Baire's theorem chooses the competitors $`s'` continuously, as a function $`\varphi(s, t)`,
  on a smaller open set where $`\partial_s u \ne 0`
  ({name}`TauCeti.exists_continuousOn_slice_eq_of_forall_exists_ne`). Read in the chart at the
  common value $`u(\varphi(s, t), t) = u(s, t)`, the Floer equation at the two points has the same
  data, so $`\varphi(s, t) = s + c`
  ({name}`TauCeti.Floer.hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub`,
  {name}`TauCeti.exists_eventually_eq_add_of_hasFDerivAt`). Then $`u` agrees with its translate by
  $`c` on an open set, hence everywhere by unique continuation
  ({name}`TauCeti.SmoothTwoForm.periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn`), and a
  periodic slice with limits at both ends only takes the values of the asymptotic orbits.

The regularity of the data is stated in the charts of $`M`: the family $`J_t` and the Hamiltonian
vector field of $`H_t`, read in the chart at every point
({name}`TauCeti.Floer.almostComplexInChartAt`,
{name}`TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt`), are $`C^1` in $`t` and the chart
coordinate, as for the unique continuation theorem
{name}`TauCeti.SmoothTwoForm.eqOn_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn`. No closedness or
nondegeneracy of $`\omega` is used.

## Main definitions

* {forward}`TauCeti.Floer.mregularPoints`: the regular points of a map
  $`u : \mathbb{R} \times \mathbb{R} \to M` relative to two loops.

## Main results

* {forward}`TauCeti.Floer.isOpen_mregularPoints`: the regular points of a $`C^1` map with converging
  ends form an open set.
* {forward}`TauCeti.Floer.interior_setOf_eq_subset_setOf_mfderiv_apply_eq_zero`: $`\partial_s u`
  vanishes where $`u` follows a loop.
* {forward}`TauCeti.Floer.setOf_mfderiv_apply_ne_zero_mem_codiscrete`: the zeros of $`\partial_s u`
  of a nonstationary Floer cylinder in a manifold are isolated.
* {forward}`TauCeti.Floer.eq_or_eq_of_eqOn_comp_add_of_isComplexLinearMap_perturbedMFDeriv`: a Floer
  cylinder agreeing with a translate on an open set takes only the values of its asymptotic orbits.
* {forward}`TauCeti.Floer.dense_mregularPoints`: the regular points of a nonstationary Floer
  cylinder in a manifold are dense.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. *80* (1995), 251–292 (the regular points of a Floer trajectory and the
  proof of their density followed here).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7* (1999), 143–229.
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {u : ℝ × ℝ → M}
  {xm xp : ℝ → M}

variable (I) in
/-- The regular points of Floer, Hofer and Salamon of a map
$`u : \mathbb{R} \times \mathbb{R} \to M` into a manifold, relative to loops {lean}`xm` and
{lean}`xp`: the points $`(s, t)` with $`\partial_s u(s, t) \ne 0`, $`u(s, t) \ne xm(t)`,
$`u(s, t) \ne xp(t)` and $`u(s', t) \ne u(s, t)` for all $`s' \ne s`. For a Floer cylinder,
{lean}`xm` and {lean}`xp` are its asymptotic orbits. For a map into a normed space this is
{name}`TauCeti.Floer.regularPoints` ({forward}`TauCeti.Floer.mregularPoints_modelWithCornersSelf`).
-/
def mregularPoints (u : ℝ × ℝ → M) (xm xp : ℝ → M) : Set (ℝ × ℝ) :=
  {z | mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0 ∧ u z ≠ xm z.2 ∧ u z ≠ xp z.2 ∧
    ∀ s, u (s, z.2) = u z → s = z.1}

@[simp]
theorem mem_mregularPoints {z : ℝ × ℝ} :
    z ∈ mregularPoints I u xm xp ↔ mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0 ∧
      u z ≠ xm z.2 ∧ u z ≠ xp z.2 ∧ ∀ s, u (s, z.2) = u z → s = z.1 :=
  Iff.rfl

/-- For a map into a normed space, the regular points are those of
{name}`TauCeti.Floer.regularPoints`. -/
@[simp]
theorem mregularPoints_modelWithCornersSelf {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : ℝ × ℝ → V) (xm xp : ℝ → V) :
    mregularPoints 𝓘(ℝ, V) u xm xp = regularPoints u xm xp := by
  ext z
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) u z stdComplexLineReal =
      fderiv ℝ u z stdComplexLineReal :=
    (mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply u z _).trans
      (congrArg _ (mvfderiv_eq_fderiv_apply u z _))
  rw [mem_mregularPoints, mem_regularPoints, h]
  -- Only the type of `0` differs: the tangent space of `V` at `u z` is `V` itself.
  exact Iff.rfl

/-! ### Reading $`\partial_s u` in a chart -/

section Openness

variable [IsManifold I 1 M]

/-- *A nonvanishing $`\partial_s u` makes $`(s, t) \mapsto (u(s, t), t)` injective nearby.* If
{lean}`u` is $`C^1` with $`\partial_s u(z) \ne 0`, then two points near {lean}`z` on one horizontal
line {forward_lean}`t = const` have different images under {lean}`u`. -/
theorem exists_mem_nhds_injOn_of_mfderiv_apply_ne_zero
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {z : ℝ × ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0) :
    ∃ N ∈ 𝓝 z, InjOn (fun w ↦ (u w, w.2)) N := by
  have hU : IsOpen (u ⁻¹' (extChartAt I (u z)).source) :=
    (isOpen_extChartAt_source (u z)).preimage hu.continuous
  have hzU : z ∈ u ⁻¹' (extChartAt I (u z)).source := mem_extChartAt_source (u z)
  obtain ⟨N, hN, hinj⟩ := exists_mem_nhds_injOn_of_fderiv_apply_ne_zero
    ((hu.contDiffOn_extChartAt_comp (u z)).contDiffAt (hU.mem_nhds hzU))
    ((hu.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff hzU _).not.2 h)
  refine ⟨N ∩ u ⁻¹' (extChartAt I (u z)).source, inter_mem hN (hU.mem_nhds hzU),
    fun w hw w' hw' hww' ↦ hinj hw.1 hw'.1 ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hww'
  simp only [comp_apply, h₁, h₂]

/-! ### Openness -/

/-- *The regular points form an open set.* Let $`u : \mathbb{R} \times \mathbb{R} \to M` be a $`C^1`
map into a Hausdorff manifold, and {lean}`xm`, {lean}`xp` continuous loops such that
$`u(s, t') \to xm(t)` as $`s \to -\infty` and $`t' \to t`, and $`u(s, t') \to xp(t)` as
$`s \to +\infty` and $`t' \to t`, for every $`t`. Then the regular points of {lean}`u` form an open
subset of $`\mathbb{R} \times \mathbb{R}`. -/
theorem isOpen_mregularPoints [T2Space M] (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hxm : Continuous xm) (hxp : Continuous xp)
    (hm : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (xm t)))
    (hp : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (xp t))) :
    IsOpen (mregularPoints I u xm xp) := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  obtain ⟨hd, hmz, hpz, hinj⟩ := hz
  have huc := hu.continuous
  filter_upwards [(hu.isOpen_setOf_mfderiv_apply_ne_zero stdComplexLineReal).mem_nhds hd,
    (huc.continuousAt.ne_iff_eventually_ne (hxm.comp continuous_snd).continuousAt).1 hmz,
    (huc.continuousAt.ne_iff_eventually_ne (hxp.comp continuous_snd).continuousAt).1 hpz,
    eventually_forall_slice_eq_imp_eq_of_tendsto (fun _ ↦ huc.continuousAt) (hm z.2) (hp z.2)
      (exists_mem_nhds_injOn_of_mfderiv_apply_ne_zero hu hd) hmz hpz hinj]
    with w h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

end Openness

/-- *$`\partial_s u` vanishes where {lean}`u` follows a loop.* On the interior of the set of points
where $`u(s, t) = x(t)`, the map {lean}`u` does not depend on $`s`, so $`\partial_s u = 0` there. -/
theorem interior_setOf_eq_subset_setOf_mfderiv_apply_eq_zero {x : ℝ → M} :
    interior {z : ℝ × ℝ | u z = x z.2} ⊆
      {z | mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal = 0} := by
  intro z hz
  -- `u` is constant along the horizontal line through `z`, whose velocity is `(1, 0)`.
  have h0 : u ∘ (fun s : ℝ ↦ (s, z.2)) =ᶠ[𝓝 z.1] fun _ ↦ x z.2 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.1 hz)
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (s, z.2)) z.1 (1 : ℝ) =
      stdComplexLineReal := by
    have hl : HasFDerivAt (fun s : ℝ ↦ (s, z.2)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    rw [hl.hasMFDerivAt.mfderiv]
    -- The tangent spaces of `ℝ` and `ℝ × ℝ` are the spaces themselves.
    change ((ContinuousLinearMap.id ℝ ℝ).prod 0 : ℝ →L[ℝ] ℝ × ℝ) (1 : ℝ) = stdComplexLineReal
    simp [stdComplexLineReal_eq]
  have h := TauCeti.mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const
    (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ)) (K := I) h0 (1 : ℝ)
  rwa [hd] at h

/-! ### Floer cylinders in a chart -/

section Floer

variable [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E]
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

variable {ω : SmoothTwoForm I M} {Hm : ℝ → M → ℝ}

/-- *A Floer cylinder in a chart.* At a point {lean}`z` with {lean}`u z` in the source of the chart
at {lean}`α`, the coordinate expression $`v = \operatorname{extChartAt}(I, \alpha) \circ u` of a
solution of the Floer equation $`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0` solves the
cylindrical coordinate Floer equation $`\partial_t v - X(t, v) = J(t, v) \partial_s v` at {lean}`z`,
for {lean}`J` and the Hamiltonian vector field read in the chart. -/
private theorem fderiv_extChartAt_comp_stdComplexLineImag_sub {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z).toLinearMap)
    {α : M} (hz : u z ∈ (extChartAt I α).source) :
    fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineImag -
        ω.hamiltonianVectorFieldInChartAt α Hm (z.2, (extChartAt I α ∘ u) z) =
      almostComplexInChartAt I α J (z.2, (extChartAt I α ∘ u) z)
        (fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal) := by
  have h := (ω.isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub
    (J := fun z : ℝ × ℝ ↦ J z.2) hu hz).1 hF
  simp only [SmoothTwoForm.hamiltonianVectorFieldInChartAt_zero, Pi.zero_apply, sub_zero] at h
  rwa [SmoothTwoForm.hamiltonianVectorFieldInChartAt_comp ω α Hm Prod.snd,
    almostComplexInChartAt_comp Prod.snd] at h

/-- *A continuous competitor on the slices of a Floer cylinder is a translate to first order.* Let
{lean}`u` be a $`C^1` solution of the Floer equation
$`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0`, and let {lean}`φ` be continuous on an open
set {lean}`W`, with $`u(\varphi(w), w_2) = u(w)` for $`w \in W`. At a point $`z \in W` with
$`\partial_s u(\varphi(z), z_2) \ne 0`, the function {lean}`φ` has derivative $`(s, t) \mapsto s`.
-/
private theorem hasFDerivAt_fst_of_forall_slice_eq (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hF : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z).toLinearMap)
    {φ : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hφc : ContinuousOn φ W)
    (hφu : ∀ w ∈ W, u (φ w, w.2) = u w) {z : ℝ × ℝ} (hz : z ∈ W)
    (hφG : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (φ z, z.2) stdComplexLineReal ≠ 0) :
    HasFDerivAt φ (ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
  -- Both `z` and `(φ z, z.2)` lie in the preimage `U` of the source of the chart at `u z`.
  have hU : IsOpen (u ⁻¹' (extChartAt I (u z)).source) :=
    (isOpen_extChartAt_source (u z)).preimage hu.continuous
  have hzU : z ∈ u ⁻¹' (extChartAt I (u z)).source := mem_extChartAt_source (u z)
  have hφU : (φ z, z.2) ∈ u ⁻¹' (extChartAt I (u z)).source := by
    rw [mem_preimage, hφu z hz]
    exact mem_extChartAt_source (u z)
  have hv := hu.contDiffOn_extChartAt_comp (u z)
  exact hasFDerivAt_fst_of_fderiv_stdComplexLineImag_sub
    (J := almostComplexInChartAt I (u z) J) (X := ω.hamiltonianVectorFieldInChartAt (u z) Hm)
    (almostComplexInChartAt_comp_self ((extChartAt I (u z)).map_source hzU) z.2)
    ((hv.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero)
    ((hv.contDiffAt (hU.mem_nhds hφU)).differentiableAt one_ne_zero)
    (fderiv_extChartAt_comp_stdComplexLineImag_sub (hu.mdifferentiable one_ne_zero z) (hF z) hzU)
    (fderiv_extChartAt_comp_stdComplexLineImag_sub (hu.mdifferentiable one_ne_zero _)
      (hF (φ z, z.2)) hφU)
    ((hφc z hz).continuousAt (hW.mem_nhds hz))
    (eventually_of_mem (hW.mem_nhds hz) fun w hw ↦ by simp only [comp_apply, hφu w hw])
    ((hu.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff hφU _).not.2 hφG)

variable [I.Boundaryless]

/-- *A Floer cylinder agreeing with a translate takes only asymptotic values.* Let {lean}`u` be a
$`C^1` solution of the Floer equation $`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0` in a
boundaryless Hausdorff manifold, where $`J_t` and the Hamiltonian vector field of $`H_t`, read in
every chart, are $`C^1` in $`t` and the chart coordinate, with $`u(s, t) \to xm(t)` as
$`s \to -\infty` and $`u(s, t) \to xp(t)` as $`s \to +\infty` for every $`t`. If
$`u(s + c, t) = u(s, t)` on a nonempty open set, for some $`c \ne 0`, then $`u(s, t)` is
$`\operatorname{xm}(t)` or $`\operatorname{xp}(t)` at every point. -/
theorem eq_or_eq_of_eqOn_comp_add_of_isComplexLinearMap_perturbedMFDeriv [T2Space M]
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hH : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α Hm)
      (univ ×ˢ (extChartAt I α).target))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hF : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z).toLinearMap)
    (hm : ∀ t, Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (xm t)))
    (hp : ∀ t, Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (xp t))) {c : ℝ} (hc : c ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUc : EqOn u (fun z ↦ u (z + (c, 0))) U) (z : ℝ × ℝ) : u z = xm z.2 ∨ u z = xp z.2 := by
  -- The data read in the chart, as functions of `(s, t)` and the chart coordinate, are `C¹`.
  have hmaps (α : M) : MapsTo (fun p : (ℝ × ℝ) × E ↦ (p.1.2, p.2))
      (univ ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hJ' (α : M) : ContDiffOn ℝ 1 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_comp (hJ α) contDiff_snd (hmaps α)
  have hH' (α : M) : ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ Hm z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp (hH α) contDiff_snd (hmaps α)
  -- By unique continuation `u` is `(c, 0)`-periodic, and a periodic slice with limits at both
  -- ends takes only these values.
  have hper := SmoothTwoForm.periodic_of_isComplexLinearMap_perturbedMFDeriv_of_eqOn hJ' hH' hu hF
    hU hUne hUc
  have hslice : Periodic (fun s ↦ u (s, z.2)) c := fun s ↦ by simpa using hper (s, z.2)
  exact hslice.eq_or_eq_of_tendsto hc (hm _) (hp _) z.1

variable
  (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
  (hH : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α Hm)
    (univ ×ˢ (extChartAt I α).target))
  (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
  (hF : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) u z).toLinearMap)

include hJ hH hu hF

/-- *The local alternative for $`\partial_s u`.* Around every point there is a disc on which
$`\partial_s u` either vanishes identically or has isolated zeros. -/
private theorem exists_forall_mfderiv_eq_zero_or_mem_codiscreteWithin (z₀ : ℝ × ℝ) :
    ∃ r > 0, (∀ w ∈ Metric.ball z₀ r, mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineReal = 0) ∨
      {w | mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineReal ≠ 0} ∈
        codiscreteWithin (Metric.ball z₀ r) := by
  set α := u z₀
  set U := u ⁻¹' (extChartAt I α).source
  have hU : IsOpen U := (isOpen_extChartAt_source α).preimage hu.continuous
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z₀ (mem_extChartAt_source α)
  set v := extChartAt I α ∘ u
  have hT {w : ℝ × ℝ} (hw : w ∈ U) : univ ×ˢ (extChartAt I α).target ∈ 𝓝 (w.2, v w) :=
    (isOpen_univ.prod (isOpen_extChartAt_target α)).mem_nhds
      ⟨mem_univ _, (extChartAt I α).map_source hw⟩
  have hv : ContDiffOn ℝ 2 v (Metric.ball z₀ r) :=
    (hu.contDiffOn_extChartAt_comp α).mono hrU
  have hFv (w) (hw : w ∈ Metric.ball z₀ r) := fderiv_extChartAt_comp_stdComplexLineImag_sub
    ((hu.mdifferentiable (by norm_num)) w) (hF w) (hrU hw)
  refine ⟨r, hr, ?_⟩
  by_cases hne : ∃ w ∈ Metric.ball z₀ r, fderiv ℝ v w stdComplexLineReal ≠ 0
  · refine .inr (mem_of_superset (inter_mem
      (setOf_fderiv_apply_ne_zero_mem_codiscreteWithin_of_fderiv_stdComplexLineImag_sub
        Metric.isOpen_ball (convex_ball z₀ r).isPreconnected
        (fun w hw ↦ (hJ α).contDiffAt (hT (hrU hw))) (fun w hw ↦ (hH α).contDiffAt (hT (hrU hw)))
        (fun w hw ↦ almostComplexInChartAt_comp_self ((extChartAt I α).map_source (hrU hw)) w.2)
        hv hFv hne)
      (self_mem_codiscreteWithin _)) fun w hw ↦ ?_)
    exact (hu.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff (hrU hw.2) _).not.1
      hw.1
  · simp only [not_exists, not_and, not_not] at hne
    exact .inl fun w hw ↦
      (hu.continuous.continuousAt.fderiv_extChartAt_comp_apply_eq_zero_iff (hrU hw) _).1 (hne w hw)

/-- *The zeros of $`\partial_s u` are isolated.* Let $`u : \mathbb{R} \times \mathbb{R} \to M` be a
$`C^2` solution of the Floer equation $`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0` in a
boundaryless manifold, where $`J_t` and the Hamiltonian vector field of $`H_t`, read in every chart,
are $`C^1` in $`t` and the chart coordinate. If {lean}`u` is not stationary, that is $`\partial_s u`
does not vanish identically, then its zeros form a discrete subset of
$`\mathbb{R} \times \mathbb{R}`. -/
theorem setOf_mfderiv_apply_ne_zero_mem_codiscrete
    (hne : ∃ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0) :
    {z | mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0} ∈ codiscrete (ℝ × ℝ) := by
  -- Near every point, `∂ₛu` vanishes identically or has no zero other than possibly the point.
  have hdich (z₀ : ℝ × ℝ) : (∀ᶠ w in 𝓝 z₀, mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineReal = 0) ∨
      ∀ᶠ w in 𝓝[≠] z₀, mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineReal ≠ 0 := by
    obtain ⟨r, hr, h | h⟩ := exists_forall_mfderiv_eq_zero_or_mem_codiscreteWithin hJ hH hu hF z₀
    · exact .inl (eventually_of_mem (Metric.ball_mem_nhds z₀ hr) h)
    refine .inr ?_
    filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 h z₀ (Metric.mem_ball_self hr),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hr)] with w hw hwB
    exact hw.resolve_right (not_not.2 hwB)
  -- Since `u` is not stationary, `∂ₛu` vanishes near no point.
  obtain ⟨z, hz⟩ := hne
  refine mem_codiscrete_iff_forall_mem_nhdsNE.2 fun z₀ ↦ (hdich z₀).resolve_left fun h ↦ hz ?_
  exact congrFun (eq_zero_of_eventually_eq_zero_of_forall_eventually
    (s := fun w ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineReal) hdich h) z

/-- *The regular points of a nonstationary Floer cylinder in a manifold are dense* (Floer, Hofer and
Salamon). Let {lean}`M` be a boundaryless Hausdorff manifold with a two-form {lean}`ω`, and let
$`u : \mathbb{R} \times \mathbb{R} \to M` be a $`C^2` solution of the Floer equation
$`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0`, where $`J_t` and the Hamiltonian vector
field of $`H_t`, read in every chart, are $`C^1` in {lean}`t` and the chart coordinate. Suppose
$`u(s, t)` tends to $`\operatorname{xm}(t)` as $`s \to -\infty` and to $`\operatorname{xp}(t)` as
$`s \to +\infty`, for continuous loops {lean}`xm` and {lean}`xp`. If {lean}`u` is not stationary,
that is $`\partial_s u` does not vanish identically, then its regular points are dense in
$`\mathbb{R} \times \mathbb{R}`. -/
theorem dense_mregularPoints [T2Space M]
    (hne : ∃ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0) (hxm : Continuous xm)
    (hxp : Continuous xp) (hm : ∀ t, Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (xm t)))
    (hp : ∀ t, Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (xp t))) :
    Dense (mregularPoints I u xm xp) := by
  have hu1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le one_le_two
  have huc := hu.continuous
  set G := {z | mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal ≠ 0}
  have hG : IsOpen G := hu1.isOpen_setOf_mfderiv_apply_ne_zero _
  have hcod : G ∈ codiscreteWithin univ :=
    setOf_mfderiv_apply_ne_zero_mem_codiscrete hJ hH hu hF hne
  -- The zeros of `∂ₛu` are isolated, so they are countably many and every open set meets `G`.
  have hGc : (univ \ G).Countable := by
    simpa using (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := univ \ G)
        (mem_of_superset hcod fun w hw ↦ by simp [hw]))
  have hGd : Dense G := by
    simpa [dense_iff_closure_eq, ← univ_subset_iff] using
      isOpen_univ.subset_closure_inter_of_mem_codiscreteWithin hcod
  -- An open set meeting `G` meets it away from an asymptotic orbit, where `∂ₛu` would vanish.
  have hloop (x : ℝ → M) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
      (hOne : (O ∩ G).Nonempty) : (O ∩ G ∩ {z | u z ≠ x z.2}).Nonempty := by
    refine not_not.1 fun h ↦ ?_
    obtain ⟨z, hz⟩ := hOne
    have hsub : O ∩ G ⊆ {z | u z = x z.2} := fun w hw ↦ not_not.1 fun h' ↦ h ⟨w, hw, h'⟩
    exact hz.2 (interior_setOf_eq_subset_setOf_mfderiv_apply_eq_zero (interior_maximal hsub
      (hO.inter hG) hz))
  have hne' {x : ℝ → M} (hx : Continuous x) : IsOpen {z : ℝ × ℝ | u z ≠ x z.2} :=
    isOpen_ne_fun huc (hx.comp continuous_snd)
  -- Suppose an open set `U` contains no regular point. On an open `W ⊆ U` where `∂ₛu ≠ 0` and `u`
  -- avoids the asymptotic orbits, competitors `φ` are chosen continuously, in `G`.
  refine dense_iff_inter_open.2 fun U hU hUne ↦ not_not.1 fun hR ↦ ?_
  have hO := ((hU.inter (hne' hxm)).inter hG).inter (hne' hxp)
  have hOne : (U ∩ {z | u z ≠ xm z.2} ∩ G ∩ {z | u z ≠ xp z.2}).Nonempty :=
    hloop xp (hU.inter (hne' hxm))
      (inter_right_comm U G {z | u z ≠ xm z.2} ▸ hloop xm hU (hGd.inter_open_nonempty U hU hUne))
  obtain ⟨W, hWU, hWo, ⟨z₀, hz₀⟩, φ, hφc, hφ⟩ := exists_continuousOn_slice_eq_of_forall_exists_ne
    huc.continuousOn isOpen_univ hG (subset_univ _)
    (fun p hp ↦ exists_mem_nhds_injOn_of_mfderiv_apply_ne_zero hu1 hp) hGc hO (subset_univ _)
    hOne fun w hw ↦ by
      have hwR : w ∉ mregularPoints I u xm xp := fun h ↦ hR ⟨w, hw.1.1.1, h⟩
      simp only [mem_mregularPoints, not_and, not_forall] at hwR
      obtain ⟨s, hs, hsw⟩ := hwR hw.1.2 hw.1.1.2 hw.2
      exact ⟨s, hsw, mem_univ _, hs⟩
  -- In charts, `φ` has derivative `(s, t) ↦ s` on `W`, so `φ(s, t) = s + c` near `z₀`, `c ≠ 0`.
  obtain ⟨c, hc⟩ := exists_eventually_eq_add_of_hasFDerivAt
    (eventually_of_mem (hWo.mem_nhds hz₀) fun z hz ↦ hasFDerivAt_fst_of_forall_slice_eq hu1 hF
      hWo hφc (fun w hw ↦ (hφ w hw).2.1) hz (hφ z hz).2.2)
  have hc₀ : c ≠ 0 := fun h ↦ (hφ z₀ hz₀).1 (by simpa [h] using hc.self_of_nhds)
  obtain ⟨N, hN, hNo, hz₀N⟩ := _root_.mem_nhds_iff.1 (inter_mem hc (hWo.mem_nhds hz₀))
  -- So `u` agrees with its translate by `c` near `z₀`, and `u(z₀)` is an asymptotic value.
  have hNc (w) (hw : w ∈ N) : (φ w, w.2) = w + (c, 0) := by ext <;> simp [(hN hw).1.out]
  exact (eq_or_eq_of_eqOn_comp_add_of_isComplexLinearMap_perturbedMFDeriv hJ hH hu1 hF hm hp hc₀
    hNo ⟨z₀, hz₀N⟩ (fun w hw ↦ (hφ w (hN hw).2).2.1.symm.trans (congrArg u (hNc w hw)))
    z₀).elim (hWU hz₀).1.1.2 (hWU hz₀).2

end Floer

end TauCeti.Floer
