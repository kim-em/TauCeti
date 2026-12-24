/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adapted charts along a totally real embedding

Let $`\iota : N \to M` be a totally real embedding for a $`C^{\mathcal{l}}` almost complex structure
$`J` on a boundaryless manifold $`M`, where $`N` is modelled on $`F` and $`M` on $`E`, and let
$`x_0 \in N`. This file constructs a $`C^{\mathcal{l}}` chart $`\psi` of $`M` near $`\iota x_0` with
values in $`F \times F`, in which the zero section $`F \times \{0\}` plays the role of
$`\mathbb{R}^n \subseteq \mathbb{C}^n` and $`(v, w) \mapsto (-w, v)` the role of multiplication by
$`i`, such that

* $`\psi` flattens $`\iota`: a point of the source of $`\psi` lies on $`\iota (N)` exactly when its
  image lies on the zero section, so $`\psi(\iota(N)) = \psi(U) \cap (F \times \{0\})` on the source
  $`U` of $`\psi`;
* along $`\iota (N)` the derivative of $`\psi` turns $`J` into the standard structure;
* the pushed-forward structure $`\psi_* J = d\psi \circ J \circ d\psi^{-1}` is $`C^{\mathcal{l}-1}`
  on the target of $`\psi` and equals the standard structure on the zero section.

This is McDuff–Salamon Exercise B.4.10. The chart is read off from the model construction of
{name}`TauCeti.exists_adaptedChart`: with $`\chi` the extended chart of $`M` at $`\iota x_0`,
$`\varphi` that of $`N` at $`x_0`, $`\gamma = \chi \circ \iota \circ \varphi^{-1}` and $`J_{\chi}`
the structure read in $`\chi`, the inverse of $`\psi` is $`\chi^{-1} \circ \Phi` for the adapted
normal extension $`\Phi(x, y) = \gamma(x) + J_{\chi}(\gamma(x))(D\gamma(x)(y))`. The topological
embedding hypothesis is what allows the source of $`\psi` to be shrunk so that it meets $`\iota (N)`
only in the image of a neighbourhood of $`x_0`. The step from a model adapted extension and a
shrinking set to the manifold chart is stated separately, so that the converging families of
{module -checked}`TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart.Family` can reuse it.

## Main declarations

* {forward}`TauCeti.IsAdaptedChart`: the properties of an adapted chart listed above, for the image
  $`\iota (N)` or any other subset of $`M`.
* {forward}`TauCeti.IsMaximalTotallyRealMap.isMaximalTotallyReal_range_fderiv_writtenInExtChartAt`:
  the total reality hypothesis of the model construction, read in the extended charts.
* {forward}`TauCeti.exists_isAdaptedChart_of_coe_eq_adaptedNormalExtension`: the adapted chart built
  from a model adapted extension.
* {forward}`TauCeti.IsTotallyRealEmbedding.exists_adaptedChart`: the adapted chart.
* {forward}`TauCeti.adaptedNormalExtension_writtenInExtChartAt_inl`: in the flat model
  $`V \subseteq V \times V` with the standard structure the adapted extension is the identity.
* {forward}`TauCeti.IsAdaptedChart.mdifferentiable`: an adapted chart of positive regularity is a
  differentiable open partial homeomorphism.
* {forward}`TauCeti.IsAdaptedChart.snd_mfderiv_mfderiv_eq_zero`: an adapted chart takes the tangent
  vectors of a map into the flattened set into the zero section.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Exercise B.4.10.
-/

public noncomputable section

open Set Filter Manifold
open scoped Topology Manifold ContDiff

namespace TauCeti

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  {ℓ : ℕ∞} {k : ℕ∞ω} {J : ContMDiffAlmostComplexStructure I ℓ M} {ι : N → M}

variable (J) in
/-- *Adapted charts along a subset.* A chart {lean}`ψ` of {lean}`M` with values in $`F \times F` is
adapted to a subset $`s \subseteq M`, typically the image of a totally real embedding, and to the
$`C^{\mathcal{l}}` almost complex structure {lean}`J` when

* {lean}`ψ` is $`C^{\mathcal{l}}` with $`C^{\mathcal{l}}` inverse;
* {lean}`ψ` flattens {lean}`s`: a point of the source of {lean}`ψ` lies in {lean}`s` exactly when
  its image lies on the zero section $`F \times \{0\}`;
* at points of {lean}`s` the derivative of {lean}`ψ` intertwines {lean}`J` with the standard
  structure $`(v, w) \mapsto (-w, v)`;
* the pushed-forward structure $`\psi_* J = d\psi \circ J \circ d\psi^{-1}` is $`C^{\mathcal{l}-1}`
  on the target of {lean}`ψ` and standard on its zero section. -/
structure IsAdaptedChart (s : Set M) (ψ : OpenPartialHomeomorph M (F × F)) : Prop where
  /-- The chart is $`C^{\mathcal{l}}` on its source. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, F × F) ℓ ψ ψ.source
  /-- The inverse chart is $`C^{\mathcal{l}}` on its target. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, F × F) I ℓ ψ.symm ψ.target
  /-- The chart flattens {lean}`s` onto the zero section. -/
  isImage : ψ.IsImage s {p | p.2 = 0}
  /-- Along {lean}`s` the derivative of the chart turns {lean}`J` into the standard structure. -/
  mfderiv_comp_toEndomorphism : ∀ x ∈ ψ.source ∩ s,
    (mfderiv I 𝓘(ℝ, F × F) ψ x).comp (J.toEndomorphism x) =
      ((-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F)).comp
        (mfderiv I 𝓘(ℝ, F × F) ψ x)
  /-- The pushed-forward structure loses at most one derivative. -/
  contDiffOn_chartPushforward :
    ContDiffOn ℝ ((ℓ - 1 : ℕ∞) : ℕ∞ω) (J.chartPushforward ψ) ψ.target
  /-- The pushed-forward structure is standard on the zero section. -/
  chartPushforward_of_snd_eq_zero : ∀ p ∈ ψ.target, p.2 = 0 →
    J.chartPushforward ψ p = (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- Read in the extended charts at {lean}`x₀` and {lean}`ι x₀`, the tangent image at {lean}`x₀` of a
maximal totally real map for {lean}`J`, differentiable at {lean}`x₀`, is maximal totally real for
{lean}`J` read in the chart at {lean}`ι x₀`. -/
theorem IsMaximalTotallyRealMap.isMaximalTotallyReal_range_fderiv_writtenInExtChartAt
    (h : IsMaximalTotallyRealMap I' I J.almostComplexStructureAt ι) {x₀ : N}
    (hι : MDifferentiableAt I' I ι x₀) :
    IsMaximalTotallyReal
      (J.inChart (ι x₀) (writtenInExtChartAt I' I x₀ ι (extChartAt I' x₀ x₀))).toLinearMap
      (fderiv ℝ (writtenInExtChartAt I' I x₀ ι) (extChartAt I' x₀ x₀)).range := by
  rw [writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x₀), J.inChart_extChartAt_self,
    writtenInExtChartAt, ← hι.mfderiv_eq_fderiv_extChartAt_conj rfl]
  exact h.isMaximalTotallyReal_range_mfderiv x₀

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- *Adapted charts from adapted extensions.* Let {lean}`ι` be a $`C^k` map, {lean}`J` a
$`C^{\mathcal{l}}` almost complex structure, with $`1 \le \mathcal{l}` and $`\mathcal{l} + 1 \le k`,
and write $`\varphi` and $`\chi` for the extended charts at {lean}`x₀` and {lean}`ι x₀`. Let
{lean}`e` be a partial homeomorphism with $`C^{\mathcal{l}}` inverse, whose underlying map is the
adapted normal extension of {lean}`ι` and {lean}`J` read in $`\varphi` and $`\chi`, with source over
the parameters $`z` with $`\varphi^{-1}(z) \in \iota^{-1}(\operatorname{source}(\chi))`. Let
$`O \ni \iota x_0` be open in {lean}`M` such that a point $`z` of {lean}`N` with $`\iota z \in O`
lies in the source of $`\varphi` with $`(\varphi z, 0)` in the source of {lean}`e`. Then
$`x \mapsto e^{-1}(\chi(x))`, restricted to {lean}`O`, is an adapted chart for $`\iota (N)` and
{lean}`J`, sending {lean}`ι x₀` to $`(\varphi x_0, 0)`.

Several extensions with one source, as produced by
{name (scope := "TauCeti.Analysis.Calculus.AdaptedChart.Family")}`TauCeti.exists_adaptedChart_family`,
can share one {lean}`O`; this is how converging families of adapted charts are built. -/
theorem exists_isAdaptedChart_of_coe_eq_adaptedNormalExtension
    [IsManifold I' k N] (hι : ContMDiff I' I k ι) (hℓ : 1 ≤ ℓ) (hk : (ℓ : ℕ∞ω) + 1 ≤ k)
    {x₀ : N} {e : OpenPartialHomeomorph (F × F) E}
    (he : ⇑e = adaptedNormalExtension (writtenInExtChartAt I' I x₀ ι) (J.inChart (ι x₀)))
    (hesc : ContDiffOn ℝ ℓ e.symm e.target)
    (heU : e.source ⊆ ((extChartAt I' x₀).target ∩
      (extChartAt I' x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I (ι x₀)).source)) ×ˢ univ)
    {O : Set M} (hO : IsOpen O) (hx₀O : ι x₀ ∈ O)
    (hOe : ∀ z, ι z ∈ O → z ∈ (extChartAt I' x₀).source ∧ (extChartAt I' x₀ z, 0) ∈ e.source) :
    ∃ ψ : OpenPartialHomeomorph M (F × F),
      (∀ x, ψ x = e.symm (extChartAt I (ι x₀) x)) ∧
      (∀ p, ψ.symm p = (extChartAt I (ι x₀)).symm (e p)) ∧
      (∀ x, x ∈ ψ.source ↔
        x ∈ (extChartAt I (ι x₀)).source ∧ extChartAt I (ι x₀) x ∈ e.target ∧ x ∈ O) ∧
      (∀ p, p ∈ ψ.target ↔
        p ∈ e.source ∧ e p ∈ (extChartAt I (ι x₀)).target ∧
          (extChartAt I (ι x₀)).symm (e p) ∈ O) ∧
      ι x₀ ∈ ψ.source ∧ ψ (ι x₀) = (extChartAt I' x₀ x₀, 0) ∧ IsAdaptedChart J (range ι) ψ := by
  -- Regularity bookkeeping: everything happens at order `ℓ + 1`.
  have hkM : ((ℓ : ℕ∞ω) + 1) ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I' ((ℓ : ℕ∞ω) + 1) N := IsManifold.of_le hk
  have : IsManifold I ((ℓ : ℕ∞ω) + 1) M := IsManifold.of_le hkM
  have hℓ' : (1 : ℕ∞ω) ≤ ℓ := by exact_mod_cast hℓ
  replace hι : ContMDiff I' I ((ℓ : ℕ∞ω) + 1) ι := hι.of_le hk
  set y := ι x₀
  set χ := extChartAt I y
  set φ := extChartAt I' x₀
  set γ := writtenInExtChartAt I' I x₀ ι
  set Jχ := J.inChart y
  have hγapp (z : F) : γ z = χ (ι (φ.symm z)) := rfl
  set U := φ.target ∩ φ.symm ⁻¹' (ι ⁻¹' χ.source)
  obtain ⟨hU, -, hγ, hγΩ⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt hι x₀
  have hΩ : IsOpen χ.target := isOpen_extChartAt_target y
  have hJ : ContDiffOn ℝ (ℓ : ℕ∞ω) Jχ χ.target := J.contDiffOn_inChart y
  have hec : ContDiffOn ℝ ℓ e e.source :=
    he ▸ (contDiffOn_adaptedNormalExtension hU hγ hJ hγΩ).mono heU
  have hγe (q : F) : e (q, 0) = γ q := by rw [he, adaptedNormalExtension_zero]
  have he₀ : (φ x₀, (0 : F)) ∈ e.source := (hOe x₀ hx₀O).2
  have hγx₀ : γ (φ x₀) = χ y := writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x₀)
  -- The extended chart at `y` as an open partial homeomorphism, then `e⁻¹`, restricted to `O`.
  let ψ := (((chartAt H y).extendTrans I (Homeomorph.refl E)).trans e.symm).restrOpen O hO
  have hψcoe (x : M) : ψ x = e.symm (χ x) := by
    simp [ψ, χ]
  have hψsymm (p : F × F) : ψ.symm p = χ.symm (e p) := by
    simp [ψ, χ]
  have hψsrc (x : M) : x ∈ ψ.source ↔ x ∈ χ.source ∧ χ x ∈ e.target ∧ x ∈ O := by
    simp [ψ, χ, and_assoc]
  have hψtgt (p : F × F) :
      p ∈ ψ.target ↔ p ∈ e.source ∧ e p ∈ χ.target ∧ χ.symm (e p) ∈ O := by
    simp [ψ, χ, I.range_eq_univ, and_assoc]
  have hℓ0 : (ℓ : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le hℓ').ne'
  have : IsManifold I (ℓ : ℕ∞ω) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hed {p : F × F} (hp : p ∈ e.source) : DifferentiableAt ℝ e p :=
    (hec.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt hℓ0
  have hesd {z : E} (hz : z ∈ e.target) : DifferentiableAt ℝ e.symm z :=
    (hesc.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt hℓ0
  have htgt : ψ.target ⊆ e.source := fun p hp ↦ ((hψtgt p).1 hp).1
  have hsrc : ψ.source ⊆ χ.source := fun x hx ↦ ((hψsrc x).1 hx).1
  -- The base point.
  have hx₀ψ : y ∈ ψ.source := by
    refine (hψsrc y).2 ⟨mem_extChartAt_source y, ?_, hx₀O⟩
    rw [← hγx₀, ← hγe]
    exact e.map_source he₀
  have hψx₀ : ψ y = (φ x₀, 0) := by
    rw [hψcoe, ← hγx₀, ← hγe, e.left_inv he₀]
  -- Regularity of the chart and of its inverse.
  have hcont : ContMDiffOn I 𝓘(ℝ, F × F) ℓ ψ ψ.source := by
    refine (hesc.contMDiffOn.comp ((contMDiffOn_extChartAt (x := y)).mono fun x hx ↦ ?_)
      fun x hx ↦ ((hψsrc x).1 hx).2.1).congr fun x _ ↦ hψcoe x
    rw [← extChartAt_source I]
    exact hsrc hx
  have hcont_symm : ContMDiffOn 𝓘(ℝ, F × F) I ℓ ψ.symm ψ.target :=
    ((contMDiffOn_extChartAt_symm y).comp (hec.contMDiffOn.mono htgt)
      fun p hp ↦ ((hψtgt p).1 hp).2.1).congr fun p _ ↦ hψsymm p
  -- Flattening.
  have hImage : ψ.IsImage (range ι) {p | p.2 = 0} := by
    intro x hx
    simp only [mem_ofPred_eq]
    constructor
    · intro h0
      have hpe : ((ψ x).1, (0 : F)) ∈ e.source := by
        rw [← h0]
        exact htgt (ψ.map_source hx)
      have hqU := (heU hpe).1
      have hxt : χ x ∈ e.target := ((hψsrc x).1 hx).2.1
      have heq : χ x = χ (ι (φ.symm (ψ x).1)) := by
        rw [← hγapp, ← hγe, ← h0, hψcoe, e.right_inv hxt]
      exact ⟨φ.symm (ψ x).1, (χ.injOn (hsrc hx) hqU.2 heq).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨hzφ, hze⟩ := hOe z ((hψsrc _).1 hx).2.2
      rw [hψcoe, ← φ.left_inv hzφ, ← hγapp, ← hγe, e.left_inv hze]
  -- The pushed-forward structure is the model pullback by `e`.
  have hK : ∀ p ∈ ψ.target, J.chartPushforward ψ p = e.pullbackEnd Jχ p := fun p hp ↦
    J.chartPushforward_eq_pullbackEnd_inChart y ψ e ((hψtgt p).1 hp).2.1
      (Eventually.of_forall hψcoe) (Eventually.of_forall hψsymm) (hed (htgt hp))
      (hesd (e.map_source (htgt hp)))
  -- On the zero section it is the standard structure.
  have hstd : ∀ p ∈ ψ.target, p.2 = 0 →
      J.chartPushforward ψ p =
        (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F) := by
    intro p hp h0
    have hpq : p = (p.1, 0) := Prod.ext rfl h0
    have hqe : (p.1, (0 : F)) ∈ e.source := hpq ▸ htgt hp
    have hqU : p.1 ∈ U := (heU hqe).1
    rw [hK p hp, hpq]
    refine e.pullbackEnd_of_coe_eq_adaptedNormalExtension he hqe
      ((hγ.contDiffAt (hU.mem_nhds hqU)).of_le le_add_self)
      (hJ.continuousOn.continuousAt (hΩ.mem_nhds (hγΩ hqU))) (J.inChart_inChart y (hγΩ hqU))
      (hesd ?_)
    rw [← hγe]
    exact e.map_source hqe
  have hn : (((ℓ - 1 : ℕ∞) : ℕ∞ω) + 1) ≤ ℓ := by
    exact_mod_cast (tsub_add_cancel_of_le hℓ).le
  refine ⟨ψ, hψcoe, hψsymm, hψsrc, hψtgt, hx₀ψ, hψx₀,
    { contMDiffOn := hcont
      contMDiffOn_symm := hcont_symm
      isImage := hImage
      mfderiv_comp_toEndomorphism := ?_
      contDiffOn_chartPushforward :=
        (e.contDiffOn_pullbackEnd_of_mapsTo htgt hec hesc (hJ.of_le (le_self_add.trans hn))
          (fun p hp ↦ ((hψtgt p).1 hp).2.1) hn).congr hK
      chartPushforward_of_snd_eq_zero := hstd }⟩
  -- Intertwining along `ι (N)`: `dψ` turns `J` into `ψ_* J`, which is standard there.
  rintro x ⟨hx, hxι⟩
  have hpx := ψ.map_source hx
  rw [J.mfderiv_comp_toEndomorphism ψ hx
      ((hcont.contMDiffAt (ψ.open_source.mem_nhds hx)).mdifferentiableAt hℓ0)
      ((hcont_symm.contMDiffAt (ψ.open_target.mem_nhds hpx)).mdifferentiableAt hℓ0),
    hstd _ hpx ((hImage hx).2 hxι)]

/-- *Adapted charts along a totally real embedding.* Let {lean}`ι` be a $`C^k` totally real
embedding for a $`C^{\mathcal{l}}` almost complex structure {lean}`J`, with $`1 \le \mathcal{l}` and
$`\mathcal{l} + 1 \le k`. Near {lean}`ι x₀` there is an adapted chart $`\psi` of {lean}`M` into
$`F \times F` ({name}`TauCeti.IsAdaptedChart`): $`C^{\mathcal{l}}` with $`C^{\mathcal{l}}` inverse,

* a point of the source of $`\psi` lies on $`\iota (N)` exactly when its image lies on
  $`F \times \{0\}`;
* at points of $`\iota (N)` the derivative of $`\psi` intertwines {lean}`J` with
  $`(v, w) \mapsto (-w, v)`;
* the pushed-forward structure $`\psi_* J = d\psi \circ J \circ d\psi^{-1}` is $`C^{\mathcal{l}-1}`
  on the target of $`\psi` and standard on its zero section.

Moreover $`\psi^{-1} = \chi^{-1} \circ e` on the target of $`\psi`, for the extended chart $`\chi`
at {lean}`ι x₀` and a partial homeomorphism $`e` whose underlying map is the adapted normal
extension of {lean}`ι` and {lean}`J` read in the extended charts at {lean}`x₀` and {lean}`ι x₀`. -/
theorem IsTotallyRealEmbedding.exists_adaptedChart [IsManifold I' k N]
    (h : IsTotallyRealEmbedding I' I k J.almostComplexStructureAt ι) (hℓ : 1 ≤ ℓ)
    (hk : (ℓ : ℕ∞ω) + 1 ≤ k) (x₀ : N) :
    ∃ (ψ : OpenPartialHomeomorph M (F × F)) (e : OpenPartialHomeomorph (F × F) E),
      ⇑e = adaptedNormalExtension (writtenInExtChartAt I' I x₀ ι) (J.inChart (ι x₀)) ∧
      ψ.target ⊆ e.source ∧ (∀ p ∈ ψ.target, ψ.symm p = (extChartAt I (ι x₀)).symm (e p)) ∧
      ι x₀ ∈ ψ.source ∧ ψ.source ⊆ (extChartAt I (ι x₀)).source ∧
      IsAdaptedChart J (range ι) ψ := by
  have : IsManifold I' ((ℓ : ℕ∞ω) + 1) N := IsManifold.of_le hk
  have : IsManifold I ((ℓ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hℓ' : (1 : ℕ∞ω) ≤ ℓ := by exact_mod_cast hℓ
  have hι : ContMDiff I' I ((ℓ : ℕ∞ω) + 1) ι := h.isSmoothEmbedding.contMDiff.of_le hk
  have hιd : MDifferentiableAt I' I ι x₀ := (hι x₀).mdifferentiableAt (by simp)
  obtain ⟨hU, hx₀U, hγ, hγΩ⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt hι x₀
  obtain ⟨e, he, he₀, heU, -, -, hesc⟩ :=
    TauCeti.exists_adaptedChart hU (isOpen_extChartAt_target (ι x₀)) hx₀U hℓ' hγ
      (J.contDiffOn_inChart (ι x₀)) hγΩ (J.inChart_inChart (ι x₀) (hγΩ hx₀U))
      (h.isMaximalTotallyRealMap.fderiv_writtenInExtChartAt_injective h.two_mul_finrank hιd)
      (h.isMaximalTotallyRealMap.isMaximalTotallyReal_range_fderiv_writtenInExtChartAt hιd)
  -- The parameters whose zero-section point lies in the source of `e` are cut out by an open `O`.
  obtain ⟨O, hO, hx₀O, hOe⟩ :=
    h.isSmoothEmbedding.isEmbedding.isInducing.exists_isOpen_extChartAt_prodMk_mem
      (e.open_source.mem_nhds he₀)
  obtain ⟨ψ, -, hψsymm, hψsrc, hψtgt, hx₀ψ, -, hψ⟩ :=
    exists_isAdaptedChart_of_coe_eq_adaptedNormalExtension h.isSmoothEmbedding.contMDiff hℓ hk he
      hesc heU hO hx₀O hOe
  exact ⟨ψ, e, he, fun p hp ↦ ((hψtgt p).1 hp).1, fun p _ ↦ hψsymm p, hx₀ψ,
    fun x hx ↦ ((hψsrc x).1 hx).1, hψ⟩

/-- *Flat model.* For the inclusion $`V \to V \times V`, $`v \mapsto (v, 0)`, and the standard
structure $`(v, w) \mapsto (-w, v)` on $`V \times V`, the adapted extension built from the extended
charts is the identity. -/
theorem adaptedNormalExtension_writtenInExtChartAt_inl {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x₀ : V) :
    adaptedNormalExtension
        (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V × V) x₀ (ContinuousLinearMap.inl ℝ V V))
        ((SmoothAlmostComplexStructure.product V).inChart (ContinuousLinearMap.inl ℝ V V x₀)) =
      id := by
  have hJ : (SmoothAlmostComplexStructure.product V).inChart (ContinuousLinearMap.inl ℝ V V x₀) =
      fun _ ↦ (-ContinuousLinearMap.snd ℝ V V).prod (ContinuousLinearMap.fst ℝ V V) := by
    funext z
    rw [SmoothAlmostComplexStructure.inChart_def]
    exact (inCoordinates_tangent_bundle_core_model_space (I := 𝓘(ℝ, V × V))
      (I' := 𝓘(ℝ, V × V)) _ _ _ _ _).trans
        (ContinuousLinearMap.ext fun v ↦ (SmoothAlmostComplexStructure.product_apply z v).trans rfl)
  rw [writtenInExtChartAt_model_space, hJ, adaptedNormalExtension_inl]

namespace IsAdaptedChart

variable {s : Set M} {ψ : OpenPartialHomeomorph M (F × F)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [I'.Boundaryless]

/-- An adapted chart of positive regularity is a differentiable open partial homeomorphism: it is
differentiable on its source and its inverse is differentiable on its target. -/
theorem mdifferentiable (hψ : IsAdaptedChart J s ψ) (hℓ : 1 ≤ ℓ) :
    ψ.MDifferentiable I 𝓘(ℝ, F × F) :=
  ⟨hψ.contMDiffOn.mdifferentiableOn (by exact_mod_cast (zero_lt_one.trans_le hℓ).ne'),
    hψ.contMDiffOn_symm.mdifferentiableOn (by exact_mod_cast (zero_lt_one.trans_le hℓ).ne')⟩

/-- *An adapted chart flattens tangent vectors of the flattened set.* If a map {lean}`f` takes the
points near {lean}`y` into the set {lean}`s` flattened by {lean}`ψ`, then {lean}`ψ` takes the
tangent vectors $`\operatorname{df}(u)` at {lean}`y` into the zero section $`F \times \{0\}`. -/
theorem snd_mfderiv_mfderiv_eq_zero (hψ : IsAdaptedChart J s ψ) (hℓ : 1 ≤ ℓ) {f : N → M}
    {y : N} (hf : MDifferentiableAt I' I f y) (hfs : ∀ᶠ z in 𝓝 y, f z ∈ s)
    (hy : f y ∈ ψ.source) (u : TangentSpace I' y) :
    (mfderiv I 𝓘(ℝ, F × F) ψ (f y) (mfderiv I' I f y u)).2 = 0 := by
  have hψy := (hψ.mdifferentiable hℓ).mdifferentiableAt hy
  -- The second coordinate `snd ∘ ψ` of the chart vanishes along `f` near `y`.
  have hev : (ContinuousLinearMap.snd ℝ F F ∘ ψ) ∘ f =ᶠ[𝓝 y] fun _ ↦ (0 : F) := by
    filter_upwards [hfs, hf.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hy)]
      with z hz hz'
    simpa using (hψ.isImage hz').2 hz
  have h := mfderiv_apply_mfderiv_of_eventuallyEq_comp hev
    ((ContinuousLinearMap.snd ℝ F F).mdifferentiableAt.comp _ hψy) hf u
  rwa [mfderiv_const, mfderiv_comp _ (ContinuousLinearMap.snd ℝ F F).mdifferentiableAt hψy,
    ContinuousLinearMap.mfderiv_eq] at h

end IsAdaptedChart

end TauCeti
