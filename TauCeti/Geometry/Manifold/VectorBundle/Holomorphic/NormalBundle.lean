/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.DefiningEquation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.DefiningFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.HypersurfaceLineBundle
import TauCeti.Geometry.Manifold.Immersion.NormalSpace.AlmostComplexStructure
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal line bundles of complex hypersurfaces and the real-hypersurface obstruction

For an embedded complex submanifold $`i : Z \to M` of complex codimension one
($`\operatorname{finrank}_{\mathbb{C}}(EZ) + 1 = \operatorname{finrank}_{\mathbb{C}}(EM)`), the
differential
$`\operatorname{mfderiv}_{\mathcal{I}(\mathbb{C}, EZ), \mathcal{I}(\mathbb{C}, EM)}(i, x)` on each
fibre $`x : Z` is $`\mathbb{C}`-linear and injective
({name}`Manifold.IsImmersion.mfderiv_injective`), and
{name (full := TauCeti.SmoothEmbedding.tangentMap_injective)}`SmoothEmbedding.tangentMap_injective`
({module}`TauCeti.Geometry.Manifold.SmoothEmbedding.Basic`) shows that the induced total tangent map
$`\operatorname{tangentMap}_{\mathcal{I}(\mathbb{C}, EZ), \mathcal{I}(\mathbb{C}, EM)}(i)` is
injective; promoting $`i` via
{name (scope := "TauCeti.Geometry.Manifold.Complex.Immersion")}`TauCeti.SmoothEmbedding.ofNeZero`
({module -checked}`TauCeti.Geometry.Manifold.Complex.Immersion`) and applying
{module -checked}`TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.TangentSubbundle`
realizes $`x \mapsto \operatorname{tangentRange}(i, x)` as a holomorphic ($`C^{\infty}`, and
$`C^{\omega}` after regularity promotion) vector subbundle of $`i^* TM` biholomorphic to $`TZ`;
{name}`Manifold.IsImmersion.finrank_normalSpace_eq_one`
({module}`TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic`) shows that the quotient
$`i^* TM / TZ` ($`\operatorname{NormalSpace}(i)`) has complex rank one; and
{name (full := TauCeti.SmoothEmbedding.DefiningFunctions.normalBundleDiffeomorph)}`DefiningFunctions.normalBundleDiffeomorph`
({module}`TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.DefiningFunctions`)
identifies $`\operatorname{NormalSpace}(i)` biholomorphically with the transition-cocycle model
{name (full := TauCeti.SmoothEmbedding.DefiningFunctions.core)}`DefiningFunctions.core` built from
transverse local defining functions.

This file upgrades the transition cocycle
{name (full := TauCeti.SmoothEmbedding.DefiningFunctions.core)}`DefiningFunctions.core` of any
complex submanifold to complex-analytic ($`C^{\omega}`) regularity
({forward (full := TauCeti.SmoothEmbedding.DefiningFunctions.contMDiffOn_omega_coordChange)}`DefiningFunctions.contMDiffOn_omega_coordChange`,
{forward (full := TauCeti.SmoothEmbedding.DefiningFunctions.isContMDiff_omega_core)}`DefiningFunctions.isContMDiff_omega_core`),
characterizes closedness of complex hypersurfaces by holomorphic local defining equations
({forward (full := TauCeti.SmoothEmbedding.isClosed_range_iff_forall_exists_mdifferentiableOn_eq_zero)}`isClosed_range_iff_forall_exists_mdifferentiableOn_eq_zero`),
deduces that closed complex hypersurfaces have an atlas of holomorphic local equations
({forward}`TauCeti.SmoothEmbedding.nonempty_localEquations`), and specializes the pointwise
almost-complex obstructions of
{module}`TauCeti.Geometry.Manifold.Immersion.NormalSpace.AlmostComplexStructure` to complex ambient
manifolds ({forward}`Manifold.IsImmersion.not_forall_ofComplexManifold_mem_tangentRange`) and the
closed real axis {forward}`TauCeti.realAxisEmbedding`
({forward (full := TauCeti.one_mem_and_I_notMem_tangentRange_realAxisEmbedding)}`one_mem_and_I_notMem_tangentRange_realAxisEmbedding`,
{forward (full := TauCeti.not_forall_ofComplexManifold_mem_tangentRange_realAxisEmbedding)}`not_forall_ofComplexManifold_mem_tangentRange_realAxisEmbedding`,
{forward (full := TauCeti.not_exists_module_complex_isScalarTower_normalSpace_realAxisEmbedding)}`not_exists_module_complex_isScalarTower_normalSpace_realAxisEmbedding`).

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, §§2.1–2.2.
* Phillip Griffiths and Joseph Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Ch. 0–1.
-/

public noncomputable section

open Set Function Bundle Topology Manifold
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothEmbedding

section ComplexSubmanifold

variable {EZ EM P H G Z M : Type*}
  [NormedAddCommGroup EZ] [NormedSpace ℂ EZ] [FiniteDimensional ℂ EZ]
  [NormedAddCommGroup EM] [NormedSpace ℂ EM] [FiniteDimensional ℂ EM]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℂ EZ H} {J : ModelWithCorners ℂ EM G} [I.Boundaryless]
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I 1 Z]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 1 M]
  {n : ℕ∞ω} {i : SmoothEmbedding I J n Z M}

/-- *Complex analyticity ($`C^{\omega}`) of defining-function transition maps.* On a boundaryless
finite-dimensional complex submanifold $`i : Z \to M` of regularity {lean}`n` with $`\infty \le n`
(i.e. $`n = \infty` or $`n = \omega`), the transition maps {lean}`φ.coordChange` of any
defining-function atlas {lean}`φ : i.DefiningFunctions P` are complex-analytic ($`C^{\omega}`) on
base-set overlaps. -/
theorem DefiningFunctions.contMDiffOn_omega_coordChange (φ : i.DefiningFunctions P) (hn : n ≠ 0)
    (hinf : ∞ ≤ n) (hdim : Module.finrank ℂ EZ + Module.finrank ℂ P = Module.finrank ℂ EM)
    (z₀ z₁ : Z) :
    ContMDiffOn I 𝓘(ℂ, P →L[ℂ] P) ω (φ.coordChange hn hdim z₀ z₁)
      (φ.baseSet z₀ ∩ φ.baseSet z₁) :=
  ((φ.contMDiffOn_coordChange hn hdim (m := ∞) (by simpa using hinf) z₀ z₁).mdifferentiableOn
    (by simp)).contMDiffOn ((φ.isOpen_baseSet z₀).inter (φ.isOpen_baseSet z₁))

/-- *The transition-cocycle core of a complex submanifold is complex-analytic ($`C^{\omega}`).* -/
theorem DefiningFunctions.isContMDiff_omega_core (φ : i.DefiningFunctions P) (hn : n ≠ 0)
    (hinf : ∞ ≤ n) (hdim : Module.finrank ℂ EZ + Module.finrank ℂ P = Module.finrank ℂ EM) :
    (φ.core hn hdim).IsContMDiff I ω :=
  ⟨fun z₀ z₁ ↦ by
    simpa only [DefiningFunctions.core_coordChange, DefiningFunctions.core_baseSet] using
      φ.contMDiffOn_omega_coordChange hn hinf hdim z₀ z₁⟩

end ComplexSubmanifold

section ComplexHypersurface

variable {EZ EM Z M : Type*} [NormedAddCommGroup EZ] [NormedSpace ℂ EZ]
  [NormedAddCommGroup EM] [NormedSpace ℂ EM] [FiniteDimensional ℂ EM]
  [TopologicalSpace Z] [ChartedSpace EZ Z]
  [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℂ, EM) ∞ M]
  (i : SmoothEmbedding 𝓘(ℂ, EZ) 𝓘(ℂ, EM) ∞ Z M)

/-- *Holomorphic local defining equations for closed embedded complex hypersurfaces.* An embedded
complex submanifold $`i : Z \to M` of complex codimension one
({lean}`Module.finrank ℂ EZ + 1 = Module.finrank ℂ EM`) has closed image in {lean}`M` if and only if
every ambient point $`y_0 : M` admits an open neighbourhood $`S` and a holomorphic
({name}`MDifferentiableOn`) function $`g : M \to \mathbb{C}` on $`S` whose zero locus in $`S` is
{forward_lean}`S ∩ Set.range i` and whose differential
$`\operatorname{mvfderiv}_{\mathcal{I}(\mathbb{C}, EM)}(g, y)` is nonzero along
{forward_lean}`S ∩ Set.range i`. Unlike the smooth case over $`\mathbb{R}`, no $`C^1`
derivative-continuity hypothesis on $`g` is needed. -/
theorem isClosed_range_iff_forall_exists_mdifferentiableOn_eq_zero
    (hcodim : Module.finrank ℂ EZ + 1 = Module.finrank ℂ EM) :
    IsClosed (Set.range i) ↔
      ∀ y₀ : M, ∃ S : Set M, IsOpen S ∧ y₀ ∈ S ∧ ∃ g : M → ℂ,
        MDifferentiableOn 𝓘(ℂ, EM) 𝓘(ℂ) g S ∧
        (∀ y ∈ S, y ∈ Set.range i ↔ g y = 0) ∧
        ∀ y ∈ S ∩ Set.range i, mvfderiv 𝓘(ℂ, EM) g y ≠ 0 := by
  rw [i.isClosed_range_iff_forall_exists_contMDiffOn_eq_zero (by simp)
    (by rw [Module.finrank_self]; omega)]
  exact forall_congr' fun _ ↦ exists_congr fun S ↦ and_congr_right fun hS ↦
    and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr
      (TauCeti.contMDiffOn_iff_mdifferentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0) hS)
      (and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
        TauCeti.isRegularPoint_iff_mvfderiv_ne_zero)

/-- *Closed complex hypersurfaces have holomorphic local equations.* The image of a closed
embedding of complex codimension one into a complex manifold admits an atlas of local equations,
each extended by $`0` outside its base set. -/
theorem nonempty_localEquations (hclosed : IsClosed (Set.range i))
    (hcodim : Module.finrank ℂ EZ + 1 = Module.finrank ℂ EM) :
    Nonempty (LocalEquations 𝓘(ℂ, EM) (Set.range i)) := by
  choose U hU hyU g hg hzero hreg using
    (i.isClosed_range_iff_forall_exists_mdifferentiableOn_eq_zero hcodim).1 hclosed
  -- on its base set, the extension by `0` of an equation agrees with the equation near each point
  have heq (x : M) {y : M} (hy : y ∈ U x) : (U x).indicator (g x) =ᶠ[𝓝 y] g x :=
    Filter.eventuallyEq_of_mem ((hU x).mem_nhds hy) fun _ hz ↦ indicator_of_mem hz _
  exact ⟨{ baseSet := U, isOpen_baseSet := hU, mem_baseSet := hyU
           toFun x := (U x).indicator (g x)
           contMDiffOn x := ((TauCeti.contMDiffOn_iff_mdifferentiableOn (by simp) (hU x)).2
             (hg x)).congr fun _ hy ↦ indicator_of_mem hy _
           eq_zero_iff x _ hy := by rw [indicator_of_mem hy]; exact (hzero x _ hy).symm
           isRegularPoint x _ hy hyS := TauCeti.isRegularPoint_iff_mvfderiv_ne_zero.2 <| by
             rw [(heq x hy).mvfderiv_eq]; exact hreg x _ ⟨hy, hyS⟩
           eq_zero_of_notMem_baseSet _ _ hy := indicator_of_notMem hy _ }⟩

end ComplexHypersurface

end SmoothEmbedding

/-- *A real-codimension-one immersion into a complex manifold never has $`J`-invariant tangent
spaces.* For any $`C^n` ($`n \ne 0`) real immersion $`f : H \to M` of real codimension one
({lean}`Module.finrank ℝ EH + 1 = Module.finrank ℝ EM`) into a complex manifold {lean}`M`, at every
point $`x : H` the tangent image {lean}`hf.tangentRange x hn` is not preserved by the ambient
complex structure {lean}`SmoothAlmostComplexStructure.ofComplexManifold EM M (f x)`; in particular
$`\operatorname{tangentMap}(f)` cannot cut out a complex vector subbundle of $`f^* TM`. -/
theorem _root_.Manifold.IsImmersion.not_forall_ofComplexManifold_mem_tangentRange
    {EH EM HH H M : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [NormedAddCommGroup EM] [NormedSpace ℂ EM] [TopologicalSpace HH]
    {I : ModelWithCorners ℝ EH HH} [TopologicalSpace H] [ChartedSpace HH H]
    [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℂ, EM) ∞ M] {n : ℕ∞ω} {f : H → M}
    (hf : IsImmersion I 𝓘(ℝ, EM) n f) (hn : n ≠ 0)
    (hcodim : Module.finrank ℝ EH + 1 = Module.finrank ℝ EM) (x : H) :
    ¬ ∀ v ∈ hf.tangentRange x hn,
      SmoothAlmostComplexStructure.ofComplexManifold EM M (f x) v ∈ hf.tangentRange x hn :=
  fun hinv ↦ hf.not_forall_almostComplexStructure_mem_tangentRange hn hcodim x
    ((SmoothAlmostComplexStructure.ofComplexManifold EM M).almostComplexStructureAt (f x))
    fun v hv ↦ by rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]; exact hinv v hv

/-- The inclusion $`x \mapsto (x : \mathbb{C})` of the real axis into the complex plane as a
$`C^{\infty}` closed real hypersurface embedding. -/
def realAxisEmbedding : SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ ℝ ℂ :=
  SmoothEmbedding.ofIsSmoothEmbedding Complex.ofRealCLM
    (Complex.ofRealCLM.isSmoothEmbedding_of_injective Complex.ofReal_injective)

@[simp] theorem realAxisEmbedding_apply (x : ℝ) : realAxisEmbedding x = (x : ℂ) := by
  rw [realAxisEmbedding, SmoothEmbedding.ofIsSmoothEmbedding_apply, Complex.ofRealCLM_apply]

@[simp] theorem coe_realAxisEmbedding : ⇑realAxisEmbedding = Complex.ofReal :=
  funext realAxisEmbedding_apply

/-- The image of {name}`realAxisEmbedding` in $`\mathbb{C}` is the real axis
{lean}`{z : ℂ | z.im = 0}`. -/
theorem range_realAxisEmbedding : Set.range realAxisEmbedding = {z : ℂ | z.im = 0} := by
  ext z; simp only [Set.mem_range, realAxisEmbedding_apply, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Complex.ofReal_im x, fun hz ↦ ⟨z.re, Complex.ext rfl hz.symm⟩⟩

/-- {name}`realAxisEmbedding` has closed image in $`\mathbb{C}`. -/
theorem isClosed_range_realAxisEmbedding : IsClosed (Set.range realAxisEmbedding) :=
  coe_realAxisEmbedding ▸ Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isClosed_range

/-- At every point $`x : \mathbb{R}`, the unit real tangent vector $`1` lies in
{lean}`realAxisEmbedding.isImmersion.tangentRange`, whereas its image {name}`Complex.I` under the
complex structure of $`\mathbb{C}` does not. -/
theorem one_mem_and_I_notMem_tangentRange_realAxisEmbedding (x : ℝ) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (realAxisEmbedding x)).symm (1 : ℂ) ∈
        realAxisEmbedding.isImmersion.tangentRange x (by simp) ∧
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (realAxisEmbedding x)).symm Complex.I ∉
        realAxisEmbedding.isImmersion.tangentRange x (by simp) := by
  have hcoe : (realAxisEmbedding : ℝ → ℂ) = Complex.ofRealCLM :=
    funext fun y ↦ (realAxisEmbedding_apply y).trans (Complex.ofRealCLM_apply y).symm
  have hmf (v : TangentSpace 𝓘(ℝ, ℝ) x) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (realAxisEmbedding x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) realAxisEmbedding x v) =
      Complex.ofRealCLM (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) := by
    simp only [hcoe, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨(realAxisEmbedding.isImmersion.mem_tangentRange_iff x _ _).2
    ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (1 : ℝ),
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (realAxisEmbedding x)).injective ?_⟩, fun hI ↦ ?_⟩
  · rw [hmf, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Complex.ofReal_one
  · obtain ⟨v, hv⟩ := (realAxisEmbedding.isImmersion.mem_tangentRange_iff x _ _).1 hI
    have hv' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (realAxisEmbedding x)) hv
    rw [hmf, ContinuousLinearEquiv.apply_symm_apply] at hv'
    simpa using congrArg Complex.im hv'

/-- At every point $`x : \mathbb{R}`, the tangent range of {lean}`realAxisEmbedding : ℝ → ℂ` is not
preserved by the ambient complex structure of $`\mathbb{C}`. -/
theorem not_forall_ofComplexManifold_mem_tangentRange_realAxisEmbedding (x : ℝ) :
    ¬ ∀ v ∈ realAxisEmbedding.isImmersion.tangentRange x (by simp),
      SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ (realAxisEmbedding x) v ∈
        realAxisEmbedding.isImmersion.tangentRange x (by simp) :=
  realAxisEmbedding.isImmersion.not_forall_ofComplexManifold_mem_tangentRange (by simp)
    (by rw [Module.finrank_self, Complex.finrank_real_complex]) x

/-- At every point $`x : \mathbb{R}`, the normal space of {lean}`realAxisEmbedding : ℝ → ℂ` admits
no compatible $`\mathbb{C}`-module structure. -/
theorem not_exists_module_complex_isScalarTower_normalSpace_realAxisEmbedding (x : ℝ) :
    ¬ ∃ m : Module ℂ (realAxisEmbedding.isImmersion.NormalSpace x (by simp)),
      @IsScalarTower ℝ ℂ (realAxisEmbedding.isImmersion.NormalSpace x (by simp)) _ m.toSMul _ :=
  realAxisEmbedding.isImmersion.not_exists_module_complex_isScalarTower_normalSpace (by simp)
    (by rw [Module.finrank_self, Complex.finrank_real_complex]) x

end TauCeti
