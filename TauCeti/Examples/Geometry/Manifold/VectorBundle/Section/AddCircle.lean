/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.ContMDiffMap.Chart.AddCircle
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Symmetric
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks of the finite-atlas $`C^k` seminorms of sections over the circle

A smooth section of a vector bundle has, in a finite chart-frame atlas with compact coordinate
pieces, the finite-atlas $`C^k` seminorm {name}`ContMDiffSection.finiteAtlasSeminorm`: the largest
coordinate derivative, of order at most $`k`, of its frame coordinates
({name}`Bundle.Trivialization.frameCoordinates`) over the pieces. For a function on the circle
$`\mathbb{R} / 2\pi\mathbb{Z}`, read in the charts of the circle, the function model computes the
same quantity ({name}`ContMDiffMap.finiteAtlasSeminorm`); for $`\sin \theta` it is $`1` for every
$`k` ({name}`TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinCircle`). This file computes the
section model for $`\sin \theta` as a section of the trivial line bundle and for the symmetric
two-tensor $`\sin \theta \cdot d\theta^2`, a section of $`\operatorname{Sym}^2(T\cdot S^1)`, and
finds the same values.

* *The trivial line bundle.* Every trivialization in the atlas of the trivial bundle is the
  identity, so on every open set of the circle the frame coordinates of the section $`\sin \theta`
  ({forward}`TauCeti.Examples.SinCircle.sinSection`) are the function $`\sin \theta` itself
  ({forward}`TauCeti.Examples.SinCircle.frameCoordinates_sinSection`). So, for every finite atlas
  whose compact pieces cover the circle, the largest derivative seminorm of order $`m` over the
  pieces is $`1` for every $`m`
  ({forward}`TauCeti.Examples.SinCircle.iSup_chartDerivativeSeminorm_sinSection`), and the
  finite-atlas $`C^k` norm is $`1` for every $`k`
  ({forward}`TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinSection`).
* *The tensor $`\sin \theta \cdot d\theta^2`.* The charts of the circle differ near each point by
  translations, so the trivializations of its tangent bundle are the identity of the tangent line
  $`\mathbb{R}` ({name}`AddCircle.symmL_trivializationAt_tangent`), and so are the induced
  trivializations of $`\operatorname{Sym}^2(T\cdot S^1)`
  ({name}`AddCircle.symmetricBilinearMaps_trivializationAt_tangent_snd`). Hence the frame
  coordinates of $`\sin \theta \cdot d\theta^2` ({forward}`TauCeti.Examples.SinCircle.sinTensor`)
  are $`\sin \theta` times the form $`(v, w) \mapsto v w`
  ({forward}`TauCeti.Examples.SinCircle.mulForm`), whose norm is $`1`
  ({forward}`TauCeti.Examples.SinCircle.frameCoordinates_sinTensor`). The comparison of the section
  with its coefficient $`\sin \theta` is the identity, not a rescaling: the coordinate derivatives
  have the norms of the derivatives of $`\sin`
  ({forward}`TauCeti.Examples.SinCircle.norm_chartIteratedFDeriv_frameCoordinates_sinTensor`), and
  the derivative seminorms and the finite-atlas $`C^k` norm of $`\sin \theta \cdot d\theta^2` are
  again $`1` ({forward}`TauCeti.Examples.SinCircle.iSup_chartDerivativeSeminorm_sinTensor`,
  {forward}`TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinTensor`).
-/

public section

open Set Bundle Real TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.Examples.SinCircle

/-- The period $`2\pi` of the circle $`\mathbb{R} / 2\pi\mathbb{Z}` is positive. -/
local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ## Sections whose frame coordinates have the derivatives of {name}`sin` -/

section Generic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : AddCircle (2 * π) → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ)] {ι : Type*}
  (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens (AddCircle (2 * π))) (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆ (e i).baseSet)
  (c : ∀ i, U i) (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target) {s : Cₛ^∞⟮𝓘(ℝ); F, V⟯}

/-- For a section whose frame coordinates have, in every chart of the atlas, the coordinate
derivatives of {name}`sin`, the largest derivative seminorm of order {lean}`m` over a covering atlas
is $`1`. -/
private theorem iSup_chartDerivativeSeminorm_eq_one [Finite ι]
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i)
    (hs : ∀ i m (z : (extChartAt 𝓘(ℝ) (c i)).target),
      ‖ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) (c i) m
        (by exact_mod_cast le_top) z‖ = |iteratedDeriv m sin z|) (m : ℕ) :
    ⨆ i, (e i).chartDerivativeSeminorm (hU i) (c i) (K i) m (by exact_mod_cast le_top) s = 1 := by
  -- The point of the circle where the derivative of order `m` of `sin` has absolute value `1`.
  obtain ⟨i, hyU, hy, hyK⟩ := hK (if Even m then ((π / 2 : ℝ) : AddCircle (2 * π)) else 0)
  have : Nonempty ι := ⟨i⟩
  refine le_antisymm (ciSup_le fun i ↦ ((e i).chartDerivativeSeminorm_le_iff (hU i) (c i) (K i) m
    _ s zero_le_one).2 fun z _ ↦ (hs i m z).trans_le (abs_iteratedDeriv_sin_le_one m z)) ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
  -- The chart coordinate `z` of that point lies in `K i`, and is a lift of the point.
  set z : (extChartAt 𝓘(ℝ) (c i)).target := ⟨_, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩
  have hz : ((z : ℝ) : AddCircle (2 * π)) =
      if Even m then ((π / 2 : ℝ) : AddCircle (2 * π)) else 0 := by
    rw [← AddCircle.extChartAt_symm_apply (c i : AddCircle (2 * π))
        ((U i).extChartAt_target_subset (c i) z.property),
      ← (U i).coe_extChartAt_symm_apply (c i) z.property, (extChartAt 𝓘(ℝ) (c i)).left_inv hy]
  rw [Bundle.Trivialization.chartDerivativeSeminorm_apply, ← abs_iteratedDeriv_sin_eq_one m hz,
    ← hs i m z]
  exact ContinuousMap.norm_coe_le_norm
    ((ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) (c i) m _).restrict
      (K i : Set _)) ⟨z, hyK⟩

/-- For a section whose frame coordinates have, in every chart of the atlas, the coordinate
derivatives of {name}`sin`, the finite-atlas $`C^k` norm over a covering atlas is $`1`. -/
private theorem finiteAtlasSeminorm_eq_one [Fintype ι]
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i)
    (hs : ∀ i m (z : (extChartAt 𝓘(ℝ) (c i)).target),
      ‖ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) (c i) m
        (by exact_mod_cast le_top) z‖ = |iteratedDeriv m sin z|) (k : ℕ) :
    ContMDiffSection.finiteAtlasSeminorm e U hU c K k (by exact_mod_cast le_top) s = 1 := by
  refine le_antisymm ((ContMDiffSection.finiteAtlasSeminorm_le_iff e U hU c K k _ _
    zero_le_one).2 fun i m _ z _ ↦ (hs i m z).trans_le (abs_iteratedDeriv_sin_le_one m z)) ?_
  obtain ⟨i₀, -⟩ := hK 0
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦
    (e i).chartDerivativeSeminorm (hU i) (c i) (K i) 0 (by exact_mod_cast le_top) s)
  rw [← iSup_chartDerivativeSeminorm_eq_one e U hU c K hK hs 0, ← hi]
  exact ContMDiffSection.chartDerivativeSeminorm_le_finiteAtlasSeminorm e U hU c K k _ i
    (Nat.zero_le k) s

end Generic

/-! ### $`\sin \theta` as a section of the trivial line bundle -/

/-- The function $`\sin \theta` on the circle $`\mathbb{R} / 2\pi\mathbb{Z}`, as a smooth section of
the trivial line bundle. -/
noncomputable def sinSection : Cₛ^∞⟮𝓘(ℝ); ℝ, Bundle.Trivial (AddCircle (2 * π)) ℝ⟯ :=
  ⟨fun x ↦ sinCircle x,
    fun x ↦ (contMDiffAt_section_iff x).2 (by simpa using sinCircle.contMDiff x)⟩

/-- $`\sin \theta` as a section of the trivial line bundle has the values of $`\sin \theta`. -/
@[simp]
theorem sinSection_apply (x : AddCircle (2 * π)) : sinSection x = sinCircle x :=
  (rfl)

/-- In every trivialization in the atlas of the trivial line bundle, on every open set of the
circle, the frame coordinates of $`\sin \theta` are $`\sin \theta` itself: the section model and the
function model of $`\sin \theta` agree, with no rescaling. -/
theorem frameCoordinates_sinSection
    (e : Trivialization ℝ (π ℝ (Bundle.Trivial (AddCircle (2 * π)) ℝ))) [MemTrivializationAtlas e]
    {U : Opens (AddCircle (2 * π))} (hU : (U : Set (AddCircle (2 * π))) ⊆ e.baseSet) :
    e.frameCoordinates hU sinSection = ContMDiffMap.restrict sinCircle U := by
  obtain rfl := Bundle.Trivial.eq_trivialization _ _ e
  ext x
  simp [Bundle.Trivialization.frameCoordinates_apply]

/-- The coordinate derivatives of the frame coordinates of $`\sin \theta`, in a chart of an open set
of the circle, are the derivatives of {name}`sin`. -/
theorem norm_chartIteratedFDeriv_frameCoordinates_sinSection
    (e : Trivialization ℝ (π ℝ (Bundle.Trivial (AddCircle (2 * π)) ℝ))) [MemTrivializationAtlas e]
    {U : Opens (AddCircle (2 * π))} (hU : (U : Set (AddCircle (2 * π))) ⊆ e.baseSet) (x : U)
    (m : ℕ) (z : (extChartAt 𝓘(ℝ) x).target) :
    ‖ContMDiffMap.chartIteratedFDeriv (e.frameCoordinates hU sinSection) x m
        (by exact_mod_cast le_top) z‖ = |iteratedDeriv m sin z| := by
  rw [frameCoordinates_sinSection, ContMDiffMap.chartIteratedFDeriv_restrict_apply,
    norm_chartIteratedFDeriv_sinCircle]

/-- *Each derivative seminorm of the section $`\sin \theta` over a covering atlas is $`1`.* For a
finite chart-frame atlas of the trivial line bundle over the circle whose compact pieces $`K(i)`
cover it, the largest frame-coordinate derivative of order {lean}`m` of $`\sin \theta` over the
pieces is $`1`, for every {lean}`m`, as in the function model
({name}`TauCeti.Examples.SinCircle.iSup_chartDerivativeSeminorm_sinCircle`).
-/
theorem iSup_chartDerivativeSeminorm_sinSection {ι : Type*} [Finite ι]
    (e : ι → Trivialization ℝ (π ℝ (Bundle.Trivial (AddCircle (2 * π)) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens (AddCircle (2 * π)))
    (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆ (e i).baseSet) (c : ∀ i, U i)
    (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (m : ℕ) :
    ⨆ i, (e i).chartDerivativeSeminorm (hU i) (c i) (K i) m (by exact_mod_cast le_top)
      sinSection = 1 :=
  iSup_chartDerivativeSeminorm_eq_one e U hU c K hK
    (fun i ↦ norm_chartIteratedFDeriv_frameCoordinates_sinSection (e i) (hU i) (c i)) m

/-- *The finite-atlas $`C^k` norm of the section $`\sin \theta` is $`1`*, for every finite
chart-frame atlas of the trivial line bundle over the circle whose compact pieces cover it, and
every {lean}`k`, as in the function model
({name}`TauCeti.Examples.SinCircle.finiteAtlasSeminorm_sinCircle`). -/
theorem finiteAtlasSeminorm_sinSection {ι : Type*} [Fintype ι]
    (e : ι → Trivialization ℝ (π ℝ (Bundle.Trivial (AddCircle (2 * π)) ℝ)))
    [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens (AddCircle (2 * π)))
    (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆ (e i).baseSet) (c : ∀ i, U i)
    (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (k : ℕ) :
    ContMDiffSection.finiteAtlasSeminorm e U hU c K k (by exact_mod_cast le_top) sinSection = 1 :=
  finiteAtlasSeminorm_eq_one e U hU c K hK
    (fun i ↦ norm_chartIteratedFDeriv_frameCoordinates_sinSection (e i) (hU i) (c i)) k

/-! ### The tensor $`\sin \theta \cdot d\theta^2` -/

/-- The symmetric bilinear form $`(v, w) \mapsto v w` on the line $`\mathbb{R}`: the coordinate
expression of $`d\theta^2`. -/
noncomputable def mulForm : TauCeti.symmetricBilinearMaps ℝ ℝ ℝ :=
  ⟨ContinuousLinearMap.mul ℝ ℝ, by simp [mul_comm]⟩

/-- The form $`(v, w) \mapsto v w` takes the value {lean}`v * w`. -/
@[simp]
theorem mulForm_apply (v w : ℝ) : (mulForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) v w = v * w :=
  (rfl)

/-- The form $`(v, w) \mapsto v w` has norm $`1`. -/
theorem norm_mulForm : ‖mulForm‖ = 1 :=
  ContinuousLinearMap.opNorm_mul ℝ ℝ

/-- The tensor $`\sin \theta \cdot d\theta^2` on the circle, read in the coordinate $`\theta`, as a
smooth map to the symmetric bilinear forms on $`\mathbb{R}`. -/
noncomputable def sinTensorMap :
    C^∞⟮𝓘(ℝ), AddCircle (2 * π); 𝓘(ℝ, TauCeti.symmetricBilinearMaps ℝ ℝ ℝ),
      TauCeti.symmetricBilinearMaps ℝ ℝ ℝ⟯ :=
  ⟨fun x ↦ sinCircle x • mulForm,
    (LinearIsometry.toSpanSingleton ℝ _ norm_mulForm).toContinuousLinearMap.contMDiff.comp
      sinCircle.contMDiff⟩

/-- The tensor $`\sin \theta \cdot d\theta^2` read in the coordinate $`\theta` is $`\sin \theta`
times $`d\theta^2`. -/
@[simp]
theorem sinTensorMap_apply (x : AddCircle (2 * π)) : sinTensorMap x = sinCircle x • mulForm :=
  (rfl)

/-- The tensor $`\sin \theta \cdot d\theta^2` on the circle, a smooth section of
$`\operatorname{Sym}^2(T\cdot S^1)`.
-/
noncomputable def sinTensor :
    Cₛ^∞⟮𝓘(ℝ); TauCeti.symmetricBilinearMaps ℝ ℝ ℝ,
      fun x : AddCircle (2 * π) ↦ TauCeti.symmetricBilinearMaps ℝ (TangentSpace 𝓘(ℝ) x) ℝ⟯ :=
  ⟨fun x ↦ sinTensorMap x, fun x ↦ (contMDiffAt_section_iff x).2 <|
    (sinTensorMap.contMDiff x).congr_of_eventuallyEq <| by
      filter_upwards [(chartAt ℝ x).open_source.mem_nhds (mem_chart_source ℝ x)] with y hy
      rw [TauCeti.trivializationAt_symmetricBilinearMaps]
      exact AddCircle.symmetricBilinearMaps_trivializationAt_tangent_snd hy _⟩

/-- The tensor $`\sin \theta \cdot d\theta^2` is $`\sin \theta` times $`d\theta^2`. -/
@[simp]
theorem sinTensor_apply (x : AddCircle (2 * π)) : sinTensor x = sinTensorMap x :=
  (rfl)

/-- In the trivialization of $`\operatorname{Sym}^2(T\cdot S^1)` induced by the tangent bundle at
any point {lean}`b`, on every open set of its base set, the frame coordinates of
$`\sin \theta \cdot d\theta^2` are $`\sin \theta \cdot d\theta^2` read in the coordinate $`\theta`:
the comparison of the two models is the identity, not a rescaling. -/
theorem frameCoordinates_sinTensor (b : AddCircle (2 * π)) {U : Opens (AddCircle (2 * π))}
    (hU : (U : Set (AddCircle (2 * π))) ⊆
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) b).symmetricBilinearMaps ℝ ℝ).baseSet) :
    ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) b).symmetricBilinearMaps ℝ ℝ).frameCoordinates hU
      sinTensor = ContMDiffMap.restrict sinTensorMap U := by
  ext x
  rw [Bundle.Trivialization.frameCoordinates_apply, ContMDiffMap.restrict_apply,
    AddCircle.symmetricBilinearMaps_trivializationAt_tangent_snd (by simpa using hU x.property),
    sinTensor_apply]

/-- The coordinate derivatives of $`\sin \theta \cdot d\theta^2` read in the coordinate $`\theta`
have the norms of the derivatives of {name}`sin`, since $`d\theta^2` has norm $`1`. -/
theorem norm_chartIteratedFDeriv_sinTensorMap (x : AddCircle (2 * π)) (m : ℕ)
    (z : (extChartAt 𝓘(ℝ) x).target) :
    ‖ContMDiffMap.chartIteratedFDeriv sinTensorMap x m (by exact_mod_cast le_top) z‖ =
      |iteratedDeriv m sin z| := by
  -- Multiplying `dθ²` by a real number is a linear isometry.
  set L := LinearIsometry.toSpanSingleton ℝ _ norm_mulForm
  have hL : sinTensorMap ∘ ((↑) : ℝ → AddCircle (2 * π)) = L ∘ sin := funext fun t ↦ by
    simp [L, sinCircle_coe]
  rw [ContMDiffMap.chartIteratedFDeriv_addCircle_apply, hL,
    L.norm_iteratedFDeriv_comp_left (contDiff_sin.contDiffAt (n := ⊤)) (by exact_mod_cast le_top),
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

/-- The coordinate derivatives of the frame coordinates of $`\sin \theta \cdot d\theta^2`, in a
trivialization of $`\operatorname{Sym}^2(T\cdot S^1)` induced by the tangent bundle and a chart of
an open set of its base set, have the norms of the derivatives of {name}`sin`. -/
theorem norm_chartIteratedFDeriv_frameCoordinates_sinTensor (b : AddCircle (2 * π))
    {U : Opens (AddCircle (2 * π))}
    (hU : (U : Set (AddCircle (2 * π))) ⊆
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) b).symmetricBilinearMaps ℝ ℝ).baseSet)
    (x : U) (m : ℕ) (z : (extChartAt 𝓘(ℝ) x).target) :
    ‖ContMDiffMap.chartIteratedFDeriv
        (((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) b).symmetricBilinearMaps ℝ ℝ).frameCoordinates hU
          sinTensor) x m (by exact_mod_cast le_top) z‖ = |iteratedDeriv m sin z| := by
  rw [frameCoordinates_sinTensor, ContMDiffMap.chartIteratedFDeriv_restrict_apply,
    norm_chartIteratedFDeriv_sinTensorMap]

/-- *Each derivative seminorm of $`\sin \theta \cdot d\theta^2` over a covering atlas is $`1`.* For
finitely many trivializations of $`\operatorname{Sym}^2(T\cdot S^1)` induced by the tangent bundle,
with compact chart pieces $`K(i)` covering the circle, the largest frame-coordinate derivative of
order {lean}`m` of $`\sin \theta \cdot d\theta^2` over the pieces is $`1`, for every {lean}`m`: the
coefficient seminorms of $`\sin \theta` itself. -/
theorem iSup_chartDerivativeSeminorm_sinTensor {ι : Type*} [Finite ι] (b : ι → AddCircle (2 * π))
    (U : ι → Opens (AddCircle (2 * π)))
    (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (b i)).symmetricBilinearMaps ℝ ℝ).baseSet)
    (c : ∀ i, U i) (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (m : ℕ) :
    ⨆ i, Bundle.Trivialization.chartDerivativeSeminorm
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (b i)).symmetricBilinearMaps ℝ ℝ) (hU i) (c i) (K i)
      m (by exact_mod_cast le_top) sinTensor = 1 :=
  iSup_chartDerivativeSeminorm_eq_one _ U hU c K hK
    (fun i ↦ norm_chartIteratedFDeriv_frameCoordinates_sinTensor (b i) (hU i) (c i)) m

/-- *The finite-atlas $`C^k` norm of $`\sin \theta \cdot d\theta^2` is $`1`*, for finitely many
trivializations of $`\operatorname{Sym}^2(T\cdot S^1)` induced by the tangent bundle, with compact
chart pieces covering the circle, and every {lean}`k`: the value of the finite-atlas norm of
$`\sin \theta` in both the function and the section model. -/
theorem finiteAtlasSeminorm_sinTensor {ι : Type*} [Fintype ι] (b : ι → AddCircle (2 * π))
    (U : ι → Opens (AddCircle (2 * π)))
    (hU : ∀ i, (U i : Set (AddCircle (2 * π))) ⊆
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (b i)).symmetricBilinearMaps ℝ ℝ).baseSet)
    (c : ∀ i, U i) (K : ∀ i, Compacts (extChartAt 𝓘(ℝ) (c i)).target)
    (hK : ∀ y : AddCircle (2 * π), ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt 𝓘(ℝ) (c i)).source,
        (⟨extChartAt 𝓘(ℝ) (c i) ⟨y, hyU⟩, (extChartAt 𝓘(ℝ) (c i)).map_source hy⟩ :
          (extChartAt 𝓘(ℝ) (c i)).target) ∈ K i) (k : ℕ) :
    ContMDiffSection.finiteAtlasSeminorm
      (fun i ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (b i)).symmetricBilinearMaps ℝ ℝ) U hU c K k
      (by exact_mod_cast le_top) sinTensor = 1 :=
  finiteAtlasSeminorm_eq_one _ U hU c K hK
    (fun i ↦ norm_chartIteratedFDeriv_frameCoordinates_sinTensor (b i) (hU i) (c i)) k

end TauCeti.Examples.SinCircle
