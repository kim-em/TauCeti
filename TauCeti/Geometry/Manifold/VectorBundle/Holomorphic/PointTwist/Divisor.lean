/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Functor
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.TransverseZero
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Untwist
public import TauCeti.Topology.VectorBundle.Trivialization
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# A smooth line bundle is the bundle of a divisor

Let $`X` be a Riemann surface. For a finite list $`D` of signed points $`(x_i, s_i)` of $`X`, the
line bundle $`\mathcal{O}(D)` ({forward}`TauCeti.divisorCore`) is the trivial bundle
$`X \times \mathbb{C}` twisted at each $`x_i`, by $`x_i` when {forward_lean}`sᵢ = true` and by
$`-x_i` when {forward_lean}`sᵢ = false`; it is the line bundle of the divisor $`\Sigma \pm x_i`, of
degree $`\operatorname{divisorDegree}(D) = \Sigma \pm 1`. It is a holomorphic line bundle
({forward}`TauCeti.divisorCore.isContMDiff`), and its underlying real bundle is smooth
({forward}`TauCeti.divisorCore.contMDiffVectorBundle_real`).

This file shows that every complex line bundle $`L` over a compact Riemann surface whose underlying
real bundle is smooth is smoothly isomorphic to some $`\mathcal{O}(D)`, with $`\deg D = c_1(L)[X]`
({forward}`TauCeti.exists_contMDiff_divisorCore_equiv`). The route is that of McDuff–Salamon,
Theorem C.1.10, step 5:

* $`L` has a smooth section $`\sigma` whose finitely many zeros $`x_i` are transverse, each positive
  ({forward_lean}`εᵢ = false`) or negative ({forward_lean}`εᵢ = true`) in the sense of
  {name}`TauCeti.IsSignedTransverseZero`, with
  $`c_1(L)[X] = \Sigma (\text{if } \varepsilon_i \text{ then } -1 \text{ else } 1)`
  ({name}`TauCeti.exists_contMDiffSection_complexEulerClass_eq_sum_sign`).
* Twisting at a zero $`x` of sign $`\varepsilon` by $`-x` (positive) or $`x` (negative) removes that
  zero without changing $`\sigma` near the other zeros
  ({forward}`TauCeti.exists_untwist_section_of_finset`, built on
  {name}`TauCeti.exists_untwist_section_of_isSignedTransverseZero`), so their chart readings, hence
  their signs, are unchanged ({name}`TauCeti.preferredChartReading_eventuallyEq_of_pointTwistDiv`).
* After all zeros are removed the section vanishes nowhere, and a line bundle with a nowhere-zero
  smooth section is isomorphic to the trivial bundle ({forward}`TauCeti.contMDiff_lineCoord`).
* Twisting back with the opposite signs, cancellation ({name}`TauCeti.signedPointTwistCancelEquiv`)
  and functoriality ({name}`TauCeti.signedPointTwistEquiv`) of point twists give
  $`L \cong \mathcal{O}(\Sigma \pm x_i)`
  ({forward}`TauCeti.exists_contMDiff_divisorCore_equiv_of_section`).

The isomorphisms are families of complex linear fibre isomorphisms whose total-space maps are smooth
for the real structures; by {name}`TauCeti.bundleDiffeomorph` (after restricting scalars to
$`\mathbb{R}`) they are diffeomorphisms of total spaces with smooth inverses.

## Main definitions

* {forward}`TauCeti.divisorCore`: the coordinate core of the line bundle $`\mathcal{O}(D)` of a list
  of signed points.
* {forward}`TauCeti.divisorDegree`: the degree $`\Sigma \pm1` of a list of signed points.

## Main results

* {forward}`TauCeti.divisorCore.isContMDiff` and
  {forward}`TauCeti.divisorCore.contMDiffVectorBundle_real`: $`\mathcal{O}(D)` is a holomorphic line
  bundle whose underlying real bundle is smooth.
* {forward}`TauCeti.contMDiff_lineCoord`: a line bundle with a nowhere-zero smooth section is
  isomorphic to the trivial bundle.
* {forward}`TauCeti.exists_untwist_section_of_finset`: untwisting one of finitely many zeros.
* {forward}`TauCeti.exists_contMDiff_divisorCore_equiv_of_section`: a smooth section whose zeros are
  transverse, listed with their signs, gives $`L \cong \mathcal{O}(D)`.
* {forward}`TauCeti.exists_contMDiff_divisorCore_equiv`: every smooth complex line bundle over a
  compact Riemann surface is isomorphic to $`\mathcal{O}(D)` for a list $`D` of distinct points with
  $`\deg D = c_1(L)[X]`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem C.1.10.
* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Chapter 1, Section 1
  (divisors and line bundles).
-/

public section

noncomputable section

open Bundle Set Topology Filter
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-! ### The line bundle of a divisor -/

/-- The coordinate core of the line bundle $`\mathcal{O}(D)` of a list $`D` of signed points: the
trivial bundle for the empty list, and the point twist $`\mathcal{O}(D)(x)`
({forward_lean}`s = true`) or $`\mathcal{O}(D)(-x)` ({forward_lean}`s = false`) for $`(x, s) :: D`.
The trivial bundle is indexed by {lean}`X × Bool`, like the point twists, with the whole of
{lean}`X` as every base set and identity coordinate changes. -/
def divisorCore : List (X × Bool) → VectorBundleCore ℂ X ℂ (X × Bool)
  | [] =>
    { baseSet := fun _ ↦ univ
      isOpen_baseSet := fun _ ↦ isOpen_univ
      indexAt := fun z ↦ (z, false)
      mem_baseSet_at := mem_univ
      coordChange := fun _ _ _ ↦ ContinuousLinearMap.id ℂ ℂ
      coordChange_self := fun _ _ _ _ ↦ rfl
      continuousOn_coordChange := fun _ _ ↦ continuousOn_const
      coordChange_comp := fun _ _ _ _ _ _ ↦ rfl }
  | (x, s) :: D => signedPointTwistCore ℂ (divisorCore D).Fiber x s

theorem divisorCore_cons (x : X) (s : Bool) (D : List (X × Bool)) :
    divisorCore ((x, s) :: D) = signedPointTwistCore ℂ (divisorCore D).Fiber x s :=
  (rfl)

/-- The degree of a list of signed points: the number of points with sign {name}`true` minus the
number with sign {name}`false`. -/
def divisorDegree (D : List (X × Bool)) : ℤ :=
  (D.map fun p ↦ if p.2 then 1 else -1).sum

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
@[simp] theorem divisorDegree_nil : divisorDegree ([] : List (X × Bool)) = 0 := (rfl)

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
@[simp] theorem divisorDegree_cons (x : X) (s : Bool) (D : List (X × Bool)) :
    divisorDegree ((x, s) :: D) = (if s then 1 else -1) + divisorDegree D :=
  List.sum_cons

variable {n : ℕ∞ω} [IsManifold 𝓘(ℂ) n X]

/-- *The line bundle of a divisor is holomorphic.* The coordinate changes of $`\mathcal{O}(D)` are
$`C^n` over $`\mathcal{I}(\mathbb{C})`: those of the trivial bundle are constant, and point twists
of $`C^n` bundles are $`C^n` ({name}`TauCeti.signedPointTwistCore.isContMDiff`). For $`n = \infty`
this is the holomorphic structure of $`\mathcal{O}(D)`. -/
instance divisorCore.isContMDiff (D : List (X × Bool)) : (divisorCore D).IsContMDiff 𝓘(ℂ) n := by
  induction D with
  | nil => exact ⟨fun _ _ ↦ contMDiffOn_const⟩
  | cons p D ih =>
    obtain ⟨x, s⟩ := p
    rw [divisorCore_cons]
    exact signedPointTwistCore.isContMDiff (E := (divisorCore D).Fiber) x s

/-- The fibres of $`\mathcal{O}(D)` are real vector spaces, through the model fibre $`\mathbb{C}`.
-/
instance divisorCore.moduleRealFiber (D : List (X × Bool)) (z : X) :
    Module ℝ ((divisorCore D).Fiber z) :=
  (divisorCore D).moduleFiberRestrictScalars ℝ z

instance divisorCore.isScalarTowerRealFiber (D : List (X × Bool)) (z : X) :
    IsScalarTower ℝ ℂ ((divisorCore D).Fiber z) :=
  (divisorCore D).scalarTowerFiberRestrictScalars ℝ z

local instance instVectorBundleRealDivisorCore (D : List (X × Bool)) :
    VectorBundle ℝ ℂ (divisorCore D).Fiber :=
  (divisorCore D).vectorBundleRestrictScalars ℝ

/-- *The line bundle of a divisor is real smooth.* The underlying real bundle of $`\mathcal{O}(D)`
is a $`C^n` vector bundle over the real manifold underlying {lean}`X`: the trivial bundle has
identity coordinate changes, and point twists of real-$`C^n` bundles are real $`C^n`
({name}`TauCeti.signedPointTwistCore.contMDiffVectorBundle_real`). -/
instance divisorCore.contMDiffVectorBundle_real (D : List (X × Bool)) :
    ContMDiffVectorBundle n ℂ (divisorCore D).Fiber 𝓘(ℝ, ℂ) := by
  induction D with
  | nil =>
    -- The coordinate changes of the trivial core are the identity.
    exact (divisorCore []).contMDiffVectorBundle_restrictScalars_of_contMDiffOn_coordChange ℝ
      fun _ _ ↦ contMDiffOn_const.congr fun _ _ ↦ rfl
  | cons p D ih =>
    obtain ⟨x, s⟩ := p
    exact signedPointTwistCore.contMDiffVectorBundle_real (E := (divisorCore D).Fiber) x s

/-! ### Sections without zeros -/

section Trivial

variable {L : X → Type} [∀ z, AddCommGroup (L z)] [∀ z, Module ℂ (L z)] [∀ z, Module ℝ (L z)]
  [∀ z, IsScalarTower ℝ ℂ (L z)] [∀ z, TopologicalSpace (L z)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealDivisor : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

omit [IsManifold 𝓘(ℂ) n X] in
/-- The fibre of $`\mathcal{O}(0)` at $`z` is $`\mathbb{C}` by definition
({name}`VectorBundleCore.Fiber`), and every chart of $`\mathcal{O}(0)` is the identity on it: the
coordinate changes of {lean}`divisorCore (X := X) []` are the identity. -/
theorem divisorCore_nil_trivializationAt_snd (z₀ : X) (q : TotalSpace ℂ (divisorCore []).Fiber) :
    (trivializationAt ℂ (divisorCore []).Fiber z₀ q).2 = q.snd :=
  (rfl)

variable [ContMDiffVectorBundle n ℂ L 𝓘(ℝ, ℂ)]

/-- *A line bundle with a nowhere-zero section is trivial.* If {lean}`σ` is a real-$`C^n` section of
a real-$`C^n` complex line bundle {lean}`L` without zeros, the coordinates
{lean}`fun z ↦ VectorBundle.lineCoord (Module.finrank_self ℂ) (hσ₀ z)` along {lean}`σ`, as fiber
isomorphisms of {lean}`L` with the trivial bundle $`\mathcal{O}(0)`, are real $`C^n` on total
spaces. -/
theorem contMDiff_lineCoord {σ : ∀ z, L z}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n fun z ↦ TotalSpace.mk' ℂ z (σ z))
    (hσ₀ : ∀ z, σ z ≠ 0) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n
      fun p : TotalSpace ℂ L ↦ TotalSpace.mk' ℂ (E := (divisorCore []).Fiber) p.proj
        (VectorBundle.lineCoord (Module.finrank_self ℂ) (hσ₀ p.proj) p.snd) := by
  have : IsManifold 𝓘(ℝ, ℂ) n X := IsManifold.restrictScalars ℝ ‹_›
  -- The inverse family `w ↦ w • σ z`, from the fibers of `𝒪(0)`, which are `ℂ` by definition.
  let e : ∀ z, (divisorCore []).Fiber z ≃L[ℝ] L z := fun z ↦
    ((VectorBundle.lineCoord (Module.finrank_self ℂ) (hσ₀ z)).restrictScalars' ℝ).symm
  have he (z : X) (w : ℂ) : e z w = w • σ z :=
    (congrFun (ContinuousLinearEquiv.coe_restrictScalars'_symm (R := ℝ)
      (VectorBundle.lineCoord (Module.finrank_self ℂ) (hσ₀ z))) w).trans
      (VectorBundle.lineCoord_symm_apply (Module.finrank_self ℂ) (hσ₀ z) w)
  have he' (z : X) (v : L z) :
      (e z).symm v = VectorBundle.lineCoord (Module.finrank_self ℂ) (hσ₀ z) v :=
    congrFun (ContinuousLinearEquiv.coe_restrictScalars' (R := ℝ)
      (VectorBundle.lineCoord (Module.finrank_self ℂ) (hσ₀ z))) v
  -- It is smooth: in a chart of `L` it is `w` times the reading of `σ`.
  have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n
      fun p : TotalSpace ℂ (divisorCore []).Fiber ↦ TotalSpace.mk' ℂ (E := L) p.proj
        (e p.proj p.snd) := by
    intro p
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_proj _, ?_⟩
    have hw := (Bundle.contMDiffAt_totalSpace_iff.mp
      (contMDiffAt_id (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (x := p) (n := n))).2
    have hg := (((trivializationAt ℂ L p.proj).contMDiffAt_section_iff
      (mem_baseSet_trivializationAt ℂ L p.proj)).1 (hσ p.proj)).comp p (contMDiffAt_proj _)
    refine (((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).contMDiff.contMDiffAt.comp p
      hw).clm_apply hg).congr_of_eventuallyEq ?_
    filter_upwards [(FiberBundle.continuous_proj ℂ _).continuousAt.preimage_mem_nhds
      ((trivializationAt ℂ L p.proj).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt ℂ L p.proj))] with q hq
    simp only [Function.comp_apply, ContinuousLinearMap.lsmul_apply, id_eq]
    -- `q.snd` is its own coordinate in `𝒪(0)` (`divisorCore_nil_trivializationAt_snd`).
    rw [← divisorCore_nil_trivializationAt_snd p.proj q, he,
      (trivializationAt ℂ L p.proj).linear ℂ hq |>.map_smul]
  refine (contMDiff_bundle_symm e h).congr fun p ↦ ?_
  rw [he']

end Trivial

/-! ### Untwisting the zeros one at a time -/

section Assembly

variable {L : X → Type} [∀ z, AddCommGroup (L z)] [∀ z, Module ℂ (L z)] [∀ z, Module ℝ (L z)]
  [∀ z, IsScalarTower ℝ ℂ (L z)] [∀ z, TopologicalSpace (L z)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealDivisorAssembly {L : X → Type} [∀ z, AddCommGroup (L z)]
    [∀ z, Module ℂ (L z)] [∀ z, Module ℝ (L z)] [∀ z, IsScalarTower ℝ ℂ (L z)]
    [∀ z, TopologicalSpace (L z)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

local instance instVectorBundleRealSignedPointTwistCoreDivisor (x : X) (s : Bool) :
    VectorBundle ℝ ℂ (signedPointTwistCore ℂ L x s).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

variable [T2Space X] [IsManifold 𝓘(ℂ) ∞ X] [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)]

/-- *Untwisting one zero among finitely many.* Let {lean}`σ` be a smooth section of {lean}`L` whose
zeros are {lean}`x` and the points of a finite set {lean}`x ∉ S`, with {lean}`x` transverse of sign
{lean}`s`. Then the signed point twist $`L(-x)` ({lean}`s = false`) or $`L(x)` ({lean}`s = true`)
has a smooth section $`\tau` whose zeros are exactly the points of {lean}`S`, and which near every
point of {lean}`S` is {lean}`σ`, read in {lean}`L` through {name}`pointTwistDiv`. -/
theorem exists_untwist_section_of_finset {x : X} {S : Finset X} (hxS : x ∉ S) {σ : ∀ z, L z}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun z ↦ TotalSpace.mk' ℂ z (σ z))
    (hZ : ∀ z, σ z = 0 ↔ z = x ∨ z ∈ S) {s : Bool} (hx : IsSignedTransverseZero σ x s) :
    ∃ τ : ∀ z, (signedPointTwistCore ℂ L x s).Fiber z,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun z ↦ TotalSpace.mk' ℂ z (τ z)) ∧
        (∀ z, τ z = 0 ↔ z ∈ S) ∧ ∀ y ∈ S, ∀ᶠ z in 𝓝 y, pointTwistDiv ℂ L x z (τ z) = σ z := by
  -- Disjoint open neighbourhoods `U` of `x` and `W` of `S`; the untwisting happens inside `U`.
  obtain ⟨U, W, hU, hW, hxU, hSW, hUW⟩ := SeparatedNhds.of_singleton_finset hxS
  have hxU' : x ∈ U := hxU rfl
  have hUS : ∀ z ∈ U, z ∉ S := fun z hz hzS ↦ hUW.notMem_of_mem_left hz (hSW hzS)
  obtain ⟨τ, hτ, hτU, hτσ⟩ := exists_untwist_section_of_isSignedTransverseZero hσ
    ((hZ x).2 (Or.inl rfl)) (hU.mem_nhds hxU')
    (fun z hz h0 ↦ ((hZ z).1 h0).resolve_right (hUS z hz)) hx
  refine ⟨τ, hτ, fun z ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hz : z ∈ U
    · exact ⟨fun h ↦ (hτU z hz h).elim, fun h ↦ (hUS z hz h).elim⟩
    · have hzx : z ≠ x := fun h ↦ hz (h ▸ hxU')
      have h := pointTwistDiv_eq_zero_iff (F := ℂ) (E := L) (x := x) (z := z) (τ z)
      rw [hτσ z hz, hZ z] at h
      simp only [hzx, false_or] at h
      exact h.symm
  · filter_upwards [hW.mem_nhds (hSW hy)] with z hz
    exact hτσ z fun hzU ↦ hUW.notMem_of_mem_left hzU hz

/-- *A section with signed transverse zeros identifies a line bundle with $`\mathcal{O}(D)`.* Let
{lean}`σ` be a smooth section of {lean}`L` whose zeros are the distinct points $`x_i` of a list
{lean}`l` of pairs $`(x_i, \varepsilon_i)`, each transverse of sign $`\varepsilon_i`. Then {lean}`L`
is isomorphic to $`\mathcal{O}(\Sigma \pm x_i)`, with $`+x_i` at the positive zeros
({forward_lean}`εᵢ = false`) and $`-x_i` at the negative ones, by complex linear fibre isomorphisms
which are smooth on total spaces. -/
theorem exists_contMDiff_divisorCore_equiv_of_section (l : List (X × Bool))
    (hl : (l.map Prod.fst).Nodup) {σ : ∀ z, L z}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun z ↦ TotalSpace.mk' ℂ z (σ z))
    (hZ : ∀ z, σ z = 0 ↔ z ∈ l.map Prod.fst) (hT : ∀ p ∈ l, IsSignedTransverseZero σ p.1 p.2) :
    ∃ e : ∀ z, L z ≃L[ℂ] (divisorCore (l.map fun p ↦ (p.1, !p.2))).Fiber z,
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun p : TotalSpace ℂ L ↦
        TotalSpace.mk' ℂ (E := (divisorCore (l.map fun p ↦ (p.1, !p.2))).Fiber) p.proj
          (e p.proj p.snd) := by
  induction l generalizing L with
  | nil =>
    -- No zeros: `σ` trivializes `L`.
    have hσ₀ : ∀ z, σ z ≠ 0 := fun z h ↦ by simpa using (hZ z).1 h
    exact ⟨fun z ↦ VectorBundle.lineCoord (Module.finrank_self ℂ) (hσ₀ z),
      contMDiff_lineCoord hσ hσ₀⟩
  | cons p l ih =>
    classical
    obtain ⟨x, s⟩ := p
    rw [List.forall_mem_cons] at hT
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hl hZ ⊢
    -- Untwist the zero at `x` in `L(±x)`; the other zeros and their signs are unchanged.
    obtain ⟨τ, hτ, hτZ, hτσ⟩ := exists_untwist_section_of_finset
      (S := (l.map Prod.fst).toFinset) (by simpa using hl.1) hσ (by simpa using hZ) hT.1
    have hne : ∀ q ∈ l, q.1 ≠ x := fun q hq h ↦ hl.1 (h ▸ List.mem_map_of_mem hq)
    obtain ⟨e, he⟩ := ih hl.2 hτ (fun z ↦ by simpa using hτZ z) fun q hq ↦ (hT.2 q hq).congr
      (preferredChartReading_eventuallyEq_of_pointTwistDiv (hne q hq)
        (hτσ q.1 (List.mem_toFinset.2 (List.mem_map_of_mem hq)))).symm
    -- `L ≅ L(±x)(∓x) ≅ 𝒪(D')(∓x)`, by cancellation and functoriality.
    refine ⟨fun z ↦ (signedPointTwistCancelEquiv ℂ L x s z).symm.trans
      (signedPointTwistEquiv ℂ ℂ x (!s) e z), ((contMDiff_signedPointTwistEquiv x (!s) he).comp
        (signedPointTwistCancelDiffeomorph ℂ L 𝓘(ℝ, ℂ) x s).symm.contMDiff).congr fun p ↦ ?_⟩
    rw [Function.comp_apply, signedPointTwistCancelDiffeomorph_symm_apply]
    -- The twist of `𝒪(D')` at `x` is `𝒪((x, !s) :: D')` (`divisorCore_cons`), so the composite
    -- fiber map is applied in two steps.
    exact congrArg (TotalSpace.mk' ℂ p.proj) (ContinuousLinearEquiv.trans_apply _ _ _)

open Classical in
/-- *Every smooth line bundle is the bundle of a divisor.* Let {lean}`L` be a complex line bundle
with fibre $`\mathbb{C}` over a compact Riemann surface {lean}`X`, whose underlying real bundle is
smooth. Then there is a list $`D` of signed points of {lean}`X`, with distinct points, and complex
linear fibre isomorphisms $`L z \simeq \mathcal{O}(D) z` which are smooth on total spaces, such that
the degree of $`D` is the Euler number $`c_1(L)[X]` of {lean}`L` with its complex orientation. -/
theorem exists_contMDiff_divisorCore_equiv [CompactSpace X] :
    ∃ (D : List (X × Bool)) (e : ∀ z, L z ≃L[ℂ] (divisorCore D).Fiber z),
      (D.map Prod.fst).Nodup ∧
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun p : TotalSpace ℂ L ↦
        TotalSpace.mk' ℂ (E := (divisorCore D).Fiber) p.proj (e p.proj p.snd)) ∧
      ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
          (complexEulerClass ℂ L (r := 0) (Module.finrank_self ℂ))).down = divisorDegree D := by
  obtain ⟨σ, hZ, ε, hT, hc⟩ := exists_contMDiffSection_complexEulerClass_eq_sum_sign (L := L)
  -- The zeros of `σ`, each with its sign.
  set l := hZ.toFinset.toList.map fun z ↦ (z, ε z)
  have hl : l.map Prod.fst = hZ.toFinset.toList := by simp [l, Function.comp_def]
  obtain ⟨e, he⟩ := exists_contMDiff_divisorCore_equiv_of_section l
    (hl ▸ Finset.nodup_toList _) σ.contMDiff (fun z ↦ by simp [hl])
    fun p hp ↦ by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
      exact hT z (by simpa using hz)
  refine ⟨_, e, by simpa [l, Function.comp_def] using Finset.nodup_toList hZ.toFinset, he, ?_⟩
  rw [hc, divisorDegree, ← Finset.sum_map_toList]
  simp only [l, List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun z _ ↦ by cases ε z <;> rfl)

end Assembly

end TauCeti
