/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
public import TauCeti.Analysis.Normed.Operator.Nuclear
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
import TauCeti.Analysis.Normed.Module.TensorProduct.IntegralBilinearForm
import TauCeti.Analysis.Normed.Module.TensorProduct.Series
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# The approximation property and completed tensor products

Let $`E` and $`F` be normed spaces over $`\mathbb{R}` or $`\mathbb{C}`. The elementary functionals
$`x \otimes y \mapsto f(x) \cdot g(y)`, for $`f \in E^*` and $`g \in F^*`, are bounded for the
injective norm, so they factor through the contraction
$`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F`. This file proves Grothendieck's
equivalences between the approximation property and the injectivity of this contraction:

* if $`E` or $`F` has the approximation property, the elementary functionals separate the points of
  $`E \hat{\otimes}_\pi F`, so the contraction
  $`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F` is injective;
* conversely, a normed space $`E` has the approximation property as soon as the tensor trace
  $`E^* \hat{\otimes}_\pi E \to \mathbb{k}` vanishes on the kernel of
  $`E^* \hat{\otimes}_\pi E \to E^* \hat{\otimes}_\varepsilon E`, and in particular as soon as
  $`F \hat{\otimes}_\pi E \to F \hat{\otimes}_\varepsilon E` is injective for $`F = E^*` (hence iff
  it is injective for every Banach space $`F`);
* when $`E` is a Banach space, $`E` has the approximation property iff the canonical operator from
  $`E^* \hat{\otimes}_\pi E` to the space of continuous $`\mathbb{k}`-linear maps $`E \to E` is
  injective, iff the tensor trace vanishes on its kernel (supplying the hypothesis for
  {name}`TauCeti.NuclearOperator.trace`), and iff every nuclear representation
  $`\sum_n f(n)(v) \cdot x(n) = 0` ($`\sum_n \|f(n)\| \cdot \|x(n)\| < \infty`) of the zero operator
  has scalar trace $`\sum_n f(n)(x(n)) = 0`.

For the forward implication, write $`u = \sum_n x(n) \otimes y(n)` with $`\sum_n \|x(n)\|` finite
and $`y n \to 0`, and let $`B` be a bounded bilinear form on $`E \times F`. If $`F` has the
approximation property, there is a finite-rank operator $`R` on $`F` within $`\delta` of the
identity on the compact set $`\{y(n)\} \cup \{0\}`. The form $`(x, y) \mapsto B(x)(R(y))` is a
finite sum of elementary forms, so it vanishes on $`u` when all elementary functionals do, while it
differs from $`B` on $`u` by at most $`\|B\| \cdot \delta \cdot \sum_n \|x(n)\|`.

For the converse, Grothendieck's compactness lemma places any compact subset $`K \subseteq E` inside
the closed convex hull of a null sequence $`x : \mathbb{N} \to E`. Evaluating bounded endomorphisms
of $`E` along $`x` maps the space of continuous $`\mathbb{k}`-linear maps $`E \to E` into
$`C_0(\mathbb{N}, E)`, whose continuous dual is $`\mathcal{l}^1(\mathbb{N}, E^*)`. A functional
$`\Lambda` on $`C_0(\mathbb{N}, E)` vanishing on the images of all finite-rank operators has
summable coordinate functionals $`f(n) = \Lambda \circ \operatorname{singleCLM}(\mathbb{k}, n)`,
so $`u = \sum_n f(n) \otimes x(n)` defines an element of
$`E^* \hat{\otimes}_\pi E` annihilated by all rank-one forms $`f \otimes y \mapsto f(v) \cdot g(y)`
($`v \in E`, $`g \in E^*`), hence in the kernel of
$`E^* \hat{\otimes}_\pi E \to E^* \hat{\otimes}_\varepsilon E`. Vanishing of the trace gives
$`\Lambda(x) = \sum_n f(n)(x(n)) = 0`, and Hahn–Banach in $`C_0(\mathbb{N}, E)` produces a
finite-rank operator approximating the identity uniformly along $`x`, hence on $`K`. Neither
completeness of $`E` nor any choice of basis is used in the tensor characterizations.

## Main results

* {forward}`TauCeti.CompletedProjectiveTensor.eq_zero_of_hasApproximationProperty_right` and its
  left-hand counterpart: if $`F`, or $`E`, has the approximation property, an element of
  $`E \hat{\otimes}_\pi F` on which every elementary functional vanishes is zero.
* {forward (full := TauCeti.CompletedProjectiveTensor.injective_toCompletedInjectiveTensor_of_hasApproximationProperty_right)}`CompletedProjectiveTensor.injective_toCompletedInjectiveTensor_of_hasApproximationProperty_right`
  and its left-hand counterpart: the contraction
  $`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F` is injective when $`F` or $`E` has the
  approximation property.
* {forward}`TauCeti.CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty`
  and
  {forward}`TauCeti.CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty_strongDual`:
  the canonical operator from $`E^* \hat{\otimes}_\pi F` to the space of
  continuous $`\mathbb{k}`-linear maps $`E \to F` is injective when $`F` or $`E^*` has the
  approximation property.
* {forward}`TauCeti.hasApproximationProperty_of_trace_eq_zero` and
  {forward}`TauCeti.hasApproximationProperty_iff_trace_eq_zero`: $`E` has the approximation property
  iff the tensor trace $`E^* \hat{\otimes}_\pi E \to \mathbb{k}` vanishes on the kernel of
  $`E^* \hat{\otimes}_\pi E \to E^* \hat{\otimes}_\varepsilon E`.
* {forward}`TauCeti.hasApproximationProperty_iff_injective_toCompletedInjectiveTensor_strongDual`
  and {forward}`TauCeti.hasApproximationProperty_iff_forall_injective_toCompletedInjectiveTensor`:
  $`E` has the approximation property iff
  $`E^* \hat{\otimes}_\pi E \to E^* \hat{\otimes}_\varepsilon E` is injective, iff
  $`F \hat{\otimes}_\pi E \to F \hat{\otimes}_\varepsilon E` is injective for every Banach space
  $`F` (and symmetrically $`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F`); consequently
  {forward}`TauCeti.HasApproximationProperty.of_strongDual` transfers the approximation property
  from $`E^*` to $`E`.
* {forward}`TauCeti.hasApproximationProperty_iff_injective_toContinuousLinearMap`,
  {forward}`TauCeti.hasApproximationProperty_iff_trace_eq_zero_of_toContinuousLinearMap_eq_zero`,
  and {forward}`TauCeti.hasApproximationProperty_iff_tsum_apply_eq_zero`: for a Banach space $`E`,
  the canonical-operator, nuclear-trace, and nuclear-series characterizations of the approximation
  property.
* {forward}`TauCeti.CompletedProjectiveTensor.summable_coe_comp_singleCLM_tmul`: for a null sequence
  $`x`, the summable series $`\sum_n f_n \otimes x(n)` built from the coordinate functionals $`f_n`
  of a functional on $`C_0(\mathbb{N}, E)`.

## References

* A. Grothendieck, _Produits tensoriels topologiques et espaces nucléaires_, Mem. Amer. Math.
  Soc. *16* (1955), Chap. I, §5, Théorème 6.
* R. A. Ryan, _Introduction to Tensor Products of Banach Spaces_, Springer, 2002, Theorem 4.3.
-/

public section

open Filter Set
open scoped TensorProduct Topology ZeroAtInfty

namespace TauCeti.CompletedProjectiveTensor

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If every elementary functional vanishes on {lean}`u`, then so does the functional induced by
$`(x, y) \mapsto B(x)(R(y))` for a finite-rank operator {lean}`R`, which is a finite sum of
elementary functionals. -/
private theorem liftIsometry_bilinearComp_eq_zero {u : CompletedProjectiveTensor 𝕜 E F}
    (hu : ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F),
      liftIsometry 𝕜 E F 𝕜 (f.smulRight g) u = 0)
    (B : E →L[𝕜] F →L[𝕜] 𝕜) {R : F →L[𝕜] F} (hR : R.toLinearMap.HasFiniteRange) :
    liftIsometry 𝕜 E F 𝕜 (B.bilinearComp (ContinuousLinearMap.id 𝕜 E) R) u = 0 := by
  obtain ⟨⟨w⟩, rfl⟩ := (InjectiveTensor.mem_range_toOperator_iff R).2 hR
  simp only [LinearIsometry.coe_toLinearMap, InjectiveTensor.toOperator_mk]
  clear hR
  induction w with
  | tmul g z =>
    have : B.bilinearComp (ContinuousLinearMap.id 𝕜 E) (TensorProduct.toOperator (g ⊗ₜ z)) =
        (B.flip z).smulRight g := by
      ext x y
      simp [mul_comm]
    rw [this]
    exact hu _ _
  | add w w' hw hw' =>
    have : B.bilinearComp (ContinuousLinearMap.id 𝕜 E) (TensorProduct.toOperator (w + w')) =
        B.bilinearComp (ContinuousLinearMap.id 𝕜 E) (TensorProduct.toOperator w) +
          B.bilinearComp (ContinuousLinearMap.id 𝕜 E) (TensorProduct.toOperator w') := by
      ext x y
      simp
    rw [this, map_add]
    simp [hw, hw']

/-- *Elementary functionals separate points under the approximation property.* If {lean}`F` has the
approximation property, an element of $`E \hat{\otimes}_\pi F` on which every functional
$`x \otimes y \mapsto f(x) \cdot g(y)` vanishes is zero. -/
theorem eq_zero_of_hasApproximationProperty_right (hF : HasApproximationProperty 𝕜 F)
    {u : CompletedProjectiveTensor 𝕜 E F}
    (hu : ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F),
      liftIsometry 𝕜 E F 𝕜 (f.smulRight g) u = 0) :
    u = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun Λ ↦ ?_
  obtain ⟨B, rfl⟩ := (liftIsometry 𝕜 E F 𝕜).surjective Λ
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_hasSum_tmul_tendsto_zero u
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set S := ∑' n, ‖x n‖
  set δ := ε / ((‖B‖ + 1) * (S + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  -- A finite-rank operator `R` within `δ` of the identity on the compact set `{y n} ∪ {0}`.
  obtain ⟨R, hR, hRy⟩ := hasApproximationProperty_iff.1 hF _ hy.isCompact_insert_range δ hδ
  -- The form `(x, y) ↦ B x y - B x (R y)` takes the same value as `B` on `u`, and is small on
  -- each term of the series.
  have hsum : HasSum (fun n ↦ B (x n) (y n - R (y n))) (liftIsometry 𝕜 E F 𝕜 B u) := by
    have h := hxy.map (liftIsometry 𝕜 E F 𝕜 (B - B.bilinearComp (ContinuousLinearMap.id 𝕜 E) R))
      (ContinuousLinearMap.continuous _)
    rw [LinearIsometryEquiv.map_sub, sub_apply,
      liftIsometry_bilinearComp_eq_zero hu B hR, sub_zero] at h
    simpa [Function.comp_def] using h
  have hbound (n : ℕ) : ‖B (x n) (y n - R (y n))‖ ≤ ‖B‖ * δ * ‖x n‖ := by
    have hn : ‖y n - R (y n)‖ ≤ δ := by
      rw [norm_sub_rev]
      exact (hRy _ (mem_insert_of_mem _ (mem_range_self n))).le
    calc ‖B (x n) (y n - R (y n))‖ ≤ ‖B‖ * ‖x n‖ * ‖y n - R (y n)‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖x n‖ * δ := by gcongr
      _ = ‖B‖ * δ * ‖x n‖ := by ring
  calc ‖liftIsometry 𝕜 E F 𝕜 B u‖ ≤ ‖B‖ * δ * S :=
        hsum.norm_le_of_bounded (hx.hasSum.mul_left (‖B‖ * δ)) hbound
    _ = δ * (‖B‖ * S) := by ring
    _ ≤ δ * ((‖B‖ + 1) * (S + 1)) := by gcongr <;> linarith
    _ = 0 + ε := by rw [hδ_def, div_mul_cancel₀ _ (by positivity), zero_add]

/-- If {lean}`E` has the approximation property, an element of $`E \hat{\otimes}_\pi F` on which
every functional $`x \otimes y \mapsto f(x) \cdot g(y)` vanishes is zero. -/
theorem eq_zero_of_hasApproximationProperty_left (hE : HasApproximationProperty 𝕜 E)
    {u : CompletedProjectiveTensor 𝕜 E F}
    (hu : ∀ (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F),
      liftIsometry 𝕜 E F 𝕜 (f.smulRight g) u = 0) :
    u = 0 := by
  have hcomm (f : StrongDual 𝕜 E) (g : StrongDual 𝕜 F) :
      liftIsometry 𝕜 F E 𝕜 (g.smulRight f) (comm 𝕜 E F u) =
        liftIsometry 𝕜 E F 𝕜 (f.smulRight g) u := by
    have h : liftIsometry 𝕜 F E 𝕜 (g.smulRight f) ∘L
        (comm 𝕜 E F).toContinuousLinearEquiv.toContinuousLinearMap =
          liftIsometry 𝕜 E F 𝕜 (f.smulRight g) :=
      continuousLinearMap_ext fun x y ↦ by simp [comm_coe, mul_comm]
    exact congr($h u)
  have h := eq_zero_of_hasApproximationProperty_right hE (u := comm 𝕜 E F u)
    fun g f ↦ (hcomm f g).trans (hu f g)
  rwa [LinearIsometryEquiv.map_eq_zero_iff] at h

/-- If {lean}`F` has the approximation property, the contraction
$`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F` is injective.
-/
theorem injective_toCompletedInjectiveTensor_of_hasApproximationProperty_right
    (hF : HasApproximationProperty 𝕜 F) :
    Function.Injective (toCompletedInjectiveTensor 𝕜 E F) :=
  (injective_iff_map_eq_zero _).2 fun _ hu ↦
    eq_zero_of_hasApproximationProperty_right hF
      (liftIsometry_smulRight_eq_zero_of_toCompletedInjectiveTensor_eq_zero hu)

/-- If {lean}`E` has the approximation property, the contraction
$`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F` is injective.
-/
theorem injective_toCompletedInjectiveTensor_of_hasApproximationProperty_left
    (hE : HasApproximationProperty 𝕜 E) :
    Function.Injective (toCompletedInjectiveTensor 𝕜 E F) :=
  (injective_iff_map_eq_zero _).2 fun _ hu ↦
    eq_zero_of_hasApproximationProperty_left hE
      (liftIsometry_smulRight_eq_zero_of_toCompletedInjectiveTensor_eq_zero hu)

section Operator

variable [CompleteSpace F]

/-- If the Banach space {lean}`F` has the approximation property, the canonical operator from
$`E^* \hat{\otimes}_\pi F` to the space of continuous $`\mathbb{k}`-linear maps $`E \to F` is
injective: every nuclear operator $`E \to F` has a unique representing tensor. -/
theorem injective_toContinuousLinearMap_of_hasApproximationProperty
    (hF : HasApproximationProperty 𝕜 F) :
    Function.Injective (toContinuousLinearMap 𝕜 E F) :=
  injective_toContinuousLinearMap_iff.2
    (injective_toCompletedInjectiveTensor_of_hasApproximationProperty_right hF)

/-- If the dual $`E^*` has the approximation property, the canonical operator from
$`E^* \hat{\otimes}_\pi F` to the space of continuous $`\mathbb{k}`-linear maps $`E \to F` is
injective: every nuclear operator $`E \to F` has a unique representing tensor. -/
theorem injective_toContinuousLinearMap_of_hasApproximationProperty_strongDual
    (hE : HasApproximationProperty 𝕜 (StrongDual 𝕜 E)) :
    Function.Injective (toContinuousLinearMap 𝕜 E F) :=
  injective_toContinuousLinearMap_iff.2
    (injective_toCompletedInjectiveTensor_of_hasApproximationProperty_left hE)

end Operator

end TauCeti.CompletedProjectiveTensor

/-! ### Grothendieck's tensor and trace characterizations -/

namespace TauCeti

section Normed

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

open ZeroAtInftyContinuousMap in
/-- For a null sequence {lean}`x` and a functional {lean}`Λ` on $`C_0(\mathbb{N}, E)`, the series
$`\sum_n f_n \otimes x(n)` of the coordinate functionals
$`f_n = \Lambda \circ \operatorname{singleCLM}(\mathbb{k}, n)` is summable in
$`E^* \hat{\otimes}_\pi E`, since $`C_0(\mathbb{N}, E)^* = \mathcal{l}^1(\mathbb{N}, E^*)`. -/
theorem CompletedProjectiveTensor.summable_coe_comp_singleCLM_tmul {x : ℕ → E}
    (hx : Tendsto x atTop (𝓝 0)) (Λ : StrongDual 𝕜 C₀(ℕ, E)) :
    Summable fun n ↦
      ((⟨Λ.comp (singleCLM 𝕜 n) ⊗ₜ x n⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :
        CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E) := by
  obtain ⟨C, hC⟩ := hx.norm.bddAbove_range
  exact summable_coe_tmul 𝕜 <| .of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (norm_nonneg _))
    ((summable_norm_comp_singleCLM Λ).mul_right C)

open CompletedProjectiveTensor ZeroAtInftyContinuousMap in
/-- If the tensor trace $`E^* \hat{\otimes}_\pi E \to \mathbb{k}` vanishes on the kernel of
$`E^* \hat{\otimes}_\pi E \to E^* \hat{\otimes}_\varepsilon E`, then the identity of {lean}`E` can
be approximated uniformly along any null sequence $`x : \mathbb{N} \to E` by bounded finite-rank
endomorphisms. -/
private theorem exists_hasFiniteRange_forall_norm_sub_lt_of_trace_eq_zero
    (htrace : ∀ u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E,
      toCompletedInjectiveTensor 𝕜 (StrongDual 𝕜 E) E u = 0 → trace 𝕜 E u = 0)
    {x : ℕ → E} (hx : Tendsto x atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ∈ {R : E →L[𝕜] E | R.toLinearMap.HasFiniteRange}, ∀ n, ‖R (x n) - x n‖ < δ := by
  set L := evalNullSeq 𝕜 E hx with hL
  set S : Submodule 𝕜 C₀(ℕ, E) := ((InjectiveTensor.toOperator 𝕜 E E).toLinearMap.range).map L
  -- Any functional `Λ` on `C₀(ℕ, E)` annihilating `S` corresponds to a tensor in `E* ⊗̂π E` whose
  -- image in `E* ⊗̂ε E` vanishes, so its trace `Λ (L id) = ∑ n, Λ_n (x n)` is zero.
  have hmem : L (ContinuousLinearMap.id 𝕜 E) ∈ S.topologicalClosure := by
    rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
    intro Λ hΛ
    obtain ⟨u, hu⟩ := summable_coe_comp_singleCLM_tmul hx Λ
    set f : ℕ → StrongDual 𝕜 E := fun n ↦ Λ.comp (singleCLM 𝕜 n)
    have hu0 : toCompletedInjectiveTensor 𝕜 (StrongDual 𝕜 E) E u = 0 := by
      refine toCompletedInjectiveTensor_strongDual_eq_zero_iff.2 fun v g ↦ ?_
      have hmemS : L (g.smulRight v) ∈ S :=
        ⟨g.smulRight v, ⟨⟨g ⊗ₜ v⟩, by simp⟩, rfl⟩
      have h₁ : HasSum (fun n ↦ g (x n) * f n v)
          (liftIsometry 𝕜 (StrongDual 𝕜 E) E 𝕜
            ((NormedSpace.inclusionInDoubleDual 𝕜 E v).smulRight g) u) := by
        simpa [mul_comm, f] using (liftIsometry 𝕜 (StrongDual 𝕜 E) E 𝕜
          ((NormedSpace.inclusionInDoubleDual 𝕜 E v).smulRight g)).hasSum hu
      have h₂ : HasSum (fun n ↦ g (x n) * f n v) (Λ (L (g.smulRight v))) := by
        simpa [hL, f] using hasSum_comp_singleCLM Λ (L (g.smulRight v))
      exact (h₁.unique h₂).trans (hΛ _ hmemS)
    have htr := hasSum_trace hu
    have hid : HasSum (fun n ↦ f n (x n)) (Λ (L (ContinuousLinearMap.id 𝕜 E))) := by
      simpa [hL, f] using hasSum_comp_singleCLM Λ (L (ContinuousLinearMap.id 𝕜 E))
    exact (hid.unique htr).trans (htrace u hu0)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.map_coe] at hmem
  obtain ⟨R, hR, hRx⟩ := exists_mem_forall_norm_sub_lt_of_mem_closure hx hmem hδ
  exact ⟨R, (InjectiveTensor.mem_range_toOperator_iff R).1 hR, hRx⟩

/-- If the tensor trace $`E^* \hat{\otimes}_\pi E \to \mathbb{k}` vanishes on the kernel of the
contraction $`E^* \hat{\otimes}_\pi E \to E^* \hat{\otimes}_\varepsilon E`, then {lean}`E` has the
approximation property. -/
theorem hasApproximationProperty_of_trace_eq_zero
    (htrace : ∀ u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E,
      CompletedProjectiveTensor.toCompletedInjectiveTensor 𝕜 (StrongDual 𝕜 E) E u = 0 →
        CompletedProjectiveTensor.trace 𝕜 E u = 0) :
    HasApproximationProperty 𝕜 E :=
  hasApproximationProperty_iff.2 fun _ hK _ hε ↦
    exists_mem_forall_norm_sub_lt_of_forall_tendsto_zero
      (fun _ hx _ hδ ↦ exists_hasFiniteRange_forall_norm_sub_lt_of_trace_eq_zero htrace hx hδ)
      hK.totallyBounded hε

open CompletedProjectiveTensor in
/-- *Grothendieck's trace criterion for the approximation property.* A normed space {lean}`E` over
$`\mathbb{R}` or $`\mathbb{C}` has the approximation property iff the tensor trace
$`E^* \hat{\otimes}_\pi E \to \mathbb{k}` vanishes on the kernel of the contraction
$`E^* \hat{\otimes}_\pi E \to E^* \hat{\otimes}_\varepsilon E`. -/
theorem hasApproximationProperty_iff_trace_eq_zero :
    HasApproximationProperty 𝕜 E ↔
      ∀ u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E,
        toCompletedInjectiveTensor 𝕜 (StrongDual 𝕜 E) E u = 0 → trace 𝕜 E u = 0 :=
  ⟨fun hE _ hu ↦ by
    rw [injective_toCompletedInjectiveTensor_of_hasApproximationProperty_right hE
      (hu.trans (map_zero _).symm), map_zero],
    hasApproximationProperty_of_trace_eq_zero⟩

/-- A normed space {lean}`E` over $`\mathbb{R}` or $`\mathbb{C}` has the approximation property iff
the contraction $`E^* \hat{\otimes}_\pi E \to E^* \hat{\otimes}_\varepsilon E` is injective. -/
theorem hasApproximationProperty_iff_injective_toCompletedInjectiveTensor_strongDual :
    HasApproximationProperty 𝕜 E ↔
      Function.Injective
        (CompletedProjectiveTensor.toCompletedInjectiveTensor 𝕜 (StrongDual 𝕜 E) E) :=
  ⟨CompletedProjectiveTensor.injective_toCompletedInjectiveTensor_of_hasApproximationProperty_right,
    fun hinj ↦ hasApproximationProperty_of_trace_eq_zero fun _ hu ↦ by
      rw [hinj (hu.trans (map_zero _).symm), map_zero]⟩

/-- Symmetric dual-tensor criterion: a normed space {lean}`E` over $`\mathbb{R}` or $`\mathbb{C}`
has the approximation property iff the contraction
$`E \hat{\otimes}_\pi E^* \to E \hat{\otimes}_\varepsilon E^*` is injective. -/
theorem hasApproximationProperty_iff_injective_toCompletedInjectiveTensor_strongDual_right :
    HasApproximationProperty 𝕜 E ↔
      Function.Injective
        (CompletedProjectiveTensor.toCompletedInjectiveTensor 𝕜 E (StrongDual 𝕜 E)) :=
  hasApproximationProperty_iff_injective_toCompletedInjectiveTensor_strongDual.trans
    CompletedProjectiveTensor.injective_toCompletedInjectiveTensor_comm

/-- *Grothendieck's dual approximation property theorem.* If the strong dual $`E^*` of a normed
space {lean}`E` over $`\mathbb{R}` or $`\mathbb{C}` has the approximation property, then {lean}`E`
itself has the approximation property. -/
theorem HasApproximationProperty.of_strongDual
    (h : HasApproximationProperty 𝕜 (StrongDual 𝕜 E)) : HasApproximationProperty 𝕜 E :=
  hasApproximationProperty_iff_injective_toCompletedInjectiveTensor_strongDual.2
    (CompletedProjectiveTensor.injective_toCompletedInjectiveTensor_of_hasApproximationProperty_left
      h)

end Normed

section UniversalTensor

universe u v w

open CompletedProjectiveTensor in
/-- *Grothendieck's tensor-product characterization of the approximation property.* A normed space
{lean}`E` over $`\mathbb{R}` or $`\mathbb{C}` has the approximation property iff for every Banach
space $`F` the contraction $`F \hat{\otimes}_\pi E \to F \hat{\otimes}_\varepsilon E` from the
completed projective to the completed injective tensor product is injective.

The Banach spaces $`F` range over any universe containing those of {lean}`𝕜` and {lean}`E` (in
particular the same universe when $`w = 0`); for the forward implication without completeness or
universe restrictions on $`F`, see
{name}`injective_toCompletedInjectiveTensor_of_hasApproximationProperty_right`. -/
theorem hasApproximationProperty_iff_forall_injective_toCompletedInjectiveTensor
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasApproximationProperty 𝕜 E ↔
      ∀ (F : Type (max u v w)) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
        Function.Injective (toCompletedInjectiveTensor 𝕜 F E) := by
  refine ⟨fun hE F _ _ _ ↦
    injective_toCompletedInjectiveTensor_of_hasApproximationProperty_right hE, fun h ↦ ?_⟩
  rw [hasApproximationProperty_iff_injective_toCompletedInjectiveTensor_strongDual]
  let e : ULift.{w} (StrongDual 𝕜 E) ≃L[𝕜] StrongDual 𝕜 E := ContinuousLinearEquiv.ulift
  exact injective_toCompletedInjectiveTensor_of_leftInverse_left
    (i := e.symm.toContinuousLinearMap) (r := e.toContinuousLinearMap) e.apply_symm_apply
    (h (ULift.{w} (StrongDual 𝕜 E)))

/-- Symmetric tensor-product characterization: a normed space {lean}`E` over $`\mathbb{R}` or
$`\mathbb{C}` has the approximation property iff for every Banach space $`F` the contraction
$`E \hat{\otimes}_\pi F \to E \hat{\otimes}_\varepsilon F` is injective. -/
theorem hasApproximationProperty_iff_forall_injective_toCompletedInjectiveTensor_left
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasApproximationProperty 𝕜 E ↔
      ∀ (F : Type (max u v w)) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
        Function.Injective (CompletedProjectiveTensor.toCompletedInjectiveTensor 𝕜 E F) := by
  rw [hasApproximationProperty_iff_forall_injective_toCompletedInjectiveTensor.{u, v, w}]
  exact forall₄_congr fun F _ _ _ ↦
    CompletedProjectiveTensor.injective_toCompletedInjectiveTensor_comm

end UniversalTensor

section Banach

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- A Banach space {lean}`E` over $`\mathbb{R}` or $`\mathbb{C}` has the approximation property iff
the canonical operator from $`E^* \hat{\otimes}_\pi E` to the space of continuous
$`\mathbb{k}`-linear maps $`E \to E` is injective. -/
theorem hasApproximationProperty_iff_injective_toContinuousLinearMap :
    HasApproximationProperty 𝕜 E ↔
      Function.Injective (CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E) :=
  hasApproximationProperty_iff_injective_toCompletedInjectiveTensor_strongDual.trans
    CompletedProjectiveTensor.injective_toContinuousLinearMap_iff.symm

/-- A Banach space {lean}`E` over $`\mathbb{R}` or $`\mathbb{C}` has the approximation property iff
the tensor trace $`E^* \hat{\otimes}_\pi E \to \mathbb{k}` vanishes on the kernel of the canonical
operator from $`E^* \hat{\otimes}_\pi E` to the space of continuous $`\mathbb{k}`-linear maps
$`E \to E`, that is, iff the nuclear trace is well-defined on {lean}`nuclearOperators 𝕜 E E`. -/
theorem hasApproximationProperty_iff_trace_eq_zero_of_toContinuousLinearMap_eq_zero :
    HasApproximationProperty 𝕜 E ↔
      ∀ u : CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) E,
        CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E u = 0 →
          CompletedProjectiveTensor.trace 𝕜 E u = 0 := by
  rw [hasApproximationProperty_iff_trace_eq_zero]
  refine forall_congr' fun u ↦ imp_congr_left ?_
  rw [← CompletedProjectiveTensor.toOperator_comp_toCompletedInjectiveTensor,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_eq_zero_iff _ (CompletedInjectiveTensor.toOperator 𝕜 E E).injective]

/-- *Grothendieck's nuclear-series criterion for the approximation property.* A Banach space
{lean}`E` over $`\mathbb{R}` or $`\mathbb{C}` has the approximation property iff for every sequence
of functionals $`f : \mathbb{N} \to` {lean}`StrongDual 𝕜 E` and vectors $`x : \mathbb{N} \to E` with
$`\sum_n \|f(n)\| \cdot \|x(n)\| < \infty` such that $`\sum_n f(n)(v) \cdot x(n) = 0` for every
$`v : E`, one has $`\sum_n f(n)(x(n)) = 0`. -/
theorem hasApproximationProperty_iff_tsum_apply_eq_zero :
    HasApproximationProperty 𝕜 E ↔
      ∀ (f : ℕ → StrongDual 𝕜 E) (x : ℕ → E),
        Summable (fun n ↦ ‖f n‖ * ‖x n‖) →
        (∀ v : E, ∑' n, f n v • x n = 0) →
        ∑' n, f n (x n) = 0 := by
  rw [hasApproximationProperty_iff_trace_eq_zero_of_toContinuousLinearMap_eq_zero]
  refine ⟨fun h f x hfx hv ↦ ?_, fun h u hu0 ↦ ?_⟩
  · obtain ⟨u, hu⟩ := CompletedProjectiveTensor.summable_coe_tmul 𝕜 hfx
    have hT : CompletedProjectiveTensor.toContinuousLinearMap 𝕜 E E u = 0 :=
      ContinuousLinearMap.ext fun v ↦
        (CompletedProjectiveTensor.hasSum_toContinuousLinearMap_apply hu v)
          |>.tsum_eq.symm.trans (hv v)
    exact (CompletedProjectiveTensor.hasSum_trace hu).tsum_eq.trans (h u hT)
  · obtain ⟨f, x, hu, hfx, -⟩ :=
      CompletedProjectiveTensor.exists_hasSum_tmul_of_norm_lt u (lt_add_one ‖u‖)
    have hv (v : E) : ∑' n, f n v • x n = 0 := by
      simpa [hu0] using
        (CompletedProjectiveTensor.hasSum_toContinuousLinearMap_apply hu v).tsum_eq
    exact (CompletedProjectiveTensor.hasSum_trace hu).tsum_eq.symm.trans (h f x hfx hv)

end Banach

end TauCeti
