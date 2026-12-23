/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradient fields on star-convex sets

A covector field $`L` from $`E` to the continuous $`\mathbb{R}`-linear maps from $`E` to $`F` is the
gradient of a function $`S : E \to F` on a set $`D` when $`dS = L` on $`D`, that is $`S` has
derivative $`L(c)` at every $`c \in D`. The one-form
$`\beta = \operatorname{ofSubsingletonLIE}(0) \circ L` has exterior derivative

$`d\beta(v, w) = dL(v)(w) - dL(w)(v)`

({name}`TauCeti.extDeriv_ofSubsingletonLIE_apply_pair`). On an open star-convex set, a closed $`C^r`
covector field, $`r \ge 1`, is the gradient of a $`C^{r+1}` function
({forward}`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero`), by the Poincaré
lemma {name}`StarConvex.exists_contDiffOn_forall_extDeriv_eq`. Equivalently, a $`C^r` covector field
with symmetric derivative is a gradient
({forward}`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`). Closedness along a
subset $`C \subseteq D` star-convex with respect to the same centre already makes $`L` the gradient
of a function smooth on $`D` at the points of $`C`
({forward}`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset`,
{forward}`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric_of_subset`), since the
correction term of the homotopy formula at $`c` only sees $`d\beta` on the segment from the centre
to $`c`; $`C` need not be open, as for a field whose derivative is only known to be symmetric on the
part of a ball in a closed orthant. Mathlib's
{name (scope := "Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare")}`Convex.exists_forall_hasFDerivWithinAt_of_fderivWithin_symmetric`
gives a primitive on a convex set $`C` with derivative only within $`C`; here the primitive is
smooth on the open set $`D` and has derivative $`L(c)` at the points of $`C`. Mathlib's
{name (scope := "Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare")}`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`
gives a potential on convex sets for a covector field that is only differentiable. The star-convex
version here instead needs $`L` to be $`C^r` with $`r \ge 1`, and it also shows that the potential
is $`C^{r+1}`.

In coordinates on $`\iota \to \mathbb{R}`, the gradient field of
$`h : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})` is the one-form $`\sum_j h_j \, dc_j`, with
value $`v \mapsto h \cdot v` ({name}`TauCeti.sum_smul_proj_apply`). Its derivative is
$`(v, w) \mapsto dh(v) \cdot w` ({forward}`TauCeti.fderiv_sum_smul_proj_apply`). So the derivative
of a differentiable gradient field is symmetric, $`\partial_j h_i = \partial_i h_j`
({forward}`TauCeti.fderiv_dotProduct_comm_of_eventually_hasFDerivAt`), by Mathlib's
{name}`second_derivative_symmetric_of_eventually_of_real`, and conversely on an open star-convex set
({forward}`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm`).

On the dual $`E^*` of a finite-dimensional space, write a gradient as $`dF(c) = b \mapsto b(k(c))`
for a map $`k : E^* \to E`. A smooth such gradient on an open set $`W` can be cut off to a gradient
on all of $`E^*` which agrees with it near a closed subset of $`W` and vanishes outside a closed
subset of $`W` ({forward}`TauCeti.exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed`), by cutting
off the potential $`F` ({name}`ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed`). Translating
the argument of such a gradient $`k = \nabla F` gives the gradient of the translate of $`F`
({forward}`TauCeti.contDiffOn_and_hasFDerivAt_comp_sub`).

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11 (closed and exact covector fields) and Chapter 17 (the Poincaré
  lemma).
-/

public section

open Set Filter Topology ContinuousAlternatingMap
open ContinuousLinearMap (proj)
open scoped ContDiff

namespace TauCeti

/-- *Covector fields with symmetric derivative have closed one-forms.* If {lean}`L : E → E →L[𝕜] F`
is differentiable at {lean}`x` with symmetric derivative there,
$`\operatorname{dL}(v)(w) = \operatorname{dL}(w)(v)`, then the one-form
$`\operatorname{ofSubsingletonLIE}(0) \circ L` has exterior derivative zero at {lean}`x`. -/
theorem extDeriv_ofSubsingletonLIE_eq_zero {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {L : E → E →L[𝕜] F} {x : E} (hL : DifferentiableAt 𝕜 L x)
    (hsym : ∀ v w, fderiv 𝕜 L x v w = fderiv 𝕜 L x w v) :
    extDeriv (fun y ↦ ofSubsingletonLIE (0 : Fin 1) (L y)) x = 0 := by
  ext m
  have hm : m = ![m 0, m 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hm, extDeriv_ofSubsingletonLIE_apply_pair hL]
  simp [hsym]

variable {ι : Type*} [Fintype ι] {h : (ι → ℝ) → ι → ℝ} {c : ι → ℝ}

/-- *The derivative of a coordinate one-form.* The covector field $`\sum_j h_j \, dc_j` of a map
$`h : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})` differentiable at {lean}`c` has derivative
$`(v, w) \mapsto dh(v) \cdot w` at {lean}`c`. -/
theorem fderiv_sum_smul_proj_apply (hh : DifferentiableAt ℝ h c) (v w : ι → ℝ) :
    fderiv ℝ (fun c ↦ ∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c v w =
      fderiv ℝ h c v ⬝ᵥ w := by
  have hd : HasFDerivAt (fun c' ↦ ∑ j, h c' j • (proj j : (ι → ℝ) →L[ℝ] ℝ))
      (∑ j, (((proj j : (ι → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ h c)).smulRight
        (proj j : (ι → ℝ) →L[ℝ] ℝ))) c :=
    HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_pi'.1 hh.hasFDerivAt j).smul_const (proj j : (ι → ℝ) →L[ℝ] ℝ)
  simp [hd.fderiv, dotProduct]

/-- *Gradient fields have symmetric derivatives.* If $`dS = \sum_j h_j \, dc_j` near {lean}`c` and
{lean}`h` is differentiable at {lean}`c`, then the derivative of {lean}`h` at {lean}`c` is
symmetric: $`dh(v) \cdot w = dh(w) \cdot v`, that is $`\partial_j h_i = \partial_i h_j`. This is
Mathlib's {name}`second_derivative_symmetric_of_eventually_of_real` in coordinates. -/
theorem fderiv_dotProduct_comm_of_eventually_hasFDerivAt {S : (ι → ℝ) → ℝ}
    (hh : DifferentiableAt ℝ h c)
    (hS : ∀ᶠ c' in 𝓝 c, HasFDerivAt S (∑ j, h c' j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c')
    (v w : ι → ℝ) :
    fderiv ℝ h c v ⬝ᵥ w = fderiv ℝ h c w ⬝ᵥ v := by
  have hL : DifferentiableAt ℝ (fun c ↦ ∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c :=
    DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_pi.1 hh j).smul_const _
  rw [← fderiv_sum_smul_proj_apply hh, ← fderiv_sum_smul_proj_apply hh]
  exact second_derivative_symmetric_of_eventually_of_real hS hL.hasFDerivAt v w

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- *Cutting off a gradient.* Let {lean}`F` be a function on an open set {lean}`W` of the dual
$`E^*` of a finite-dimensional space whose differential at $`c \in W` is $`b \mapsto b(k(c))` for a
smooth $`k : E^* \to E` on {lean}`W`, and let $`K \subseteq W` be closed. Then there are a smooth
$`k' : E^* \to E` and a function $`F'` on all of $`E^*` with differential $`b \mapsto b (k' c)` at
every $`c`, such that $`k' = k` on an open neighbourhood $`O` of {lean}`K` and $`k'` vanishes
outside a closed subset $`D` of {lean}`W`. -/
theorem exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed {W K : Set (StrongDual ℝ E)}
    (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W) {k : StrongDual ℝ E → E}
    {F : StrongDual ℝ E → ℝ} (hk : ContDiffOn ℝ ∞ k W)
    (hF : ∀ c ∈ W, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) :
    ∃ (k' : StrongDual ℝ E → E) (F' : StrongDual ℝ E → ℝ) (O D : Set (StrongDual ℝ E)),
      IsOpen O ∧ K ⊆ O ∧ IsClosed D ∧ D ⊆ W ∧ ContDiff ℝ ∞ k' ∧
      (∀ c, HasFDerivAt F' (NormedSpace.inclusionInDoubleDual ℝ E (k' c)) c) ∧
      EqOn k' k O ∧ ∀ c ∉ D, k' c = 0 := by
  -- `F` is smooth on `W`, its differential being the smooth map `c ↦ b ↦ b (k c)`.
  have hFs : ContDiffOn ℝ ∞ F W := by
    refine (contDiffOn_infty_iff_fderiv_of_isOpen hW).2
      ⟨fun c hc ↦ (hF c hc).differentiableAt.differentiableWithinAt, ?_⟩
    exact ((NormedSpace.inclusionInDoubleDual ℝ E).contDiff.comp_contDiffOn hk).congr
      fun c hc ↦ by rw [(hF c hc).fderiv, Function.comp_apply]
  -- Cut `F` off to a smooth `G`, equal to `F` near `K` and vanishing off `tsupport G ⊆ W`; then
  -- `k'` is the gradient of `G`.
  obtain ⟨G, hG, hGW, -, hGF⟩ := hFs.exists_contDiff_eventuallyEq_on_isClosed hK hW hKW
  refine ⟨fun c ↦ (inclusionInDoubleDualEquiv ℝ E).symm (fderiv ℝ G c), G,
    {c | G =ᶠ[𝓝 c] F} ∩ W, tsupport G, isOpen_setOfPred_eventually_nhds.inter hW,
    fun c hc ↦ ⟨hGF c hc, hKW hc⟩, isClosed_tsupport G, hGW,
    (hG.fderiv_right (m := ∞) le_rfl).continuousLinearMap_comp
      ((inclusionInDoubleDualEquiv ℝ E).symm : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E),
    fun c ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← inclusionInDoubleDualEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact (hG.differentiable (by simp) c).hasFDerivAt
  · dsimp only
    rw [hc.1.fderiv_eq, (hF c hc.2).fderiv, ← inclusionInDoubleDualEquiv_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  · simp [fderiv_of_notMem_tsupport ℝ hc]

end Cutoff

/-- *Translating a gradient.* If $`k = \nabla F` is smooth on {lean}`V`, then $`c \mapsto k (c - d)`
is smooth and is the gradient of the smooth function $`c \mapsto F (c - d)` on every set {lean}`W`
mapped into {lean}`V` by $`c \mapsto c - d`. -/
theorem contDiffOn_and_hasFDerivAt_comp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V W : Set (StrongDual ℝ E)} {d : StrongDual ℝ E}
    (hWV : MapsTo (fun c ↦ c - d) W V) {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ}
    (hk : ContDiffOn ℝ ∞ k V) (hF : ContDiffOn ℝ ∞ F V)
    (hkF : ∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) :
    ContDiffOn ℝ ∞ (fun c ↦ k (c - d)) W ∧ ContDiffOn ℝ ∞ (fun c ↦ F (c - d)) W ∧
      ∀ c ∈ W, HasFDerivAt (fun c ↦ F (c - d))
        (NormedSpace.inclusionInDoubleDual ℝ E (k (c - d))) c :=
  ⟨hk.comp (contDiff_id.sub contDiff_const).contDiffOn hWV,
    hF.comp (contDiff_id.sub contDiff_const).contDiffOn hWV,
    fun _ hc ↦ (hasFDerivAt_comp_sub d).2 (hkF _ (hWV hc))⟩

end TauCeti

namespace StarConvex

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : Set E} {c₀ : E} {L : E → E →L[ℝ] F} {r : ℕ∞}

/-- *Covector fields closed along a star-convex subset are gradients there.* Let {lean}`D` be an
open set, star-convex with respect to {lean}`c₀`, let $`C \subseteq D` be star-convex with respect
to {lean}`c₀`, and let {lean}`L : E → E →L[ℝ] F` be $`C^r` on {lean}`D`, $`r \ge 1`, with one-form
closed at the points of {lean}`C`: $`d(\operatorname{ofSubsingletonLIE}(0) \circ L) = 0` on
{lean}`C`. Then there is a $`C^r` function $`S` on {lean}`D` with $`dS = L` at every point of
{lean}`C`. The set {lean}`C` need not be open, so this also applies to fields that are closed only
on a closed region with boundary, such as the part of a ball in a closed orthant. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset
    (hD : StarConvex ℝ c₀ D) (hDo : IsOpen D) {C : Set E} (hC : StarConvex ℝ c₀ C) (hCD : C ⊆ D)
    (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hdL : ∀ c ∈ C, extDeriv (fun y ↦ ofSubsingletonLIE (0 : Fin 1) (L y)) c = 0) :
    ∃ S : E → F, ContDiffOn ℝ r S D ∧ ∀ c ∈ C, HasFDerivAt S (L c) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  set β := fun y ↦ ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1) (L y)
  have hβ : ContDiffOn ℝ r β D :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).contDiff.comp_contDiffOn hL
  -- The Poincaré homotopy `α = K β` of the one-form of `L` is a `0`-form, that is a function `S`.
  set α := TauCeti.poincareHomotopy c₀ β
  have hα : ContDiffOn ℝ r α D := hD.contDiffOn_poincareHomotopy hDo hβ
  let e := constOfIsEmptyLIE ℝ E F (Fin 0)
  set S : E → F := fun y ↦ e.symm (α y)
  have hS : ContDiffOn ℝ r S D := e.symm.contDiff.comp_contDiffOn hα
  have hαS : α = fun y ↦ constOfIsEmpty ℝ E (Fin 0) (S y) := by
    funext y
    exact (e.apply_symm_apply (α y)).symm
  refine ⟨S, hS, fun c hc ↦ ?_⟩
  -- The homotopy formula `d (K β) + K (d β) = β` at `c`, where `K (d β)` only sees `d β` on the
  -- segment `[c₀, c] ⊆ C`, on which it vanishes.
  have h0 : TauCeti.poincareHomotopy c₀ (extDeriv β) c = 0 := by
    rw [TauCeti.poincareHomotopy_congr (ω₂ := 0) fun y hy ↦ hdL y (hC.segment_subset hc hy),
      TauCeti.poincareHomotopy_zero, Pi.zero_apply]
  have heq : extDeriv α c = β c := by
    simpa [h0] using hD.extDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv hDo
      (hβ.of_le (by exact_mod_cast hr)) (hCD hc)
  rw [hαS, extDeriv_constOfIsEmpty] at heq
  have hder : fderiv ℝ S c = L c :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).injective heq
  rw [← hder]
  exact ((hS.differentiableOn hr' c (hCD hc)).differentiableAt (hDo.mem_nhds (hCD hc))).hasFDerivAt

/-- *Closed covector fields on star-convex sets are exact.* Let {lean}`D` be an open set,
star-convex with respect to {lean}`c₀`, and let {lean}`L : E → E →L[ℝ] F` be $`C^r` on {lean}`D`,
$`r \ge 1`, with closed one-form: $`d(\operatorname{ofSubsingletonLIE}(0) \circ L) = 0` on
{lean}`D`. Then {lean}`L` is the gradient of a $`C^{r+1}` function $`S` on {lean}`D`: $`dS = L`. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero (hD : StarConvex ℝ c₀ D)
    (hDo : IsOpen D) (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hdL : ∀ c ∈ D, extDeriv (fun y ↦ ofSubsingletonLIE (0 : Fin 1) (L y)) c = 0) :
    ∃ S : E → F, ContDiffOn ℝ (r + 1) S D ∧ ∀ c ∈ D, HasFDerivAt S (L c) c := by
  obtain ⟨S, -, hSL⟩ :=
    hD.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset hDo hD subset_rfl hr hL
      hdL
  -- `S` is one degree smoother than its derivative `L`.
  exact ⟨S, (contDiffOn_succ_iff_fderiv_of_isOpen hDo).2
    ⟨fun c hcD ↦ (hSL c hcD).differentiableAt.differentiableWithinAt, by simp,
      hL.congr fun c hcD ↦ (hSL c hcD).fderiv⟩, hSL⟩

/-- *Covector fields with symmetric derivative along a star-convex subset are gradients there.* Let
{lean}`D` be an open set, star-convex with respect to {lean}`c₀`, let $`C \subseteq D` be
star-convex with respect to {lean}`c₀`, and let {lean}`L : E → E →L[ℝ] F` be $`C^r` on {lean}`D`,
$`r \ge 1`, with symmetric derivative at the points of {lean}`C`:
$`\operatorname{dL}(v)(w) = \operatorname{dL}(w)(v)`. Then there is a $`C^r` function $`S` on
{lean}`D` with $`dS = L` at every point of {lean}`C`. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric_of_subset
    (hD : StarConvex ℝ c₀ D) (hDo : IsOpen D) {C : Set E} (hC : StarConvex ℝ c₀ C) (hCD : C ⊆ D)
    (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hsym : ∀ c ∈ C, ∀ v w, fderiv ℝ L c v w = fderiv ℝ L c w v) :
    ∃ S : E → F, ContDiffOn ℝ r S D ∧ ∀ c ∈ C, HasFDerivAt S (L c) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  exact hD.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset hDo hC hCD hr hL
    fun c hc ↦ TauCeti.extDeriv_ofSubsingletonLIE_eq_zero
      ((hL.differentiableOn hr' c (hCD hc)).differentiableAt (hDo.mem_nhds (hCD hc))) (hsym c hc)

/-- *Covector fields with symmetric derivative on star-convex sets are gradients.* Let {lean}`D` be
an open set, star-convex with respect to {lean}`c₀`, and let {lean}`L : E → E →L[ℝ] F` be $`C^r` on
{lean}`D`, $`r \ge 1`, with symmetric derivative:
$`\operatorname{dL}(v)(w) = \operatorname{dL}(w)(v)` on {lean}`D`. Then {lean}`L` is the gradient of
a $`C^{r+1}` function $`S` on {lean}`D`: $`dS = L`. For convex {lean}`D`, the existence of $`S` is
Mathlib's
{name (scope := "Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare")}`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`.
-/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric (hD : StarConvex ℝ c₀ D)
    (hDo : IsOpen D) (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hsym : ∀ c ∈ D, ∀ v w, fderiv ℝ L c v w = fderiv ℝ L c w v) :
    ∃ S : E → F, ContDiffOn ℝ (r + 1) S D ∧ ∀ c ∈ D, HasFDerivAt S (L c) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  -- The one-form of `L` is closed, since the derivative of `L` is symmetric.
  exact hD.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero hDo hr hL fun c hcD ↦
    TauCeti.extDeriv_ofSubsingletonLIE_eq_zero
      ((hL.differentiableOn hr' c hcD).differentiableAt (hDo.mem_nhds hcD)) (hsym c hcD)

end General

variable {ι : Type*} [Fintype ι] {h : (ι → ℝ) → ι → ℝ}

/-- *Closed coordinate one-forms on star-convex sets are exact.* Let {lean}`D` be an open set,
star-convex with respect to {lean}`c₀`, and let
$`h : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})` be $`C^r` on {lean}`D`, $`r \ge 1`, with
symmetric derivative: $`dh(v) \cdot w = dh(w) \cdot v` on {lean}`D`. Then {lean}`h` is the gradient
of a $`C^{r+1}` function $`S` on {lean}`D`: $`dS = \sum_j h_j \, dc_j`. This is
{name}`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric` in coordinates. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm {D : Set (ι → ℝ)}
    {c₀ : ι → ℝ} (hD : StarConvex ℝ c₀ D) (hDo : IsOpen D) {r : ℕ∞} (hr : 1 ≤ r)
    (hh : ContDiffOn ℝ r h D)
    (hsym : ∀ c ∈ D, ∀ v w, fderiv ℝ h c v ⬝ᵥ w = fderiv ℝ h c w ⬝ᵥ v) :
    ∃ S : (ι → ℝ) → ℝ, ContDiffOn ℝ (r + 1) S D ∧
      ∀ c ∈ D, HasFDerivAt S (∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  refine hD.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric
    (L := fun c ↦ ∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) hDo hr
    (ContDiffOn.sum fun j _ ↦ (contDiffOn_pi.1 hh j).smul_const _) fun c hcD v w ↦ ?_
  have hhd := (hh.differentiableOn hr' c hcD).differentiableAt (hDo.mem_nhds hcD)
  rw [TauCeti.fderiv_sum_smul_proj_apply hhd, TauCeti.fderiv_sum_smul_proj_apply hhd,
    hsym c hcD]

/-- *Coordinate one-forms closed along a star-convex subset are gradients there.* Let {lean}`D` be
an open set, star-convex with respect to {lean}`c₀`, let $`C \subseteq D` be star-convex with
respect to {lean}`c₀`, and let $`h : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})` be $`C^r` on
{lean}`D`, $`r \ge 1`, with symmetric derivative at the points of {lean}`C`:
$`dh(v) \cdot w = dh(w) \cdot v`. Then there is a $`C^r` function $`S` on {lean}`D` with
$`dS = \sum_j h_j \, dc_j` at every point of {lean}`C`. This is
{name}`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric_of_subset` in
coordinates. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm_of_subset
    {D C : Set (ι → ℝ)} {c₀ : ι → ℝ} (hD : StarConvex ℝ c₀ D) (hDo : IsOpen D)
    (hC : StarConvex ℝ c₀ C) (hCD : C ⊆ D) {r : ℕ∞} (hr : 1 ≤ r) (hh : ContDiffOn ℝ r h D)
    (hsym : ∀ c ∈ C, ∀ v w, fderiv ℝ h c v ⬝ᵥ w = fderiv ℝ h c w ⬝ᵥ v) :
    ∃ S : (ι → ℝ) → ℝ, ContDiffOn ℝ r S D ∧
      ∀ c ∈ C, HasFDerivAt S (∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  refine hD.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric_of_subset
    (L := fun c ↦ ∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) hDo hC hCD hr
    (ContDiffOn.sum fun j _ ↦ (contDiffOn_pi.1 hh j).smul_const _) fun c hc v w ↦ ?_
  have hhd := (hh.differentiableOn hr' c (hCD hc)).differentiableAt (hDo.mem_nhds (hCD hc))
  rw [TauCeti.fderiv_sum_smul_proj_apply hhd, TauCeti.fderiv_sum_smul_proj_apply hhd,
    hsym c hc]

end StarConvex
