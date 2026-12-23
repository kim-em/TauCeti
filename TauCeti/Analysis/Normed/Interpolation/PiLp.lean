/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite $`\mathcal{l}^q` sums of a compatible couple

For a compatible couple $`(X_0, X_1)` in an ambient space $`V`, a finite index type $`\iota` and
exponents $`1 \le q_0, q_1 \le \infty`, the spaces $`\ell^{q_0}(\iota; X_0) =`
{forward_lean (ns := TauCeti)}`PiLp q₀ (fun _ : ι => X₀)` and $`\ell^{q_1}(\iota; X_1) =`
{forward_lean (ns := TauCeti)}`PiLp q₁ (fun _ : ι => X₁)` form a compatible couple
{forward}`TauCeti.CompatibleCouple.piLp` applied to C, ι, q₀ and q₁ in the ambient space
$`\iota \to V`, embedded coordinatewise. Its intersection consists of the families whose coordinates
lie in $`X_0 \cap X_1` ({forward}`TauCeti.CompatibleCouple.mem_piLp_inter_iff`).

Its sum space is the finite product of copies of $`X_0 + X_1`: the coordinate inclusions
{forward}`TauCeti.CompatibleCouple.sumSingle` and projections
{forward}`TauCeti.CompatibleCouple.sumProj` of the sum spaces satisfy
$`\operatorname{sumProj}(k, \operatorname{sumSingle}(j, u)) = \operatorname{Pi.single}(j, u)(k)`
({forward}`TauCeti.CompatibleCouple.sumProj_sumSingle`) and
$`\sum_k \operatorname{sumSingle}(k, \operatorname{sumProj}(k, u)) = u`
({forward}`TauCeti.CompatibleCouple.sum_sumSingle_sumProj`), and both lie over the coordinate maps
of $`\iota \to V`.

These couples are the vector-valued sequence spaces of interpolation theory: Bergh–Löfström, Theorem
5.1.2, computes their complex interpolation spaces as
$`[\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1)]_{\theta} = \mathcal{l}^q([X_0, X_1]_{\theta})`
with $`1 / q = (1 - \theta) / q_0 + \theta / q_1`, which for two coordinates interpolates two-term
maps such as $`(x, y) \mapsto (x + y, x - y)` in Clarkson's inequalities.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §5.1 (Theorem 5.1.2).
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (ι : Type*) [Fintype ι] (q₀ q₁ : ℝ≥0∞)
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]

/-- The couple $`(\ell^{q_0}(\iota; X_0), \ell^{q_1}(\iota; X_1))` of finite $`\mathcal{l}^q` sums
of the spaces of a compatible couple $`(X_0, X_1)`, embedded coordinatewise into $`\iota \to V`. -/
def piLp : CompatibleCouple 𝕜 (PiLp q₀ fun _ : ι => X₀) (PiLp q₁ fun _ : ι => X₁) (ι → V) where
  embed₀ := .pi fun k => C.embed₀.comp (PiLp.proj q₀ (fun _ : ι => X₀) k)
  embed₁ := .pi fun k => C.embed₁.comp (PiLp.proj q₁ (fun _ : ι => X₁) k)
  embed₀_injective _ _ h :=
    WithLp.ofLp_injective q₀ <| funext fun k => C.embed₀_injective (by simpa using congrFun h k)
  embed₁_injective _ _ h :=
    WithLp.ofLp_injective q₁ <| funext fun k => C.embed₁_injective (by simpa using congrFun h k)

variable {C ι q₀ q₁}

omit [Fintype ι] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
@[simp]
theorem piLp_embed₀_apply (x : PiLp q₀ fun _ : ι => X₀) (k : ι) :
    (C.piLp ι q₀ q₁).embed₀ x k = C.embed₀ (x k) :=
  (rfl)

omit [Fintype ι] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
@[simp]
theorem piLp_embed₁_apply (x : PiLp q₁ fun _ : ι => X₁) (k : ι) :
    (C.piLp ι q₀ q₁).embed₁ x k = C.embed₁ (x k) :=
  (rfl)

/-- A pair of families lies in the intersection
$`\mathcal{l}^{q_0}(X_0) \cap \mathcal{l}^{q_1}(X_1)` exactly when each pair of coordinates lies in
$`X_0 \cap X_1`. -/
theorem mem_piLp_inter_iff {x : (PiLp q₀ fun _ : ι => X₀) × PiLp q₁ fun _ : ι => X₁} :
    x ∈ (C.piLp ι q₀ q₁).inter ↔ ∀ k, (x.1 k, x.2 k) ∈ C.inter := by
  simp [funext_iff]

variable (C ι q₀ q₁) in
/-- Assemble a finite family of intersection elements into the intersection of the finite sums.
The two endpoint coordinates are assembled with their respective sequence norms. -/
def interPi : (ι → C.inter) →L[𝕜] (C.piLp ι q₀ q₁).inter :=
  (((PiLp.continuousLinearEquiv q₀ 𝕜 (fun _ : ι => X₀)).symm.toContinuousLinearMap.comp
    (.pi fun i => C.interFst.comp (.proj i))).prod
    ((PiLp.continuousLinearEquiv q₁ 𝕜 (fun _ : ι => X₁)).symm.toContinuousLinearMap.comp
      (.pi fun i => C.interSnd.comp (.proj i)))).codRestrict _ fun u =>
        mem_piLp_inter_iff.mpr fun i => C.mem_inter_iff.mpr (C.embed₀_interFst (u i))

@[simp]
theorem coe_interPi (u : ι → C.inter) :
    (C.interPi ι q₀ q₁ u : (PiLp q₀ fun _ : ι => X₀) × PiLp q₁ fun _ : ι => X₁) =
      (WithLp.toLp q₀ (fun i => C.interFst (u i)),
        WithLp.toLp q₁ (fun i => C.interSnd (u i))) :=
  (rfl)

/-! ### The coordinate maps of the sum spaces -/

section Coordinate

variable (C q₀ q₁) in
/-- The coordinate projection from the intersection of the finite sum couple to the fibre
intersection. -/
def piLpInterProj (k : ι) : (C.piLp ι q₀ q₁).inter →L[𝕜] C.inter :=
  (((PiLp.proj q₀ (fun _ : ι ↦ X₀) k).comp (C.piLp ι q₀ q₁).interFst).prod
    ((PiLp.proj q₁ (fun _ : ι ↦ X₁) k).comp (C.piLp ι q₀ q₁).interSnd)).codRestrict C.inter
      fun x ↦ by simpa [interFst_apply, interSnd_apply] using mem_piLp_inter_iff.mp x.property k

@[simp]
theorem coe_piLpInterProj_fst (k : ι) (x : (C.piLp ι q₀ q₁).inter) :
    (C.piLpInterProj q₀ q₁ k x : X₀ × X₁).1 = (x :
      (PiLp q₀ fun _ : ι ↦ X₀) × PiLp q₁ fun _ : ι ↦ X₁).1 k := by
  simp [piLpInterProj, interFst_apply]

@[simp]
theorem coe_piLpInterProj_snd (k : ι) (x : (C.piLp ι q₀ q₁).inter) :
    (C.piLpInterProj q₀ q₁ k x : X₀ × X₁).2 = (x :
      (PiLp q₀ fun _ : ι ↦ X₀) × PiLp q₁ fun _ : ι ↦ X₁).2 k := by
  simp [piLpInterProj, interSnd_apply]

omit [Fintype ι] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
/-- The family {lean}`fun j => C.embed₀ (Pi.single (M := fun _ => X₀) k x j)` is
{lean}`(Pi.single k (C.embed₀ x) : ι → V)`. -/
private theorem embed₀_single [DecidableEq ι] (k : ι) (x : X₀) :
    (C.piLp ι q₀ q₁).embed₀ (PiLp.single q₀ k x) = Pi.single k (C.embed₀ x) := by
  ext j
  rcases eq_or_ne j k with rfl | hj <;> simp [*]

omit [Fintype ι] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] in
private theorem embed₁_single [DecidableEq ι] (k : ι) (x : X₁) :
    (C.piLp ι q₀ q₁).embed₁ (PiLp.single q₁ k x) = Pi.single k (C.embed₁ x) := by
  ext j
  rcases eq_or_ne j k with rfl | hj <;> simp [*]

variable [ContinuousAdd V]


variable (C q₀ q₁) in
/-- The inclusion $`X_0 + X_1 \to \mathcal{l}^{q_0}(X_0) + \mathcal{l}^{q_1}(X_1)` of the
{lean}`k`-th coordinate of the sum spaces:
$`x_0 + x_1 \mapsto \operatorname{single}(k, x_0) + \operatorname{single}(k, x_1)`. It lies over
{name}`Pi.single` at $`k` ({forward}`sumSpaceEmbed_sumSingle`). -/
def sumSingle [DecidableEq ι] (k : ι) : C.SumSpace →L[𝕜] (C.piLp ι q₀ q₁).SumSpace :=
  C.sumLift ((C.piLp ι q₀ q₁).fstToSum.comp (PiLp.singleCLM q₀ 𝕜 (fun _ : ι => X₀) k))
    ((C.piLp ι q₀ q₁).sndToSum.comp (PiLp.singleCLM q₁ 𝕜 (fun _ : ι => X₁) k)) fun x =>
      sumSpace_ext _ <| by
        simp only [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, ContinuousLinearMap.comp_apply,
          PiLp.singleCLM_apply, embed₀_single, embed₁_single]
        exact congrArg _ (C.embed₀_interFst x)

@[simp]
theorem sumSingle_fstToSum [DecidableEq ι] (k : ι) (x : X₀) :
    C.sumSingle q₀ q₁ k (C.fstToSum x) = (C.piLp ι q₀ q₁).fstToSum (PiLp.single q₀ k x) := by
  simp [sumSingle]

@[simp]
theorem sumSingle_sndToSum [DecidableEq ι] (k : ι) (x : X₁) :
    C.sumSingle q₀ q₁ k (C.sndToSum x) = (C.piLp ι q₀ q₁).sndToSum (PiLp.single q₁ k x) := by
  simp [sumSingle]

/-- The coordinate inclusion of the sum spaces lies over
{lean}`(Pi.single (M := fun _ : ι => V) k : V → (ι → V))`. -/
@[simp]
theorem sumSpaceEmbed_sumSingle [DecidableEq ι] (k : ι) (u : C.SumSpace) :
    (C.piLp ι q₀ q₁).sumSpaceEmbed (C.sumSingle q₀ q₁ k u) = Pi.single k (C.sumSpaceEmbed u) := by
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  simp [embed₀_single, embed₁_single, Pi.single_add]

variable (C q₀ q₁) in
/-- The projection $`\mathcal{l}^{q_0}(X_0) + \mathcal{l}^{q_1}(X_1) \to X_0 + X_1` onto the
{lean}`k`-th coordinate of the sum spaces: $`x_0 + x_1 \mapsto x_0 k + x_1 k`. It lies over the
evaluation at {lean}`k` ({forward}`sumSpaceEmbed_sumProj`). -/
def sumProj (k : ι) : (C.piLp ι q₀ q₁).SumSpace →L[𝕜] C.SumSpace :=
  (C.piLp ι q₀ q₁).sumLift (C.fstToSum.comp (PiLp.proj q₀ (fun _ : ι => X₀) k))
    (C.sndToSum.comp (PiLp.proj q₁ (fun _ : ι => X₁) k)) fun x =>
      sumSpace_ext _ <| by simpa using congrFun ((C.piLp ι q₀ q₁).embed₀_interFst x) k

@[simp]
theorem sumProj_fstToSum (k : ι) (x : PiLp q₀ fun _ : ι => X₀) :
    C.sumProj q₀ q₁ k ((C.piLp ι q₀ q₁).fstToSum x) = C.fstToSum (x k) := by
  simp [sumProj]

@[simp]
theorem sumProj_sndToSum (k : ι) (x : PiLp q₁ fun _ : ι => X₁) :
    C.sumProj q₀ q₁ k ((C.piLp ι q₀ q₁).sndToSum x) = C.sndToSum (x k) := by
  simp [sumProj]

/-- The coordinate projection of the sum spaces lies over the evaluation at {lean}`k`. -/
@[simp]
theorem sumSpaceEmbed_sumProj (k : ι) (u : (C.piLp ι q₀ q₁).SumSpace) :
    C.sumSpaceEmbed (C.sumProj q₀ q₁ k u) = (C.piLp ι q₀ q₁).sumSpaceEmbed u k := by
  obtain ⟨x₀, x₁, rfl⟩ := (C.piLp ι q₀ q₁).exists_fstToSum_add_sndToSum_eq u
  simp

@[simp]
theorem sumProj_sumSingle [DecidableEq ι] (k j : ι) (u : C.SumSpace) :
    C.sumProj q₀ q₁ k (C.sumSingle q₀ q₁ j u) = Pi.single (M := fun _ : ι => C.SumSpace) j u k := by
  refine sumSpace_ext _ ?_
  rcases eq_or_ne k j with rfl | hk <;> simp [*]

/-- The sum space of $`(\mathcal{l}^{q_0}(X_0), \mathcal{l}^{q_1}(X_1))` is the product of copies of
$`X_0 + X_1`: every element is the sum of the coordinate inclusions of its coordinate projections.
-/
theorem sum_sumSingle_sumProj [DecidableEq ι] (u : (C.piLp ι q₀ q₁).SumSpace) :
    ∑ k, C.sumSingle q₀ q₁ k (C.sumProj q₀ q₁ k u) = u := by
  refine sumSpace_ext _ ?_
  simp [map_sum, Finset.univ_sum_single]

/-- The sum-space image of an assembled intersection family is the sum of its coordinate
inclusions. -/
theorem fstToSum_interPi [DecidableEq ι] (u : ι → C.inter) :
    (C.piLp ι q₀ q₁).fstToSum
      ((C.piLp ι q₀ q₁).interFst (C.interPi ι q₀ q₁ u)) =
        ∑ i, C.sumSingle q₀ q₁ i (C.fstToSum (C.interFst (u i))) := by
  simp only [sumSingle_fstToSum, ← map_sum, interFst_apply, coe_interPi]
  congr 1
  exact (PiLp.univ_sum_single _).symm

end Coordinate

end TauCeti.CompatibleCouple
