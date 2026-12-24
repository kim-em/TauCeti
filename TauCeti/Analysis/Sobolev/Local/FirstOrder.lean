/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Sobolev.WeakDeriv.AddHaar
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import scripts.DocRoles

set_option doc.verso true

/-!
# First-order local Sobolev classes on Euclidean domains

For an open subset $`\Omega` of a real normed space $`E` carrying a measure $`\mu` (defaulting to
{name}`MeasureTheory.MeasureSpace.volume`) and a real normed codomain $`F`, a map $`u : E \to F`
belongs to the first-order local Sobolev class $`\operatorname{MemW1pLoc}(p, \Omega, u, \mu)` when
$`u` is locally $`L^p` on $`\Omega` ($`\operatorname{MemLpLoc}(p, \Omega, u, \mu)`) and admits a
weak Fréchet derivative $`Du`, sending each point of $`E` to a continuous $`\mathbb{R}`-linear map
from $`E` to $`F`, on $`\Omega` ($`\operatorname{HasWeakFDerivOn}(\mu, \Omega, u, Du)`) that is
itself locally $`L^p` on $`\Omega`.

The definition applies to actual functions without quotienting by almost-everywhere equality and
imposes no global integrability condition on $`\Omega`. Completeness of $`F` is not a typeclass
argument on {forward (full := TauCeti.MemW1pLoc)}`MemW1pLoc`; it is carried by
{name}`TauCeti.HasWeakFDerivOn` and recovered by {forward}`TauCeti.MemW1pLoc.completeSpace`.
Comparison with {name (scope := "TauCeti.Analysis.Sobolev.W1p.Basic")}`TauCeti.W1p` lives in
{module -checked}`TauCeti.Analysis.Sobolev.Local.W1p`, and the identification with the order-one
class $`\operatorname{MemWkpLoc}(p, \Omega, 1)` is in
{module -checked}`TauCeti.Analysis.Sobolev.Local.Iterated`. Counterexamples and sharpness checks
live in {module -checked}`TauCeti.Analysis.Sobolev.Local.FirstOrder.Examples`.

## Main results

* *Uniqueness transfer and measurability.* By almost-everywhere uniqueness of weak derivatives
  ({name}`TauCeti.HasWeakFDerivOn.ae_eq`), _every_ weak derivative of
  $`u \in \operatorname{MemW1pLoc}(p, \Omega)` on $`\Omega` belongs to
  $`\operatorname{MemLpLoc}(p, \Omega)` ({forward}`TauCeti.MemW1pLoc.memLpLoc_of_hasWeakFDerivOn`).
  Every member is locally integrable ({forward}`TauCeti.MemW1pLoc.locallyIntegrableOn`) and, on
  second-countable domains, almost-everywhere strongly measurable
  ({forward}`TauCeti.MemW1pLoc.aestronglyMeasurable_restrict`) for all exponents
  $`p : \mathbb{R}\ge0\infty`.
* *Restriction, monotonicity, and algebraic structure.*
  {forward (full := TauCeti.MemW1pLoc)}`MemW1pLoc` restricts to smaller open sets, depends only on
  almost-everywhere values on $`\Omega`, decreases in the exponent $`p` when compact sets have
  finite measure, and is closed under addition, negation, subtraction, scalar multiplication, finite
  sums, continuous linear maps on the codomain, Banach rays $`x \mapsto a x \cdot v`, and finite
  products.
* *Classical and Lipschitz maps.* $`C^1` maps ({forward}`ContDiffOn.memW1pLoc`,
  {forward}`ContDiff.memW1pLoc`), differentiable maps with continuous derivative
  ({forward}`DifferentiableOn.memW1pLoc_of_continuousOn_fderiv`), and—when domain and codomain are
  finite-dimensional—locally Lipschitz maps ({forward}`LocallyLipschitzOn.memW1pLoc`,
  {forward}`LipschitzOnWith.memW1pLoc`, {forward}`LipschitzWith.memW1pLoc`) belong to
  $`\operatorname{MemW1pLoc}(p, \Omega)` for every exponent $`p`; for
  $`u \in \operatorname{MemW1pLoc}(p, \Omega)` agreeing almost everywhere with a $`C^1` map $`g`,
  $`\operatorname{fderiv}(\mathbb{R}, g)` is a weak derivative of $`u` in
  $`\operatorname{MemLpLoc}(p, \Omega)`
  ({forward}`TauCeti.MemW1pLoc.hasWeakFDerivOn_fderiv_of_contDiffOn`).
* *Sheaf property and locality.* On finite-dimensional Borel spaces with complete codomain,
  {forward (full := TauCeti.MemW1pLoc)}`MemW1pLoc` satisfies the sheaf condition on arbitrary open
  covers ({forward}`TauCeti.memW1pLoc_iSup_iff`) and is detected on open neighbourhoods of each
  point ({forward}`TauCeti.memW1pLoc_iff_locally`).
* *Coordinates and dual testing.* Membership is detected in any finite basis of the codomain
  ({forward}`Module.Basis.memW1pLoc_iff`) and by directional weak derivatives along any finite basis
  of the domain ({forward}`Module.Basis.memW1pLoc_iff_apply`). For an arbitrary Banach codomain and
  $`1 \le p`, testing against $`\operatorname{StrongDual}(\mathbb{R}, F)` characterizes
  {forward (full := TauCeti.MemW1pLoc)}`MemW1pLoc` _once_ $`u` and its candidate derivative lie in
  $`\operatorname{MemLpLoc}(p, \Omega)` ({forward}`TauCeti.memW1pLoc_iff_forall_strongDual`,
  {forward}`TauCeti.MemLpLoc.memW1pLoc_of_forall_strongDual`).
* *Haar-measure and linear invariance.* On finite-dimensional real normed spaces,
  {forward (full := TauCeti.MemW1pLoc)}`MemW1pLoc` is independent of the choice of additive Haar
  measure ({forward}`TauCeti.memW1pLoc_iff_of_isAddHaarMeasure`), invariant under finite nonzero
  measure rescaling ({forward}`TauCeti.memW1pLoc_smul_measure_iff`), and preserved and reflected by
  every continuous linear equivalence $`e` from $`E_1` to $`E`
  ({forward}`ContinuousLinearEquiv.memW1pLoc_comp_iff`), regardless of Jacobian determinant or
  choice of equivalent norm ({forward}`TauCeti.memW1pLoc_comp_toLp_iff`); the corresponding
  {name}`TauCeti.MemLpLoc` invariance results live in
  {module}`TauCeti.MeasureTheory.Function.MemLpLoc`.

## References

* W. P. Ziemer, _Weakly Differentiable Functions_, Graduate Texts in Mathematics 120, Springer,
  1989, §2.1–§2.2.
* W. Arendt and M. Kreuter, _Mapping theorems for Sobolev spaces of vector-valued functions_,
  Studia Math. 240 (2018), 275–299 (Bochner strong measurability vs. scalar weak differentiability).
-/

public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace TauCeti

section Basic

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} {p q : ℝ≥0∞} {Ω Ω' : Opens E} {u v : E → F}

/-- A map $`u : E \to F` on an open set $`\Omega \subseteq E` belongs to the first-order local
Sobolev class {lean}`MemW1pLoc p Ω u μ` when {lean}`u` is locally $`L^p(\mu)` on {lean}`Ω` and has a
weak Fréchet derivative on {lean}`Ω` with respect to {lean}`μ` that is also locally $`L^p(\mu)` on
{lean}`Ω`. -/
def MemW1pLoc (p : ℝ≥0∞) (Ω : Opens E) (u : E → F) (μ : Measure E := by volume_tac) : Prop :=
  MemLpLoc p Ω u μ ∧ ∃ Du : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u Du ∧ MemLpLoc p Ω Du μ

/-- Unfolding characterization of {name}`MemW1pLoc`. -/
theorem memW1pLoc_iff :
    MemW1pLoc p Ω u μ ↔
      MemLpLoc p Ω u μ ∧ ∃ Du : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u Du ∧ MemLpLoc p Ω Du μ :=
  Iff.rfl

/-- Every member of $`\operatorname{MemW1pLoc}(p, \Omega)` belongs to
$`\operatorname{MemLpLoc}(p, \Omega)`. -/
theorem MemW1pLoc.memLpLoc (hu : MemW1pLoc p Ω u μ) : MemLpLoc p Ω u μ :=
  hu.1

/-- Every member of $`\operatorname{MemW1pLoc}(p, \Omega)` admits a weak Fréchet derivative in
$`\operatorname{MemLpLoc}(p, \Omega)`. -/
theorem MemW1pLoc.exists_hasWeakFDerivOn (hu : MemW1pLoc p Ω u μ) :
    ∃ Du : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u Du ∧ MemLpLoc p Ω Du μ :=
  hu.2

/-- Membership in {name}`MemW1pLoc` supplies completeness of the codomain, inherited from
{name}`HasWeakFDerivOn`. -/
theorem MemW1pLoc.completeSpace (hu : MemW1pLoc p Ω u μ) : CompleteSpace F := by
  obtain ⟨_, hDu, _⟩ := hu.exists_hasWeakFDerivOn
  exact hDu.completeSpace

/-- Every weak derivative of a member of $`\operatorname{MemW1pLoc}(p, \Omega)` is locally $`L^p` on
{lean}`Ω`, not only the existential witness, since weak derivatives on {lean}`Ω` agree almost
everywhere. -/
theorem MemW1pLoc.memLpLoc_of_hasWeakFDerivOn [FiniteDimensional ℝ E] [BorelSpace E]
    (hu : MemW1pLoc p Ω u μ) {Du : E → E →L[ℝ] F} (hDu : HasWeakFDerivOn μ Ω u Du) :
    MemLpLoc p Ω Du μ := by
  obtain ⟨Du', hDu', hLp⟩ := hu.exists_hasWeakFDerivOn
  exact hLp.congr_ae (hDu'.ae_eq hDu)

/-- Every member of $`\operatorname{MemW1pLoc}(p, \Omega)` is locally integrable on {lean}`Ω` for
_every_ exponent $`p : \mathbb{R}\ge0\infty`, since local integrability is part of
{name}`HasWeakFDerivOn`. -/
theorem MemW1pLoc.locallyIntegrableOn (hu : MemW1pLoc p Ω u μ) :
    LocallyIntegrableOn u Ω μ := by
  obtain ⟨_, hDu, _⟩ := hu.exists_hasWeakFDerivOn
  exact hDu.locallyIntegrableOn

/-- On a second-countable domain, every member of $`\operatorname{MemW1pLoc}(p, \Omega)` is
almost-everywhere strongly measurable on {lean}`Ω`, for every exponent $`p : \mathbb{R}\ge0\infty`.
-/
theorem MemW1pLoc.aestronglyMeasurable_restrict [SecondCountableTopology E]
    (hu : MemW1pLoc p Ω u μ) : AEStronglyMeasurable u (μ.restrict Ω) :=
  hu.locallyIntegrableOn.aestronglyMeasurable

/-- {name}`MemW1pLoc` restricts to any smaller open subset. -/
theorem MemW1pLoc.mono (hu : MemW1pLoc p Ω u μ) (hΩ : Ω' ≤ Ω) : MemW1pLoc p Ω' u μ := by
  obtain ⟨hLp, Du, hDu, hDuLp⟩ := hu
  exact ⟨hLp.mono_set hΩ, Du, hDu.mono hΩ, hDuLp.mono_set hΩ⟩

/-- Almost-everywhere equality on {lean}`Ω` preserves $`\operatorname{MemW1pLoc}(p, \Omega)`. -/
theorem MemW1pLoc.congr_ae (hu : MemW1pLoc p Ω u μ) (huv : u =ᵐ[μ.restrict Ω] v) :
    MemW1pLoc p Ω v μ := by
  obtain ⟨hLp, Du, hDu, hDuLp⟩ := hu
  exact ⟨hLp.congr_ae huv, Du, hDu.congr_ae huv, hDuLp⟩

/-- Restricting to a smaller open subset preserves {name}`MemW1pLoc` for any map agreeing with the
original one there. -/
theorem MemW1pLoc.congr_mono [OpensMeasurableSpace E] (hu : MemW1pLoc p Ω u μ)
    (hvu : Set.EqOn v u Ω') (hΩ : Ω' ≤ Ω) : MemW1pLoc p Ω' v μ :=
  (hu.mono hΩ).congr_ae <| by
    filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with x hx using (hvu hx).symm

/-- $`\operatorname{MemW1pLoc}(p, \Omega)` depends only on the values of the map on {lean}`Ω`. -/
theorem MemW1pLoc.congr [OpensMeasurableSpace E] (hu : MemW1pLoc p Ω u μ)
    (hvu : Set.EqOn v u Ω) : MemW1pLoc p Ω v μ :=
  hu.congr_mono hvu le_rfl

/-- Decreasing the exponent preserves {name}`MemW1pLoc` whenever compact subsets have finite
measure. -/
theorem MemW1pLoc.mono_exponent [IsFiniteMeasureOnCompacts μ]
    (hu : MemW1pLoc p Ω u μ) (hqp : q ≤ p) : MemW1pLoc q Ω u μ := by
  obtain ⟨hLp, Du, hDu, hDuLp⟩ := hu
  exact ⟨hLp.mono_exponent hqp, Du, hDu, hDuLp.mono_exponent hqp⟩

/-! # Algebraic and linear operations -/

/-- The zero map belongs to $`\operatorname{MemW1pLoc}(p, \Omega)` for every complete codomain. -/
@[simp]
theorem memW1pLoc_zero [CompleteSpace F] : MemW1pLoc p Ω (0 : E → F) μ :=
  ⟨memLpLoc_zero, 0, hasWeakFDerivOn_zero, memLpLoc_zero⟩

/-- Every constant map belongs to $`\operatorname{MemW1pLoc}(p, \Omega)` on a finite-dimensional
space with a Borel additive Haar measure. -/
@[simp]
theorem memW1pLoc_const [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    [CompleteSpace F] (c : F) :
    MemW1pLoc p Ω (fun _ => c) μ :=
  ⟨memLpLoc_const c, 0, hasWeakFDerivOn_iff.2 fun w =>
    hasWeakLineDerivOn_const (μ := μ) (Ω := Ω) (v := w) c, memLpLoc_zero⟩

/-- {name}`MemW1pLoc` is closed under addition. -/
theorem MemW1pLoc.add [OpensMeasurableSpace E] (hu : MemW1pLoc p Ω u μ)
    (hv : MemW1pLoc p Ω v μ) : MemW1pLoc p Ω (u + v) μ := by
  obtain ⟨huLp, Du, hDu, hDuLp⟩ := hu
  obtain ⟨hvLp, Dv, hDv, hDvLp⟩ := hv
  exact ⟨huLp.add hvLp, Du + Dv, hDu.add hDv, hDuLp.add hDvLp⟩

/-- {name}`MemW1pLoc` is closed under negation. -/
theorem MemW1pLoc.neg (hu : MemW1pLoc p Ω u μ) : MemW1pLoc p Ω (-u) μ := by
  obtain ⟨huLp, Du, hDu, hDuLp⟩ := hu
  exact ⟨huLp.neg, -Du, hDu.neg, hDuLp.neg⟩

/-- {name}`MemW1pLoc` is closed under subtraction. -/
theorem MemW1pLoc.sub [OpensMeasurableSpace E] (hu : MemW1pLoc p Ω u μ)
    (hv : MemW1pLoc p Ω v μ) : MemW1pLoc p Ω (u - v) μ := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- {name}`MemW1pLoc` is closed under real scalar multiplication. -/
theorem MemW1pLoc.const_smul (hu : MemW1pLoc p Ω u μ) (c : ℝ) : MemW1pLoc p Ω (c • u) μ := by
  obtain ⟨huLp, Du, hDu, hDuLp⟩ := hu
  exact ⟨huLp.const_smul c, c • Du, hDu.const_smul c, hDuLp.const_smul c⟩

/-- Finite sums preserve {name}`MemW1pLoc`. -/
theorem MemW1pLoc.sum {ι : Type*} [OpensMeasurableSpace E] [CompleteSpace F] (s : Finset ι)
    {f : ι → E → F} (hf : ∀ i ∈ s, MemW1pLoc p Ω (f i) μ) :
    MemW1pLoc p Ω (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using (memW1pLoc_zero (p := p) (Ω := Ω))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Pi.add_def] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Postcomposition with a continuous linear map into a complete codomain preserves
{name}`MemW1pLoc`. -/
theorem MemW1pLoc.clm_comp [OpensMeasurableSpace E] [CompleteSpace G] (hu : MemW1pLoc p Ω u μ)
    (L : F →L[ℝ] G) : MemW1pLoc p Ω (fun x => L (u x)) μ := by
  obtain ⟨huLp, Du, hDu, hDuLp⟩ := hu
  exact ⟨huLp.clm_comp L, fun x => L.comp (Du x), hDu.clm_comp L,
    hDuLp.clm_comp ((ContinuousLinearMap.compL ℝ E F G) L)⟩

/-- Postcomposition with a continuous linear equivalence preserves and reflects {name}`MemW1pLoc`,
transferring completeness between codomains automatically. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.comp_memW1pLoc_iff [OpensMeasurableSpace E] (e : F ≃L[ℝ] G) :
    MemW1pLoc p Ω (fun x => e (u x)) μ ↔ MemW1pLoc p Ω u μ := by
  constructor
  · intro h
    have : CompleteSpace G := h.completeSpace
    have : CompleteSpace F :=
      (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance
    simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using
      h.clm_comp e.symm.toContinuousLinearMap
  · intro h
    have : CompleteSpace F := h.completeSpace
    have : CompleteSpace G :=
      (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mp inferInstance
    exact h.clm_comp e.toContinuousLinearMap

/-- *Banach rays.* Scaling a fixed vector $`v : F` in a complete space by a scalar function
{lean}`MemW1pLoc p Ω a μ` produces a map $`x \mapsto a x \cdot v` in
$`\operatorname{MemW1pLoc}(p, \Omega)`. -/
theorem MemW1pLoc.smul_const [OpensMeasurableSpace E] [CompleteSpace F] {a : E → ℝ}
    (ha : MemW1pLoc p Ω a μ) (v : F) : MemW1pLoc p Ω (fun x => a x • v) μ :=
  ha.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

/-- Pairing two maps in $`\operatorname{MemW1pLoc}(p, \Omega)` produces a product-valued map in
$`\operatorname{MemW1pLoc}(p, \Omega)`. -/
theorem MemW1pLoc.prodMk [OpensMeasurableSpace E] {w : E → G} (hu : MemW1pLoc p Ω u μ)
    (hw : MemW1pLoc p Ω w μ) : MemW1pLoc p Ω (fun x => (u x, w x)) μ := by
  have : CompleteSpace F := hu.completeSpace
  have : CompleteSpace G := hw.completeSpace
  have h := (hu.clm_comp (ContinuousLinearMap.inl ℝ F G)).add
    (hw.clm_comp (ContinuousLinearMap.inr ℝ F G))
  convert h using 1
  ext x <;> simp

/-- The pointwise product map {lean}`fun x => (A x).prodMap (B x)` of two operator fields in
$`\operatorname{MemW1pLoc}(p, \Omega)` (acting componentwise on $`E_1 \times E_3`) belongs to
$`\operatorname{MemW1pLoc}(p, \Omega)`. -/
theorem MemW1pLoc.prodMap {E₁ E₂ E₃ E₄ : Type*} [OpensMeasurableSpace E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [CompleteSpace E₄]
    {A : E → E₁ →L[ℝ] E₂} {B : E → E₃ →L[ℝ] E₄} (hA : MemW1pLoc p Ω A μ)
    (hB : MemW1pLoc p Ω B μ) :
    MemW1pLoc p Ω (fun x => (A x).prodMap (B x)) μ := by
  simpa using (hA.prodMk hB).clm_comp (ContinuousLinearMap.prodMapL ℝ E₁ E₂ E₃ E₄)

/-! # Classical differentiability and Lipschitz maps -/

/-- A map continuous on {lean}`Ω` lies in $`\operatorname{MemW1pLoc}(p, \Omega)` if and only if it
admits a weak derivative on {lean}`Ω` lying in $`\operatorname{MemLpLoc}(p, \Omega)`. -/
theorem _root_.ContinuousOn.memW1pLoc_iff [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ]
    (hu : ContinuousOn u Ω) :
    MemW1pLoc p Ω u μ ↔ ∃ Du : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u Du ∧ MemLpLoc p Ω Du μ :=
  ⟨MemW1pLoc.exists_hasWeakFDerivOn, fun h => ⟨hu.memLpLoc, h⟩⟩

/-- On a finite-dimensional space with a Borel additive Haar measure, a map differentiable on
{lean}`Ω` with continuous Fréchet derivative on {lean}`Ω` belongs to
$`\operatorname{MemW1pLoc}(p, \Omega)` for every exponent {lean}`p`. -/
theorem _root_.DifferentiableOn.memW1pLoc_of_continuousOn_fderiv [FiniteDimensional ℝ E]
    [BorelSpace E] [μ.IsAddHaarMeasure] [CompleteSpace F]
    (hu : DifferentiableOn ℝ u Ω) (hDu : ContinuousOn (fderiv ℝ u) Ω) : MemW1pLoc p Ω u μ :=
  ⟨hu.continuousOn.memLpLoc, fderiv ℝ u,
    hasWeakFDerivOn_of_differentiableOn (hDu.locallyIntegrableOn Ω.isOpen.measurableSet)
      fun _ hx => hu.differentiableAt (Ω.isOpen.mem_nhds hx),
    hDu.memLpLoc⟩

/-- A $`C^1` map on {lean}`Ω` belongs to $`\operatorname{MemW1pLoc}(p, \Omega)` for every exponent
{lean}`p`. -/
theorem _root_.ContDiffOn.memW1pLoc [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] [CompleteSpace F] (hu : ContDiffOn ℝ 1 u Ω) :
    MemW1pLoc p Ω u μ :=
  ⟨hu.continuousOn.memLpLoc, fderiv ℝ u, hu.hasWeakFDerivOn_fderiv,
    (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).memLpLoc⟩

/-- A globally $`C^1` map belongs to $`\operatorname{MemW1pLoc}(p, \Omega)` on every open set and
for every exponent {lean}`p`. -/
theorem _root_.ContDiff.memW1pLoc [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] [CompleteSpace F] (hu : ContDiff ℝ 1 u) :
    MemW1pLoc p Ω u μ :=
  hu.contDiffOn.memW1pLoc

/-- Every continuous linear map belongs to $`\operatorname{MemW1pLoc}(p, \Omega)` for every exponent
{lean}`p`. -/
theorem _root_.ContinuousLinearMap.memW1pLoc [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] [CompleteSpace F] (L : E →L[ℝ] F) :
    MemW1pLoc p Ω L μ :=
  L.contDiff.memW1pLoc

/-- If a $`C^1` map {lean}`g` on {lean}`Ω` agrees almost everywhere on {lean}`Ω` with
{lean}`MemW1pLoc p Ω u μ`, then {lean}`fderiv ℝ g` is a weak derivative of {lean}`u` on {lean}`Ω`
and belongs to $`\operatorname{MemLpLoc}(p, \Omega)`. -/
theorem MemW1pLoc.hasWeakFDerivOn_fderiv_of_contDiffOn [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] {g : E → F} (hu : MemW1pLoc p Ω u μ)
    (hg : ContDiffOn ℝ 1 g Ω) (hug : u =ᵐ[μ.restrict Ω] g) :
    HasWeakFDerivOn μ Ω u (fderiv ℝ g) ∧ MemLpLoc p Ω (fderiv ℝ g) μ := by
  have := hu.completeSpace
  have hg' : HasWeakFDerivOn μ Ω g (fderiv ℝ g) := hg.hasWeakFDerivOn_fderiv
  exact ⟨hg'.congr_ae hug.symm, hu.memLpLoc_of_hasWeakFDerivOn (hg'.congr_ae hug.symm)⟩

/-- *Rademacher's theorem in {name}`MemW1pLoc`.* A map locally Lipschitz on {lean}`Ω` between
finite-dimensional real normed spaces belongs to $`\operatorname{MemW1pLoc}(p, \Omega)` for every
exponent {lean}`p`. -/
theorem _root_.LocallyLipschitzOn.memW1pLoc [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
    (hu : LocallyLipschitzOn Ω u) : MemW1pLoc p Ω u μ := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  refine ⟨hu.continuousOn.memLpLoc, fderiv ℝ u, hu.hasWeakFDerivOn_fderiv,
    memLpLoc_of_forall_eventually_norm_le (measurable_fderiv ℝ u).aestronglyMeasurable
      fun x hx => ?_⟩
  obtain ⟨K, t, ht, hK⟩ := hu hx
  rw [nhdsWithin_eq_nhds.2 (Ω.isOpen.mem_nhds hx)] at ht
  exact ⟨K, (eventually_mem_nhds_iff.2 ht).mono fun _ hy => norm_fderiv_le_of_lipschitzOn ℝ hy hK⟩

/-- A map Lipschitz on {lean}`Ω` between finite-dimensional real normed spaces belongs to
$`\operatorname{MemW1pLoc}(p, \Omega)` for every exponent {lean}`p`. -/
theorem _root_.LipschitzOnWith.memW1pLoc [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] {K : ℝ≥0}
    (hu : LipschitzOnWith K u Ω) : MemW1pLoc p Ω u μ :=
  LocallyLipschitzOn.memW1pLoc fun _ _ => ⟨K, Ω, self_mem_nhdsWithin, hu⟩

/-- A globally Lipschitz map between finite-dimensional real normed spaces belongs to
$`\operatorname{MemW1pLoc}(p, \Omega)` on every open set and for every exponent {lean}`p`. -/
theorem _root_.LipschitzWith.memW1pLoc [FiniteDimensional ℝ E] [BorelSpace E]
    [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F] {K : ℝ≥0}
    (hu : LipschitzWith K u) : MemW1pLoc p Ω u μ :=
  hu.locallyLipschitz.locallyLipschitzOn.memW1pLoc

/-! # Sheaf and locality properties -/

/-- *Sheaf property for {name}`MemW1pLoc`.* On a finite-dimensional Borel space with complete
codomain, $`\operatorname{MemW1pLoc}(p)` on a union of open sets is equivalent to
$`\operatorname{MemW1pLoc}(p)` on each member of the cover. Completeness of {lean}`F` is assumed so
that the equivalence holds for an empty cover. -/
theorem memW1pLoc_iSup_iff [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F]
    {ι : Type*} (V : ι → Opens E) :
    MemW1pLoc p (⨆ i, V i) u μ ↔ ∀ i, MemW1pLoc p (V i) u μ := by
  refine ⟨fun hu i => hu.mono (le_iSup V i), fun h => ?_⟩
  choose D hD hDLp using fun i => (h i).exists_hasWeakFDerivOn
  obtain ⟨G, hG, hGD⟩ := exists_hasWeakFDerivOn_iSup V D hD
  refine ⟨(memLpLoc_iSup_iff V).2 fun i => (h i).memLpLoc, G, hG,
    (memLpLoc_iSup_iff V).2 fun i => (hDLp i).congr_ae (hGD i).symm⟩

/-- *Pointwise locality of {name}`MemW1pLoc`.* Membership on {lean}`Ω` holds if and only if every
point of {lean}`Ω` has an open neighbourhood inside {lean}`Ω` on which membership holds. -/
theorem memW1pLoc_iff_locally [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] :
    MemW1pLoc p Ω u μ ↔ ∀ x ∈ Ω, ∃ W : Opens E, x ∈ W ∧ W ≤ Ω ∧ MemW1pLoc p W u μ := by
  refine ⟨fun hu x hx => ⟨Ω, hx, le_rfl, hu⟩, fun h => ?_⟩
  choose W hxW hWΩ hWu using fun x : Ω => h x.val x.property
  have hsup : (⨆ x : Ω, W x) = Ω :=
    le_antisymm (iSup_le hWΩ) fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  exact hsup ▸ (memW1pLoc_iSup_iff W).2 hWu

end Basic

/-! # Coordinates and dual testing -/

section Coordinates

/-- *Codomain basis characterization.* Membership in $`\operatorname{MemW1pLoc}(p, \Omega)` into a
space with a finite basis {lean}`b` is equivalent to membership of every scalar coordinate
{lean}`fun i x => b.repr (u x) i`. -/
theorem _root_.Module.Basis.memW1pLoc_iff {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Finite ι] {μ : Measure E} {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} (b : Module.Basis ι ℝ F) :
    MemW1pLoc p Ω u μ ↔ ∀ i, MemW1pLoc p Ω (fun x => b.repr (u x) i) μ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  constructor
  · intro h i
    exact h.clm_comp ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap)
  · intro h
    have hs : MemW1pLoc p Ω (fun x => ∑ i, b.repr (u x) i • b i) μ :=
      MemW1pLoc.sum Finset.univ fun i _ => (h i).smul_const (b i)
    simpa only [b.sum_repr] using hs

/-- *Domain basis characterization (partial derivatives).* Given a finite basis {lean}`b` of
{lean}`E`, {lean}`MemW1pLoc p Ω u μ` if and only if {lean}`MemLpLoc p Ω u μ` and, in each basis
direction $`b(i)`, {lean}`u` has a weak directional derivative $`u_i` on {lean}`Ω` belonging to
$`\operatorname{MemLpLoc}(p, \Omega)`. Completeness of {lean}`F` and finite measure on compacts
handle the zero-dimensional domain ({lean}`IsEmpty ι`). -/
theorem _root_.Module.Basis.memW1pLoc_iff_apply {E F ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Finite ι]
    {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} (b : Module.Basis ι ℝ E) :
    MemW1pLoc p Ω u μ ↔
      MemLpLoc p Ω u μ ∧
        ∀ i, ∃ u' : E → F, HasWeakLineDerivOn μ Ω u u' (b i) ∧ MemLpLoc p Ω u' μ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  constructor
  · rintro ⟨huLp, Du, hDu, hDuLp⟩
    exact ⟨huLp, fun i => ⟨fun x => Du x (b i), hDu.hasWeakLineDerivOn (b i),
      hDuLp.clm_comp (ContinuousLinearMap.apply ℝ F (b i))⟩⟩
  · rintro ⟨huLp, h⟩
    choose u' hu' hu'Lp using h
    have huLoc : LocallyIntegrableOn u Ω μ := by
      rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
      · have : Subsingleton E := b.repr.toEquiv.subsingleton
        have huc : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
        rw [huc]
        exact (integrableOn_const
          (hs := (Set.toFinite (Ω : Set E)).isCompact.measure_lt_top.ne)).locallyIntegrableOn
      · exact (hu' i₀).locallyIntegrableOn
    let coordCLM : ι → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
    let Du : E → E →L[ℝ] F := fun x => ∑ i, (coordCLM i).smulRight (u' i x)
    have hDu : HasWeakFDerivOn μ Ω u Du :=
      b.hasWeakFDerivOn_sum_smulRight huLoc hu'
    have hDuLp : MemLpLoc p Ω Du μ :=
      MemLpLoc.sum Finset.univ fun i _ =>
        (hu'Lp i).clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (coordCLM i))
    exact ⟨huLp, Du, hDu, hDuLp⟩

/-- *Testing {name}`MemW1pLoc` against the continuous dual.* For $`1 \le p` and a complete codomain
{lean}`F`, once $`u : E \to F` and a candidate {lean}`Du : E → E →L[ℝ] F` already belong to
$`\operatorname{MemLpLoc}(p, \Omega)`, testing $`\ell \circ Du` as weak derivative of
$`\mathcal{l} \circ u` for every $`\ell` in {lean}`StrongDual ℝ F` certifies
{lean}`MemW1pLoc p Ω u μ`. Prior {name}`MemLpLoc` membership cannot be dropped in infinite
dimensions (see
{name (scope := "TauCeti.Analysis.Sobolev.Local.FirstOrder.Examples")}`TauCeti.forall_strongDual_memW1pLoc_and_not_memLpLoc_lpSingle`
in {module -checked}`TauCeti.Analysis.Sobolev.Local.FirstOrder.Examples`). -/
theorem MemLpLoc.memW1pLoc_of_forall_strongDual {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : MemLpLoc p Ω u μ) (hDu : MemLpLoc p Ω Du μ) (hp : 1 ≤ p)
    (h : ∀ ℓ : StrongDual ℝ F,
      HasWeakFDerivOn μ Ω (fun x => ℓ (u x)) (fun x => ℓ.comp (Du x))) :
    MemW1pLoc p Ω u μ :=
  ⟨hu, Du, hasWeakFDerivOn_of_forall_strongDual
    (hu.locallyIntegrableOn hp Ω.isOpen.isLocallyClosed)
    (fun v => (hDu.clm_comp (ContinuousLinearMap.apply ℝ F v)).locallyIntegrableOn hp
      Ω.isOpen.isLocallyClosed) h, hDu⟩

/-- *Characterization of {name}`MemW1pLoc` through the continuous dual.* For $`1 \le p` and a
complete codomain {lean}`F`, {lean}`MemW1pLoc p Ω u μ` if and only if {lean}`MemLpLoc p Ω u μ` and
there exists $`Du \in \operatorname{MemLpLoc}(p, \Omega)` such that $`\ell \circ Du` is a weak
derivative of $`\mathcal{l} \circ u` on {lean}`Ω` for every $`\ell` in {lean}`StrongDual ℝ F`. -/
theorem memW1pLoc_iff_forall_strongDual {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} (hp : 1 ≤ p) :
    MemW1pLoc p Ω u μ ↔
      MemLpLoc p Ω u μ ∧ ∃ Du : E → E →L[ℝ] F, MemLpLoc p Ω Du μ ∧
        ∀ ℓ : StrongDual ℝ F,
          HasWeakFDerivOn μ Ω (fun x => ℓ (u x)) (fun x => ℓ.comp (Du x)) := by
  refine ⟨fun ⟨hu, Du, hDu, hDuLp⟩ => ⟨hu, Du, hDuLp, fun ℓ => hDu.clm_comp (ℓ : F →L[ℝ] ℝ)⟩, ?_⟩
  rintro ⟨hu, Du, hDuLp, h⟩
  exact hu.memW1pLoc_of_forall_strongDual hDuLp hp h

end Coordinates

/-! # Haar-measure independence and linear invariance -/

section HaarAndLinear

/-- *Haar-measure independence of {name}`MemW1pLoc`.* On a finite-dimensional real normed space,
{name}`MemW1pLoc` does not depend on the choice of Borel additive Haar measure. -/
theorem memW1pLoc_iff_of_isAddHaarMeasure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} :
    MemW1pLoc p Ω u μ ↔ MemW1pLoc p Ω u ν := by
  simp only [memW1pLoc_iff, memLpLoc_iff_of_isAddHaarMeasure μ ν,
    hasWeakFDerivOn_iff_of_isAddHaarMeasure μ ν]

/-- Multiplying the measure by a finite nonzero constant leaves {name}`MemW1pLoc` unchanged. -/
theorem memW1pLoc_smul_measure_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ⊤) {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} :
    MemW1pLoc p Ω u (c • μ) ↔ MemW1pLoc p Ω u μ := by
  simp only [memW1pLoc_iff, memLpLoc_smul_measure_iff hc₀ hc,
    hasWeakFDerivOn_smul_measure_iff hc₀ hc]

/-- *Precomposition with a continuous linear equivalence in {name}`MemW1pLoc`.* Any continuous
linear equivalence {lean}`e : E₁ ≃L[ℝ] E` between finite-dimensional real normed spaces carrying
Borel additive Haar measures pulls $`\operatorname{MemW1pLoc}(p, V)` back to
$`\operatorname{MemW1pLoc}(p, U)` whenever {lean}`MapsTo e U V`. -/
theorem MemW1pLoc.comp_continuousLinearEquiv {E₁ E F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E₁} [μ.IsAddHaarMeasure] {ν : Measure E} [ν.IsAddHaarMeasure]
    {p : ℝ≥0∞} {U : Opens E₁} {V : Opens E} {u : E → F}
    (hu : MemW1pLoc p V u ν) (e : E₁ ≃L[ℝ] E) (hUV : MapsTo e U V) :
    MemW1pLoc p U (u ∘ e) μ := by
  obtain ⟨huLp, Du, hDu, hDuLp⟩ := hu
  refine ⟨((e.memLpLoc_comp_right_iff μ ν).2 huLp).mono_set hUV,
    fun x => (Du (e x)).comp (e : E₁ →L[ℝ] E),
    hDu.comp_continuousLinearEquiv_of_isAddHaarMeasure e hUV, ?_⟩
  exact (((e.memLpLoc_comp_right_iff μ ν).2 hDuLp).mono_set hUV).clm_comp
    ((ContinuousLinearMap.compL ℝ E₁ E F).flip (e : E₁ →L[ℝ] E))

/-- *Linear and norm invariance of {name}`MemW1pLoc`.* For any continuous linear equivalence
{lean}`e : E₁ ≃L[ℝ] E` between finite-dimensional real normed spaces carrying Borel additive Haar
measures, $`u \circ e \in \operatorname{MemW1pLoc}(p, e^{-1}(\Omega))` if and only if
$`u \in \operatorname{MemW1pLoc}(p, \Omega)`. -/
theorem _root_.ContinuousLinearEquiv.memW1pLoc_comp_iff {E₁ E F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] {μ : Measure E₁} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} (e : E₁ ≃L[ℝ] E) :
    MemW1pLoc p (Ω.comap e.toHomeomorph.toContinuousMap) (u ∘ e) μ ↔ MemW1pLoc p Ω u ν := by
  refine ⟨fun h => ?_, fun h =>
    h.comp_continuousLinearEquiv e (mapsTo_preimage e (Ω : Set E))⟩
  have hVU : MapsTo e.symm Ω (Ω.comap e.toHomeomorph.toContinuousMap) := fun y hy => by
    simpa using hy
  simpa [Function.comp_def] using h.comp_continuousLinearEquiv (ν := μ) (μ := ν) e.symm hVU

/-- *Equivalence of supremum and Euclidean norms on $`\mathbb{R}^n`.* Identifying
{lean}`(Fin n → ℝ)` (carrying the supremum norm) with {lean}`EuclideanSpace ℝ (Fin n)` (carrying the
$`\mathcal{l}^2` norm) via {lean}`WithLp.toLp 2` preserves and reflects {name}`MemW1pLoc`. -/
theorem memW1pLoc_comp_toLp_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {U : Opens (Fin n → ℝ)} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → F} (hU : (U : Set (Fin n → ℝ)) = WithLp.toLp 2 ⁻¹' Ω) :
    MemW1pLoc p U (u ∘ WithLp.toLp 2) ↔ MemW1pLoc p Ω u := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm
  have he : ⇑e = WithLp.toLp 2 := PiLp.coe_symm_continuousLinearEquiv 2 ℝ _
  have hUe : U = Ω.comap e.toHomeomorph.toContinuousMap :=
    SetLike.ext' <| by
      rw [hU, ← he, Opens.coe_comap, Homeomorph.coe_toContinuousMap, e.coe_toHomeomorph]
  rw [hUe, ← he]
  exact e.memW1pLoc_comp_iff

end HaarAndLinear

end TauCeti
