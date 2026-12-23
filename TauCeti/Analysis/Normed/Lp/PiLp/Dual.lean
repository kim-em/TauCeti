/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.BoundedContinuous
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate dual representation for finite $`L^p` products of $`\mathcal{l}^1` spaces

Pulling back a continuous linear functional $`\Lambda` on a product
$`\operatorname{PiLp}(p, i \mapsto \ell^1(\alpha i, \mathbb{k}))` along the coordinate inclusions
{name}`PiLp.singleCLM` produces coordinate bounded continuous functions
$`\operatorname{piLpCoordBCF}(\Lambda, i) : \alpha i \to^{b} \mathbb{k}` whenever each
coordinate space $`\alpha i` carries the discrete topology and $`\mathbb{k}` is a complete
nontrivially normed field.

When the index type $`\iota` is finite, $`\Lambda` is recovered as the sum of the
$`\mathcal{l}^1`-pairings {name}`lp.bcfPairing` of $`v(i)` with
$`\operatorname{piLpCoordBCF}(\Lambda, i)` ({forward}`StrongDual.apply_eq_sum_bcfPairing`).
Conversely, on arbitrary topological coordinate spaces $`\alpha i` over a complete
nontrivially normed field $`\mathbb{k}`, {forward}`StrongDual.ofPiLpCoordBCF` assembles a
continuous linear functional from any family of bounded continuous coordinate functions by
summing the coordinate pairings composed with {name}`PiLp.proj`. For discrete coordinate spaces
over a complete nontrivially normed field, these two constructions form the
linear equivalence {forward}`StrongDual.piLpCoordBCFEquiv`.

## Main definitions

* {forward}`StrongDual.piLpCoordBCF`: for discrete coordinate spaces $`\alpha i` over a complete
  nontrivially normed field $`\mathbb{k}`, the coordinate bounded functions
  $`y \mapsto \Lambda(\operatorname{PiLp.single}(p, i, \operatorname{lp.single}(1, y, 1)))`
  associated to
  $`\Lambda \in \operatorname{StrongDual}(\mathbb{k}, \operatorname{PiLp}(p, i \mapsto \ell^1(\alpha i, \mathbb{k})))`.
* {forward}`StrongDual.ofPiLpCoordBCF`: for finite $`\iota`, assemble a continuous linear functional
  on $`\operatorname{PiLp}(p, i \mapsto \ell^1(\alpha i, \mathbb{k}))` from a family $`f`, with each
  $`f(i)` a bounded continuous function $`\alpha i \to \mathbb{k}`.
* {forward}`StrongDual.piLpCoordBCFEquiv`: for finite $`\iota` and discrete coordinate spaces
  $`\alpha i` over a complete nontrivially normed field $`\mathbb{k}`, the linear equivalence
  ($`\mathbb{k}`-linear) between
  $`\operatorname{StrongDual}(\mathbb{k}, \operatorname{PiLp}(p, i \mapsto \ell^1(\alpha i, \mathbb{k})))`
  and the families, indexed by $`i`, of bounded continuous functions $`\alpha i \to \mathbb{k}`.

## Main results

* {forward}`StrongDual.apply_piLpSingle_eq_bcfPairing`: single-coordinate pairing formula on
  $`\operatorname{PiLp.single}(p, i, u)` for discrete coordinate spaces over a complete
  nontrivially normed field $`\mathbb{k}`.
* {forward}`StrongDual.norm_piLpCoordBCF_le`:
  $`\|\operatorname{piLpCoordBCF}(\Lambda, i)\| \le \|\Lambda\|` when $`\iota` is finite and
  $`1 \le p`.
* {forward}`StrongDual.apply_eq_sum_bcfPairing`: finite-product coordinate pairing decomposition for
  discrete coordinate spaces over a complete nontrivially normed field $`\mathbb{k}`.
* {forward}`StrongDual.ofPiLpCoordBCF_piLpSingle`: single-coordinate pairing formula for
  {forward}`StrongDual.ofPiLpCoordBCF` on arbitrary topological coordinate spaces.
* {forward}`StrongDual.piLpCoordBCF_ofPiLpCoordBCF`, {forward}`StrongDual.piLpCoordBCF_injective`,
  {forward}`StrongDual.ext_piLpCoordBCF`: coordinate recovery, uniqueness, and extensionality for
  {forward}`StrongDual.piLpCoordBCF`.
-/

public section

noncomputable section

open scoped ENNReal BoundedContinuousFunction

namespace StrongDual

section PiLpCoordBCF

variable {ι : Type*} {α : ι → Type*} {𝕜 : Type*}
  [∀ i, TopologicalSpace (α i)] [∀ i, DiscreteTopology (α i)]
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {p : ℝ≥0∞}

/-- For discrete coordinate spaces {lean}`α i` over a complete nontrivially normed field {lean}`𝕜`,
the {lean}`i`-th coordinate bounded function
$`y \mapsto \Lambda(\operatorname{PiLp.single}(p, i, \operatorname{lp.single}(1, y, 1)))` of a
continuous linear functional {lean}`Λ` on {lean}`PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)`. -/
def piLpCoordBCF (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) (i : ι) :
    α i →ᵇ 𝕜 :=
  letI := Classical.decEq ι
  (lp.bcfDualEquiv 𝕜 (α i)).symm
    (Λ.comp (PiLp.singleCLM p 𝕜 (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1) i))

/-- For discrete coordinate spaces {lean}`α i` over a complete nontrivially normed field {lean}`𝕜`,
evaluating {lean}`Λ` on a single coordinate
vector {lean}`PiLp.single (β := fun i ↦ lp (fun _ : α i ↦ 𝕜) 1) p i u` agrees with
the $`\mathcal{l}^1`-pairing of {lean}`u` against {lean}`Λ.piLpCoordBCF i`. -/
theorem apply_piLpSingle_eq_bcfPairing [inst : DecidableEq ι]
    (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) (i : ι)
    (u : lp (fun _ : α i ↦ 𝕜) 1) :
    Λ (PiLp.single p i u) = lp.bcfPairing 𝕜 (α i) 𝕜 u (Λ.piLpCoordBCF i) := by
  simp only [piLpCoordBCF, lp.bcfPairing_bcfDualEquiv_symm, ContinuousLinearMap.comp_apply,
    PiLp.singleCLM_apply]
  rw [Subsingleton.elim inst (Classical.decEq ι)]

/-- The {lean}`i`-th coordinate bounded function of {lean}`Λ` evaluates at {lean}`y` to
{lean}`Λ (PiLp.single p i (lp.single 1 y 1))`. -/
@[simp]
theorem piLpCoordBCF_apply [DecidableEq ι]
    (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) (i : ι)
    [DecidableEq (α i)] (y : α i) :
    Λ.piLpCoordBCF i y = Λ (PiLp.single p i (lp.single 1 y 1)) := by
  rw [Λ.apply_piLpSingle_eq_bcfPairing, lp.bcfPairing_single, one_smul]

@[simp]
theorem piLpCoordBCF_zero :
    piLpCoordBCF (ι := ι) (α := α) (𝕜 := 𝕜) (p := p) 0 = 0 := by
  classical
  ext i y
  simp [piLpCoordBCF_apply]

@[simp]
theorem piLpCoordBCF_add
    (Λ₁ Λ₂ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) :
    (Λ₁ + Λ₂).piLpCoordBCF = Λ₁.piLpCoordBCF + Λ₂.piLpCoordBCF := by
  classical
  ext i y
  simp [piLpCoordBCF_apply]

@[simp]
theorem piLpCoordBCF_neg
    (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) :
    (-Λ).piLpCoordBCF = -Λ.piLpCoordBCF := by
  classical
  ext i y
  simp [piLpCoordBCF_apply]

@[simp]
theorem piLpCoordBCF_sub
    (Λ₁ Λ₂ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) :
    (Λ₁ - Λ₂).piLpCoordBCF = Λ₁.piLpCoordBCF - Λ₂.piLpCoordBCF := by
  classical
  ext i y
  simp [piLpCoordBCF_apply]

@[simp]
theorem piLpCoordBCF_smul (c : 𝕜)
    (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) :
    (c • Λ).piLpCoordBCF = c • Λ.piLpCoordBCF := by
  classical
  ext i y
  simp [piLpCoordBCF_apply]

/-- When the coordinate index type {lean}`ι` is finite and $`1 \le p`, each coordinate bounded
function of {lean}`Λ` has supremum norm at most $`\|\Lambda\|`. -/
theorem norm_piLpCoordBCF_le [Fintype ι] [Fact (1 ≤ p)]
    (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) (i : ι) :
    ‖Λ.piLpCoordBCF i‖ ≤ ‖Λ‖ := by
  classical
  rw [piLpCoordBCF, LinearIsometryEquiv.norm_map]
  exact (Λ.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg Λ) (PiLp.norm_singleCLM_le i))

/-- When {lean}`ι` is finite and each coordinate space $`\alpha i` is discrete over a complete
nontrivially normed field {lean}`𝕜`, a continuous linear functional {lean}`Λ` on
{lean}`PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)` is the sum over $`i` of the
$`\mathcal{l}^1`-pairings with its coordinate bounded functions {lean}`fun i ↦ Λ.piLpCoordBCF i`. -/
theorem apply_eq_sum_bcfPairing [Fintype ι]
    (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)))
    (v : PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)) :
    Λ v = ∑ i : ι, lp.bcfPairing 𝕜 (α i) 𝕜 (v i) (Λ.piLpCoordBCF i) := by
  classical
  rw [← Λ.sum_comp_piLpSingleCLM v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [ContinuousLinearMap.comp_apply, PiLp.singleCLM_apply] using
    Λ.apply_piLpSingle_eq_bcfPairing i (v i)

end PiLpCoordBCF

section OfPiLpCoordBCF

variable {ι : Type*} [Fintype ι] {α : ι → Type*} {𝕜 : Type*}
  [∀ i, TopologicalSpace (α i)] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Assemble a continuous linear functional on the finite $`L^p` product
{lean}`PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)` from a family of bounded continuous coordinate
functions {lean}`f : ∀ i, α i →ᵇ 𝕜`, by summing the coordinate $`\mathcal{l}^1`-pairings composed
with the projections {name}`PiLp.proj`. -/
def ofPiLpCoordBCF (p : ℝ≥0∞) (f : ∀ i, α i →ᵇ 𝕜) :
    StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)) :=
  ∑ i : ι, ((lp.bcfPairing 𝕜 (α i) 𝕜).flip (f i)).comp
    (PiLp.proj p (fun j ↦ lp (fun _ : α j ↦ 𝕜) 1) i)

/-- Evaluating {lean}`ofPiLpCoordBCF p f` at {lean}`v` equals the sum of the
$`\mathcal{l}^1`-pairings of $`v(i)` with $`f(i)`. -/
@[simp]
theorem ofPiLpCoordBCF_apply (p : ℝ≥0∞) (f : ∀ i, α i →ᵇ 𝕜)
    (v : PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)) :
    ofPiLpCoordBCF p f v = ∑ i : ι, lp.bcfPairing 𝕜 (α i) 𝕜 (v i) (f i) := by
  simp [ofPiLpCoordBCF]

@[simp]
theorem ofPiLpCoordBCF_zero (p : ℝ≥0∞) :
    ofPiLpCoordBCF (ι := ι) (α := α) (𝕜 := 𝕜) p 0 = 0 := by
  ext v
  simp

@[simp]
theorem ofPiLpCoordBCF_add (p : ℝ≥0∞) (f g : ∀ i, α i →ᵇ 𝕜) :
    ofPiLpCoordBCF p (f + g) = ofPiLpCoordBCF p f + ofPiLpCoordBCF p g := by
  ext v
  simp [Finset.sum_add_distrib]

@[simp]
theorem ofPiLpCoordBCF_neg (p : ℝ≥0∞) (f : ∀ i, α i →ᵇ 𝕜) :
    ofPiLpCoordBCF p (-f) = -ofPiLpCoordBCF p f := by
  ext v
  simp

@[simp]
theorem ofPiLpCoordBCF_sub (p : ℝ≥0∞) (f g : ∀ i, α i →ᵇ 𝕜) :
    ofPiLpCoordBCF p (f - g) = ofPiLpCoordBCF p f - ofPiLpCoordBCF p g := by
  ext v
  simp [Finset.sum_sub_distrib]

@[simp]
theorem ofPiLpCoordBCF_smul (p : ℝ≥0∞) (c : 𝕜) (f : ∀ i, α i →ᵇ 𝕜) :
    ofPiLpCoordBCF p (c • f) = c • ofPiLpCoordBCF p f := by
  ext v
  simp [Finset.mul_sum]

/-- Evaluating {lean}`ofPiLpCoordBCF p f` on a single coordinate vector
{lean}`PiLp.single (β := fun i ↦ lp (fun _ : α i ↦ 𝕜) 1) p i u` yields
the $`\mathcal{l}^1`-pairing of {lean}`u` with {lean}`f i`. -/
@[simp high]
theorem ofPiLpCoordBCF_piLpSingle [DecidableEq ι] (p : ℝ≥0∞) (f : ∀ i, α i →ᵇ 𝕜)
    (i : ι) (u : lp (fun _ : α i ↦ 𝕜) 1) :
    ofPiLpCoordBCF p f (PiLp.single p i u) = lp.bcfPairing 𝕜 (α i) 𝕜 u (f i) := by
  rw [ofPiLpCoordBCF_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

end OfPiLpCoordBCF

section PiLpCoordBCFEquiv

variable {ι : Type*} {α : ι → Type*} {𝕜 : Type*}
  [∀ i, TopologicalSpace (α i)] [∀ i, DiscreteTopology (α i)]
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- For discrete coordinate spaces {lean}`α i` over a complete nontrivially normed field {lean}`𝕜`,
extracting the coordinate bounded functions of {lean}`ofPiLpCoordBCF p f` recovers {lean}`f`. -/
@[simp]
theorem piLpCoordBCF_ofPiLpCoordBCF [Fintype ι] {p : ℝ≥0∞} (f : ∀ i, α i →ᵇ 𝕜) (i : ι) :
    (ofPiLpCoordBCF p f).piLpCoordBCF i = f i := by
  classical
  ext y
  simp

/-- For discrete coordinate spaces $`\alpha i` over a complete nontrivially normed field {lean}`𝕜`,
reassembling a continuous linear functional {lean}`Λ` from {lean}`Λ.piLpCoordBCF` recovers
{lean}`Λ`. -/
@[simp]
theorem ofPiLpCoordBCF_piLpCoordBCF [Fintype ι] {p : ℝ≥0∞}
    (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) :
    ofPiLpCoordBCF p Λ.piLpCoordBCF = Λ := by
  ext v
  rw [ofPiLpCoordBCF_apply, ← Λ.apply_eq_sum_bcfPairing]

/-- For finite {lean}`ι` and discrete coordinate spaces $`\alpha i` over a complete nontrivially
normed field {lean}`𝕜`, a continuous linear functional on
{lean}`PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)` is uniquely determined by its coordinate bounded
functions {name}`StrongDual.piLpCoordBCF`. -/
theorem piLpCoordBCF_injective [Finite ι] {p : ℝ≥0∞} :
    Function.Injective (piLpCoordBCF (ι := ι) (α := α) (𝕜 := 𝕜) (p := p)) := by
  have := Fintype.ofFinite ι
  intro Λ₁ Λ₂ h
  rw [← ofPiLpCoordBCF_piLpCoordBCF Λ₁, ← ofPiLpCoordBCF_piLpCoordBCF Λ₂, h]

/-- For finite {lean}`ι` and discrete coordinate spaces $`\alpha i` over a complete nontrivially
normed field {lean}`𝕜`, two continuous linear functionals on
{lean}`PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)` are equal if all their coordinate bounded functions
{name}`StrongDual.piLpCoordBCF` are equal. -/
@[ext]
theorem ext_piLpCoordBCF [Finite ι] {p : ℝ≥0∞}
    {Λ₁ Λ₂ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))}
    (h : ∀ i, Λ₁.piLpCoordBCF i = Λ₂.piLpCoordBCF i) : Λ₁ = Λ₂ :=
  piLpCoordBCF_injective (funext h)

end PiLpCoordBCFEquiv

section Equiv

/-- For finite {lean}`ι` and discrete coordinate spaces $`\alpha i` over a complete nontrivially
normed field {lean}`𝕜`, the linear equivalence identifying
{lean}`StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))` with families of bounded continuous
functions {lean}`(i : ι) → (α i →ᵇ 𝕜)` via {name}`StrongDual.piLpCoordBCF`. -/
def piLpCoordBCFEquiv (p : ℝ≥0∞) (𝕜 : Type*) {ι : Type*} (α : ι → Type*)
    [Fintype ι] [∀ i, TopologicalSpace (α i)] [∀ i, DiscreteTopology (α i)]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] :
    StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1)) ≃ₗ[𝕜] (∀ i, α i →ᵇ 𝕜) where
  toFun := piLpCoordBCF
  map_add' := piLpCoordBCF_add
  map_smul' := piLpCoordBCF_smul
  invFun := ofPiLpCoordBCF p
  left_inv := ofPiLpCoordBCF_piLpCoordBCF
  right_inv f := funext (piLpCoordBCF_ofPiLpCoordBCF f)

@[simp]
theorem piLpCoordBCFEquiv_apply {p : ℝ≥0∞} {𝕜 : Type*} {ι : Type*} {α : ι → Type*}
    [Fintype ι] [∀ i, TopologicalSpace (α i)] [∀ i, DiscreteTopology (α i)]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (Λ : StrongDual 𝕜 (PiLp p (fun i ↦ lp (fun _ : α i ↦ 𝕜) 1))) :
    piLpCoordBCFEquiv p 𝕜 α Λ = Λ.piLpCoordBCF := by
  rfl

@[simp]
theorem piLpCoordBCFEquiv_symm_apply {p : ℝ≥0∞} {𝕜 : Type*} {ι : Type*} {α : ι → Type*}
    [Fintype ι] [∀ i, TopologicalSpace (α i)] [∀ i, DiscreteTopology (α i)]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (f : ∀ i, α i →ᵇ 𝕜) :
    (piLpCoordBCFEquiv p 𝕜 α).symm f = ofPiLpCoordBCF p f := by
  rfl

end Equiv

end StrongDual
