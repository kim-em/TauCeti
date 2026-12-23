/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Topology.Instances.RealVectorSpace
import TauCeti.Topology.OpenPartialHomeomorph.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about test functions

A test function on $`\Omega` supported in an open set $`\Omega' \le \Omega` is the extension by zero
({name}`TestFunction.monoCLM`) of a test function on $`\Omega'`. A test function on $`\Omega` times
a function that is $`C^n` on $`\Omega`, with no condition off $`\Omega`, is again a test function on
$`\Omega`.

Let $`F` be a space with a finite basis $`(b_i)` over a complete normed field $`\mathbb{k}` that is
a normed $`\mathbb{R}`-algebra acting compatibly on $`F`, such as $`\mathbb{R}` or $`\mathbb{C}`. An
$`F`-valued test function $`\varphi` has the $`\mathbb{k}`-valued components $`b_i^* \circ \varphi`,
obtained by postcomposition with the coordinate functionals of the basis, and is recovered from them
as $`\varphi = \sum_i (b_i^* \circ \varphi) \cdot b_i`. Conversely, for a $`\mathbb{k}`-valued test
function $`\psi` and a vector $`v : F`, any continuous $`\mathbb{k}`-linear functional $`f` on $`F`
sends the test function $`\psi \cdot v` to the multiple $`f v \cdot \psi`; in particular the
components of $`\psi \cdot v` are the multiples $`\operatorname{repr}_b(v)(i) \cdot \psi`. These
identities reduce statements about $`F`-valued test functions to statements about scalar-valued
ones. Pointwise complex conjugation, postcomposition with {name}`Complex.conjCLE`, is an involution
on complex test functions. On an infinite-dimensional space every test function is zero (Riesz).

For an open partial homeomorphism $`e : M \to E`, such as a chart of a manifold, a test function
$`\varphi` on the target of $`e` has a compact support $`e^{-1}(\operatorname{supp}(\varphi))` in
$`M`, which bounds the support of every function on $`M` vanishing off the source of $`e` and
wherever $`\varphi \circ e` vanishes.

## Main declarations

* {forward}`TestFunction.monoCLM_eq_id`: extension by zero from $`\Omega` to itself is the identity.
* {forward}`TestFunction.coe_monoCLM_of_le`: the inclusion
  {forward_lean (ns := TestFunction)}`monoCLM` to a lower regularity and a larger open set does not
  change the underlying function.
* {forward}`TestFunction.congrCLE`: test functions on equal open sets, identified by
  {forward_lean (ns := TestFunction)}`monoCLM` in both directions.
* {forward}`TestFunction.exists_monoCLM_eq_of_tsupport_subset`: a test function supported in a
  smaller open set is the extension by zero of a test function on that set.
* {forward}`TestFunction.exists_coe_eq_of_tsupport_subset`: a function $`C^n` on $`\Omega` and
  supported in the support of a test function on $`\Omega` is a test function on $`\Omega`.
* {forward}`TestFunction.exists_coe_eq_smul_of_contDiffOn`: the product of a $`C^n` test function on
  $`\Omega` with a function $`C^n` on $`\Omega` is a $`C^n` test function on $`\Omega`.
* {forward}`TestFunction.tsupport_subset_inter_of_apply_eq_smul`: a test function with values
  $`g x \cdot \varphi x` is supported in the supports of $`g` and of $`\varphi`.
* {forward}`TestFunction.sdiff_tsupport_nonempty_of_not_isCompact`: on a noncompact domain
  $`\Omega`, a test function vanishes on the nonempty set
  $`\Omega \setminus \operatorname{tsupport}(\varphi)`.
* {forward}`TestFunction.eq_zero_of_not_finiteDimensional`: on an infinite-dimensional space every
  test function is zero.
* {forward}`TestFunction.postcompCLM_postcompCLM`: postcomposing with $`L_1` and then with $`L_2` is
  postcomposing with $`L_2 \circ L_1`.
* {forward}`TestFunction.postcompCLM_conj_postcompCLM_conj`: conjugating a complex test function
  twice gives it back.
* {forward}`TestFunction.sum_postcompCLM_toSpanSingleton_coord`: an $`F`-valued test function is the
  sum of its components in a basis, times the basis vectors.
* {forward}`TestFunction.postcompCLM_postcompCLM_toSpanSingleton`: a continuous linear functional
  applied to $`\psi \cdot v`.
* {forward}`OpenPartialHomeomorph.isCompact_symm_image_tsupport`: the image
  $`e^{-1}(\operatorname{supp}(\varphi))` of the support of a test function on the target of $`e` is
  compact.
* {forward}`OpenPartialHomeomorph.symm_image_tsupport_subset_source`: the image
  $`e^{-1}(\operatorname{supp}(\varphi))` lies in the source of $`e`.
* {forward}`OpenPartialHomeomorph.hasCompactSupport_and_tsupport_subset_source_of_subset`: a
  function on $`M` supported in $`e^{-1}(\operatorname{supp}(\varphi))` has compact support inside
  the source of $`e`.
* {forward}`OpenPartialHomeomorph.tsupport_subset_symm_image_tsupport`: a function on $`M` vanishing
  off the source of $`e` and wherever $`\varphi \circ e` vanishes is supported in
  $`e^{-1}(\operatorname{supp}(\varphi))`.
* {forward}`TestFunction.compOfIsProperMap`: the composite of a $`C^n` test function on $`\Omega`
  with a proper map that is $`C^n` on the preimage of $`\Omega`, with its values, support bound,
  behaviour under identity and composition, and linearity.
* {forward}`TestFunction.compOfIsClosedEmbedding`: the pullback of a $`C^n` test function on
  $`\Omega` along a closed embedding $`f` that is $`C^n` on {forward_lean}`f ⁻¹' Ω`, the case of
  {forward}`TestFunction.compOfIsProperMap` with target {forward_lean}`f ⁻¹' Ω`, with its support
  bound and linearity, and {forward}`TestFunction.lineTestFunction`: its restriction
  $`t \mapsto \psi (y + t \cdot e)` to an affine line, the pullback along the closed embedding
  {name}`TauCeti.isClosedEmbedding_add_smul_left`.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousLinearMap Topology
open scoped Distributions BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- A test function is zero as a bounded continuous function exactly when it is zero. -/
@[simp]
theorem toBoundedContinuousFunction_eq_zero (φ : 𝓓^{n}(Ω, F)) :
    φ.toBoundedContinuousFunction = 0 ↔ φ = 0 := by
  simpa only [map_zero, toBoundedContinuousFunctionCLM_apply] using
    ((toBoundedContinuousFunctionCLM_injective ℝ).eq_iff (a := φ) (b := 0))

/-- Repackaging a test function with support in {lean}`K` and including it back recovers the
original function. -/
@[simp]
theorem ofSupportedInCLM_of_support_subset (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {K : Compacts E} (hK : (K : Set E) ⊆ Ω)
    (φ : 𝓓^{n}(Ω, F)) (hφ : Function.support φ ⊆ (K : Set E)) :
    ofSupportedInCLM 𝕜 hK (ContDiffMapSupportedIn.of_support_subset φ.contDiff hφ) = φ := by
  ext x
  simp [ContDiffMapSupportedIn.coe_of_support_subset]

/-- Extension by zero from {lean}`Ω` to itself is the identity, for any nontrivially normed field
{lean}`𝕜` over $`\mathbb{R}` acting compatibly on {lean}`F`. -/
@[simp]
theorem monoCLM_eq_id {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [Algebra ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 F] :
    (monoCLM 𝕜 : 𝓓^{n}(Ω, F) →L[𝕜] 𝓓^{n}(Ω, F)) = ContinuousLinearMap.id 𝕜 _ :=
  ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun x ↦ by simp

/-- For $`n_2 \le n_1` and $`\Omega_1 \le \Omega_2`, the inclusion {name}`monoCLM` of test functions
of class $`C^{n_1}` on {lean}`Ω₁` into those of class $`C^{n_2}` on {lean}`Ω₂` does not change the
underlying function, for any nontrivially normed field {lean}`𝕜` over $`\mathbb{R}` acting
compatibly on {lean}`F`. -/
theorem coe_monoCLM_of_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {n₁ n₂ : ℕ∞} {Ω₁ Ω₂ : Opens E} (hn : n₂ ≤ n₁)
    (hΩ : Ω₁ ≤ Ω₂) (f : 𝓓^{n₁}(Ω₁, F)) : ⇑(monoCLM 𝕜 f : 𝓓^{n₂}(Ω₂, F)) = f := by
  simp [monoCLM_apply, hn, hΩ]

/-- Test functions on equal open sets are the same: for $`\Omega_1 = \Omega_2`, the inclusions
{name}`monoCLM` in both directions form an isomorphism of topological vector spaces over any
nontrivially normed field {lean}`𝕜` over $`\mathbb{R}` acting compatibly on {lean}`F`. It transports
test functions along an equality of open sets that holds only up to a proof, such as the target of a
chart. -/
noncomputable def congrCLE (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {Ω₁ Ω₂ : Opens E} (h : Ω₁ = Ω₂) :
    𝓓^{n}(Ω₁, F) ≃L[𝕜] 𝓓^{n}(Ω₂, F) :=
  .ofContinuousLinearMap (monoCLM 𝕜) (monoCLM 𝕜)
    (ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun x ↦ by simp [h])
    (ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun x ↦ by simp [h])

/-- Transporting a test function along an equality of open sets keeps the function. -/
@[simp]
theorem coe_congrCLE {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {Ω₁ Ω₂ : Opens E} (h : Ω₁ = Ω₂) (φ : 𝓓^{n}(Ω₁, F)) :
    ⇑(congrCLE 𝕜 h φ) = φ :=
  coe_monoCLM_of_le le_rfl h.le φ

/-- The inverse of the transport along $`\Omega_1 = \Omega_2` is the transport along
$`\Omega_2 = \Omega_1`. -/
@[simp]
theorem congrCLE_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {Ω₁ Ω₂ : Opens E} (h : Ω₁ = Ω₂) :
    (congrCLE 𝕜 h : 𝓓^{n}(Ω₁, F) ≃L[𝕜] 𝓓^{n}(Ω₂, F)).symm = congrCLE 𝕜 h.symm :=
  (rfl)

/-- A test function on {lean}`Ω` supported in an open set $`\Omega' \le \Omega` is the extension by
zero of a test function on {lean}`Ω'`, as $`\operatorname{monoCLM}(\mathbb{k})` for any nontrivially
normed field {lean}`𝕜` over $`\mathbb{R}` acting compatibly on {lean}`F`. -/
theorem exists_monoCLM_eq_of_tsupport_subset (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {Ω' : Opens E} (h : Ω' ≤ Ω)
    {φ : 𝓓^{n}(Ω, F)} (hφ : tsupport φ ⊆ Ω') : ∃ ψ : 𝓓^{n}(Ω', F), monoCLM 𝕜 ψ = φ :=
  ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩, TestFunction.ext fun x ↦ by simp [h]⟩

/-- A function that is $`C^n` on {lean}`Ω` and supported in the support of a test function on
{lean}`Ω` is a $`C^n` test function on {lean}`Ω`. No condition off {lean}`Ω` is needed, since the
function vanishes near every point outside its support. -/
theorem exists_coe_eq_of_tsupport_subset {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ∞} {f : E → F} (hf : ContDiffOn ℝ n f Ω) {φ : 𝓓^{m}(Ω, G)}
    (h : tsupport f ⊆ tsupport φ) : ∃ ψ : 𝓓^{n}(Ω, F), ⇑ψ = f :=
  ⟨⟨f, hf.contDiff_of_tsupport_subset Ω.isOpen (h.trans φ.tsupport_subset),
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) h,
    h.trans φ.tsupport_subset⟩, rfl⟩

/-- *A test function times a function $`C^n` on {lean}`Ω` is a test function.* If {lean}`g` is
$`C^n` on {lean}`Ω`, with no condition off {lean}`Ω`, and $`\varphi \in \mathcal{D}^n(\Omega, F)`,
then $`x \mapsto g x \cdot \varphi x` is again a $`C^n` test function on {lean}`Ω`: it is $`C^n` on
{lean}`Ω`, which contains the support of {lean}`φ`. The multiplier may take values in any normed
ring {lean}`R` that is a real normed space and acts continuously on {lean}`F`, such as $`\mathbb{C}`
acting on a complex test function. No compatibility between the real structures and the action, and
no bound on its norm, is assumed. -/
theorem exists_coe_eq_smul_of_contDiffOn {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    [Module R F] [ContinuousSMul R F] {g : E → R}
    (hg : ContDiffOn ℝ n g Ω) (φ : 𝓓^{n}(Ω, F)) : ∃ ψ : 𝓓^{n}(Ω, F), ⇑ψ = fun x => g x • φ x :=
  ⟨⟨fun x => g x • φ x, by
      simpa only [lsmulReal_apply] using (lsmulReal R F).contDiff_of_tsupport_subset_right hg
        φ.contDiff.contDiffOn Ω.isOpen φ.tsupport_subset, φ.hasCompactSupport.smul_left,
    (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩, rfl⟩

/-- A test function with values $`g x \cdot \varphi x` is supported both in the support of {lean}`g`
and in the support of {lean}`φ`. This bounds the support of every multiple of a test function,
whatever operator produces it. -/
theorem tsupport_subset_inter_of_apply_eq_smul {R : Type*} [Zero R] [SMulWithZero R F]
    {Ω' : Opens E} {m : ℕ∞} {g : E → R}
    {φ : 𝓓^{m}(Ω', F)} {ψ : 𝓓^{n}(Ω, F)} (h : ∀ x, ψ x = g x • φ x) :
    tsupport ψ ⊆ tsupport g ∩ tsupport φ := by
  rw [funext h]
  exact Set.subset_inter (tsupport_smul_subset_left g φ) (tsupport_smul_subset_right g φ)

/-- *A test function vanishes somewhere in a noncompact domain.* If {lean}`Ω` is not compact, then
the part $`\Omega \setminus \operatorname{tsupport}(\varphi)` of {lean}`Ω` outside the support of a
test function {lean}`φ` on {lean}`Ω` is nonempty, since otherwise {lean}`Ω` would be the compact
support of {lean}`φ`. -/
theorem sdiff_tsupport_nonempty_of_not_isCompact (φ : 𝓓^{n}(Ω, F))
    (hΩ : ¬IsCompact (Ω : Set E)) : ((Ω : Set E) \ tsupport φ).Nonempty :=
  Set.sdiff_nonempty.2 fun h ↦
    hΩ (Set.Subset.antisymm h φ.tsupport_subset ▸ φ.hasCompactSupport.isCompact)

/-- On an infinite-dimensional space every test function is zero: a nonzero continuous function
with compact support forces finite dimension (Riesz,
{name}`HasCompactSupport.eq_zero_or_finiteDimensional`). -/
theorem eq_zero_of_not_finiteDimensional (φ : 𝓓^{n}(Ω, F)) (hE : ¬FiniteDimensional ℝ E) :
    φ = 0 :=
  DFunLike.coe_injective <|
    (φ.hasCompactSupport.eq_zero_or_finiteDimensional ℝ φ.continuous).resolve_right hE

/-- Postcomposing a test function with {lean}`L₁` and then with {lean}`L₂` is postcomposing it with
{lean}`L₂ ∘L L₁`. Unlike
{name (scope := "Mathlib.Analysis.Distribution.SchwartzSpace.Basic")}`SchwartzMap.postcompCLM_postcompCLM`,
this is not a simp lemma: it would merge the factors of the basis expansion in
{forward}`sum_postcompCLM_toSpanSingleton_coord` into composites such as
$`\operatorname{toSpanSingleton}(\mathbb{R}, b(i)) \circ \operatorname{coord}_b(i)`, which simp
cannot evaluate further. -/
theorem postcompCLM_postcompCLM {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H] (L₁ : F →L[𝕜] G) (L₂ : G →L[𝕜] H)
    (φ : 𝓓^{n}(Ω, F)) :
    postcompCLM L₂ (postcompCLM L₁ φ) = postcompCLM (L₂ ∘L L₁) φ :=
  rfl

/-- Conjugating a complex test function twice gives it back. -/
@[simp]
theorem postcompCLM_conj_postcompCLM_conj (φ : 𝓓^{n}(Ω, ℂ)) :
    postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
      (postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap φ) = φ := by
  ext y
  simp

/-- An {lean}`F`-valued test function {lean}`φ` is the sum of its components $`b_i^* \circ \varphi`
in a finite basis {lean}`b` of {lean}`F` over a complete normed field {lean}`𝕜` that is a normed
$`\mathbb{R}`-algebra acting compatibly on {lean}`F`, each multiplied by the corresponding basis
vector $`b_i`. The basis makes {lean}`F` finite-dimensional, so the coordinate functionals $`b_i^*`
are continuous. -/
theorem sum_postcompCLM_toSpanSingleton_coord {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 F) (φ : 𝓓^{n}(Ω, F)) :
    letI : FiniteDimensional 𝕜 F := b.finiteDimensional_of_finite
    ∑ i, postcompCLM (toSpanSingleton 𝕜 (b i))
      (postcompCLM (b.coord i).toContinuousLinearMap φ) = φ := by
  ext x
  simp only [sum_apply, postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  exact b.sum_repr (φ x)

/-- A continuous {lean}`𝕜`-linear functional {lean}`f` on {lean}`F` sends the test function
$`\psi \cdot v` to {lean}`f v • ψ`. -/
@[simp]
theorem postcompCLM_postcompCLM_toSpanSingleton {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (f : F →L[𝕜] 𝕜)
    (ψ : 𝓓^{n}(Ω, 𝕜)) (v : F) :
    postcompCLM f (postcompCLM (toSpanSingleton 𝕜 v) ψ) = f v • ψ := by
  ext x
  rw [postcompCLM_postcompCLM, postcompCLM_apply]
  simp [mul_comm]

/-- The composite $`\psi \circ f` of a test function on {lean}`Ω` with a proper map $`f : D \to E`
that is $`C^n` on {lean}`f ⁻¹' Ω`, as a test function on any open set {lean}`Ω'` containing
{lean}`f ⁻¹' Ω`. Off {lean}`f ⁻¹' Ω` the composite vanishes near every point, so {lean}`f` need not
be differentiable there; it is still continuous everywhere, since it is proper. -/
noncomputable def compOfIsProperMap {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') : 𝓓^{n}(Ω', F) :=
  have hs := tsupport_comp_subset_preimage (ψ : E → F) hfp.continuous
  ⟨ψ ∘ f, (ψ.contDiff.comp_contDiffOn hf).contDiff_of_tsupport_subset
      (Ω.isOpen.preimage hfp.continuous) (hs.trans (Set.preimage_mono ψ.tsupport_subset)),
    (hfp.isCompact_preimage ψ.hasCompactSupport.isCompact).of_isClosed_subset isClosed_closure hs,
    hs.trans ((Set.preimage_mono ψ.tsupport_subset).trans hΩ)⟩

/-- The composite of a test function {lean}`ψ` with a proper map {lean}`f` is the function
$`\psi \circ f`. -/
@[simp]
theorem compOfIsProperMap_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    ⇑(ψ.compOfIsProperMap hf hfp hΩ) = ψ ∘ f :=
  (rfl)

/-- The support of the composite of {lean}`ψ` with a proper map {lean}`f` lies in the preimage of
the support of {lean}`ψ`. -/
theorem tsupport_compOfIsProperMap_subset {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    tsupport (ψ.compOfIsProperMap hf hfp hΩ) ⊆ f ⁻¹' tsupport ψ := by
  rw [compOfIsProperMap_apply]
  exact tsupport_comp_subset_preimage (ψ : E → F) hfp.continuous

/-- The composite with the identity is the test function itself. -/
@[simp]
theorem compOfIsProperMap_id (ψ : 𝓓^{n}(Ω, F)) :
    ψ.compOfIsProperMap contDiffOn_id isProperMap_id subset_rfl = ψ :=
  DFunLike.coe_injective (ψ.compOfIsProperMap_apply contDiffOn_id isProperMap_id subset_rfl)

/-- Composing with {lean}`f` and then with {lean}`g` is composing with $`f \circ g`. -/
theorem compOfIsProperMap_compOfIsProperMap {D D' : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D'] {Ω' : Opens D} {Ω'' : Opens D'}
    (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') {g : D' → D} (hg : ContDiffOn ℝ n g (g ⁻¹' Ω'))
    (hgp : IsProperMap g) (hΩ' : g ⁻¹' Ω' ⊆ Ω'') :
    (ψ.compOfIsProperMap hf hfp hΩ).compOfIsProperMap hg hgp hΩ' =
      ψ.compOfIsProperMap (hf.comp (hg.mono (Set.preimage_mono hΩ)) fun _ hx => hx)
        (hfp.comp hgp) ((Set.preimage_mono hΩ).trans hΩ') :=
  TestFunction.ext fun x => by simp only [compOfIsProperMap_apply, Function.comp_apply]

/-- The composite of the zero test function with a proper map is zero. -/
@[simp]
theorem compOfIsProperMap_zero {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    (0 : 𝓓^{n}(Ω, F)).compOfIsProperMap hf hfp hΩ = 0 := by
  ext x
  simp

/-- The composite with a proper map is additive. -/
@[simp]
theorem compOfIsProperMap_add {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} (ψ ψ' : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    (ψ + ψ').compOfIsProperMap hf hfp hΩ =
      ψ.compOfIsProperMap hf hfp hΩ + ψ'.compOfIsProperMap hf hfp hΩ := by
  ext x
  simp

/-- The composite with a proper map commutes with scalar multiplication. -/
@[simp]
theorem compOfIsProperMap_smul {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Ω' : Opens D} {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (ψ : 𝓓^{n}(Ω, F)) {f : D → E}
    (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfp : IsProperMap f) (hΩ : f ⁻¹' Ω ⊆ Ω') :
    (c • ψ).compOfIsProperMap hf hfp hΩ = c • ψ.compOfIsProperMap hf hfp hΩ := by
  ext x
  simp

/-- The pullback $`\psi \circ f` of a test function on {lean}`Ω` along a closed embedding
$`f : D \to E` that is $`C^n` on {lean}`f ⁻¹' Ω`, as a test function on the open set
{lean}`f ⁻¹' Ω`: the composite {name}`TestFunction.compOfIsProperMap` with the proper map {lean}`f`.
-/
noncomputable def compOfIsClosedEmbedding {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) :
    𝓓^{n}(Opens.comap ⟨f, hfe.continuous⟩ Ω, F) :=
  ψ.compOfIsProperMap hf hfe.isProperMap fun _ hx => hx

/-- The pullback of a test function {lean}`ψ` along a closed embedding {lean}`f` is the function
$`\psi \circ f`. -/
@[simp]
theorem compOfIsClosedEmbedding_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) :
    ⇑(ψ.compOfIsClosedEmbedding hf hfe) = ψ ∘ f :=
  ψ.compOfIsProperMap_apply hf hfe.isProperMap _

/-- The support of the pullback of {lean}`ψ` along {lean}`f` lies in the preimage of the support of
{lean}`ψ`. -/
theorem tsupport_compOfIsClosedEmbedding_subset {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfe : IsClosedEmbedding f) :
    tsupport (ψ.compOfIsClosedEmbedding hf hfe) ⊆ f ⁻¹' tsupport ψ := by
  rw [compOfIsClosedEmbedding_apply,
    ← ψ.compOfIsProperMap_apply hf hfe.isProperMap (Ω' := ⊤) fun _ _ => trivial]
  exact ψ.tsupport_compOfIsProperMap_subset hf hfe.isProperMap _

/-- The pullback along the identity is the test function itself; the open sets agree
definitionally ({name}`Opens.comap_id`). -/
@[simp]
theorem compOfIsClosedEmbedding_id (ψ : 𝓓^{n}(Ω, F)) :
    ψ.compOfIsClosedEmbedding contDiffOn_id IsClosedEmbedding.id = ψ :=
  ψ.compOfIsProperMap_id

/-- Pulling back along {lean}`f` and then along {lean}`g` is pulling back along $`f \circ g`; the
open sets agree definitionally ({name}`Opens.comap_comp`). -/
theorem compOfIsClosedEmbedding_compOfIsClosedEmbedding {D D' : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D'] (ψ : 𝓓^{n}(Ω, F)) {f : D → E}
    (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) {g : D' → D}
    (hg : ContDiffOn ℝ n g (g ⁻¹' (f ⁻¹' Ω))) (hge : IsClosedEmbedding g) :
    (ψ.compOfIsClosedEmbedding hf hfe).compOfIsClosedEmbedding hg hge =
      ψ.compOfIsClosedEmbedding (hf.comp hg fun _ hx => hx) (hfe.comp hge) :=
  ψ.compOfIsProperMap_compOfIsProperMap hf hfe.isProperMap _ hg hge.isProperMap _

/-- The pullback of the zero test function is zero. -/
@[simp]
theorem compOfIsClosedEmbedding_zero {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) :
    (0 : 𝓓^{n}(Ω, F)).compOfIsClosedEmbedding hf hfe = 0 :=
  compOfIsProperMap_zero _ _ _

/-- The pullback along a closed embedding is additive. -/
@[simp]
theorem compOfIsClosedEmbedding_add {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (ψ ψ' : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω)) (hfe : IsClosedEmbedding f) :
    (ψ + ψ').compOfIsClosedEmbedding hf hfe =
      ψ.compOfIsClosedEmbedding hf hfe + ψ'.compOfIsClosedEmbedding hf hfe :=
  compOfIsProperMap_add _ _ _ _ _

/-- The pullback along a closed embedding commutes with scalar multiplication. -/
@[simp]
theorem compOfIsClosedEmbedding_smul {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F] [ContinuousConstSMul R F]
    (c : R) (ψ : 𝓓^{n}(Ω, F)) {f : D → E} (hf : ContDiffOn ℝ n f (f ⁻¹' Ω))
    (hfe : IsClosedEmbedding f) :
    (c • ψ).compOfIsClosedEmbedding hf hfe = c • ψ.compOfIsClosedEmbedding hf hfe :=
  compOfIsProperMap_smul _ _ _ _ _

/-- The restriction $`t \mapsto \psi (y + t \cdot e)` of a test function on {lean}`Ω` to the line
through {lean}`y` in a nonzero direction {lean}`e`, as a test function on the open set of parameters
of the line lying in {lean}`Ω`: the pullback along the closed embedding $`t \mapsto y + t \cdot e`.
-/
noncomputable def lineTestFunction (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    𝓓^{n}(Opens.comap ⟨fun t : ℝ => y + t • e,
      (TauCeti.isClosedEmbedding_add_smul_left y he).continuous⟩ Ω, F) :=
  ψ.compOfIsClosedEmbedding (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    (TauCeti.isClosedEmbedding_add_smul_left y he)

/-- The restriction of a test function {lean}`ψ` to the line through {lean}`y` in direction
{lean}`e` is the function $`t \mapsto \psi (y + t \cdot e)`. -/
@[simp]
theorem lineTestFunction_apply (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    ⇑(ψ.lineTestFunction y e he) = fun t => ψ (y + t • e) :=
  ψ.compOfIsClosedEmbedding_apply _ _

/-- The support of the restriction of {lean}`ψ` to a line lies in the parameters {lean}`t` with
$`y + t \cdot e \in \operatorname{tsupport}(\psi)`. -/
theorem tsupport_lineTestFunction_subset (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    tsupport (ψ.lineTestFunction y e he) ⊆ (fun t : ℝ => y + t • e) ⁻¹' tsupport ψ := by
  rw [lineTestFunction_apply, ← Function.comp_def,
    ← ψ.compOfIsClosedEmbedding_apply (f := fun t : ℝ => y + t • e)
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
      (TauCeti.isClosedEmbedding_add_smul_left y he)]
  exact ψ.tsupport_compOfIsClosedEmbedding_subset _ _

/-- Restricting the zero test function to a line gives zero. -/
@[simp]
theorem lineTestFunction_zero (y e : E) (he : e ≠ 0) :
    (0 : 𝓓^{n}(Ω, F)).lineTestFunction y e he = 0 :=
  compOfIsClosedEmbedding_zero _ _

/-- Restriction to a line is additive. -/
@[simp]
theorem lineTestFunction_add (ψ ψ' : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    (ψ + ψ').lineTestFunction y e he = ψ.lineTestFunction y e he + ψ'.lineTestFunction y e he :=
  compOfIsClosedEmbedding_add _ _ _ _

/-- Restriction to a line commutes with scalar multiplication. -/
@[simp]
theorem lineTestFunction_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (c : R) (ψ : 𝓓^{n}(Ω, F)) (y e : E) (he : e ≠ 0) :
    (c • ψ).lineTestFunction y e he = c • ψ.lineTestFunction y e he :=
  compOfIsClosedEmbedding_smul _ _ _ _

end TestFunction

namespace OpenPartialHomeomorph

open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}
  {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M E)

/-- The image of the support of a test function on the target of {lean}`e` under the inverse of
{lean}`e` is compact. -/
theorem isCompact_symm_image_tsupport (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) :
    IsCompact (e.symm '' tsupport φ) :=
  e.isCompact_symm_image_tsupport_of_hasCompactSupport φ.hasCompactSupport φ.tsupport_subset

/-- The image of the support of a test function on the target of {lean}`e` under the inverse of
{lean}`e` lies in the source of {lean}`e`. -/
theorem symm_image_tsupport_subset_source (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) :
    e.symm '' tsupport φ ⊆ e.source :=
  (e.mapsTo_symm.mono_left φ.tsupport_subset).image_subset

/-- A function on {lean}`M` supported in the image $`e^{-1}(\operatorname{supp}(\varphi))` of the
support of a test function {lean}`φ` on the target of {lean}`e` has compact support inside the
source of {lean}`e`. -/
theorem hasCompactSupport_and_tsupport_subset_source_of_subset {G : Type*} [Zero G] {g : M → G}
    (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) (hg : tsupport g ⊆ e.symm '' tsupport φ) :
    HasCompactSupport g ∧ tsupport g ⊆ e.source :=
  ⟨(e.isCompact_symm_image_tsupport φ).of_isClosed_subset (isClosed_tsupport g) hg,
    hg.trans (e.symm_image_tsupport_subset_source φ)⟩

/-- A function on {lean}`M` vanishing off the source of {lean}`e` and at the points $`x` with
$`\varphi(e(x)) = 0` is supported in the image of the support of {lean}`φ` under the inverse of
{lean}`e`.
-/
theorem tsupport_subset_symm_image_tsupport [T2Space M] {G : Type*} [Zero G] {g : M → G}
    (φ : 𝓓^{n}(⟨e.target, e.open_target⟩, F)) (hg : ∀ x ∈ e.source, φ (e x) = 0 → g x = 0)
    (hg0 : ∀ x ∉ e.source, g x = 0) : tsupport g ⊆ e.symm '' tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (e.isCompact_symm_image_tsupport φ).isClosed
  have hxs : x ∈ e.source := by_contra fun h ↦ hx (hg0 x h)
  exact ⟨e x, subset_tsupport _ fun h ↦ hx (hg x hxs h), e.left_inv hxs⟩

end OpenPartialHomeomorph
