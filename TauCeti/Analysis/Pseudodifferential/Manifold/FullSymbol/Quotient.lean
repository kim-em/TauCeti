/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# Operators modulo order $`-\infty` as compatible families of full symbols

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`e_i` a family of charts of its maximal
atlas. A family $`a_i` of classical symbols of order $`m` is *compatible*
({forward}`TauCeti.compatibleChartSymbols`) when $`a_i` in $`e_i` and $`a_j` in $`e_j` agree on
every chart overlap modulo order $`-\infty` ({name}`TauCeti.IsChartSymbolCompatible`). The
compatible families form a complex vector space, and they contain the *smoothing families*
({forward}`TauCeti.smoothingChartSymbols`), whose chart quantizations all have order $`-\infty`. The
full symbols of one operator in the charts $`e_i` form a compatible family.

Fix cutoffs $`\varphi_i` in the charts whose pullbacks add up to $`1` and cutoffs $`\psi_i` equal to
$`1` near the supports of the $`\varphi_i`, with locally finite chart preimages. The patched
quantization $`Q(a) = \sum_i \varphi_i \operatorname{Op}_{e_i}(a_i) \psi_i`
({name}`TauCeti.patchedQuantization`) is linear in the family
({forward}`TauCeti.patchedQuantizationLinearMap`), and this file shows that it identifies compatible
families modulo smoothing families with classical pseudodifferential operators of order $`m` modulo
operators of order $`-\infty`, the composition of operators corresponding to the composition $`\#`
of symbols chart by chart:

* {forward (full := TauCeti.forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators)}`forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`
  (in the namespace TauCeti): a compatible family is the family of full symbols of an operator $`P`
  exactly when $`P - Q(a)` has order $`-\infty`;
* {forward}`TauCeti.patchedQuantization_mem_smoothingPseudodifferentialOperators_iff`: for a
  compatible family $`a`, the operator $`Q(a)` has order $`-\infty` exactly when $`a` is a smoothing
  family;
* {forward}`TauCeti.patchedQuantizationQuotientEquiv`: if every operator of order $`m` has a full
  symbol in each chart $`e_i`, as it does in charts relatively compact in larger charts
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Existence")}`TauCeti.exists_hasChartFullSymbol`),
  then $`Q` induces a linear equivalence from the compatible families modulo the smoothing families
  onto $`\Psi^m / \Psi^{-\infty}`, whose inverse sends the class of an operator to the class of its
  full symbols ({forward}`TauCeti.patchedQuantizationQuotientEquiv_symm_mk`). On a σ-compact
  manifold such charts and cutoffs exist
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Existence")}`TauCeti.exists_locallyFinite_finsum_complexCutoffPullback_eq_one_forall_hasChartFullSymbol`);
* {forward (full := TauCeti.patchedQuantization_comp_patchedQuantization_sub_mem_smoothingPseudodifferentialOperators)}`patchedQuantization_comp_patchedQuantization_sub_mem_smoothingPseudodifferentialOperators`,
  in the namespace TauCeti: if $`a` and $`b` are compatible and
  $`c_i \sim \sum_k \operatorname{sharpTerm}(a_i, b_i, k)` ({name}`TauCeti.Symbol.sharpTerm`) in
  each chart, then $`c` is compatible and $`Q(a) \circ Q(b) - Q(c)` has order $`-\infty`. So the
  composition of operators modulo order $`-\infty` is the chartwise composition $`\#` of full
  symbols.

Formal adjoints correspond to the chartwise *weighted adjoints* of full symbols. Let $`\mu` be a
measure on $`M` with a smooth positive density, reading in each chart $`e_i` as $`\rho_i(y) dy`, and
let $`g_i` be smooth functions on $`\mathbb{R}^n` with invertible values which are multiplication by
$`\rho_i` on the chart targets, as they exist in relatively compact charts
({name}`TauCeti.exists_forall_hasChartFullSymbol_of_forall_integral_inner_eq`). Let $`c_i` be an
asymptotic sum of the weighted adjoint expansion of $`a_i` for the weight $`g_i`,
$`c_i \sim \sum_j \operatorname{weightedAdjointTerm}(a_i, j)`
({name}`TauCeti.Symbol.weightedAdjointTerm`), in each chart:

* {forward (full := TauCeti.sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_integral_inner_eq)}`sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_integral_inner_eq`,
  in the namespace TauCeti: if the operator $`P` has the full symbols $`a_i` and $`Q` is a formal
  adjoint of $`P` for $`\mu` of order $`m`, then $`Q - Q(c)` has order $`-\infty`;
* {forward}`TauCeti.patchedQuantizationQuotientEquiv_symm_mk`, applied to the full symbols
  {name}`TauCeti.HasChartFullSymbol.of_forall_integral_inner_eq` of $`Q`: in
  $`\Psi^m / \Psi^{-\infty}`, the class of $`Q` corresponds to the class of the family $`c`;
* {forward (full := TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq_and_sub_mem)}`exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq_and_sub_mem`
  and
  {forward (full := TauCeti.mem_compatibleChartSymbols_of_forall_isAsymptoticSum_weightedAdjointTerm)}`mem_compatibleChartSymbols_of_forall_isAsymptoticSum_weightedAdjointTerm`,
  in the namespace TauCeti: on a σ-compact manifold of positive dimension, for every compatible
  family $`a`, $`Q(a)` has a formal adjoint $`Q` of order $`m` with $`Q - Q(c)` of order $`-\infty`,
  and $`c` is compatible. So $`Q(c)` is a formal adjoint of $`Q(a)` modulo order $`-\infty`.

These rest on the full symbol of a formal adjoint in one chart
({name}`TauCeti.HasChartFullSymbol.of_forall_integral_inner_eq`) and on the existence of formal
adjoints
({name (full := TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_inner_eq)}`exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_inner_eq`,
in the namespace TauCeti).

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1, Theorem
  18.1.17 and Definition 18.1.20.
* R. Melrose, _Introduction to Microlocal Analysis_, §5.3, Propositions 5.1 and 5.2.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (2.3) and §8
  (the adjoint expansion and its invariance).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {m m' : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-! ### Compatible and smoothing families -/

/-- The *compatible families* of classical symbols of order {lean}`m` in the charts $`e_i`: the
families $`a_i` such that $`a_i` in $`e_i` and $`a_j` in $`e_j` are compatible
({name}`TauCeti.IsChartSymbolCompatible`) for all $`i` and $`j`. -/
def compatibleChartSymbols (m : ℝ) : Submodule ℂ (ι → ClassicalSymbol n ℂ ℂ m) where
  carrier := {a | ∀ i j, IsChartSymbolCompatible (he i) (a i) (he j) (a j)}
  zero_mem' i j :=
    (hasChartFullSymbol_zero (he i)).isChartSymbolCompatible (hasChartFullSymbol_zero (he j))
  add_mem' ha hb i j := (ha i j).add (hb i j)
  smul_mem' c _ ha i j := (ha i j).smul c

theorem mem_compatibleChartSymbols_iff {a : ι → ClassicalSymbol n ℂ ℂ m} :
    a ∈ compatibleChartSymbols he m ↔
      ∀ i j, IsChartSymbolCompatible (he i) (a i) (he j) (a j) :=
  Iff.rfl

/-- The full symbols of one operator in the charts $`e_i` form a compatible family. -/
theorem mem_compatibleChartSymbols_of_forall_hasChartFullSymbol {a : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ i, HasChartFullSymbol P (he i) (a i)) : a ∈ compatibleChartSymbols he m :=
  fun i j ↦ (ha i).isChartSymbolCompatible (ha j)

/-- The *smoothing families* of classical symbols of order {lean}`m` in the charts $`e_i`: the
families $`a_i` all of whose chart quantizations $`\varphi \operatorname{Op}_{e_i}(a_i) \psi` have
order $`-\infty`, that is, the families of full symbols of the zero operator
({forward}`TauCeti.mem_smoothingChartSymbols_iff_forall_hasChartFullSymbol`). -/
def smoothingChartSymbols (m : ℝ) : Submodule ℂ (ι → ClassicalSymbol n ℂ ℂ m) where
  carrier := {a | ∀ i φ ψ, (e i).chartQuantization (he i) φ ψ (a i) ∈
    smoothingPseudodifferentialOperators}
  zero_mem' i := hasChartFullSymbol_zero_iff.1 (hasChartFullSymbol_zero (he i))
  add_mem' {a b} ha hb i := hasChartFullSymbol_zero_iff.1 (by
    simpa only [add_zero, Pi.add_apply] using
      (hasChartFullSymbol_zero_iff.2 (ha i)).add (hasChartFullSymbol_zero_iff.2 (hb i)))
  smul_mem' c a ha i := hasChartFullSymbol_zero_iff.1 (by
    simpa only [smul_zero, Pi.smul_apply] using (hasChartFullSymbol_zero_iff.2 (ha i)).smul c)

theorem mem_smoothingChartSymbols_iff {a : ι → ClassicalSymbol n ℂ ℂ m} :
    a ∈ smoothingChartSymbols he m ↔ ∀ i φ ψ,
      (e i).chartQuantization (he i) φ ψ (a i) ∈ smoothingPseudodifferentialOperators :=
  Iff.rfl

/-- A family is smoothing exactly when it is the family of full symbols of the zero operator. -/
theorem mem_smoothingChartSymbols_iff_forall_hasChartFullSymbol
    {a : ι → ClassicalSymbol n ℂ ℂ m} :
    a ∈ smoothingChartSymbols he m ↔ ∀ i, HasChartFullSymbol 0 (he i) (a i) :=
  forall_congr' fun _ ↦ hasChartFullSymbol_zero_iff.symm

/-- Smoothing families are compatible. -/
theorem smoothingChartSymbols_le_compatibleChartSymbols :
    smoothingChartSymbols he m ≤ compatibleChartSymbols he m := fun _ ha ↦
  mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he
    ((mem_smoothingChartSymbols_iff_forall_hasChartFullSymbol he).1 ha)

/-! ### The patched quantization of compatible families -/

variable (φ ψ : (i : ι) → 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))

/-- The patched quantization $`a \mapsto \sum_i \varphi_i \operatorname{Op}_{e_i}(a_i) \psi_i`
({name}`TauCeti.patchedQuantization`) of families of classical symbols of order {lean}`m`, as a
complex-linear map. -/
def patchedQuantizationLinearMap (m : ℝ) :
    (ι → ClassicalSymbol n ℂ ℂ m) →ₗ[ℂ]
      (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) where
  toFun a := patchedQuantization he φ ψ a hS
  map_add' a b := patchedQuantization_eq_add he φ ψ (a + b) hS fun i ↦ by
    rw [Pi.add_apply, ClassicalSymbol.toSymbol_add, Symbol.coefficient_add]
  map_smul' c a := patchedQuantization_eq_smul he φ ψ (c • a) c hS fun i ↦ by
    rw [Pi.smul_apply, ClassicalSymbol.toSymbol_smul, Symbol.coefficient_smul]

@[simp]
theorem patchedQuantizationLinearMap_apply (a : ι → ClassicalSymbol n ℂ ℂ m) :
    patchedQuantizationLinearMap he φ ψ hS m a = patchedQuantization he φ ψ a hS :=
  (rfl)

variable {φ ψ} [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (hφ : ∀ x, ∑ᶠ i, (e i).complexCutoffPullback (he i) (φ i) 1 x = 1)
  (hψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
include hφ hψ

/-- *The operators with given full symbols.* Let $`\varphi_i` be chart cutoffs whose pullbacks add
up to $`1` and $`\psi_i` cutoffs equal to $`1` near their supports, with locally finite chart
preimages. A compatible family $`a_i` of classical symbols of order {lean}`m` is the family of full
symbols in the charts $`e_i` of a classical pseudodifferential operator {lean}`P` of order {lean}`m`
exactly when {lean}`P` differs from the patched quantization
$`\sum_i \varphi_i \operatorname{Op}_{e_i}(a_i) \psi_i` by an operator of order $`-\infty`. -/
theorem
    forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) {a : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : a ∈ compatibleChartSymbols he m) :
    (∀ i, HasChartFullSymbol P (he i) (a i)) ↔
      P - patchedQuantization he φ ψ a hS ∈ smoothingPseudodifferentialOperators := by
  have hQ (i : ι) : HasChartFullSymbol (patchedQuantization he φ ψ a hS) (he i) (a i) :=
    hasChartFullSymbol_patchedQuantization he φ ψ a hS hφ hψ (he i) fun j ↦ ha j i
  refine ⟨fun hPa ↦ (sub_mem_smoothingPseudodifferentialOperators_iff_hasChartFullSymbol hP
    (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS) he
    (exists_mem_source_of_finsum_complexCutoffPullback_eq_one he φ hφ) hPa).2 hQ,
    fun h i ↦ (hQ i).of_sub_mem ?_⟩
  rw [← neg_sub]
  exact neg_mem h

/-- An operator {lean}`P` of order {lean}`m` with the full symbols $`a_i` in every chart $`e_i`
differs from the patched quantization $`\sum_i \varphi_i \operatorname{Op}_{e_i}(a_i) \psi_i` by an
operator of order $`-\infty`. -/
theorem
    sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_hasChartFullSymbol
    (hP : P ∈ classicalPseudodifferentialOperators m) {a : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ i, HasChartFullSymbol P (he i) (a i)) :
    P - patchedQuantization he φ ψ a hS ∈ smoothingPseudodifferentialOperators :=
  (forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
    he hS hφ hψ hP (mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he ha)).1 ha

/-- *The kernel of the patched quantization.* For a compatible family {lean}`a`, the patched
quantization $`\sum_i \varphi_i \operatorname{Op}_{e_i}(a_i) \psi_i` has order $`-\infty` exactly
when {lean}`a` is a smoothing family. -/
theorem patchedQuantization_mem_smoothingPseudodifferentialOperators_iff
    {a : ι → ClassicalSymbol n ℂ ℂ m} (ha : a ∈ compatibleChartSymbols he m) :
    patchedQuantization he φ ψ a hS ∈ smoothingPseudodifferentialOperators ↔
      a ∈ smoothingChartSymbols he m := by
  rw [mem_smoothingChartSymbols_iff_forall_hasChartFullSymbol,
    forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
      he hS hφ hψ (zero_mem _) ha,
    zero_sub, neg_mem_iff]

/-- *The composition of compatible families.* Let {lean}`a` and {lean}`b` be compatible families of
classical symbols of orders {lean}`m'` and {lean}`m`, and
$`c_i \sim \sum_k \operatorname{sharpTerm}(a_i, b_i, k)` ({name}`TauCeti.Symbol.sharpTerm`) an
asymptotic sum of the terms of the composition expansion in each chart. Then $`c_i` is a full symbol
in $`e_i` of the composition of the patched quantizations of {lean}`a` and {lean}`b`. -/
theorem hasChartFullSymbol_patchedQuantization_comp_patchedQuantization
    {a : ι → ClassicalSymbol n ℂ ℂ m'} {b : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : a ∈ compatibleChartSymbols he m') (hb : b ∈ compatibleChartSymbols he m)
    {c : ι → ClassicalSymbol n ℂ ℂ (m' + m)}
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol))
    (i : ι) :
    HasChartFullSymbol (patchedQuantization he φ ψ a hS ∘ₗ patchedQuantization he φ ψ b hS) (he i)
      (c i) :=
  (hasChartFullSymbol_patchedQuantization he φ ψ a hS hφ hψ (he i) fun j ↦ ha j i).comp
    (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS)
    (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ b hS)
    (hasChartFullSymbol_patchedQuantization he φ ψ b hS hφ hψ (he i) fun j ↦ hb j i) (hc i)

include hS in
/-- The chartwise composition $`\#` of two compatible families is compatible: if {lean}`a` and
{lean}`b` are compatible families of classical symbols of orders {lean}`m'` and {lean}`m`, then so
is every family {lean}`c` with $`c_i \sim \sum_k \operatorname{sharpTerm}(a_i, b_i, k)`
({name}`TauCeti.Symbol.sharpTerm`) in each chart, for charts $`e_i` carrying cutoffs as above. -/
theorem mem_compatibleChartSymbols_of_forall_isAsymptoticSum_sharpTerm
    {a : ι → ClassicalSymbol n ℂ ℂ m'} {b : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : a ∈ compatibleChartSymbols he m') (hb : b ∈ compatibleChartSymbols he m)
    {c : ι → ClassicalSymbol n ℂ ℂ (m' + m)}
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol)) :
    c ∈ compatibleChartSymbols he (m' + m) :=
  mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he
    (hasChartFullSymbol_patchedQuantization_comp_patchedQuantization he hS hφ hψ ha hb hc)

/-- *Composition is the chartwise composition of full symbols.* Let {lean}`a` and {lean}`b` be
compatible families of classical symbols of orders {lean}`m'` and {lean}`m`, and
$`c_i \sim \sum_k \operatorname{sharpTerm}(a_i, b_i, k)` ({name}`TauCeti.Symbol.sharpTerm`) in each
chart. Then the composition of the patched quantizations of {lean}`a` and {lean}`b` differs from the
patched quantization of {lean}`c` by an operator of order $`-\infty`. -/
theorem patchedQuantization_comp_patchedQuantization_sub_mem_smoothingPseudodifferentialOperators
    {a : ι → ClassicalSymbol n ℂ ℂ m'} {b : ι → ClassicalSymbol n ℂ ℂ m}
    (ha : a ∈ compatibleChartSymbols he m') (hb : b ∈ compatibleChartSymbols he m)
    {c : ι → ClassicalSymbol n ℂ ℂ (m' + m)}
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) (c i).toSymbol) ((a i).toSymbol.sharpTerm (b i).toSymbol)) :
    patchedQuantization he φ ψ a hS ∘ₗ patchedQuantization he φ ψ b hS -
        patchedQuantization he φ ψ c hS ∈ smoothingPseudodifferentialOperators :=
  (forall_hasChartFullSymbol_iff_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators
    he hS hφ hψ (comp_mem_classicalPseudodifferentialOperators
      (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS)
      (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ b hS))
    (mem_compatibleChartSymbols_of_forall_isAsymptoticSum_sharpTerm he hS hφ hψ ha hb hc)).1
    (hasChartFullSymbol_patchedQuantization_comp_patchedQuantization he hS hφ hψ ha hb hc)

/-! ### Operators modulo order $`-\infty` -/

omit hφ hψ in
/-- The patched quantization of compatible families, followed by the projection to operators
modulo order $`-\infty`, as a linear map to the classes of the operators of order {lean}`m`. -/
private def patchedQuantizationMkQ :
    compatibleChartSymbols he m →ₗ[ℂ] (classicalPseudodifferentialOperators (M := M) m).map
      (smoothingPseudodifferentialOperators (n := n) (M := M)).mkQ :=
  ((smoothingPseudodifferentialOperators (n := n) (M := M)).mkQ ∘ₗ
    patchedQuantizationLinearMap he φ ψ hS m ∘ₗ (compatibleChartSymbols he m).subtype).codRestrict _
      fun a ↦ by
        simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
          patchedQuantizationLinearMap_apply] using Submodule.mem_map_of_mem
            (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ
              (a : ι → ClassicalSymbol n ℂ ℂ m) hS)

private theorem ker_patchedQuantizationMkQ :
    LinearMap.ker (patchedQuantizationMkQ he hS (m := m)) =
      (smoothingChartSymbols he m).comap (compatibleChartSymbols he m).subtype := by
  refine Submodule.ext fun a ↦ ?_
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    ← patchedQuantization_mem_smoothingPseudodifferentialOperators_iff he hS hφ hψ a.property,
    ← Submodule.Quotient.mk_eq_zero, ← Subtype.coe_inj, patchedQuantizationMkQ,
    LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, patchedQuantizationLinearMap_apply, Submodule.mkQ_apply,
    Submodule.coe_zero]

private theorem surjective_patchedQuantizationMkQ
    (hfull : ∀ i, ∀ P ∈ classicalPseudodifferentialOperators m,
      ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he i) a) :
    Function.Surjective (patchedQuantizationMkQ he hS (m := m)) := by
  rintro ⟨_, P, hP, rfl⟩
  choose a ha using fun i ↦ hfull i P hP
  have hac := mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he ha
  refine ⟨⟨a, hac⟩, Subtype.ext ((Submodule.Quotient.eq _).2 ?_)⟩
  rw [← neg_mem_iff, neg_sub]
  exact
    sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_hasChartFullSymbol
      he hS hφ hψ hP ha

/-- *Operators modulo order $`-\infty` are compatible families of full symbols modulo smoothing
families.* Let $`e_i` be charts in which every classical pseudodifferential operator of order
{lean}`m` has a full symbol, as relatively compact charts do
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Existence")}`TauCeti.exists_hasChartFullSymbol`),
with cutoffs $`\varphi_i` whose pullbacks add up to $`1` and cutoffs $`\psi_i` equal to $`1` near
their supports, with locally finite chart preimages. The patched quantization
$`a \mapsto \sum_i \varphi_i \operatorname{Op}_{e_i}(a_i) \psi_i` induces a linear equivalence from
the compatible families of classical symbols of order {lean}`m` modulo the smoothing families onto
the classes modulo order $`-\infty` of the classical pseudodifferential operators of order
{lean}`m`. Its inverse sends the class of an operator to the class of the family of its full symbols
({forward}`TauCeti.patchedQuantizationQuotientEquiv_symm_mk`). -/
def patchedQuantizationQuotientEquiv
    (hfull : ∀ i, ∀ P ∈ classicalPseudodifferentialOperators m,
      ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he i) a) :
    (compatibleChartSymbols he m ⧸
        (smoothingChartSymbols he m).comap (compatibleChartSymbols he m).subtype) ≃ₗ[ℂ]
      (classicalPseudodifferentialOperators (M := M) m).map
        (smoothingPseudodifferentialOperators (n := n) (M := M)).mkQ :=
  (Submodule.quotEquivOfEq _ _ (ker_patchedQuantizationMkQ he hS hφ hψ).symm).trans
    ((patchedQuantizationMkQ he hS).quotKerEquivOfSurjective
      (surjective_patchedQuantizationMkQ he hS hφ hψ hfull))

variable (hfull : ∀ i, ∀ P ∈ classicalPseudodifferentialOperators m,
  ∃ a : ClassicalSymbol n ℂ ℂ m, HasChartFullSymbol P (he i) a)

/-- The class of a compatible family goes to the class of its patched quantization. -/
@[simp]
theorem coe_patchedQuantizationQuotientEquiv_mk (a : compatibleChartSymbols he m) :
    (patchedQuantizationQuotientEquiv he hS hφ hψ hfull (Submodule.Quotient.mk a) :
        (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) ⧸ smoothingPseudodifferentialOperators) =
      Submodule.Quotient.mk (patchedQuantization he φ ψ (a : ι → ClassicalSymbol n ℂ ℂ m) hS) := by
  rw [patchedQuantizationQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, patchedQuantizationMkQ,
    LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, patchedQuantizationLinearMap_apply, Submodule.mkQ_apply]

/-- The class of an operator goes to the class of the family of its full symbols. -/
theorem patchedQuantizationQuotientEquiv_symm_mk (hP : P ∈ classicalPseudodifferentialOperators m)
    {a : ι → ClassicalSymbol n ℂ ℂ m} (ha : ∀ i, HasChartFullSymbol P (he i) (a i)) :
    (patchedQuantizationQuotientEquiv he hS hφ hψ hfull).symm
        ⟨Submodule.Quotient.mk P, Submodule.mem_map_of_mem hP⟩ =
      Submodule.Quotient.mk ⟨a, mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he ha⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [coe_patchedQuantizationQuotientEquiv_mk, Submodule.Quotient.eq]
  exact
    sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_hasChartFullSymbol
      he hS hφ hψ hP ha

/-! ### Formal adjoints -/

section FormalAdjoint

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ρ : ι → CoordinateSpace n → ℝ}
  (hρ0 : ∀ i, ∀ y ∈ (e i).target, 0 < ρ i y)
  (hμe : ∀ i, (μ.restrict (e i).source).map (e i) =
    (volume.restrict (e i).target).withDensity fun y ↦ ENNReal.ofReal (ρ i y))
  {g : ι → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
  (hgi : ∀ i y, (g i y).IsInvertible)
  (hgρ : ∀ i, ∀ y ∈ (e i).target, g i y = (ρ i y : ℂ) • ContinuousLinearMap.id ℂ ℂ)
  {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {a c : ι → ClassicalSymbol n ℂ ℂ m}
include hμ hρ0 hμe hgρ

omit hφ hψ in
/-- A formal adjoint {lean}`Q` of an operator with the full symbols $`a_i` has the full symbols
$`c_i` in every chart, by the one-chart lemma
{name}`TauCeti.HasChartFullSymbol.of_forall_integral_inner_eq`. -/
private theorem forall_hasChartFullSymbol_of_forall_integral_inner_eq
    (ha : ∀ i, HasChartFullSymbol P (he i) (a i))
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hg i))) (i : ι) :
    HasChartFullSymbol Q (he i) (c i) :=
  HasChartFullSymbol.of_forall_integral_inner_eq hμ (hρ0 i) (hμe i) (hg i) (hgi i) (hgρ i) hPQ
    (ha i) (hc i)

/-- *Formal adjoints are the patched quantizations of the weighted adjoint symbols.* Let {lean}`μ`
be a measure on {lean}`M` with a smooth positive density, reading in each chart $`e_i` as
$`\rho_i(y) dy`, and let $`g_i` be smooth functions on $`\mathbb{R}^n` with invertible values which
are multiplication by $`\rho_i` on the chart targets. Let {lean}`P` have the full symbols $`a_i` in
the charts $`e_i`, and let {lean}`Q` be a classical pseudodifferential operator of order {lean}`m`
which is a formal adjoint of {lean}`P` for {lean}`μ`,
$`\int \langle P(u), v \rangle \, d\mu = \int \langle u, Q(v) \rangle \, d\mu` for compactly
supported smooth $`u` and $`v`. If $`c_i \sim \sum_j \operatorname{weightedAdjointTerm}(a_i, j)` is
an asymptotic sum of the weighted adjoint expansion of $`a_i` for the weight $`g_i` in each chart,
then {lean}`Q` differs from the patched quantization
$`\sum_i \varphi_i \operatorname{Op}_{e_i}(c_i) \psi_i` by an operator of order $`-\infty`. -/
theorem sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_integral_inner_eq
    (ha : ∀ i, HasChartFullSymbol P (he i) (a i)) (hQ : Q ∈ classicalPseudodifferentialOperators m)
    (hPQ : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v → ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (Q v x) ∂μ)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hg i))) :
    Q - patchedQuantization he φ ψ c hS ∈ smoothingPseudodifferentialOperators :=
  sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_hasChartFullSymbol
    he hS hφ hψ hQ
    (forall_hasChartFullSymbol_of_forall_integral_inner_eq he hμ hρ0 hμe hg hgi hgρ ha hPQ hc)

/-- On a σ-compact manifold of positive dimension, the patched quantization $`Q(a)` of a compatible
family has a formal adjoint $`Q` of order {lean}`m` with the full symbols $`c_i` in every chart. -/
private theorem exists_formalAdjoint_forall_hasChartFullSymbol
    [SigmaCompactSpace M] [NeZero n] [IsFiniteMeasureOnCompacts μ]
    (ha : a ∈ compatibleChartSymbols he m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hg i))) :
    ∃ Q ∈ classicalPseudodifferentialOperators m,
      (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
        HasCompactSupport v → ∫ x, inner ℂ (patchedQuantization he φ ψ a hS u x) (v x) ∂μ =
          ∫ x, inner ℂ (u x) (Q v x) ∂μ) ∧
      ∀ i, HasChartFullSymbol Q (he i) (c i) := by
  obtain ⟨Q, hQ, hPQ, -⟩ :=
    exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_inner_eq hμ
      (patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ a hS)
  exact ⟨Q, hQ, hPQ, forall_hasChartFullSymbol_of_forall_integral_inner_eq he hμ hρ0 hμe hg hgi hgρ
    (fun i ↦ hasChartFullSymbol_patchedQuantization he φ ψ a hS hφ hψ (he i) fun j ↦ ha j i) hPQ
    hc⟩

/-- *Patched quantizations have formal adjoints modulo order $`-\infty` given by the weighted
adjoint symbols.* On a σ-compact manifold modelled on $`\mathbb{R}^n` with $`n \ne 0`, let {lean}`μ`
be finite on compact sets, and let {lean}`μ` and the weights $`g_i` be as in
{name}`sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_integral_inner_eq`.
For a compatible family {lean}`a` of classical symbols of order {lean}`m` and asymptotic sums
$`c_i \sim \sum_j \operatorname{weightedAdjointTerm}(a_i, j)` of the weighted adjoint expansions,
the patched quantization $`Q(a) = \sum_i \varphi_i \operatorname{Op}_{e_i}(a_i) \psi_i` has a formal
adjoint $`Q` for {lean}`μ` which is a classical pseudodifferential operator of order {lean}`m` and
differs from $`Q(c)` by an operator of order $`-\infty`. -/
theorem exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq_and_sub_mem
    [SigmaCompactSpace M] [NeZero n] [IsFiniteMeasureOnCompacts μ]
    (ha : a ∈ compatibleChartSymbols he m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hg i))) :
    ∃ Q ∈ classicalPseudodifferentialOperators m,
      (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
        HasCompactSupport v → ∫ x, inner ℂ (patchedQuantization he φ ψ a hS u x) (v x) ∂μ =
          ∫ x, inner ℂ (u x) (Q v x) ∂μ) ∧
      Q - patchedQuantization he φ ψ c hS ∈ smoothingPseudodifferentialOperators := by
  obtain ⟨Q, hQ, hPQ, hQc⟩ :=
    exists_formalAdjoint_forall_hasChartFullSymbol he hS hφ hψ hμ hρ0 hμe hg hgi hgρ ha hc
  exact ⟨Q, hQ, hPQ,
    sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_hasChartFullSymbol
      he hS hφ hψ hQ hQc⟩

include hS in
/-- *The chartwise weighted adjoint of a compatible family is compatible.* On a σ-compact manifold
modelled on $`\mathbb{R}^n` with $`n \ne 0`, let {lean}`μ`, finite on compact sets, and the weights
$`g_i` be as in
{name}`sub_patchedQuantization_mem_smoothingPseudodifferentialOperators_of_forall_integral_inner_eq`
for charts $`e_i` carrying cutoffs as above. If {lean}`a` is a compatible family of classical
symbols of order {lean}`m`, then so is every family {lean}`c` with
$`c_i \sim \sum_j \operatorname{weightedAdjointTerm}(a_i, j)` in each chart: it is the family of
full symbols of a formal adjoint of $`Q(a)`. -/
theorem mem_compatibleChartSymbols_of_forall_isAsymptoticSum_weightedAdjointTerm
    [SigmaCompactSpace M] [NeZero n] [IsFiniteMeasureOnCompacts μ]
    (ha : a ∈ compatibleChartSymbols he m)
    (hc : ∀ i, Symbol.IsAsymptoticSum (m := fun j : ℕ ↦ m - j)
      (Symbol.inclusion (by simp) (c i).toSymbol)
      (Symbol.weightedAdjointTerm (a i).toSymbol (hg i) (hgi i) (hg i))) :
    c ∈ compatibleChartSymbols he m := by
  obtain ⟨Q, -, -, hQc⟩ :=
    exists_formalAdjoint_forall_hasChartFullSymbol he hS hφ hψ hμ hρ0 hμe hg hgi hgρ ha hc
  exact mem_compatibleChartSymbols_of_forall_hasChartFullSymbol he hQc

end FormalAdjoint

end TauCeti
