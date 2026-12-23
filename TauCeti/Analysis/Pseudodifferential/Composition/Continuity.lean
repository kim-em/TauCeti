/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Classical
public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Continuity
import TauCeti.Analysis.Pseudodifferential.Composition.Leibniz
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the composition symbol and of its remainders

Let $`a` be a symbol of order $`m'` and $`b` a symbol of order $`m` that vanishes at positions
outside a fixed compact set $`K`. This file proves that the composition symbol $`a \# b`
({name}`TauCeti.Symbol.sharp`), whose quantization is
$`\operatorname{Op}(a) \circ \operatorname{Op}(b)`, depends continuously on $`a` and $`b` in the
seminorm topologies of the symbol classes ({name}`TauCeti.Symbol.instTopologicalSpace`), and that so
does every remainder

$`R_N(a, b) = a \# b - \sum_{k < N} \operatorname{sharpTerm}(a, b, k)`

of its asymptotic expansion ({name}`TauCeti.Symbol.sharpRemainder`), in the class of order
$`m' + m - N`. The continuity of $`a \# b` in the class of order $`m' + m` says nothing about
$`R_N(a, b)` in the smaller class of order $`m' + m - N`: it needs the remainder estimates
themselves.

The quantitative form is a bilinear seminorm estimate: for compact sets $`K` and $`L` of positions
and words $`\alpha`, $`\beta` of coordinate indices, there are finitely many seminorms of $`a` on
$`L` and of $`b` on $`K`, and a constant $`C`, with

$`p_{L,\alpha,\beta}(a \# b) \le C \left(\sum_i p_{L,\alpha_i,\beta_i}(a)\right) \left(\sum_j p_{K,\gamma_j,\delta_j}(b)\right)`

for all $`a` and all $`b` vanishing outside $`K`
({forward}`TauCeti.Symbol.exists_seminorm_sharp_le`), and likewise for $`R_N(a, b)` with its
seminorms of order $`m' + m - N` ({name}`TauCeti.Symbol.exists_seminorm_sharpRemainder_le`).
Consequently the composition of two continuous families of symbols, the right factors vanishing
outside one compact set, is a continuous family ({forward}`Continuous.symbol_sharp`), and so are the
remainders of the expansion ({forward}`Continuous.symbol_sharpRemainder`). For a fixed right factor,
$`a \mapsto a \# b` and $`a \mapsto R_N(a, b)` are continuous linear maps
({forward}`TauCeti.Symbol.sharpRightCLM`, {forward}`TauCeti.Symbol.sharpRemainderRightCLM`).
Continuous families of symbols arise as homotopies of symbols and as parameter-dependent symbols;
this file lets them pass through the composition of pseudodifferential operators together with its
expansion: every truncation of the expansion has a remainder of the claimed order depending
continuously on the two factors.

For classical symbols the same holds in the topology of the classical symbols
({name}`TauCeti.ClassicalSymbol.instTopologicalSpace`), which also controls the homogeneous terms
and the remainders of their classical expansions: the composition of two continuous families of
classical symbols, the right factors vanishing outside one compact set, is a continuous family of
classical symbols ({forward}`Continuous.classicalSymbol_sharp`), and for a fixed right factor
$`a \mapsto a \# b` is a continuous linear map ({forward}`TauCeti.ClassicalSymbol.sharpRightCLM`).
Each term $`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a \circ \partial_x^w b` of the expansion
is built from pointwise compositions and derivatives, which are continuous on the classical symbols
({forward}`Continuous.classicalSymbol_sharpTerm`), and $`a \# b` is their asymptotic sum with the
remainders $`R_N(a, b)` above, so it is continuous by
{name}`TauCeti.ClassicalSymbol.continuous_of_continuous_sub_sum`.

## Proof outline

Without derivatives,
$`(a \# b)(x, \xi) = \int \exp(2\pi i \langle \eta, x \rangle)\, a(x, \xi + 2\pi\eta) \circ \hat{b}(\eta, \xi)\, d\eta`
is bounded by $`p_{L,[],[]}(a)` times the decay constant of the Fourier transform $`\hat{b}` of the
position slices of $`b`, which is itself a finite sum of seminorms of $`b` on $`K`
({name}`TauCeti.Symbol.exists_norm_integral_sharpIntegrand_le_seminorm`). The Leibniz rules
$`\partial(a \# b) = (\partial a) \# b + a \# (\partial b)` for position and frequency derivatives
({name}`TauCeti.Symbol.spatialDeriv_sharp`, {name}`TauCeti.Symbol.coefficient_frequencyDeriv_sharp`)
and the identities
$`p_{L,\alpha,\beta}(\partial_{x_j} a) = p_{L,\alpha \mathbin{+\!\!+} [j],\beta}(a)` and
$`p_{L,\alpha,\beta}(\partial_{\xi_j} a) = p_{L,\alpha,\beta \mathbin{+\!\!+} [j]}(a)` then give the
estimate for every mixed derivative by induction on the number of derivatives
({name}`TauCeti.Symbol.exists_seminorm_le_of_leibniz`). The remainders satisfy the same Leibniz
rules, and their estimate without derivatives is proved with the expansion in
{module}`TauCeti.Analysis.Pseudodifferential.Composition.Expansion`. Continuity follows from the
bilinear estimates by writing
$`B(a, b) - B(a_0, b_0) = B(a - a_0, b - b_0) + B(a - a_0, b_0) + B(a_0, b - b_0)`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Theorem 18.1.8.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open Filter MeasureTheory Real Topology FourierTransform
open TopologicalSpace (Compacts)
open scoped RealInnerProductSpace

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### The seminorm estimate -/

section Seminorm

/-- The estimate without derivatives: $`p_{L,[],[]}(a \# b)` is at most $`C p_{L,[],[]}(a)` times a
finite sum of seminorms $`p_{K,\gamma,[]}(b)`, for all $`b` vanishing outside {lean}`K`. -/
private theorem exists_seminorm_nil_nil_sharp_le (K L : Compacts (CoordinateSpace n)) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) →
          Symbol.seminorm L [] [] (a.sharp b hb) ≤
            C * Symbol.seminorm L [] [] a * ∑ γ ∈ t, Symbol.seminorm K γ [] b := by
  obtain ⟨t, C, hC0, hC⟩ := exists_norm_integral_sharpIntegrand_le_seminorm (U := U) (V := V)
    (W := W) (m := m) (m' := m') K L (R := 2 * π) (by linarith [Real.two_le_pi])
  refine ⟨t, C, hC0, fun a b hb hbK ↦ seminorm_le_bound L [] [] _
    (mul_nonneg (mul_nonneg hC0 (apply_nonneg _ _)) (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))
    fun x hx ξ ↦ ?_⟩
  rw [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero, coefficient_sharp]
  simpa only [sharpIntegrand_apply] using hC a b hbK (2 * π) (abs_of_pos Real.two_pi_pos).le x hx ξ

/-- *Seminorm estimate for the composition symbol.* For compact sets {lean}`K` and {lean}`L` of
positions and words {lean}`α`, {lean}`β` of coordinate indices, there are finitely many pairs of
words and a constant $`C` such that

$`p_{L,\alpha,\beta}(a \# b) \le C \left(\sum_i p_{L,\alpha_i,\beta_i}(a)\right) \left(\sum_j p_{K,\gamma_j,\delta_j}(b)\right)`

for every symbol $`a` of order {lean}`m'` and every symbol $`b` of order {lean}`m` vanishing at
positions outside {lean}`K`. -/
theorem exists_seminorm_sharp_le (K L : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) →
          Symbol.seminorm L α β (a.sharp b hb) ≤
            C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) * ∑ i ∈ t, Symbol.seminorm K i.1 i.2 b :=
  exists_seminorm_le_of_leibniz (fun m' m ↦ m' + m) (fun _ _ ↦ by linarith)
    (fun _ _ ↦ by linarith) (fun a b hb ↦ a.sharp b hb) (fun _ _ hb j ↦ spatialDeriv_sharp hb j)
    (fun _ _ hb j ↦ funext fun p ↦ coefficient_frequencyDeriv_sharp hb j p.1 p.2) K L
    (fun {m m'} ↦ by
      obtain ⟨t, C, hC0, hC⟩ := exists_seminorm_nil_nil_sharp_le (U := U) (V := V) (W := W)
        (m := m) (m' := m') K L
      refine ⟨{([], [])}, t.image fun γ ↦ (γ, []), C, hC0, fun a b hb hbK ↦ ?_⟩
      rw [Finset.sum_singleton, Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.fst h]
      exact hC a b hb hbK)
    α β

end Seminorm

/-! ### Continuity -/

section Continuity

variable {μ : ℝ}
  (B : Symbol n W U m' → (b : Symbol n V W m) → b.HasCompactSpatialSupport → Symbol n V U μ)
  (hsub_left : ∀ (a₁ a₂ : Symbol n W U m') (b : Symbol n V W m)
    (hb : b.HasCompactSpatialSupport), B (a₁ - a₂) b hb = B a₁ b hb - B a₂ b hb)
  (hsub_right : ∀ (a : Symbol n W U m') (b₁ b₂ : Symbol n V W m)
    (hb₁ : b₁.HasCompactSpatialSupport) (hb₂ : b₂.HasCompactSpatialSupport),
      B a (b₁ - b₂) (hb₁.sub hb₂) = B a b₁ hb₁ - B a b₂ hb₂)
  (hB : ∀ (K L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
    ∃ (s t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n W U m') (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, b.coefficient (x, ξ) = 0) → Symbol.seminorm L α β (B a b hb) ≤
          C * (∑ i ∈ s, Symbol.seminorm L i.1 i.2 a) * ∑ i ∈ t, Symbol.seminorm K i.1 i.2 b)

include hsub_left hsub_right hB in
/-- Let $`B(a, b)` be a symbol depending on a symbol {lean}`a` and a symbol {lean}`b` with compact
spatial support, subtractive in each argument, with a bilinear seminorm estimate as in
{name}`exists_seminorm_sharp_le`. If the seminorms of $`a i - a_0` on {lean}`L` and those of
$`b i - b_0` on {lean}`K` tend to zero, then so does
$`p_{L,\alpha,\beta}(B(a(i), b(i)) - B(a_0, b_0))`. -/
private theorem tendsto_seminorm_sub {ι : Type*} {l : Filter ι}
    {K L : Compacts (CoordinateSpace n)} (α β : List (Fin n)) {a : ι → Symbol n W U m'}
    {a₀ : Symbol n W U m'} {b : ι → Symbol n V W m} {b₀ : Symbol n V W m}
    (hb : ∀ i, (b i).HasCompactSpatialSupport) (hb₀ : b₀.HasCompactSpatialSupport)
    (hbK : ∀ i, ∀ x ∉ K, ∀ ξ, (b i).coefficient (x, ξ) = 0)
    (hb₀K : ∀ x ∉ K, ∀ ξ, b₀.coefficient (x, ξ) = 0)
    (ha : ∀ γ δ, Tendsto (fun i ↦ Symbol.seminorm L γ δ (a i - a₀)) l (𝓝 0))
    (hbt : ∀ γ δ, Tendsto (fun i ↦ Symbol.seminorm K γ δ (b i - b₀)) l (𝓝 0)) :
    Tendsto (fun i ↦ Symbol.seminorm L α β (B (a i) (b i) (hb i) - B a₀ b₀ hb₀)) l (𝓝 0) := by
  obtain ⟨s, t, C, -, hC⟩ := hB K L α β
  have hsub : ∀ i, ∀ x ∉ K, ∀ ξ, (b i - b₀).coefficient (x, ξ) = 0 := fun i x hx ξ ↦ by
    rw [coefficient_sub, Pi.sub_apply, hbK i x hx ξ, hb₀K x hx ξ, sub_zero]
  have hP : Tendsto (fun i ↦ ∑ k ∈ s, Symbol.seminorm L k.1 k.2 (a i - a₀)) l (𝓝 0) := by
    simpa using tendsto_finsetSum s fun k _ ↦ ha k.1 k.2
  have hQ : Tendsto (fun i ↦ ∑ k ∈ t, Symbol.seminorm K k.1 k.2 (b i - b₀)) l (𝓝 0) := by
    simpa using tendsto_finsetSum t fun k _ ↦ hbt k.1 k.2
  set P₀ := ∑ k ∈ s, Symbol.seminorm L k.1 k.2 a₀
  set Q₀ := ∑ k ∈ t, Symbol.seminorm K k.1 k.2 b₀
  -- `B a b - B a₀ b₀ = B (a - a₀) (b - b₀) + B (a - a₀) b₀ + B a₀ (b - b₀)`
  have hdecomp : ∀ i, B (a i) (b i) (hb i) - B a₀ b₀ hb₀ =
      B (a i - a₀) (b i - b₀) ((hb i).sub hb₀) + B (a i - a₀) b₀ hb₀ +
        B a₀ (b i - b₀) ((hb i).sub hb₀) := fun i ↦ by
    rw [hsub_right _ _ _ (hb i) hb₀, hsub_right _ _ _ (hb i) hb₀, hsub_left, hsub_left]
    abel
  refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun i ↦ ?_)
    (show Tendsto (fun i ↦ C * (∑ k ∈ s, Symbol.seminorm L k.1 k.2 (a i - a₀)) *
        (∑ k ∈ t, Symbol.seminorm K k.1 k.2 (b i - b₀)) +
      C * (∑ k ∈ s, Symbol.seminorm L k.1 k.2 (a i - a₀)) * Q₀ +
      C * P₀ * (∑ k ∈ t, Symbol.seminorm K k.1 k.2 (b i - b₀))) l (𝓝 0) by
      simpa using (((hP.const_mul C).mul hQ).add ((hP.const_mul C).mul_const Q₀)).add
        ((hQ.const_mul (C * P₀))))
  rw [hdecomp]
  refine (map_add_le_add _ _ _).trans (add_le_add ((map_add_le_add _ _ _).trans
    (add_le_add (hC _ _ _ (hsub i)) (hC _ _ _ hb₀K))) (hC _ _ _ (hsub i)))

include hsub_left hsub_right hB in
/-- *Continuity from a bilinear seminorm estimate.* For {lean}`B` as in
{name}`tendsto_seminorm_sub`, if $`t \mapsto a t` and $`t \mapsto b t` are continuous families of
symbols, and all $`b(t)` vanish at positions outside one compact set {lean}`K`, then
$`t \mapsto B(a(t), b(t))` is a continuous family of symbols. -/
private theorem continuous_of_exists_seminorm_le {X : Type*} [TopologicalSpace X]
    {a : X → Symbol n W U m'} {b : X → Symbol n V W m} (ha : Continuous a) (hb : Continuous b)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hbK : ∀ t, ∀ x ∉ K, ∀ ξ, (b t).coefficient (x, ξ) = 0) :
    Continuous fun t ↦ B (a t) (b t) (hasCompactSpatialSupport_iff.2 ⟨K, hK, hbK t⟩) := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  rintro ⟨L, α, β⟩ ε hε
  have key := tendsto_seminorm_sub B hsub_left hsub_right hB (K := ⟨K, hK⟩) (L := L) (a := a)
    (a₀ := a t₀) (b := b) (b₀ := b t₀) α β
    (fun t ↦ hasCompactSpatialSupport_iff.2 ⟨K, hK, hbK t⟩)
    (hasCompactSpatialSupport_iff.2 ⟨K, hK, hbK t₀⟩) hbK (hbK t₀)
    (fun γ δ ↦ by
      simpa only [Function.comp_def, seminormFamily_apply] using
        ((withSeminorms.continuous_seminorm (L, γ, δ)).comp
          (show Continuous fun t ↦ a t - a t₀ from ha.sub continuous_const)).tendsto' t₀ 0
          (by simp))
    (fun γ δ ↦ by
      simpa only [Function.comp_def, seminormFamily_apply] using
        ((withSeminorms.continuous_seminorm (⟨K, hK⟩, γ, δ)).comp
          (show Continuous fun t ↦ b t - b t₀ from hb.sub continuous_const)).tendsto' t₀ 0
          (by simp))
  simpa only [seminormFamily_apply] using (tendsto_order.1 key).2 ε hε

/-- *Continuity of the composition symbol.* If $`t \mapsto a t` and $`t \mapsto b t` are continuous
families of symbols of orders {lean}`m'` and {lean}`m`, and all $`b(t)` vanish at positions outside
one compact set {lean}`K`, then $`t \mapsto a(t) \# b(t)` is a continuous family of symbols of order
$`m' + m`. -/
theorem _root_.Continuous.symbol_sharp {X : Type*} [TopologicalSpace X] {a : X → Symbol n W U m'}
    {b : X → Symbol n V W m} (ha : Continuous a) (hb : Continuous b)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hbK : ∀ t, ∀ x ∉ K, ∀ ξ, (b t).coefficient (x, ξ) = 0) :
    Continuous fun t ↦ (a t).sharp (b t) (hasCompactSpatialSupport_iff.2 ⟨K, hK, hbK t⟩) :=
  continuous_of_exists_seminorm_le (fun a b hb ↦ a.sharp b hb)
    (fun a₁ a₂ _ hb ↦ sub_sharp a₁ a₂ hb) (fun a _ _ hb₁ hb₂ ↦ sharp_sub a hb₁ hb₂)
    exists_seminorm_sharp_le ha hb hK hbK

/-- Composition with a fixed right factor {lean}`b` with compact spatial support,
$`a \mapsto a \# b`, as a continuous linear map from the symbols of order {lean}`m'` to those of
order $`m' + m`. -/
def sharpRightCLM (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport) :
    Symbol n W U m' →L[ℂ] Symbol n V U (m' + m) where
  toFun a := a.sharp b hb
  map_add' a₁ a₂ := add_sharp a₁ a₂ hb
  map_smul' c a := smul_sharp c a hb
  cont := by
    obtain ⟨K, hK, hbK⟩ := hasCompactSpatialSupport_iff.1 hb
    exact continuous_id.symbol_sharp continuous_const hK fun _ ↦ hbK

@[simp]
theorem sharpRightCLM_apply (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport)
    (a : Symbol n W U m') : sharpRightCLM b hb a = a.sharp b hb := (rfl)

variable [CompleteSpace W] [CompleteSpace U]

/-- *Continuity of the remainders of the composition expansion.* If $`t \mapsto a t` and
$`t \mapsto b t` are continuous families of symbols of orders {lean}`m'` and {lean}`m`, and all
$`b(t)` vanish at positions outside one compact set {lean}`K`, then for every {lean}`N` the
remainders $`a(t) \# b(t) - \sum_{k < N} \operatorname{sharpTerm}(a(t), b(t), k)` form a continuous
family of symbols of order $`m' + m - N`. -/
theorem _root_.Continuous.symbol_sharpRemainder {X : Type*} [TopologicalSpace X]
    {a : X → Symbol n W U m'} {b : X → Symbol n V W m} (ha : Continuous a) (hb : Continuous b)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hbK : ∀ t, ∀ x ∉ K, ∀ ξ, (b t).coefficient (x, ξ) = 0) (N : ℕ) :
    Continuous fun t ↦
      (a t).sharpRemainder (b t) (hasCompactSpatialSupport_iff.2 ⟨K, hK, hbK t⟩) N :=
  continuous_of_exists_seminorm_le (fun a b hb ↦ a.sharpRemainder b hb N)
    (fun a₁ a₂ _ hb ↦ sub_sharpRemainder a₁ a₂ hb N)
    (fun a _ _ hb₁ hb₂ ↦ sharpRemainder_sub a hb₁ hb₂ N)
    (fun K L α β ↦ exists_seminorm_sharpRemainder_le K L N α β) ha hb hK hbK

/-- The remainder of the composition expansion after {lean}`N` terms with a fixed right factor
{lean}`b` with compact spatial support,
$`a \mapsto a \# b - \sum_{k < N} \operatorname{sharpTerm}(a, b, k)`, as a continuous linear map
from the symbols of order {lean}`m'` to those of order $`m' + m - N`. -/
def sharpRemainderRightCLM (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport) (N : ℕ) :
    Symbol n W U m' →L[ℂ] Symbol n V U (m' + m - N) where
  toFun a := a.sharpRemainder b hb N
  map_add' a₁ a₂ := add_sharpRemainder a₁ a₂ hb N
  map_smul' c a := smul_sharpRemainder c a hb N
  cont := by
    obtain ⟨K, hK, hbK⟩ := hasCompactSpatialSupport_iff.1 hb
    exact continuous_id.symbol_sharpRemainder continuous_const hK (fun _ ↦ hbK) N

@[simp]
theorem sharpRemainderRightCLM_apply (b : Symbol n V W m) (hb : b.HasCompactSpatialSupport)
    (N : ℕ) (a : Symbol n W U m') : sharpRemainderRightCLM b hb N a = a.sharpRemainder b hb N :=
  (rfl)

end Continuity

end Symbol

/-! ### Classical symbols -/

namespace ClassicalSymbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  {X : Type*} [TopologicalSpace X]

/-- *Continuity of the terms of the composition expansion of classical symbols.* If $`t \mapsto a t`
and $`t \mapsto b t` are continuous families of classical symbols, then so is each term
$`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a(t) \circ \partial_x^w b(t)` of their composition
expansion, a classical symbol of order $`m' + m - k`. -/
@[continuity, fun_prop]
theorem _root_.Continuous.classicalSymbol_sharpTerm {a : X → ClassicalSymbol n W U m'}
    {b : X → ClassicalSymbol n V W m} (ha : Continuous a) (hb : Continuous b) (k : ℕ) :
    Continuous fun t ↦ (a t).sharpTerm (b t) k := by
  induction k generalizing m m' a b with
  | zero =>
    simp only [sharpTerm_zero]
    exact (continuous_inclusion _ _).comp' (ha.classicalSymbol_comp hb)
  | succ k ih =>
    simp only [sharpTerm_succ]
    have h : Continuous fun t ↦ ∑ j, (frequencyDeriv j (a t)).sharpTerm (spatialDeriv j (b t)) k :=
      continuous_finsetSum _ fun j _ ↦
        ih ((continuous_frequencyDeriv j).comp' ha) ((continuous_spatialDeriv j).comp' hb)
    have h' : Continuous fun t ↦ (-Complex.I / (k + 1)) •
        ∑ j, (frequencyDeriv j (a t)).sharpTerm (spatialDeriv j (b t)) k :=
      (continuous_const_smul _).comp' h
    exact (continuous_inclusion _ _).comp' h'

variable [CompleteSpace W] [CompleteSpace U]

/-- *Continuity of the composition of classical symbols.* If $`t \mapsto a t` and $`t \mapsto b t`
are continuous families of classical symbols of orders {lean}`m'` and {lean}`m`, and all $`b(t)`
vanish at positions outside one compact set {lean}`K`, then $`t \mapsto a(t) \# b(t)` is a
continuous family of classical symbols of order $`m' + m`: its homogeneous terms and its remainders
after any number of terms depend continuously on $`t`. -/
theorem _root_.Continuous.classicalSymbol_sharp {a : X → ClassicalSymbol n W U m'}
    {b : X → ClassicalSymbol n V W m} (ha : Continuous a) (hb : Continuous b)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (hbK : ∀ t, ∀ x ∉ K, ∀ ξ, (b t).toSymbol.coefficient (x, ξ) = 0) :
    Continuous fun t ↦ (a t).sharp (b t) (Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, hbK t⟩) :=
  continuous_of_continuous_sub_sum (c := fun t k ↦ (a t).sharpTerm (b t) k)
    (fun k ↦ ha.classicalSymbol_sharpTerm hb k)
    (fun t j p ↦ by rw [term_sharp, coefficient_sharpTerms_eq_sum_term_sharpTerm])
    (r := fun N t ↦ (a t).toSymbol.sharpRemainder (b t).toSymbol
      (Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, hbK t⟩) N)
    (fun N ↦ (continuous_toSymbol.comp' ha).symbol_sharpRemainder (continuous_toSymbol.comp' hb)
      hK hbK N)
    fun N t p ↦ by simp [Symbol.coefficient_sharpRemainder]

/-- Composition with a fixed right factor {lean}`b` with compact spatial support,
$`a \mapsto a \# b`, as a continuous linear map from the classical symbols of order {lean}`m'` to
those of order $`m' + m`. -/
def sharpRightCLM (b : ClassicalSymbol n V W m) (hb : b.toSymbol.HasCompactSpatialSupport) :
    ClassicalSymbol n W U m' →L[ℂ] ClassicalSymbol n V U (m' + m) where
  toFun a := a.sharp b hb
  map_add' a₁ a₂ := add_sharp b hb a₁ a₂
  map_smul' c a := smul_sharp a b hb c
  cont := by
    obtain ⟨K, hK, hbK⟩ := Symbol.hasCompactSpatialSupport_iff.1 hb
    exact continuous_id.classicalSymbol_sharp continuous_const hK fun _ ↦ hbK

@[simp]
theorem sharpRightCLM_apply (b : ClassicalSymbol n V W m)
    (hb : b.toSymbol.HasCompactSpatialSupport) (a : ClassicalSymbol n W U m') :
    sharpRightCLM b hb a = a.sharp b hb :=
  (rfl)

end ClassicalSymbol

end TauCeti
