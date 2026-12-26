/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.QuotSMulTop
import scripts.DocRoles

set_option doc.verso true

/-!
# Reducing a representation modulo a scalar

For a representation $`\rho` of a monoid $`G` on a module $`V` over a commutative ring $`k` and an
element $`r : k`, every operator $`\rho g` is $`k`-linear and so preserves $`r \cdot V`. The
representation therefore descends to the quotient {name}`QuotSMulTop` $`r` $`V`, i.e.
$`V / r \cdot V`; this is {forward}`Representation.quotSMulTop`, whose operators are Mathlib's
{name}`QuotSMulTop.map` $`r` applied to those of $`\rho`. It is Mathlib's
{name}`Representation.quotient` by the $`G`-stable submodule $`r \cdot \top`.

Reducing the regular representation $`k[G]` modulo $`r` gives, up to isomorphism, the regular
representation of $`G` over $`k / (r)`. Such reductions are the graded pieces of filtrations
$`V \supseteq r \cdot V \supseteq r^2 \cdot V \supseteq \cdots` of a representation, and of the
multiplicative filtrations of unit groups modelled on them. More generally a representation descends
to $`V / I \cdot V` for an ideal $`I` of $`k`, and reductions modulo the powers $`I^n` describe its
$`I`-adic topology.

## Main definitions

* {forward}`Representation.quotSMulTop`: the representation induced by $`\rho` on $`V / r \cdot V`.
* {forward}`Representation.IntertwiningMap.quotSMulTop`: the reduction modulo $`r` of an
  intertwining map.
* {forward}`Representation.smulTopSubrepresentation`: the subrepresentation $`I \cdot V` for an
  ideal $`I`.
* {forward}`Representation.quotientSMulTop`,
  {forward}`Representation.IntertwiningMap.quotientSMulTop`: the reductions modulo an ideal $`I`, on
  $`V / I \cdot V`.
* {forward}`Representation.quotientSMulTopSpanSingletonEquiv`: reduction modulo the ideal $`(r)` is
  reduction modulo $`r`.
* {forward}`Representation.quotSMulTopMulPow`, {forward}`Representation.quotSMulTopFactor`:
  multiplication by $`x^n` from $`V / x \cdot V` to $`V / x^{n+1} \cdot V`
  ({name}`QuotSMulTop.mulPow`), and for $`a \mid b` the reduction from $`V / b \cdot V` to
  $`V / a \cdot V`. Their exactness is {name}`QuotSMulTop.mulPow_injective` and
  {name}`QuotSMulTop.exact_mulPow`.

## Main statements

* {forward}`Representation.smul_top_le_comap_smul_top`: each operator $`\rho g` preserves
  $`r \cdot V`.
* {forward}`Representation.algebraMap_intertwiningMap_surjective_of_isTorsionBy`: Schur's lemma
  modulo $`r` lifts to a module killed by a power of $`r` whose subrepresentations not inside
  $`r \cdot V` are all of $`V`. An intertwining endomorphism $`\psi` with image in $`r^j \cdot V`
  induces, after dividing by $`r^j`, an endomorphism of $`V / r \cdot V`, which is a scalar $`b`, so
  $`\psi - r^j b` has image in $`r^{j+1} \cdot V`; subtracting one scalar per power of $`r` reaches
  $`r^n \cdot V = 0`.
* {forward}`Representation.quotSMulTop_forall_eq_sum`: if the identity of $`\rho` is a norm
  $`x \mapsto \sum_{g} \rho(g)(\varphi(\rho(g^{-1})(x)))`, then so is the identity of
  $`\operatorname{quotSMulTop}(\rho, r)`.
-/

public section

open scoped Pointwise

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- *$`r \cdot V` is {lean}`G`-stable*: each operator {lean}`ρ g` is {lean}`k`-linear, so it
preserves $`r \cdot V`. -/
theorem smul_top_le_comap_smul_top (ρ : Representation k G V) (r : k) (g : G) :
    r • (⊤ : Submodule k V) ≤ (r • (⊤ : Submodule k V)).comap (ρ g) := by
  simpa only [Submodule.ideal_span_singleton_smul] using
    Submodule.smul_top_le_comap_smul_top (Ideal.span {r}) (ρ g)

/-- The representation induced by {lean}`ρ` on the reduction $`V / r \cdot V` of {lean}`V` modulo
{lean}`r`: Mathlib's quotient representation {name}`Representation.quotient` by the {lean}`G`-stable
submodule $`r \cdot \top` ({name}`Representation.smul_top_le_comap_smul_top`). Its operators are
the reductions {lean}`fun g : G => QuotSMulTop.map r (ρ g)`
({forward}`Representation.quotSMulTop_apply`). -/
noncomputable def quotSMulTop (ρ : Representation k G V) (r : k) :
    Representation k G (QuotSMulTop r V) :=
  ρ.quotient (r • ⊤) (ρ.smul_top_le_comap_smul_top r)

/-- The operators of {lean}`ρ.quotSMulTop r` are the reductions {lean}`QuotSMulTop.map r (ρ g)`. -/
@[simp]
theorem quotSMulTop_apply (ρ : Representation k G V) (r : k) (g : G) :
    ρ.quotSMulTop r g = QuotSMulTop.map r (ρ g) :=
  (rfl)

/-- {lean}`ρ.quotSMulTop r g` sends the class of {lean}`x` to the class of {lean}`ρ g x`. -/
theorem quotSMulTop_apply_mk (ρ : Representation k G V) (r : k) (g : G) (x : V) :
    ρ.quotSMulTop r g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- *Reduction of an intertwining map modulo {lean}`r`*: {lean}`QuotSMulTop.map r f.toLinearMap`, a
map from $`V / rV` to $`W / rW` induced by $`f` intertwines {lean}`ρ.quotSMulTop r` and
{lean}`σ.quotSMulTop r`. -/
noncomputable def quotSMulTop (f : IntertwiningMap ρ σ) (r : k) :
    IntertwiningMap (ρ.quotSMulTop r) (σ.quotSMulTop r) where
  toLinearMap := QuotSMulTop.map r f.toLinearMap
  isIntertwining' g := by
    simp only [quotSMulTop_apply, ← QuotSMulTop.map_comp, f.isIntertwining']

/-- The linear map underlying the reduction of an intertwining map is {name}`QuotSMulTop.map`. -/
@[simp]
theorem toLinearMap_quotSMulTop (f : IntertwiningMap ρ σ) (r : k) :
    (f.quotSMulTop r).toLinearMap = QuotSMulTop.map r f.toLinearMap :=
  (rfl)

end IntertwiningMap

/-! ### Reduction modulo an ideal -/

section SMulTopSubrepresentation

variable {A W : Type*} [Semiring A] [AddCommMonoid W] [Module A W]

/-- The subrepresentation $`I \cdot W` of a representation {lean}`ρ` on {lean}`W`, for an ideal
{lean}`I` of the scalars: every operator $`\rho g` is linear and so preserves $`I \cdot W`. -/
def smulTopSubrepresentation (ρ : Representation A G W) (I : Ideal A) : Subrepresentation ρ where
  toSubmodule := I • ⊤
  apply_mem_toSubmodule g _ hw := Submodule.smul_top_le_comap_smul_top I (ρ g) hw

/-- The underlying submodule of {lean}`ρ.smulTopSubrepresentation I` is $`I \cdot \top`. -/
@[simp]
theorem toSubmodule_smulTopSubrepresentation (ρ : Representation A G W) (I : Ideal A) :
    (ρ.smulTopSubrepresentation I).toSubmodule = I • ⊤ :=
  (rfl)

end SMulTopSubrepresentation

/-- The representation induced by {lean}`ρ` on the reduction $`V / I \cdot V` of {lean}`V` modulo an
ideal {lean}`I`: Mathlib's quotient representation {name}`Representation.quotient` by the
{lean}`G`-stable submodule $`I \cdot \top`. -/
def quotientSMulTop (ρ : Representation k G V) (I : Ideal k) :
    Representation k G (V ⧸ I • (⊤ : Submodule k V)) :=
  ρ.quotient (I • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top I (ρ g)

theorem quotientSMulTop_def (ρ : Representation k G V) (I : Ideal k) :
    ρ.quotientSMulTop I =
      ρ.quotient (I • ⊤) fun g ↦ Submodule.smul_top_le_comap_smul_top I (ρ g) :=
  (rfl)

/-- {lean}`ρ.quotientSMulTop I g` sends the class of {lean}`x` to the class of {lean}`ρ g x`. -/
@[simp]
theorem quotientSMulTop_apply_mk (ρ : Representation k G V) (I : Ideal k) (g : G) (x : V) :
    ρ.quotientSMulTop I g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

/-- Reduction modulo the ideal $`(r)` is reduction modulo {lean}`r`. -/
noncomputable def quotientSMulTopSpanSingletonEquiv (ρ : Representation k G V) (r : k) :
    (ρ.quotientSMulTop (Ideal.span {r})).Equiv (ρ.quotSMulTop r) :=
  .mk (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul r ⊤)) fun g ↦ by
    ext x
    simp

/-- The equivalence {name}`quotientSMulTopSpanSingletonEquiv` sends a class to the class of the same
vector. -/
@[simp]
theorem quotientSMulTopSpanSingletonEquiv_apply_mk (ρ : Representation k G V) (r : k) (x : V) :
    ρ.quotientSMulTopSpanSingletonEquiv r (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  (rfl)

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- *Reduction of an intertwining map modulo an ideal*: the map $`V / I \cdot V \to W / I \cdot W`
induced by {lean}`f` intertwines {lean}`ρ.quotientSMulTop I` and {lean}`σ.quotientSMulTop I`. -/
noncomputable def quotientSMulTop (f : IntertwiningMap ρ σ) (I : Ideal k) :
    IntertwiningMap (ρ.quotientSMulTop I) (σ.quotientSMulTop I) where
  toLinearMap :=
    Submodule.mapQ _ _ f.toLinearMap (Submodule.smul_top_le_comap_smul_top I f.toLinearMap)
  isIntertwining' g := by
    ext x
    simp [f.isIntertwining]

/-- The linear map underlying the reduction of an intertwining map is {name}`Submodule.mapQ`. -/
@[simp]
theorem toLinearMap_quotientSMulTop (f : IntertwiningMap ρ σ) (I : Ideal k) :
    (f.quotientSMulTop I).toLinearMap =
      Submodule.mapQ _ _ f.toLinearMap (Submodule.smul_top_le_comap_smul_top I f.toLinearMap) :=
  (rfl)

/-- The reduction of {lean}`f` modulo {lean}`I` sends the class of {lean}`x` to the class of
{lean}`f x`. -/
@[simp]
theorem quotientSMulTop_apply_mk (f : IntertwiningMap ρ σ) (I : Ideal k) (x : V) :
    f.quotientSMulTop I (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  (rfl)

/-- Reduction modulo an ideal sends the identity to the identity. -/
@[simp]
theorem quotientSMulTop_id (I : Ideal k) :
    (IntertwiningMap.id ρ).quotientSMulTop I = IntertwiningMap.id (ρ.quotientSMulTop I) := by
  ext x
  simp

/-- Reduction modulo an ideal is compatible with composition. -/
@[simp]
theorem quotientSMulTop_comp {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k G U} (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ)
    (I : Ideal k) :
    (g.comp f).quotientSMulTop I = (g.quotientSMulTop I).comp (f.quotientSMulTop I) := by
  ext x
  simp

end IntertwiningMap

/-! ### Multiplication and reduction between reductions modulo scalars -/

section MulPow

variable (ρ : Representation k G V)

/-- Multiplication by $`x^n`, {name}`QuotSMulTop.mulPow`, as an intertwining map
$`V / x \cdot V \to V / x^{n+1} \cdot V`. -/
noncomputable def quotSMulTopMulPow (x : k) (n : ℕ) :
    (ρ.quotSMulTop x).IntertwiningMap (ρ.quotSMulTop (x ^ (n + 1))) where
  toLinearMap := QuotSMulTop.mulPow V x n
  isIntertwining' g := by
    ext v
    simp

/-- The linear map underlying {lean}`ρ.quotSMulTopMulPow x n` is {name}`QuotSMulTop.mulPow`. -/
@[simp]
theorem toLinearMap_quotSMulTopMulPow (x : k) (n : ℕ) :
    (ρ.quotSMulTopMulPow x n).toLinearMap = QuotSMulTop.mulPow V x n :=
  (rfl)

/-- {lean}`ρ.quotSMulTopMulPow x n` sends the class of {lean}`v` to the class of $`x^n \cdot v`. -/
@[simp]
theorem quotSMulTopMulPow_apply_mk (x : k) (n : ℕ) (v : V) :
    ρ.quotSMulTopMulPow x n (Submodule.Quotient.mk v) = Submodule.Quotient.mk (x ^ n • v) :=
  QuotSMulTop.mulPow_mk x n v

/-- For $`a \mid b`, the reduction $`V / b \cdot V \to V / a \cdot V`, as an intertwining map. -/
noncomputable def quotSMulTopFactor {a b : k} (h : a ∣ b) :
    (ρ.quotSMulTop b).IntertwiningMap (ρ.quotSMulTop a) where
  toLinearMap := Submodule.factor (Submodule.smul_top_le_smul_top_of_dvd h)
  isIntertwining' g := by
    ext v
    simp

/-- The linear map underlying {lean}`ρ.quotSMulTopFactor h` is {name}`Submodule.factor`. -/
@[simp]
theorem toLinearMap_quotSMulTopFactor {a b : k} (h : a ∣ b) :
    (ρ.quotSMulTopFactor h).toLinearMap =
      Submodule.factor (Submodule.smul_top_le_smul_top_of_dvd h) :=
  (rfl)

/-- {lean}`ρ.quotSMulTopFactor h` sends the class of {lean}`v` to the class of {lean}`v`. -/
@[simp]
theorem quotSMulTopFactor_apply_mk {a b : k} (h : a ∣ b) (v : V) :
    ρ.quotSMulTopFactor h (Submodule.Quotient.mk v) = Submodule.Quotient.mk v :=
  (rfl)

end MulPow

/-! ### Lifting Schur's lemma from the reduction modulo $`\varpi` -/

section Lifting

variable {ρ : Representation k G V} {ϖ : k}

/-- *Division by $`\varpi^j` modulo {lean}`ϖ`.* Suppose that multiplication by $`\varpi^j` is
injective from $`V / \varpi V` to $`V / \varpi^{j + 1} V`. Then an intertwining endomorphism
{lean}`ψ` with image in $`\varpi^j V` is $`\varpi^j` times an intertwining endomorphism $`\theta` of
$`V / \varpi V`, modulo $`\varpi^{j + 1} V`. -/
private theorem exists_mulPow_intertwiningMap_eq {j : ℕ}
    (hinj : Function.Injective (ρ.quotSMulTopMulPow ϖ j)) (ψ : IntertwiningMap ρ ρ)
    (hψ : ∀ x, ψ x ∈ ϖ ^ j • (⊤ : Submodule k V)) :
    ∃ θ : IntertwiningMap (ρ.quotSMulTop ϖ) (ρ.quotSMulTop ϖ), ∀ x,
      ρ.quotSMulTopMulPow ϖ j (θ (Submodule.Quotient.mk x)) = Submodule.Quotient.mk (ψ x) := by
  let μ := ρ.quotSMulTopMulPow ϖ j
  -- `ν` is the reduction of `ψ`, from `V / ϖ V` to `V / ϖ ^ (j + 1) V`.
  have hν : ϖ • (⊤ : Submodule k V) ≤
      (ϖ ^ (j + 1) • ⊤ : Submodule k V).comap ψ.toLinearMap := by
    rintro _ hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ y)
    rw [Submodule.mem_comap, map_smul, IntertwiningMap.toLinearMap_apply, ← hz, smul_smul,
      ← pow_succ']
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  let ν := Submodule.mapQ _ _ _ hν
  have hrange : LinearMap.range ν ≤ LinearMap.range μ.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ x)
    exact ⟨Submodule.Quotient.mk y, by simp [μ, ν, hy]⟩
  let e := LinearEquiv.ofInjective μ.toLinearMap hinj
  let θ : QuotSMulTop ϖ V →ₗ[k] QuotSMulTop ϖ V :=
    e.symm.toLinearMap ∘ₗ ν.codRestrict (LinearMap.range μ.toLinearMap) fun v ↦ hrange ⟨v, rfl⟩
  have hθ (v : QuotSMulTop ϖ V) : μ (θ v) = ν v := by
    rw [← IntertwiningMap.toLinearMap_apply]
    simp [θ, e]
  -- `ν` commutes with `ρ`, so `θ` does too, because `μ` is injective and intertwining.
  have hνg (g : G) (v : QuotSMulTop ϖ V) :
      ν (ρ.quotSMulTop ϖ g v) = ρ.quotSMulTop (ϖ ^ (j + 1)) g (ν v) := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    simp [ν, ψ.isIntertwining]
  have hθg (g : G) (v : QuotSMulTop ϖ V) :
      θ (ρ.quotSMulTop ϖ g v) = ρ.quotSMulTop ϖ g (θ v) :=
    hinj (by rw [hθ, μ.isIntertwining, hθ, hνg])
  exact ⟨⟨θ, fun g ↦ LinearMap.ext (hθg g)⟩, fun x ↦ hθ (Submodule.Quotient.mk x)⟩

/-- *One step of the lifting argument.* Suppose that every subrepresentation not contained in
$`\varpi V` is all of {lean}`V` and that every intertwining endomorphism of $`V / \varpi V` is a
scalar. If an intertwining endomorphism {lean}`ψ` has image in $`\varpi^j V`, then
$`\psi - \varpi^j b` has image in $`\varpi^{j + 1} V` for some scalar $`b`. -/
private theorem exists_sub_pow_mul_smul_mem
    (hW : ∀ W : Subrepresentation ρ, ¬W.toSubmodule ≤ ϖ • ⊤ → W = ⊤)
    (hS : Function.Surjective (algebraMap k (IntertwiningMap (ρ.quotSMulTop ϖ)
      (ρ.quotSMulTop ϖ))))
    (ψ : IntertwiningMap ρ ρ) {j : ℕ} (hψ : ∀ x, ψ x ∈ ϖ ^ j • (⊤ : Submodule k V)) :
    ∃ b : k, ∀ x, ψ x - (ϖ ^ j * b) • x ∈ ϖ ^ (j + 1) • (⊤ : Submodule k V) := by
  -- `L` is the preimage of `ϖ ^ (j + 1) V` under multiplication by `ϖ ^ j`; it contains `ϖ V`.
  let L : Subrepresentation ρ :=
    { toSubmodule := (ϖ ^ (j + 1) • ⊤ : Submodule k V).comap ((ϖ ^ j) • LinearMap.id)
      apply_mem_toSubmodule := fun g x hx ↦ by
        simp only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
        rw [← map_smul]
        exact smul_top_le_comap_smul_top ρ _ g hx }
  by_cases hL : L.toSubmodule ≤ ϖ • ⊤
  swap
  · -- `L` is everything, so `ϖ ^ j V = ϖ ^ (j + 1) V` contains the image of `ψ`.
    have hL' := congrArg Subrepresentation.toSubmodule (hW L hL)
    refine ⟨0, fun x ↦ ?_⟩
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hψ x)
    have : y ∈ L.toSubmodule := hL' ▸ Submodule.mem_top
    simpa [L, hy] using this
  -- Otherwise `L = ϖ V`, multiplication by `ϖ ^ j` is injective on `V / ϖ V`, and `ψ / ϖ ^ j`
  -- is a scalar `b` modulo `ϖ`.
  have hinj : Function.Injective (ρ.quotSMulTopMulPow ϖ j) := by
    rw [← IntertwiningMap.coe_toLinearMap, ← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [LinearMap.mem_ker, IntertwiningMap.toLinearMap_apply, quotSMulTopMulPow_apply_mk,
      Submodule.Quotient.mk_eq_zero] at hv
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hL (by simpa [L] using hv)
  obtain ⟨θ, hθ⟩ := exists_mulPow_intertwiningMap_eq hinj ψ hψ
  obtain ⟨b, rfl⟩ := hS θ
  refine ⟨b, fun x ↦ ?_⟩
  rw [← neg_mem_iff, neg_sub, mul_smul, ← Submodule.Quotient.eq]
  simpa [← Submodule.Quotient.mk_smul] using hθ x

/-- *Lifting Schur's lemma.* Let $`\varpi^n` kill {lean}`V`. Suppose that every subrepresentation of
{lean}`V` not contained in $`\varpi V` is all of {lean}`V`, and that every intertwining endomorphism
of the reduction $`V / \varpi V` is a scalar. Then every intertwining endomorphism of {lean}`V` is a
scalar: subtracting scalars one power of {lean}`ϖ` at a time pushes its image into
$`\varpi^n V = 0`. -/
theorem algebraMap_intertwiningMap_surjective_of_isTorsionBy {n : ℕ}
    (hn : Module.IsTorsionBy k V (ϖ ^ n))
    (hW : ∀ W : Subrepresentation ρ, ¬W.toSubmodule ≤ ϖ • ⊤ → W = ⊤)
    (hS : Function.Surjective (algebraMap k (IntertwiningMap (ρ.quotSMulTop ϖ)
      (ρ.quotSMulTop ϖ)))) :
    Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)) := by
  intro f
  have key (j : ℕ) : ∃ a : k, ∀ x, f x - a • x ∈ ϖ ^ j • (⊤ : Submodule k V) := by
    induction j with
    | zero => exact ⟨0, fun x ↦ by simp⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := exists_sub_pow_mul_smul_mem hW hS (f - algebraMap k _ a) (j := j)
        (by simpa using ha)
      exact ⟨a + ϖ ^ j * b, fun x ↦ by simpa [add_smul, sub_sub] using hb x⟩
  obtain ⟨a, ha⟩ := key n
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
  have hx := ha x
  rw [hn.smul_top_eq_bot, Submodule.mem_bot, sub_eq_zero] at hx
  simpa using hx.symm

end Lifting

section Group

variable {G : Type*} [Group G] [Fintype G] {ρ : Representation k G V}

/-- If the identity of {lean}`ρ` is the norm $`x \mapsto \sum_{g} \rho(g)(\varphi(\rho(g^{-1})(x)))`
of a {lean}`k`-linear map {lean}`φ`, then the identity of {lean}`ρ.quotSMulTop r` is the norm of the
reduction {lean}`QuotSMulTop.map r φ`. -/
theorem quotSMulTop_forall_eq_sum (φ : V →ₗ[k] V) (hφ : ∀ x, x = ∑ g : G, ρ g (φ (ρ g⁻¹ x)))
    (r : k) : ∀ x : QuotSMulTop r V,
      x = ∑ g : G, ρ.quotSMulTop r g (QuotSMulTop.map r φ (ρ.quotSMulTop r g⁻¹ x)) := by
  intro x
  induction x using Submodule.Quotient.induction_on with | H x => ?_
  conv_lhs => rw [hφ x, ← Submodule.mkQ_apply, map_sum]
  simp

end Group

end Representation
