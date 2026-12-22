/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
import scripts.DocRoles

set_option doc.verso true

/-!
# Cellular algebras

A *cellular algebra*, in the sense of Graham and Lehrer, is an algebra $`A` over a commutative ring
$`R` together with a _cell datum_: a poset $`\Lambda` of cells, a finite set $`M \mu` for each cell
$`\mu`, an $`R`-basis $`C \mu s t` of $`A` indexed by a cell $`\mu` and two elements $`s t : M \mu`,
and an $`R`-linear anti-involution $`*` of $`A` with $`(C \mu s t)^* = C \mu t s`, such that for
every $`a : A`

$`a \cdot C(\mu, s, t) \equiv \sum_u r_a(u, s) \cdot C(\mu, u, t)` modulo $`A(<\mu)`,

where $`A(<\mu)` is the span of the basis vectors in the cells strictly below $`\mu` and the
coefficients $`r_a(u, s)` do not depend on $`t`. Temperley–Lieb, Brauer, Hecke and partition
algebras are cellular, and their representation theory (cell modules, the bilinear forms on
them, the classification of simple modules over a field and the semisimplicity criterion) is
uniform in the cell datum.

This file defines cellular bases and develops the cell-by-cell linear algebra underlying cell
modules and their forms:

* $`A(<\mu)` and $`A(\le\mu)` are two-sided ideals of $`A`, stable under the anti-involution;
* the coefficients $`r_a(u, s)` form an algebra homomorphism
  $`A \to \operatorname{Matrix}(M(\mu), M(\mu), R)`, the matrix of the action of $`A` on the cell
  module $`W(\mu)`, the free $`R`-module on $`M \mu` with basis vector $`C \mu s` acted on by
  $`a \cdot C(\mu, s) = \sum_u r_a(u, s) \cdot C(\mu, u)`; it kills $`A(<\mu)` (and $`A(\le\nu)`
  whenever $`\neg \mu \le \nu`);
* the *Gram matrix* $`\varphi_{\mu}` of the cell $`\mu`, determined by
  $`C(\mu, s, t) \cdot C(\mu, u, v) \equiv \varphi_{\mu}(t, u) \cdot C(\mu, s, v)` modulo
  $`A(<\mu)`, is symmetric, and it is invariant in the sense that
  $`\rho(a^*)^T \varphi_{\mu} = \varphi_{\mu} \rho(a)`, where $`\rho` is the cell representation.
  This is the matrix of the bilinear form on $`W(\mu)` in its standard basis, and the invariance
  says that the form satisfies $`\varphi(a^* x, y) = \varphi(x, a y)`.

## Main definitions

* {forward}`TauCeti.CellularBasis` R A M: a cellular basis of the $`R`-algebra $`A` with cells
  $`\mu : \Lambda` and index sets $`M \mu`.
* {forward}`TauCeti.CellularBasis.lowerSpan` c μ: the span $`A(<\mu)` of the basis vectors in
  strictly lower cells.
* {forward}`TauCeti.CellularBasis.leSpan` c μ: the span $`A(\le\mu)` of the basis vectors in cells
  $`\nu \le \mu`.
* {forward}`TauCeti.CellularBasis.cellRep` c μ: the cell representation of $`A` on the cell $`\mu`.
* {forward}`TauCeti.CellularBasis.gramMatrix` c μ: the Gram matrix of the bilinear form of the cell
  $`\mu`.
* {forward}`TauCeti.CellularBasis.map`: transport a cellular basis along an $`R`-algebra
  isomorphism.

## Main results

* {forward}`TauCeti.CellularBasis.mul_mem_lowerSpan`,
  {forward}`TauCeti.CellularBasis.mem_lowerSpan_mul`,
  {forward}`TauCeti.CellularBasis.mul_mem_leSpan`, {forward}`TauCeti.CellularBasis.mem_leSpan_mul`:
  $`A(<\mu)` and $`A(\le\mu)` are two-sided ideals.
* {forward}`TauCeti.CellularBasis.mul_basis_sub_sum_mem`,
  {forward}`TauCeti.CellularBasis.basis_mul_sub_sum_mem`: the cellular axiom and its right-handed
  form, with coefficients given by {forward (full := TauCeti.CellularBasis.cellRep)}`cellRep`.
* {forward}`TauCeti.CellularBasis.basis_mul_basis_sub_mem`:
  $`C(\mu, s, t) \cdot C(\mu, u, v) \equiv \varphi_{\mu}(t, u) \cdot C(\mu, s, v)`.
* {forward}`TauCeti.CellularBasis.cellRep_basis`,
  {forward}`TauCeti.CellularBasis.cellRep_basis_of_ne_of_not_lt`,
  {forward}`TauCeti.CellularBasis.cellRep_basis_of_not_le`: $`C \mu s t` acts on the cell module by
  $`C \mu u \mapsto \varphi_{\mu}(t, u) \cdot C \mu s`, and basis vectors from cells $`\nu \ne \mu`
  with $`\neg \mu < \nu` act by zero.
* {forward}`TauCeti.CellularBasis.isSymm_gramMatrix`: the Gram matrix is symmetric.
* {forward}`TauCeti.CellularBasis.cellRep_transpose_mul_gramMatrix`: the Gram matrix is invariant.
* {forward}`TauCeti.CellularBasis.cellRep_map`, {forward}`TauCeti.CellularBasis.gramMatrix_map`:
  {forward (full := TauCeti.CellularBasis.map)}`map` intertwines
  {forward (full := TauCeti.CellularBasis.cellRep)}`cellRep` and preserves
  {forward (full := TauCeti.CellularBasis.gramMatrix)}`gramMatrix`.

## Implementation notes

The anti-involution is an algebra isomorphism $`A \simeq_{R\text{-alg}} A^{\mathrm{op}}`, as for
Mathlib's {name}`Matrix.transposeAlgEquiv`. That it squares to the identity is not part of the data:
it follows from its action on the basis
({forward}`TauCeti.CellularBasis.unop_antiInvolution_unop_antiInvolution`). The coefficients
$`r_a(u, s)` are not part of the data either, since they are determined by the basis: the structure
only asserts that they exist, and {forward (full := TauCeti.CellularBasis.cellRep)}`cellRep` reads
them off from the coordinates of $`a \cdot C(\mu, s, s)`. Graham and Lehrer take $`\Lambda` to be a
finite poset; nothing here needs finiteness or antisymmetry, so $`\Lambda` is any preorder.

## References

* J. J. Graham and G. I. Lehrer, _Cellular algebras_, Invent. Math. 123 (1996), 1–34,
  Definition 1.1, Proposition 1.7 and Proposition 2.4.
-/

public section

open Module Submodule
open scoped Matrix

namespace TauCeti

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

variable (R A M) in
/-- A *cellular basis* of an {lean}`R`-algebra {lean}`A`, in the sense of Graham and Lehrer: a basis
$`C \mu s t` indexed by a cell $`\mu` of the poset {lean}`Λ` and by $`s t : M \mu`, together with an
anti-involution of {lean}`A` sending $`C \mu s t` to $`C \mu t s`, such that left multiplication by
any $`a : A` acts on $`C \mu s t`, modulo the basis vectors of the cells strictly below $`\mu`, by a
combination of the $`C \mu u t` whose coefficients do not depend on $`t`. -/
structure CellularBasis where
  /-- The cellular basis vector $`C \mu s t`, indexed by a cell $`\mu` and two elements of $`M \mu`.
-/
  basis : Basis (Σ μ, M μ × M μ) R A
  /-- The anti-involution of {lean}`A`, as an algebra isomorphism with the opposite algebra. -/
  antiInvolution : A ≃ₐ[R] Aᵐᵒᵖ
  /-- The anti-involution transposes the cellular basis: $`(C \mu s t)^* = C \mu t s`. -/
  unop_antiInvolution_basis (μ : Λ) (s t : M μ) :
    (antiInvolution (basis ⟨μ, s, t⟩)).unop = basis ⟨μ, t, s⟩
  /-- The cellular axiom: $`a \cdot C(\mu, s, t)` is $`\sum_u r(u) \cdot C(\mu, u, t)` modulo the
  span of the basis vectors of the cells strictly below {lean}`μ`, with coefficients $`r`
  independent of $`t`.
-/
  exists_mul_basis (a : A) (μ : Λ) (s : M μ) : ∃ r : M μ → R, ∀ t : M μ,
    a * basis ⟨μ, s, t⟩ - ∑ u, r u • basis ⟨μ, u, t⟩ ∈ span R (basis '' {i | i.1 < μ})

namespace CellularBasis

attribute [simp] unop_antiInvolution_basis

/-- A cellular basis is determined by its basis: the anti-involution is pinned down by its values
$`C \mu t s` on the basis vectors $`C \mu s t`. -/
@[ext]
theorem ext {c c' : CellularBasis R A M} (h : c.basis = c'.basis) : c = c' := by
  revert h
  obtain ⟨b, ι, hι, -⟩ := c
  obtain ⟨b', ι', hι', -⟩ := c'
  rintro rfl
  obtain rfl : ι = ι' := by
    have : (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ ι.toLinearMap =
        (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ ι'.toLinearMap :=
      b.ext fun ⟨μ, s, t⟩ => by simp [hι, hι']
    exact AlgEquiv.ext fun a => MulOpposite.unop_injective (LinearMap.congr_fun this a)
  rfl

variable (c : CellularBasis R A M)

/-- The span $`A(<\mu)` of the cellular basis vectors in the cells strictly below {lean}`μ`. -/
noncomputable def lowerSpan (μ : Λ) : Submodule R A :=
  span R (c.basis '' {i | i.1 < μ})

/-- $`A(<\mu)` is the span of the basis vectors $`C \nu s t` with $`\nu < \mu`. -/
theorem lowerSpan_def (μ : Λ) : c.lowerSpan μ = span R (c.basis '' {i | i.1 < μ}) := (rfl)

/-- The span $`A(\le\mu)` of the cellular basis vectors in the cells $`\nu \le \mu`. -/
noncomputable def leSpan (μ : Λ) : Submodule R A :=
  span R (c.basis '' {i | i.1 ≤ μ})

/-- $`A(\le\mu)` is the span of the basis vectors $`C \nu s t` with $`\nu \le \mu`. -/
theorem leSpan_def (μ : Λ) : c.leSpan μ = span R (c.basis '' {i | i.1 ≤ μ}) := (rfl)

/-- An element lies in $`A(<\mu)` exactly when its coordinates outside the cells strictly below
{lean}`μ` vanish. -/
theorem mem_lowerSpan_iff {μ : Λ} {x : A} :
    x ∈ c.lowerSpan μ ↔ ∀ i : Σ μ, M μ × M μ, ¬ i.1 < μ → c.basis.repr x i = 0 :=
  c.basis.mem_span_image.trans Finsupp.support_subset_iff

/-- An element lies in $`A(\le\mu)` exactly when its coordinates outside {lean}`{ν | ν ≤ μ}` vanish.
-/
theorem mem_leSpan_iff {μ : Λ} {x : A} :
    x ∈ c.leSpan μ ↔ ∀ i : Σ μ, M μ × M μ, ¬ i.1 ≤ μ → c.basis.repr x i = 0 :=
  c.basis.mem_span_image.trans Finsupp.support_subset_iff

/-- The basis vectors of a cell $`\nu < \mu` lie in $`A(<\mu)`. -/
theorem basis_mem_lowerSpan {ν μ : Λ} (h : ν < μ) (s t : M ν) :
    c.basis ⟨ν, s, t⟩ ∈ c.lowerSpan μ :=
  subset_span ⟨_, h, rfl⟩

/-- The basis vectors of a cell $`\nu \le \mu` lie in $`A(\le\mu)`. -/
theorem basis_mem_leSpan {ν μ : Λ} (h : ν ≤ μ) (s t : M ν) :
    c.basis ⟨ν, s, t⟩ ∈ c.leSpan μ :=
  subset_span ⟨_, h, rfl⟩

/-- The basis vectors of the cell {lean}`μ` itself lie in $`A(\le\mu)`. -/
theorem basis_self_mem_leSpan (μ : Λ) (s t : M μ) :
    c.basis ⟨μ, s, t⟩ ∈ c.leSpan μ :=
  c.basis_mem_leSpan le_rfl s t

/-- The strict lower span $`A(<\mu)` is contained in $`A(\le\mu)`. -/
theorem lowerSpan_le_leSpan (μ : Λ) : c.lowerSpan μ ≤ c.leSpan μ := by
  rw [lowerSpan_def, leSpan_def]
  exact span_mono <| Set.image_mono fun _ hi ↦ le_of_lt hi

/-- $`A(<\mu)` grows with $`\mu`. -/
theorem lowerSpan_mono : Monotone c.lowerSpan := fun _ _ h =>
  span_mono <| Set.image_mono fun _ hi => lt_of_lt_of_le hi h

/-- $`A(\le\mu)` grows with $`\mu`. -/
theorem leSpan_mono : Monotone c.leSpan := fun _ _ h ↦
  span_mono <| Set.image_mono fun _ hi ↦ le_trans hi h

/-- Two elements congruent modulo $`A(<\mu)` have the same coordinates in the cell {lean}`μ`. -/
theorem repr_eq_of_sub_mem_lowerSpan {μ : Λ} {x y : A} (h : x - y ∈ c.lowerSpan μ)
    (s t : M μ) : c.basis.repr x ⟨μ, s, t⟩ = c.basis.repr y ⟨μ, s, t⟩ := by
  rw [← sub_eq_zero, ← sub_apply, ← map_sub]
  exact c.mem_lowerSpan_iff.1 h _ (lt_irrefl μ)

private theorem repr_sum_smul_basis (μ : Λ) [DecidableEq (M μ)] (r : M μ → R) (t u v : M μ) :
    c.basis.repr (∑ w, r w • c.basis ⟨μ, w, t⟩) ⟨μ, u, v⟩ = if v = t then r u else 0 := by
  classical
  simp [Finsupp.single_apply, ite_and, eq_comm]

private theorem repr_sum_smul_basis' (μ : Λ) [DecidableEq (M μ)] (r : M μ → R) (s u v : M μ) :
    c.basis.repr (∑ w, r w • c.basis ⟨μ, s, w⟩) ⟨μ, u, v⟩ = if u = s then r v else 0 := by
  classical
  simp [Finsupp.single_apply, ite_and, eq_comm]

/-- The cellular axiom with the coefficients read off from the coordinates of
$`a \cdot C(\mu, s, s)`. -/
private theorem mul_basis_sub_sum_mem' (a : A) (μ : Λ) (s t : M μ) :
    a * c.basis ⟨μ, s, t⟩ -
        ∑ u, c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩ • c.basis ⟨μ, u, t⟩ ∈
      c.lowerSpan μ := by
  classical
  obtain ⟨r, hr⟩ := c.exists_mul_basis a μ s
  have key (t u : M μ) : c.basis.repr (a * c.basis ⟨μ, s, t⟩) ⟨μ, u, t⟩ = r u := by
    rw [c.repr_eq_of_sub_mem_lowerSpan (hr t), repr_sum_smul_basis]
    simp
  simp only [key]
  exact hr t

private theorem mul_mem_span_basis_of_lower {P : Λ → Prop}
    (hP : ∀ ⦃ν τ⦄, ν < τ → P τ → P ν) (a : A) {x : A}
    (hx : x ∈ span R (c.basis '' {i | P i.1})) :
    a * x ∈ span R (c.basis '' {i | P i.1}) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨ν, s, t⟩, hν : P ν, rfl⟩ := hy
    have hlow : c.lowerSpan ν ≤ span R (c.basis '' {i | P i.1}) :=
      span_mono <| Set.image_mono fun _ hi ↦ hP hi hν
    have h := add_mem (hlow (c.mul_basis_sub_sum_mem' a ν s t))
      (sum_mem (t := Finset.univ) fun u _ ↦
        smul_mem _ (c.basis.repr (a * c.basis ⟨ν, s, s⟩) ⟨ν, u, s⟩)
          (subset_span ⟨⟨ν, u, t⟩, hν, rfl⟩))
    rwa [sub_add_cancel] at h
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact smul_mem _ r hx

/-- $`A(<\mu)` is a left ideal. -/
theorem mul_mem_lowerSpan (a : A) {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) :
    a * x ∈ c.lowerSpan μ :=
  c.mul_mem_span_basis_of_lower (fun _ _ h₁ h₂ ↦ lt_trans h₁ h₂) a hx

/-- $`A(\le\mu)` is a left ideal. -/
theorem mul_mem_leSpan (a : A) {μ : Λ} {x : A} (hx : x ∈ c.leSpan μ) :
    a * x ∈ c.leSpan μ :=
  c.mul_mem_span_basis_of_lower (fun _ _ h₁ h₂ ↦ le_trans h₁.le h₂) a hx

/-- The anti-involution of a cellular basis squares to the identity. -/
@[simp]
theorem unop_antiInvolution_unop_antiInvolution (a : A) :
    (c.antiInvolution (c.antiInvolution a).unop).unop = a := by
  let f : A →ₗ[R] A :=
    (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ c.antiInvolution.toLinearMap
  have : f ∘ₗ f = LinearMap.id := c.basis.ext fun ⟨μ, s, t⟩ => by simp [f]
  exact LinearMap.congr_fun this a

private theorem unop_antiInvolution_mem_span_basis (P : Λ → Prop) {x : A}
    (hx : x ∈ span R (c.basis '' {i | P i.1})) :
    (c.antiInvolution x).unop ∈ span R (c.basis '' {i | P i.1}) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨ν, s, t⟩, hν, rfl⟩ := hy
    rw [c.unop_antiInvolution_basis]
    exact subset_span ⟨⟨ν, t, s⟩, hν, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx => simpa using smul_mem _ r hx

/-- The anti-involution preserves $`A(<\mu)`. -/
theorem unop_antiInvolution_mem_lowerSpan {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) :
    (c.antiInvolution x).unop ∈ c.lowerSpan μ :=
  c.unop_antiInvolution_mem_span_basis (· < μ) hx

/-- The anti-involution preserves $`A(\le\mu)`. -/
theorem unop_antiInvolution_mem_leSpan {μ : Λ} {x : A} (hx : x ∈ c.leSpan μ) :
    (c.antiInvolution x).unop ∈ c.leSpan μ :=
  c.unop_antiInvolution_mem_span_basis (· ≤ μ) hx

/-- $`A(<\mu)` is a right ideal. -/
theorem mem_lowerSpan_mul (a : A) {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) :
    x * a ∈ c.lowerSpan μ := by
  simpa using c.unop_antiInvolution_mem_lowerSpan
    (c.mul_mem_lowerSpan (c.antiInvolution a).unop (c.unop_antiInvolution_mem_lowerSpan hx))

/-- $`A(\le\mu)` is a right ideal. -/
theorem mem_leSpan_mul (a : A) {μ : Λ} {x : A} (hx : x ∈ c.leSpan μ) :
    x * a ∈ c.leSpan μ := by
  simpa using c.unop_antiInvolution_mem_leSpan
    (c.mul_mem_leSpan (c.antiInvolution a).unop (c.unop_antiInvolution_mem_leSpan hx))

section Map

variable {B C : Type*} [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- Transport a cellular basis along an {lean}`R`-algebra equivalence {lean}`e : A ≃ₐ[R] B`. -/
noncomputable def map (e : A ≃ₐ[R] B) : CellularBasis R B M where
  basis := c.basis.map e.toLinearEquiv
  antiInvolution := e.symm.trans (c.antiInvolution.trans (AlgEquiv.op e))
  unop_antiInvolution_basis μ s t := by simp
  exists_mul_basis b μ s := by
    obtain ⟨r, hr⟩ := c.exists_mul_basis (e.symm b) μ s
    refine ⟨r, fun t ↦ ?_⟩
    have hmem : e (e.symm b * c.basis ⟨μ, s, t⟩ - ∑ u, r u • c.basis ⟨μ, u, t⟩) ∈
        (span R (c.basis '' {i | i.1 < μ})).map e.toLinearMap :=
      Submodule.mem_map_of_mem (hr t)
    simpa [Submodule.map_span, Set.image_image, Basis.coe_map] using hmem

/-- The cellular basis transported along {lean}`e` applies {lean}`e` to each basis vector. -/
@[simp]
theorem map_basis (e : A ≃ₐ[R] B) (i : Σ μ, M μ × M μ) :
    (c.map e).basis i = e (c.basis i) :=
  c.basis.map_apply e.toLinearEquiv i

/-- Coordinates in the transported cellular basis pull back along {lean}`e.symm`. -/
@[simp]
theorem map_basis_repr (e : A ≃ₐ[R] B) (b : B) :
    (c.map e).basis.repr b = c.basis.repr (e.symm b) := by
  simp [map]

/-- Transporting along the identity algebra equivalence does nothing. -/
@[simp]
theorem map_refl : c.map (AlgEquiv.refl : A ≃ₐ[R] A) = c := by
  ext i
  simp

/-- Transporting along {lean}`e` and then {lean}`e'` is transporting along {lean}`e.trans e'`. -/
@[simp]
theorem map_map (e : A ≃ₐ[R] B) (e' : B ≃ₐ[R] C) :
    (c.map e).map e' = c.map (e.trans e') := by
  ext i
  simp

/-- The anti-involution of {lean}`c.map e` conjugates {lean}`c.antiInvolution` by {lean}`e`. -/
@[simp]
theorem unop_antiInvolution_map (e : A ≃ₐ[R] B) (b : B) :
    ((c.map e).antiInvolution b).unop = e (c.antiInvolution (e.symm b)).unop :=
  (rfl)

/-- Lower cell spans push forward under {lean}`e`. -/
theorem lowerSpan_map (e : A ≃ₐ[R] B) (μ : Λ) :
    (c.map e).lowerSpan μ = (c.lowerSpan μ).map e.toLinearMap := by
  simp [lowerSpan_def, map, Submodule.map_span, Set.image_image, Basis.coe_map]

/-- Membership in {lean}`(c.map e).lowerSpan μ` pulls back via {lean}`e.symm`. -/
@[simp]
theorem mem_lowerSpan_map_iff (e : A ≃ₐ[R] B) {μ : Λ} {b : B} :
    b ∈ (c.map e).lowerSpan μ ↔ e.symm b ∈ c.lowerSpan μ := by
  rw [mem_lowerSpan_iff, mem_lowerSpan_iff]
  simp

/-- Inclusive cell spans push forward under {lean}`e`. -/
theorem leSpan_map (e : A ≃ₐ[R] B) (μ : Λ) :
    (c.map e).leSpan μ = (c.leSpan μ).map e.toLinearMap := by
  simp [leSpan_def, map, Submodule.map_span, Set.image_image, Basis.coe_map]

/-- Membership in {lean}`(c.map e).leSpan μ` pulls back via {lean}`e.symm`. -/
@[simp]
theorem mem_leSpan_map_iff (e : A ≃ₐ[R] B) {μ : Λ} {b : B} :
    b ∈ (c.map e).leSpan μ ↔ e.symm b ∈ c.leSpan μ := by
  rw [mem_leSpan_iff, mem_leSpan_iff]
  simp

end Map

variable [∀ μ, DecidableEq (M μ)]

private theorem repr_mul_basis' (a : A) (μ : Λ) (s t u v : M μ) :
    c.basis.repr (a * c.basis ⟨μ, s, t⟩) ⟨μ, u, v⟩ =
      if v = t then c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩ else 0 := by
  rw [c.repr_eq_of_sub_mem_lowerSpan (c.mul_basis_sub_sum_mem' a μ s t), repr_sum_smul_basis]

/-- The *cell representation* of {lean}`A` on the cell {lean}`μ`: the matrix of the action of
$`a : A` on the cell module $`W(\mu)`, the free {lean}`R`-module on {lean}`M μ`, in its standard
basis. Its entry $`(u, s)` is the coefficient $`r_a(u, s)` of $`C \mu u t` in
$`a \cdot C(\mu, s, t)` modulo $`A(<\mu)`, for any $`t`. -/
noncomputable def cellRep (μ : Λ) : A →ₐ[R] Matrix (M μ) (M μ) R where
  toFun a := Matrix.of fun u s => c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩
  map_one' := by
    classical
    ext u s
    simp [Matrix.one_apply, Finsupp.single_apply]
  map_mul' a b := by
    ext w s
    have h := c.mul_mem_lowerSpan a (c.mul_basis_sub_sum_mem' b μ s s)
    rw [mul_sub, ← mul_assoc] at h
    have key (u : M μ) : c.basis.repr (a * c.basis ⟨μ, u, s⟩) ⟨μ, w, s⟩ =
        c.basis.repr (a * c.basis ⟨μ, u, u⟩) ⟨μ, w, u⟩ := by
      simp [repr_mul_basis' _ a μ u s]
    simp [c.repr_eq_of_sub_mem_lowerSpan h, Finset.mul_sum, key, mul_comm, Matrix.mul_apply]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]
  commutes' r := by
    classical
    ext u s
    simp [Algebra.algebraMap_eq_smul_one, Matrix.algebraMap_matrix_apply, Finsupp.single_apply]

/-- The entries of the cell representation are coordinates of $`a \cdot C(\mu, s, s)`. Use
{forward}`TauCeti.CellularBasis.repr_mul_basis` for the coordinates of $`a \cdot C(\mu, s, t)` for
every $`t`. -/
theorem cellRep_apply (μ : Λ) (a : A) (u s : M μ) :
    c.cellRep μ a u s = c.basis.repr (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩ := (rfl)

/-- The coordinates of $`a \cdot C(\mu, s, t)` in the cell {lean}`μ` are given by the cell
representation: the coefficient of $`C \mu u v` is {lean}`cellRep c μ a u s` if $`v = t`, and zero
otherwise. -/
@[simp]
theorem repr_mul_basis (a : A) (μ : Λ) (s t u v : M μ) :
    c.basis.repr (a * c.basis ⟨μ, s, t⟩) ⟨μ, u, v⟩ = if v = t then c.cellRep μ a u s else 0 :=
  c.repr_mul_basis' a μ s t u v

/-- The cellular axiom: modulo $`A(<\mu)`,
$`a \cdot C(\mu, s, t) = \sum_u \operatorname{cellRep}(\mu, a, u, s) \cdot C(\mu, u, t)`. -/
theorem mul_basis_sub_sum_mem (a : A) (μ : Λ) (s t : M μ) :
    a * c.basis ⟨μ, s, t⟩ - ∑ u, c.cellRep μ a u s • c.basis ⟨μ, u, t⟩ ∈ c.lowerSpan μ :=
  c.mul_basis_sub_sum_mem' a μ s t

/-- The right-handed cellular axiom: modulo $`A(<\mu)`,
$`C(\mu, s, t) \cdot a = \sum_v \operatorname{cellRep}(\mu, a^*, v, t) \cdot C(\mu, s, v)`, where
$`a^*` is the anti-involution of {lean}`a`.
-/
theorem basis_mul_sub_sum_mem (a : A) (μ : Λ) (s t : M μ) :
    c.basis ⟨μ, s, t⟩ * a -
        ∑ v, c.cellRep μ (c.antiInvolution a).unop v t • c.basis ⟨μ, s, v⟩ ∈ c.lowerSpan μ := by
  simpa using c.unop_antiInvolution_mem_lowerSpan
    (c.mul_basis_sub_sum_mem (c.antiInvolution a).unop μ t s)

/-- The cell representation of the cell {lean}`μ` kills $`A(<\mu)`. -/
theorem cellRep_eq_zero_of_mem_lowerSpan {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) :
    c.cellRep μ x = 0 := by
  ext u s
  exact c.mem_lowerSpan_iff.1 (c.mem_lowerSpan_mul _ hx) _ (lt_irrefl μ)

/-- The cell representation of the cell {lean}`μ` kills $`A(\le\nu)` whenever $`\neg \mu \le \nu`.
-/
theorem cellRep_eq_zero_of_mem_leSpan {ν μ : Λ} (h : ¬ μ ≤ ν) {x : A} (hx : x ∈ c.leSpan ν) :
    c.cellRep μ x = 0 := by
  ext u s
  exact c.mem_leSpan_iff.1 (c.mem_leSpan_mul _ hx) ⟨μ, u, s⟩ h

/-- Elements congruent modulo $`A(<\mu)` have the same cell representation on {lean}`μ`. -/
theorem cellRep_eq_of_sub_mem_lowerSpan {μ : Λ} {x y : A} (h : x - y ∈ c.lowerSpan μ) :
    c.cellRep μ x = c.cellRep μ y := by
  rw [← sub_eq_zero, ← map_sub, c.cellRep_eq_zero_of_mem_lowerSpan h]

/-- The *Gram matrix* $`\varphi_{\mu}` of the cell {lean}`μ`, the matrix of the bilinear form of the
cell module $`W(\mu)` in its standard basis. It is characterized by
$`C(\mu, s, t) \cdot C(\mu, u, v) \equiv \varphi_{\mu}(t, u) \cdot C(\mu, s, v)` modulo $`A(<\mu)`
({forward}`TauCeti.CellularBasis.basis_mul_basis_sub_mem`); here it is read off at $`s = t` and
$`v = u`. -/
noncomputable def gramMatrix (μ : Λ) : Matrix (M μ) (M μ) R :=
  Matrix.of fun t u => c.cellRep μ (c.basis ⟨μ, t, t⟩) t u

private theorem cellRep_basis' (μ : Λ) (s t u v w : M μ) :
    c.cellRep μ (c.basis ⟨μ, s, t⟩) w u =
      if w = s then c.cellRep μ (c.basis ⟨μ, v, u⟩) v t else 0 := by
  have h := c.repr_eq_of_sub_mem_lowerSpan
    (c.basis_mul_sub_sum_mem (c.basis ⟨μ, u, v⟩) μ s t) w v
  rw [repr_mul_basis, repr_sum_smul_basis'] at h
  simpa using h

/-- The basis vector $`C \mu s t` acts on the cell module $`W(\mu)` by
$`C \mu u \mapsto \varphi_{\mu}(t, u) \cdot C \mu s`. -/
@[simp]
theorem cellRep_basis (μ : Λ) (s t u w : M μ) :
    c.cellRep μ (c.basis ⟨μ, s, t⟩) w u = if w = s then c.gramMatrix μ t u else 0 := by
  rw [c.cellRep_basis' μ s t u u, gramMatrix, Matrix.of_apply, c.cellRep_basis' μ t t u u]
  simp

/-- The defining property of the Gram matrix: modulo $`A(<\mu)`,
$`C(\mu, s, t) \cdot C(\mu, u, v) = \varphi_{\mu}(t, u) \cdot C(\mu, s, v)`. -/
theorem basis_mul_basis_sub_mem (μ : Λ) (s t u v : M μ) :
    c.basis ⟨μ, s, t⟩ * c.basis ⟨μ, u, v⟩ - c.gramMatrix μ t u • c.basis ⟨μ, s, v⟩ ∈
      c.lowerSpan μ := by
  simpa [cellRep_basis, ite_smul] using c.mul_basis_sub_sum_mem (c.basis ⟨μ, s, t⟩) μ u v

/-- The Gram matrix is symmetric. -/
theorem isSymm_gramMatrix (μ : Λ) : (c.gramMatrix μ).IsSymm := by
  ext t u
  have h := c.unop_antiInvolution_mem_lowerSpan (c.basis_mul_basis_sub_mem μ u u t t)
  simp only [map_sub, MulOpposite.unop_sub, map_mul, MulOpposite.unop_mul, map_smul,
    MulOpposite.unop_smul, unop_antiInvolution_basis] at h
  have h₁ := c.repr_eq_of_sub_mem_lowerSpan h t u
  simp only [map_smul, Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at h₁
  rw [Matrix.transpose_apply, ← h₁]
  simp

/-- The Gram matrix is invariant under the cell representation:
$`\rho(a^*)^T \varphi_{\mu} = \varphi_{\mu} \rho(a)`, where $`\rho` is the cell representation and
$`a^*` the anti-involution of {lean}`a`. Equivalently, the bilinear form of the cell module
satisfies $`\varphi(a^* x, y) = \varphi(x, a y)`. -/
theorem cellRep_transpose_mul_gramMatrix (a : A) (μ : Λ) :
    (c.cellRep μ (c.antiInvolution a).unop)ᵀ * c.gramMatrix μ = c.gramMatrix μ * c.cellRep μ a := by
  ext t u
  have h := congrFun (congrFun
    (c.cellRep_eq_of_sub_mem_lowerSpan (c.basis_mul_sub_sum_mem a μ t t)) t) u
  simpa [Matrix.mul_apply, Matrix.sum_apply, cellRep_basis, mul_comm] using h.symm

/-- A cellular basis vector from a cell {lean}`ν` with $`\mu \ne \nu` and $`\neg \mu < \nu` acts by
zero in the cell representation at {lean}`μ`. -/
theorem cellRep_basis_of_ne_of_not_lt {μ ν : Λ} (hne : μ ≠ ν) (hnlt : ¬ μ < ν) (x y : M ν) :
    c.cellRep μ (c.basis ⟨ν, x, y⟩) = 0 := by
  have hsum (r : M ν → R) (u s : M μ) :
      c.basis.repr (∑ v, r v • c.basis ⟨ν, x, v⟩) ⟨μ, u, s⟩ = 0 := by
    simp [hne.symm]
  ext u s
  rw [Matrix.zero_apply, cellRep_apply]
  have hsub := c.basis_mul_sub_sum_mem (c.basis ⟨μ, s, s⟩) ν x y
  have hzero := c.mem_lowerSpan_iff.1 hsub ⟨μ, u, s⟩ hnlt
  rw [map_sub, sub_apply, sub_eq_zero] at hzero
  exact hzero.trans (hsum _ u s)

/-- A cellular basis vector from a cell {lean}`ν` with $`\neg \mu \le \nu` acts by zero in the cell
representation at {lean}`μ`. -/
theorem cellRep_basis_of_not_le {μ ν : Λ} (h : ¬ μ ≤ ν) (x y : M ν) :
    c.cellRep μ (c.basis ⟨ν, x, y⟩) = 0 :=
  c.cellRep_basis_of_ne_of_not_lt (fun hEq ↦ h hEq.le) (fun hlt ↦ h hlt.le) x y

section MapDecidable

variable {B : Type*} [Ring B] [Algebra R B]

/-- The cell representation of {lean}`c.map e` pulls back {lean}`c.cellRep` along {lean}`e.symm`. -/
@[simp]
theorem cellRep_map (e : A ≃ₐ[R] B) (μ : Λ) (b : B) :
    (c.map e).cellRep μ b = c.cellRep μ (e.symm b) := by
  ext u s
  rw [cellRep_apply, cellRep_apply, map_basis_repr, map_basis, map_mul, e.symm_apply_apply]

/-- Transporting a cellular basis along an algebra isomorphism preserves every Gram matrix. -/
@[simp]
theorem gramMatrix_map (e : A ≃ₐ[R] B) (μ : Λ) :
    (c.map e).gramMatrix μ = c.gramMatrix μ := by
  ext t u
  have h₁ := (c.map e).cellRep_basis μ t t u t
  have h₂ := c.cellRep_basis μ t t u t
  simp only [↓reduceIte, cellRep_map, map_basis, AlgEquiv.symm_apply_apply] at h₁ h₂
  exact h₁.symm.trans h₂

end MapDecidable

end CellularBasis

end TauCeti
