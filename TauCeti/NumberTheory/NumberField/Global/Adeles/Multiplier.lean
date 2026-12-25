/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Saturating
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Lattice
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.Algebra.Algebra.Subalgebra.Span
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactOpenSubmodule
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.SpanCol
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplier of $`\operatorname{GL}_n` of the finite adeles

Let $`E` be a number field, $`\mathbb{A}_f` its finite adeles and {forward_lean}`Ô` the integral
ones. For $`g \in \operatorname{GL}_n(\mathbb{A}_f)`, a _saturating_ matrix
$`u \in \operatorname{GL}_n(\mathbb{A}_f)` is one with $`u` and $`g u` integral and
$`u^{-1} = l + m g` for integral $`l`, $`m` ({name}`Matrix.GeneralLinearGroup.IsSaturating`). This
file shows that saturating matrices exist and that they are exactly the $`u` with
$`u \hat{O}^n = \hat{O}^n \cap g^{-1}\hat{O}^n`; two of them differ by an element of
$`\operatorname{GL}_n(\hat{O})` ({name}`Matrix.GeneralLinearGroup.IsSaturating.exists_eq_mul_map`).
Hence the class $`\Delta(g)` of $`\det u` modulo the integral units $`\hat{O}^\times` depends on
$`g` alone ({forward}`NumberField.FiniteAdeleRing.glMultiplier`), and so does
$`\Delta_{\chi}(g) = \chi(\det u)` for every character $`\chi` of the finite ideles trivial on
$`\hat{O}^\times`: it is the image of $`\Delta(g)` under the character that $`\chi` induces on
$`\mathbb{A}_f^\times / \hat{O}^\times`. Moreover $`[\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]` is
the generalised index $`[\det u]`.

Existence is a lattice statement. A matrix $`u` is saturating for $`g` exactly when the columns of
$`(u^{-1})^T` span the lattice $`\hat{O}^n + g^T\hat{O}^n`
({name}`Matrix.GeneralLinearGroup.isSaturating_iff_span_col_transpose_eq`). That lattice is the
column span of $`\operatorname{fromCols}(1, g^T)`, so it is compact, and it contains the open
$`\hat{O}^n`, so it is open; hence it has a basis by
{name}`NumberField.FiniteAdeleRing.exists_basis_span_eq_of_isCompact_of_isOpen`. The index
$`[\hat{O}^n : u \hat{O}^n]` of an integral $`u` is $`[\det u]`
({name}`NumberField.FiniteAdeleRing.genIndex_det_eq_relIndex`, in
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.Lattice`).

The multiplier satisfies the following laws, which pass to every $`\Delta_{\chi}`:

* $`\Delta(k g k') = \Delta(g)` for $`k`, $`k' \in \operatorname{GL}_n(\hat{O})`, and
  $`\Delta(g) = 1` if $`g` is integral;
* $`\Delta(k d k') = \prod_i \delta_i` for $`d` diagonal, where
  $`\delta_i \hat{O} = \hat{O} \cap d_i^{-1} \hat{O}`;
* $`\Delta(g^{-1}) = \det g \cdot \Delta(g)` and $`\Delta(g^T) = \Delta(g)`;
* $`\Delta(\sigma g) = \sigma \Delta(g)` for a ring homomorphism
  $`\sigma : \mathbb{A}_f(E) \to \mathbb{A}_f(L)` carrying $`\hat{O}_E` into $`\hat{O}_L`, such as
  conjugation;
* $`\Delta` is invariant under reindexing, and multiplicative on block-diagonal matrices and on
  products $`a b` where $`a` is $`1` along $`1 - e` and $`b` is $`1` along $`e`, for an idempotent
  $`e` of $`\mathbb{A}_f`: for instance $`a` supported at a set $`S` of finite places and $`b`
  supported off $`S`.

## Main declarations

* {forward}`NumberField.FiniteAdeleRing.exists_isSaturating`: saturating matrices exist.
* {forward}`NumberField.FiniteAdeleRing.isSaturating_iff_span_col_eq`: $`u` is saturating for $`g`
  exactly when $`u \hat{O}^n = \hat{O}^n \cap g^{-1}\hat{O}^n`.
* {forward}`Matrix.GeneralLinearGroup.IsSaturating.genIndex_det_eq_relIndex_inf`,
  {forward}`Matrix.GeneralLinearGroup.IsSaturating.genIndex_det_eq_relIndex_comap`:
  $`[\det u] = [\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]` for a saturating $`u`.
* {forward}`NumberField.FiniteAdeleRing.glMultiplier`: the multiplier $`\Delta(g)`, the class of
  $`\det u` in $`\mathbb{A}_f^\times / \hat{O}^\times`, with
  {forward}`Matrix.GeneralLinearGroup.IsSaturating.glMultiplier_eq` (independence of $`u`),
  {forward}`Matrix.GeneralLinearGroup.IsSaturating.lift_glMultiplier`
  ($`\Delta_{\chi}(g) = \chi(\det u)`),
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_map_mul_mul_map)}`glMultiplier_map_mul_mul_map`,
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_eq_one_of_mem)}`glMultiplier_eq_one_of_mem`,
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_map_mul_diagGL_mul_map)}`glMultiplier_map_mul_diagGL_mul_map`,
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_inv)}`glMultiplier_inv`,
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_transpose)}`glMultiplier_transpose`,
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_map)}`glMultiplier_map`,
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_reindexGL)}`glMultiplier_reindexGL`,
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_fromBlocksGL)}`glMultiplier_fromBlocksGL`
  and
  {forward (full := NumberField.FiniteAdeleRing.glMultiplier_cutGL_mul_cutGL_one_sub)}`glMultiplier_cutGL_mul_cutGL_one_sub`,
  with its Weil-data-free index form
  {forward (full := NumberField.FiniteAdeleRing.relIndex_comap_cutGL_mul_cutGL_one_sub)}`relIndex_comap_cutGL_mul_cutGL_one_sub`.

## References

* G. Shimura, _Euler Products and Eisenstein Series_, CBMS Regional Conference Series in
  Mathematics 93, American Mathematical Society, 1997: coprime fractions of matrices and the
  denominator ideal.

## Attribution

Saturating matrices and the multiplier follow the source's saturating-matrix predicate and the
source's multiplier definition in the file src/Lib/Weil/Construction/FiniteMultiplier.lean of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the
multiplier is computed through elementary divisors place by place. Here saturating matrices come
instead from a basis of the lattice $`\hat{O}^n + g^T\hat{O}^n`, and the multiplier takes values in
$`\mathbb{A}_f^\times / \hat{O}^\times`, which covers every character trivial on $`\hat{O}^\times`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open Matrix.GeneralLinearGroup
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Existence of saturating matrices -/

/-- *Saturating matrices exist* over the finite adeles: every
$`g \in \operatorname{GL}_n(\mathbb{A}_f)` has one. -/
theorem exists_isSaturating (g : GL n 𝔸ᶠ[E]) :
    ∃ u : GL n 𝔸ᶠ[E], IsSaturating (integralAdeles (𝓞 E) E) g u := by
  set M := Submodule.span (integralAdeles (𝓞 E) E) (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ⊔
    Submodule.span (integralAdeles (𝓞 E) E) (Set.range (g : Matrix n n 𝔸ᶠ[E])ᵀ.col)
  -- `Ôⁿ + gᵀ Ôⁿ` is the column span of `fromCols 1 gᵀ`, hence compact, and it contains the open
  -- `Ôⁿ`, hence open.
  have hM_eq : M = Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (fromCols (1 : Matrix n n 𝔸ᶠ[E]) (g : Matrix n n 𝔸ᶠ[E])ᵀ).col) := by
    have : (fromCols (1 : Matrix n n 𝔸ᶠ[E]) (g : Matrix n n 𝔸ᶠ[E])ᵀ).col =
        Sum.elim (1 : Matrix n n 𝔸ᶠ[E]).col (g : Matrix n n 𝔸ᶠ[E])ᵀ.col :=
      funext fun j ↦ by cases j <;> ext <;> simp
    rw [this, Set.Sum.elim_range, Submodule.span_union]
  have hM_compact : IsCompact (M : Set (n → 𝔸ᶠ[E])) :=
    hM_eq ▸ isCompact_span_col isCompact_integralAdeles _
  have hM_open : IsOpen (M : Set (n → 𝔸ᶠ[E])) :=
    Submodule.isOpen_mono le_sup_left
      (by simpa using isOpen_span_col (isOpen_integralAdeles (𝓞 E) E) (1 : GL n 𝔸ᶠ[E]))
  -- A basis `β` of `M`, as the columns of an invertible matrix `w`.
  obtain ⟨β, hβ⟩ := exists_basis_span_eq_of_isCompact_of_isOpen hM_compact hM_open
  let := (Pi.basisFun 𝔸ᶠ[E] n).invertibleToMatrix β
  let w : GL n 𝔸ᶠ[E] := unitOfInvertible ((Pi.basisFun 𝔸ᶠ[E] n).toMatrix β)
  have hw : (w : Matrix n n 𝔸ᶠ[E]).col = β := by
    ext j i : 2
    simp [w, Module.Basis.toMatrix_apply]
  -- The basis `w` of `Ôⁿ + gᵀ Ôⁿ` gives the saturating matrix `(wᵀ)⁻¹`.
  refine ⟨((transposeMulEquiv n w).unop)⁻¹, isSaturating_iff_span_col_transpose_eq.2 ?_⟩
  rw [inv_inv, coe_unop_transposeMulEquiv, transpose_transpose, hw, hβ]

/-- *Saturating matrices are the bases of $`\hat{O}^n \cap g^{-1}\hat{O}^n`.* A matrix
$`u \in \operatorname{GL}_n(\mathbb{A}_f)` is saturating for {lean}`g` exactly when the
{forward_lean}`Ô`-span of its columns is $`\hat{O}^n \cap g^{-1}\hat{O}^n`. -/
theorem isSaturating_iff_span_col_eq {g u : GL n 𝔸ᶠ[E]} :
    IsSaturating (integralAdeles (𝓞 E) E) g u ↔
      Submodule.span (integralAdeles (𝓞 E) E) (Set.range (u : Matrix n n 𝔸ᶠ[E]).col) =
        Submodule.span (integralAdeles (𝓞 E) E) (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ⊓
          Submodule.span (integralAdeles (𝓞 E) E)
            (Set.range ((g⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col) := by
  refine ⟨IsSaturating.span_col_eq, fun h ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := exists_isSaturating g
  obtain ⟨k, rfl⟩ := exists_eq_mul_map_of_span_col_eq (hu₀.span_col_eq.trans h.symm)
  exact hu₀.mul_map k

/-- *The index of $`\hat{O}^n \cap g^{-1}\hat{O}^n`.* For a saturating matrix {lean}`u` of
{lean}`g`, $`[\hat{O}^n : \hat{O}^n \cap g^{-1}\hat{O}^n]` is the generalised index of
{lean}`det u`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.genIndex_det_eq_relIndex_inf
    {g u : GL n 𝔸ᶠ[E]} (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    genIndex E (det u : 𝔸ᶠ[E]) = (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ⊓ Submodule.span (integralAdeles (𝓞 E) E)
        (Set.range ((g⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup.relIndex
          (Submodule.span (integralAdeles (𝓞 E) E)
            (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup := by
  rw [← h.span_col_eq, genIndex_det_eq_relIndex h.val_mem]

/-- *The index of $`\hat{O}^n \cap g^{-1}\hat{O}^n` as a preimage index.* For a saturating matrix
{lean}`u` of {lean}`g`, $`[\hat{O}^n : g^{-1}\hat{O}^n \cap \hat{O}^n]`, the relative index of the
preimage of $`\hat{O}^n` under {lean}`g`, is the generalised index of {lean}`det u`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.genIndex_det_eq_relIndex_comap
    {g u : GL n 𝔸ᶠ[E]} (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    genIndex E (det u : 𝔸ᶠ[E]) = ((piIntegralAdeles (𝓞 E) E n).comap
      (g : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) := by
  have h_one : (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup = piIntegralAdeles (𝓞 E) E n := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_span_col_one_iff, mem_piIntegralAdeles]
  have h_inv : (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range ((g⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup =
        (piIntegralAdeles (𝓞 E) E n).comap (g : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_span_col_iff_mulVec_inv_mem, inv_inv,
      mem_comap_piIntegralAdeles]
  have h_inf (p q : Submodule (integralAdeles (𝓞 E) E) (n → 𝔸ᶠ[E])) :
      (p ⊓ q).toAddSubgroup = p.toAddSubgroup ⊓ q.toAddSubgroup :=
    AddSubgroup.ext fun _ ↦ Iff.rfl
  rw [h.genIndex_det_eq_relIndex_inf, h_inf, h_one, h_inv, AddSubgroup.inf_relIndex_left]

/-! ### The multiplier -/

/-- The *multiplier* of $`g \in \operatorname{GL}_n(\mathbb{A}_f)`: the class of $`\det u` modulo
the integral units $`\hat{O}^\times`, for a saturating matrix $`u` of {lean}`g` ($`u` and $`g u`
integral, $`u^{-1} = l + m g` with $`l`, $`m` integral). It does not depend on $`u`
({forward}`Matrix.GeneralLinearGroup.IsSaturating.glMultiplier_eq`), since
$`u \hat{O}^n = \hat{O}^n \cap g^{-1}\hat{O}^n` determines $`u` up to
$`\operatorname{GL}_n(\hat{O})`. For a character $`\chi` of the finite ideles trivial on
$`\hat{O}^\times`, the multiplier $`\Delta_{\chi}(g) = \chi(\det u)` is the image of
{lean}`glMultiplier g` under the character {name}`QuotientGroup.lift` induced by $`\chi`
on the quotient ({forward}`Matrix.GeneralLinearGroup.IsSaturating.lift_glMultiplier`). -/
def glMultiplier (g : GL n 𝔸ᶠ[E]) : 𝔸ᶠ[E]ˣ ⧸ integralUnits (𝓞 E) E :=
  (det (exists_isSaturating g).choose : 𝔸ᶠ[E]ˣ)

/-- The multiplier of {lean}`g` is the class of {lean}`det u` for every saturating matrix {lean}`u`
of {lean}`g`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.glMultiplier_eq {g u : GL n 𝔸ᶠ[E]}
    (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    glMultiplier g = (det u : 𝔸ᶠ[E]ˣ ⧸ integralUnits (𝓞 E) E) := by
  obtain ⟨k, rfl⟩ := (exists_isSaturating g).choose_spec.exists_eq_mul_map h
  rw [glMultiplier, map_mul, QuotientGroup.mk_mul_of_mem _ (det_map_mem_integralUnits k)]

/-- *The multiplier of a character.* For a character {lean}`χ` of the finite ideles trivial on the
integral units, $`\Delta_{\chi}(g) = \chi(\det u)` for every saturating matrix {lean}`u` of
{lean}`g`: the value does not depend on {lean}`u`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.lift_glMultiplier {M : Type*} [Monoid M]
    {χ : 𝔸ᶠ[E]ˣ →* M} (hχ : integralUnits (𝓞 E) E ≤ χ.ker) {g u : GL n 𝔸ᶠ[E]}
    (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    QuotientGroup.lift _ χ hχ (glMultiplier g) = χ (det u) := by
  rw [h.glMultiplier_eq, QuotientGroup.lift_mk]

/-- *Bi-invariance.* $`\Delta(k g k') = \Delta(g)` for {lean}`k`,
$`k' \in \operatorname{GL}_n(\hat{O})`. -/
theorem glMultiplier_map_mul_mul_map (k k' : GL n (integralAdeles (𝓞 E) E)) (g : GL n 𝔸ᶠ[E]) :
    glMultiplier (map (integralAdeles (𝓞 E) E).val.toRingHom k * g *
      map (integralAdeles (𝓞 E) E).val.toRingHom k') = glMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [(hu.map_mul_mul_map k k').glMultiplier_eq, hu.glMultiplier_eq, map_mul, mul_comm,
    ← GeneralLinearGroup.map_inv, QuotientGroup.mk_mul_of_mem _ (det_map_mem_integralUnits k'⁻¹)]

/-- The multiplier of an integral matrix is $`1`. -/
theorem glMultiplier_eq_one_of_mem {g : GL n 𝔸ᶠ[E]}
    (hg : (g : Matrix n n 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix) : glMultiplier g = 1 := by
  rw [(isSaturating_one_of_mem hg).glMultiplier_eq, map_one, QuotientGroup.mk_one]

/-- *The multiplier of the inverse.* $`\Delta(g^{-1}) = \det g \cdot \Delta(g)`. -/
theorem glMultiplier_inv (g : GL n 𝔸ᶠ[E]) :
    glMultiplier g⁻¹ = (det g : 𝔸ᶠ[E]ˣ ⧸ integralUnits (𝓞 E) E) * glMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [hu.inv.glMultiplier_eq, hu.glMultiplier_eq, map_mul, QuotientGroup.mk_mul]

/-- *The multiplier of the transpose.* $`\Delta(g^T) = \Delta(g)`. -/
@[simp]
theorem glMultiplier_transpose (g : GL n 𝔸ᶠ[E]) :
    glMultiplier (transposeMulEquiv n g).unop = glMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  obtain ⟨u', hu'⟩ := exists_isSaturating (transposeMulEquiv n g).unop
  obtain ⟨t, ht⟩ := hu.exists_det_eq_mul_of_transpose hu'
  rw [hu'.glMultiplier_eq, hu.glMultiplier_eq, ht, QuotientGroup.mk_mul_of_mem]
  rw [← range_units_map_val_eq_integralUnits]
  exact ⟨t, rfl⟩

/-- A ring homomorphism $`\sigma : \mathbb{A}_f(E) \to \mathbb{A}_f(L)` mapping $`\hat{O}_E` into
$`\hat{O}_L` maps $`\hat{O}_E^\times` into $`\hat{O}_L^\times`. -/
theorem integralUnits_le_comap_units_map {L : Type*} [Field L] [NumberField L]
    {σ : 𝔸ᶠ[E] →+* 𝔸ᶠ[L]}
    (hσ : ∀ x ∈ integralAdeles (𝓞 E) E, σ x ∈ integralAdeles (𝓞 L) L) :
    integralUnits (𝓞 E) E ≤ (integralUnits (𝓞 L) L).comap (Units.map (σ : 𝔸ᶠ[E] →* 𝔸ᶠ[L])) := by
  rw [integralUnits_eq_units_integralAdeles, integralUnits_eq_units_integralAdeles]
  exact fun u hu ↦ ⟨hσ _ hu.1, hσ _ hu.2⟩

/-- *The multiplier along a ring homomorphism.* If a ring homomorphism
$`\sigma : \mathbb{A}_f(E) \to \mathbb{A}_f(L)` maps $`\hat{O}_E` into $`\hat{O}_L`, then
$`\Delta(\sigma g)` is the image of $`\Delta(g)` under the map
$`\mathbb{A}_f(E)^\times / \hat{O}_E^\times \to \mathbb{A}_f(L)^\times / \hat{O}_L^\times` that
{lean}`σ` induces. Conjugation on $`\mathbb{A}_f` of a CM field is the case $`L = E`. -/
theorem glMultiplier_map {L : Type*} [Field L] [NumberField L] {σ : 𝔸ᶠ[E] →+* 𝔸ᶠ[L]}
    (hσ : ∀ x ∈ integralAdeles (𝓞 E) E, σ x ∈ integralAdeles (𝓞 L) L) (g : GL n 𝔸ᶠ[E]) :
    glMultiplier (map σ g) = QuotientGroup.map _ _ (Units.map (σ : 𝔸ᶠ[E] →* 𝔸ᶠ[L]))
      (integralUnits_le_comap_units_map hσ) (glMultiplier g) := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [(hu.map σ hσ).glMultiplier_eq, hu.glMultiplier_eq, GeneralLinearGroup.map_det,
    QuotientGroup.map_mk]

/-- *The multiplier through elementary divisors.* For {lean}`k`,
$`k' \in \operatorname{GL}_n(\hat{O})` and a diagonal matrix {lean}`d`,
$`\Delta(k d k') = \prod_i \delta_i` whenever $`\delta_i \hat{O} = \hat{O} \cap d_i^{-1} \hat{O}`
for every $`i`. -/
theorem glMultiplier_map_mul_diagGL_mul_map (k k' : GL n (integralAdeles (𝓞 E) E))
    {d δ : n → 𝔸ᶠ[E]ˣ}
    (hδ : ∀ i, Submodule.span (integralAdeles (𝓞 E) E) {(δ i : 𝔸ᶠ[E])} =
      Submodule.span (integralAdeles (𝓞 E) E) {1} ⊓
        Submodule.span (integralAdeles (𝓞 E) E) {(((d i)⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E])}) :
    glMultiplier (map (integralAdeles (𝓞 E) E).val.toRingHom k * GeneralLinearGroup.diagonal d *
      map (integralAdeles (𝓞 E) E).val.toRingHom k') =
        ∏ i, (δ i : 𝔸ᶠ[E]ˣ ⧸ integralUnits (𝓞 E) E) := by
  -- `GeneralLinearGroup.diagonal δ` is saturating for `GeneralLinearGroup.diagonal d`: its columns
  -- span `Ôⁿ ∩ (GeneralLinearGroup.diagonal d)⁻¹ Ôⁿ`.
  have hsat : IsSaturating (integralAdeles (𝓞 E) E) (GeneralLinearGroup.diagonal d)
      (GeneralLinearGroup.diagonal δ) := by
    rw [isSaturating_iff_span_col_eq]
    ext x
    rw [Submodule.mem_inf, mem_span_col_one_iff, mem_span_col_iff_mulVec_inv_mem,
      mem_span_col_iff_mulVec_inv_mem, inv_inv, ← map_inv, GeneralLinearGroup.coe_diagonal_apply,
      GeneralLinearGroup.coe_diagonal_apply]
    simp only [mulVec_diagonal, ← forall_and]
    refine forall_congr' fun i ↦ ?_
    have h := SetLike.ext_iff.1 (hδ i) (x i)
    have h_one :=
      Subalgebra.mem_span_singleton_iff_inv_mul_mem (integralAdeles (𝓞 E) E) 1 (x := x i)
    rw [Units.val_one, inv_one, Units.val_one, one_mul] at h_one
    rw [Submodule.mem_inf, Subalgebra.mem_span_singleton_iff_inv_mul_mem,
      Subalgebra.mem_span_singleton_iff_inv_mul_mem, inv_inv, h_one] at h
    simpa using h
  rw [glMultiplier_map_mul_mul_map, hsat.glMultiplier_eq, ← QuotientGroup.mk_prod]
  congr 1
  ext
  simp

/-- *Multiplicativity on block-diagonal matrices.* -/
theorem glMultiplier_fromBlocksGL {m : Type*} [Fintype m] [DecidableEq m] (g₁ : GL n 𝔸ᶠ[E])
    (g₂ : GL m 𝔸ᶠ[E]) :
    glMultiplier (TauCeti.fromBlocksGL (g₁, g₂)) = glMultiplier g₁ * glMultiplier g₂ := by
  obtain ⟨u₁, hu₁⟩ := exists_isSaturating g₁
  obtain ⟨u₂, hu₂⟩ := exists_isSaturating g₂
  rw [(hu₁.fromBlocksGL hu₂).glMultiplier_eq, hu₁.glMultiplier_eq, hu₂.glMultiplier_eq,
    ← QuotientGroup.mk_mul]
  congr 1
  ext
  simp [val_det_apply, det_fromBlocks_zero₂₁]

/-- *Invariance under reindexing.* -/
@[simp]
theorem glMultiplier_reindexGL {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (g : GL n 𝔸ᶠ[E]) : glMultiplier (e.reindexGL 𝔸ᶠ[E] g) = glMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [(hu.reindexGL e).glMultiplier_eq, hu.glMultiplier_eq, Equiv.det_reindexGL]

/-- *Multiplicativity along complementary idempotents.* For an idempotent {lean}`e` of
$`\mathbb{A}_f`, the multiplier of $`a b`, where $`a` is {lean}`g₁` along {lean}`e` and $`1` along
$`1 - e` and $`b` is $`1` along {lean}`e` and {lean}`g₂` along $`1 - e`, is $`\Delta(a) \Delta(b)`.
For the idempotent {lean}`e` that is $`1` at the places of a set $`S` and $`0` elsewhere, this is
multiplicativity on products of a matrix supported at $`S` and one supported off $`S`. -/
theorem glMultiplier_cutGL_mul_cutGL_one_sub {e : 𝔸ᶠ[E]} (he : IsIdempotentElem e)
    (g₁ g₂ : GL n 𝔸ᶠ[E]) :
    glMultiplier (he.cutGL g₁ * he.one_sub.cutGL g₂) =
      glMultiplier (he.cutGL g₁) * glMultiplier (he.one_sub.cutGL g₂) := by
  obtain ⟨u₁, hu₁⟩ := exists_isSaturating g₁
  obtain ⟨u₂, hu₂⟩ := exists_isSaturating g₂
  have heS := mem_integralAdeles_of_isIdempotentElem he
  have h_one : IsSaturating (integralAdeles (𝓞 E) E) (1 : GL n 𝔸ᶠ[E]) 1 :=
    isSaturating_one_of_mem (by rw [Units.val_one]; exact one_mem _)
  have h₁ := hu₁.cutGL_mul_cutGL_one_sub he heS h_one
  have h₂ := h_one.cutGL_mul_cutGL_one_sub he heS hu₂
  simp only [map_one, mul_one, one_mul] at h₁ h₂
  rw [(hu₁.cutGL_mul_cutGL_one_sub he heS hu₂).glMultiplier_eq, h₁.glMultiplier_eq,
    h₂.glMultiplier_eq, map_mul, QuotientGroup.mk_mul]

/-- *The lattice index along complementary idempotents.* For $`a`, $`b` as in
{name}`glMultiplier_cutGL_mul_cutGL_one_sub`, $`[\hat{O}^n : \hat{O}^n \cap (ab)^{-1}\hat{O}^n]` is
the product of their indices. -/
theorem relIndex_comap_cutGL_mul_cutGL_one_sub {e : 𝔸ᶠ[E]} (he : IsIdempotentElem e)
    (g₁ g₂ : GL n 𝔸ᶠ[E]) :
    ((piIntegralAdeles (𝓞 E) E n).comap (((he.cutGL g₁ * he.one_sub.cutGL g₂ : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E])).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) =
      ((piIntegralAdeles (𝓞 E) E n).comap ((he.cutGL g₁ : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) *
      ((piIntegralAdeles (𝓞 E) E n).comap ((he.one_sub.cutGL g₂ : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) := by
  obtain ⟨u₁, hu₁⟩ := exists_isSaturating g₁
  obtain ⟨u₂, hu₂⟩ := exists_isSaturating g₂
  have heS := mem_integralAdeles_of_isIdempotentElem he
  have h_one : IsSaturating (integralAdeles (𝓞 E) E) (1 : GL n 𝔸ᶠ[E]) 1 :=
    isSaturating_one_of_mem (by rw [Units.val_one]; exact one_mem _)
  have h₁ := (hu₁.cutGL_mul_cutGL_one_sub he heS h_one).genIndex_det_eq_relIndex_comap
  have h₂ := (h_one.cutGL_mul_cutGL_one_sub he heS hu₂).genIndex_det_eq_relIndex_comap
  simp only [map_one, mul_one, one_mul] at h₁ h₂
  have h := (hu₁.cutGL_mul_cutGL_one_sub he heS hu₂).genIndex_det_eq_relIndex_comap
  rw [map_mul, Units.val_mul, map_mul, h₁, h₂] at h
  exact_mod_cast h.symm

end NumberField.FiniteAdeleRing
