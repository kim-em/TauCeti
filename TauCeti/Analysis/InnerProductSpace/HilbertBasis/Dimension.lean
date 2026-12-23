/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Prod
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Reindex
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Real.Cardinality
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert dimension and unitary classification of Hilbert spaces

In an inner product space $`E` over $`\mathbb{k}` ($`\mathbb{R}` or $`\mathbb{C}`), any orthonormal
family $`v : \iota \to E` has index cardinality at most that of any family $`w : \kappa \to E` to
which only $`0` is orthogonal ({forward}`Orthonormal.lift_mk_le_of_forall_inner_eq_zero`), in
particular of any Hilbert basis $`c : \operatorname{HilbertBasis}(\kappa, \mathbb{k}, E)`
({forward}`Orthonormal.lift_mk_le`, {forward}`Orthonormal.mk_le`), so any two Hilbert bases of $`E`
have index types of equal cardinality ({forward}`HilbertBasis.lift_mk_eq`,
{forward}`HilbertBasis.mk_eq`):

* When $`\kappa` is finite, the span of $`w` is finite-dimensional, hence closed, with trivial
  orthogonal complement, so $`E` is finite-dimensional with
  $`\operatorname{finrank}_{\mathbb{k}}(E) \le \operatorname{card}(\kappa)`, bounding
  $`\operatorname{card}(\iota)` by linear independence.
* When $`\kappa` is infinite, each $`w(j)` has countable Fourier support in $`v`
  ({name}`Orthonormal.countable_support_inner_left`), and the union of those supports over
  $`j : \kappa` covers $`\iota`
  ({forward}`Orthonormal.iUnion_support_inner_eq_univ_of_forall_inner_eq_zero`,
  {forward}`Orthonormal.iUnion_support_inner_eq_univ`) because any omitted $`v(i)` would be
  orthogonal to every $`w(j)` and hence zero. Thus
  $`\#\iota \le \#\kappa \cdot \aleph_0 = \#\kappa`.

Consequently, two spaces carrying Hilbert bases
$`b : \operatorname{HilbertBasis}(\iota, \mathbb{k}, E)` and
$`c : \operatorname{HilbertBasis}(\kappa, \mathbb{k}, F)` admit a linear isometric equivalence
between $`E` and $`F` over $`\mathbb{k}` if and only if their basis index types have the same lifted
cardinality ({forward}`HilbertBasis.nonempty_linearIsometryEquiv_iff_lift_mk_eq`): a unitary
equivalence transports $`b` to a Hilbert basis of $`F` via {name}`HilbertBasis.mapₗᵢ`, and an index
equivalence $`e : \iota \simeq \kappa` produces a basis-preserving unitary from $`E` to $`F`,
namely {name}`HilbertBasis.equiv` applied to $`b`, $`c` and $`e`.

For any complete inner product space $`E`, the cardinal $`\operatorname{hilbertDim}(\mathbb{k}, E)`
({forward}`TauCeti.hilbertDim`, in the universe of $`E`) is the common cardinality of all Hilbert
bases of $`E` (defined from the existence theorem {name}`exists_hilbertBasis` for $`\mathbb{k}` and
$`E`). Unlike the algebraic Hamel rank $`\operatorname{rank}_{\mathbb{k}}(E)` — which strictly
exceeds $`\operatorname{hilbertDim}(\mathbb{k}, E) = \aleph_0` on separable infinite-dimensional
spaces such as $`\mathcal{l}^2(\mathbb{N}, \mathbb{k})`, though always
$`\operatorname{hilbertDim}(\mathbb{k}, E) \le \operatorname{rank}_{\mathbb{k}}(E)` — the Hilbert
dimension of $`\mathcal{l}^2(\iota, \mathbb{k})` is $`\#\iota` (up to universe lift), bounds every
orthonormal family ({forward}`Orthonormal.cardinal_lift_le_hilbertDim`), is monotone along linear
isometries and complete subspaces ({forward}`LinearIsometry.lift_hilbertDim_le`,
{forward}`Submodule.hilbertDim_le`), agrees with $`\operatorname{finrank}_{\mathbb{k}}(E)` in finite
dimension, is at most {forward_lean}`ℵ₀` if and only if $`E` is separable
({forward}`TauCeti.hilbertDim_le_aleph0_iff`), equals {forward_lean}`ℵ₀` if and only if $`E` is
separable and infinite-dimensional ({forward}`TauCeti.hilbertDim_eq_aleph0_iff`), and classifies
Hilbert spaces over $`\mathbb{k}` up to linear isometric equivalence
({forward}`TauCeti.nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq`, and
{forward}`TauCeti.nonempty_linearIsometryEquiv_iff_finrank_eq` in finite dimension). In particular,
separable Hilbert spaces have Hilbert dimension $`0`, a positive natural number, or
{forward_lean}`ℵ₀`, and separable infinite-dimensional Hilbert spaces are precisely those admitting
a $`\mathbb{N}`-indexed Hilbert basis or a unitary equivalence to
$`\mathcal{l}^2(\mathbb{N}, \mathbb{k})` ({forward}`TauCeti.nonempty_hilbertBasis_nat_iff`,
{forward}`TauCeti.nonempty_linearIsometryEquiv_lp_nat_iff`): thus
$`\mathcal{l}^2(\mathbb{N}, \mathbb{k})` and $`\mathcal{l}^2(\mathbb{Z}, \mathbb{k})` are unitarily
equivalent ({forward}`TauCeti.nonempty_linearIsometryEquiv_lp_nat_int`), whereas
$`\mathcal{l}^2(\mathbb{N}, \mathbb{k})` and $`\mathcal{l}^2(\mathbb{R}, \mathbb{k})` are not
({forward}`TauCeti.isEmpty_linearIsometryEquiv_lp_nat_real`).

The cardinality bound behind basis invariance only uses that $`0` is the only vector orthogonal to
every $`c(j)`. Applied to the images $`T(b(i))` of a Hilbert basis under an operator $`T`, a
continuous $`\mathbb{k}`-linear map from $`E` to $`F`, with dense range, it shows that $`T` does not
increase the Hilbert dimension ({forward}`ContinuousLinearMap.lift_hilbertDim_le_of_denseRange`).
Hence Hilbert spaces that are isomorphic as topological vector spaces have the same Hilbert
dimension ({forward}`ContinuousLinearEquiv.lift_hilbertDim_eq`), and so are unitarily isomorphic
({forward}`TauCeti.nonempty_continuousLinearEquiv_iff_lift_hilbertDim_eq`). Finally, Hilbert bases
of a complete subspace $`K` and of $`K^\perp` together form a Hilbert basis of $`E`, so the Hilbert
dimension is additive on orthogonal decompositions
({forward}`Submodule.hilbertDim_add_hilbertDim_orthogonal`).

The density-character bound ({forward}`TauCeti.lift_hilbertDim_le_max_aleph0_of_denseRange`) extends
the monotonicity to arbitrary continuous maps with dense range, up to {forward_lean}`ℵ₀`. The file
also characterizes the index types of Hilbert bases
({forward}`TauCeti.nonempty_hilbertBasis_iff_lift_mk_eq`) and establishes cardinal addition laws for
$`L^2` products and quotients by closed submodules, and finite-codimension laws
({forward}`TauCeti.hilbertDim_prodLp`, {forward}`Submodule.hilbertDim_add_hilbertDim_quotient`,
{forward}`Submodule.hilbertDim_orthogonal_eq_of_finiteDimensional`,
{forward}`Submodule.hilbertDim_eq_of_finiteDimensional_quotient`).

## Main declarations

* {forward}`HilbertBasis.separableSpace_iff_countable`: a space with a Hilbert basis $`b` is
  separable iff its index type is countable.
* {forward}`HilbertBasis.finiteDimensional_iff_finite`, {forward}`HilbertBasis.finrank_eq_card`:
  $`E` is finite-dimensional iff the index type is finite, with
  $`\operatorname{finrank}_{\mathbb{k}}(E) = \operatorname{card}(\iota)`.
* {forward}`Orthonormal.lift_mk_le`, {forward}`HilbertBasis.lift_mk_eq`: orthonormal cardinality
  bound and basis-cardinality invariance for {name}`HilbertBasis`.
* {forward}`TauCeti.lift_hilbertDim_le_max_aleph0_of_denseRange`: density-character bound on Hilbert
  dimension for continuous maps with dense range.
* {forward}`HilbertBasis.nonempty_linearIsometryEquiv_iff_lift_mk_eq`: unitary classification in
  terms of given Hilbert bases.
* {forward}`TauCeti.hilbertDim`: the Hilbert dimension of a complete inner product space.
* {forward}`Orthonormal.cardinal_lift_le_hilbertDim`, {forward}`LinearIsometry.lift_hilbertDim_le`,
  {forward}`Submodule.hilbertDim_le`: orthonormal upper bound and monotonicity of
  {forward (full := TauCeti.hilbertDim)}`hilbertDim`.
* {forward}`TauCeti.nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq`,
  {forward}`TauCeti.nonempty_linearIsometryEquiv_iff_finrank_eq`: unitary classification of general
  and finite-dimensional Hilbert spaces.
* {forward}`TauCeti.hilbertDim_le_aleph0_iff`, {forward}`TauCeti.hilbertDim_eq_aleph0_iff`,
  {forward}`TauCeti.nonempty_hilbertBasis_nat_iff`,
  {forward}`TauCeti.nonempty_linearIsometryEquiv_lp_nat_iff`: separability, countably infinite
  Hilbert dimension, and characterization of $`\mathcal{l}^2(\mathbb{N}, \mathbb{k})` up to unitary
  equivalence.
* {forward}`TauCeti.exists_countable_linearIsometry_lp_of_separableSpace`: a separable inner product
  space embeds isometrically into $`\mathcal{l}^2(\iota, \mathbb{k})` for a countable $`\iota`.
* {forward}`Orthonormal.lift_mk_le_of_forall_inner_eq_zero`: an orthonormal family is no larger than
  any family to which only $`0` is orthogonal.
* {forward}`ContinuousLinearMap.lift_hilbertDim_le_of_denseRange`: monotonicity along operators with
  dense range.
* {forward}`ContinuousLinearEquiv.lift_hilbertDim_eq`,
  {forward}`TauCeti.nonempty_continuousLinearEquiv_iff_lift_hilbertDim_eq`: invariance and
  classification up to continuous linear equivalence.
* {forward}`Submodule.hilbertDim_add_hilbertDim_orthogonal`: additivity on orthogonal
  decompositions.
* {forward}`TauCeti.nonempty_hilbertBasis_iff_lift_mk_eq`: index types of Hilbert bases.
* {forward}`TauCeti.hilbertDim_prodLp`, {forward}`Submodule.hilbertDim_add_hilbertDim_quotient`,
  {forward}`Submodule.hilbertDim_eq_of_finiteDimensional_quotient`: cardinal addition and
  finite-codimension laws.

## References

* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Chapter I, §§4–5.
* P. R. Halmos, _A Hilbert Space Problem Book_, 2nd ed., Problem 9.
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, §II.3.
-/

public section

open scoped Cardinal InnerProductSpace lp

universe u v w

namespace HilbertBasis

section Structure

variable {ι : Type*} {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An inner product space carrying a Hilbert basis indexed by {lean}`ι` is trivial if and only if
{lean}`ι` is empty. -/
theorem subsingleton_iff_isEmpty (b : HilbertBasis ι 𝕜 E) : Subsingleton E ↔ IsEmpty ι :=
  ⟨fun _ ↦ ⟨fun i ↦ b.orthonormal.ne_zero i (Subsingleton.elim _ _)⟩,
   fun _ ↦ b.repr.toEquiv.subsingleton⟩

/-- An inner product space carrying a Hilbert basis indexed by {lean}`ι` is nontrivial if and only
if {lean}`ι` is nonempty. -/
theorem nontrivial_iff_nonempty (b : HilbertBasis ι 𝕜 E) : Nontrivial E ↔ Nonempty ι := by
  rw [← not_subsingleton_iff_nontrivial, b.subsingleton_iff_isEmpty, not_isEmpty_iff]

/-- An inner product space carrying a Hilbert basis indexed by {lean}`ι` is finite-dimensional if
and only if {lean}`ι` is finite. -/
theorem finiteDimensional_iff_finite (b : HilbertBasis ι 𝕜 E) :
    FiniteDimensional 𝕜 E ↔ Finite ι := by
  refine ⟨fun _ ↦ b.orthonormal.linearIndependent.finite, fun _ ↦ ?_⟩
  cases nonempty_fintype ι
  exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite

/-- The index type of a Hilbert basis of {lean}`E` is infinite if and only if {lean}`E` is not
finite-dimensional. -/
theorem infinite_iff_not_finiteDimensional (b : HilbertBasis ι 𝕜 E) :
    Infinite ι ↔ ¬ FiniteDimensional 𝕜 E := by
  rw [← not_finite_iff_infinite, b.finiteDimensional_iff_finite]

/-- For a finite Hilbert basis, {lean}`Module.finrank 𝕜 E` equals {lean}`Fintype.card ι`. -/
theorem finrank_eq_card [Fintype ι] (b : HilbertBasis ι 𝕜 E) :
    Module.finrank 𝕜 E = Fintype.card ι :=
  Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis

/-- For any Hilbert basis {lean}`b : HilbertBasis ι 𝕜 E`, {lean}`Module.finrank 𝕜 E` equals
{lean}`Nat.card ι` (both sides being $`0` in infinite dimension). -/
theorem finrank_eq_nat_card (b : HilbertBasis ι 𝕜 E) :
    Module.finrank 𝕜 E = Nat.card ι := by
  by_cases h : Finite ι
  · cases nonempty_fintype ι
    rw [b.finrank_eq_card, Nat.card_eq_fintype_card]
  · have : Infinite ι := not_finite_iff_infinite.1 h
    rw [Module.finrank_of_not_finite (mt b.finiteDimensional_iff_finite.1 h),
      Nat.card_eq_zero_of_infinite]

/-- The span of the basis vectors $`b(i)` with $`i \in s` has dimension {lean}`s.ncard` (both sides
being $`0` when {lean}`s` is infinite). -/
@[simp]
theorem finrank_span_image (b : HilbertBasis ι 𝕜 E) (s : Set ι) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (b '' s)) = s.ncard :=
  b.orthonormal.linearIndependent.finrank_span_image s

/-- A subspace containing the basis vectors $`b(i)` for all $`i` in an infinite set {lean}`s` is
infinite-dimensional, so its {name}`Module.finrank` is $`0`. -/
theorem finrank_eq_zero_of_image_subset (b : HilbertBasis ι 𝕜 E) {s : Set ι} (hs : s.Infinite)
    {V : Submodule 𝕜 E} (h : b '' s ⊆ V) : Module.finrank 𝕜 V = 0 := by
  have : Infinite s := hs.to_subtype
  -- The `b i` with `i ∈ s` form an infinite linearly independent family in `V`.
  have hli : LinearIndependent 𝕜 fun i : s ↦ (⟨b i, h ⟨i, i.property, rfl⟩⟩ : V) :=
    LinearIndependent.of_comp V.subtype
      (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  exact hli.finrank_eq_zero_of_infinite

/-- *Separability in terms of a Hilbert basis.* An inner product space carrying a Hilbert basis
{lean}`b : HilbertBasis ι 𝕜 E` is separable if and only if the index type {lean}`ι` is countable. -/
theorem separableSpace_iff_countable (b : HilbertBasis ι 𝕜 E) :
    TopologicalSpace.SeparableSpace E ↔ Countable ι := by
  refine ⟨fun _ ↦ b.orthonormal.countable_of_separableSpace, fun _ ↦ ?_⟩
  have : TopologicalSpace.SeparableSpace ℓ²(ι, 𝕜) := lp.separableSpace (by norm_num)
  exact b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous

/-- The index type of a Hilbert basis of a separable infinite-dimensional Hilbert space is
countably infinite, hence equivalent to $`\mathbb{N}`. -/
theorem nonempty_equiv_nat (b : HilbertBasis ι 𝕜 E) [TopologicalSpace.SeparableSpace E]
    (hE : ¬ FiniteDimensional 𝕜 E) : Nonempty (ι ≃ ℕ) := by
  have : Countable ι := b.separableSpace_iff_countable.1 ‹_›
  have : Infinite ι := b.infinite_iff_not_finiteDimensional.2 hE
  exact nonempty_equiv_of_countable

end Structure

end HilbertBasis

namespace Orthonormal

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If $`0` is the only vector orthogonal to every $`w(j)`, then every member $`v(i)` of an
orthonormal family pairs nontrivially with at least one $`w(j)`, so the supports of
$`i \mapsto \langle v(i), w(j) \rangle_{\mathbb{k}}` cover {lean}`ι`. -/
theorem iUnion_support_inner_eq_univ_of_forall_inner_eq_zero {ι : Type*} {κ : Type*}
    {v : ι → E} (hv : Orthonormal 𝕜 v) {w : κ → E}
    (hw : ∀ x, (∀ j, ⟪x, w j⟫_𝕜 = 0) → x = 0) :
    (⋃ j : κ, Function.support fun i : ι ↦ ⟪v i, w j⟫_𝕜) = Set.univ := by
  refine Set.eq_univ_of_forall fun i ↦ Set.mem_iUnion.2 ?_
  by_contra! h
  exact hv.ne_zero i (hw _ fun j ↦ Function.notMem_support.1 (h j))

/-- Every member $`v(i)` of an orthonormal family pairs nontrivially with at least one member
$`c(j)` of any Hilbert basis of {lean}`E`, so the supports of
$`i \mapsto \langle v(i), c(j) \rangle_{\mathbb{k}}` cover {lean}`ι`. -/
theorem iUnion_support_inner_eq_univ {ι : Type*} {κ : Type*} {v : ι → E}
    (hv : Orthonormal 𝕜 v) (c : HilbertBasis κ 𝕜 E) :
    (⋃ j : κ, Function.support fun i : ι ↦ ⟪v i, c j⟫_𝕜) = Set.univ :=
  hv.iUnion_support_inner_eq_univ_of_forall_inner_eq_zero
    fun _ ↦ c.eq_zero_of_forall_inner_eq_zero

/-- *Orthonormal families are no larger than total families.* If {lean}`w` is a family to which only
$`0` is orthogonal, then any orthonormal family {lean}`v` has lifted index cardinality at most that
of {lean}`w`. -/
theorem lift_mk_le_of_forall_inner_eq_zero {ι : Type u} {κ : Type v} {v : ι → E}
    (hv : Orthonormal 𝕜 v) {w : κ → E} (hw : ∀ x, (∀ j, ⟪x, w j⟫_𝕜 = 0) → x = 0) :
    Cardinal.lift.{v} #ι ≤ Cardinal.lift.{u} #κ := by
  rcases finite_or_infinite κ with _ | _
  · -- The finite-dimensional span of `w` has trivial orthogonal complement, so it is all of `E`.
    cases nonempty_fintype κ
    set W := Submodule.span 𝕜 (Set.range w)
    have hWfg : W.FG := Submodule.fg_span (Set.finite_range w)
    have : FiniteDimensional 𝕜 W := Module.Finite.iff_fg.2 hWfg
    have hW : W = ⊤ := Submodule.orthogonal_eq_bot_iff.1 <| (Submodule.eq_bot_iff _).2
      fun x hx ↦ hw x fun j ↦
        inner_eq_zero_symm.1 ((W.mem_orthogonal x).1 hx _ (Submodule.subset_span ⟨j, rfl⟩))
    have : FiniteDimensional 𝕜 E := ⟨hW ▸ hWfg⟩
    have : Finite ι := hv.linearIndependent.finite
    cases nonempty_fintype ι
    have hE : Module.finrank 𝕜 E ≤ Fintype.card κ := by
      rw [← finrank_top 𝕜 E, ← hW]
      exact finrank_range_le_card w
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast]
    exact mod_cast hv.linearIndependent.fintype_card_le_finrank.trans hE
  set s : κ → Set ι := fun j ↦ Function.support fun i : ι ↦ ⟪v i, w j⟫_𝕜
  have hκ : ℵ₀ ≤ Cardinal.lift.{u} #κ := Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_mk κ)
  calc Cardinal.lift.{v} #ι = Cardinal.lift.{v} #(⋃ j : κ, s j) := by
        rw [hv.iUnion_support_inner_eq_univ_of_forall_inner_eq_zero hw, Cardinal.mk_univ]
    _ ≤ Cardinal.lift.{u} #κ * ⨆ j : κ, Cardinal.lift.{v} #(s j) := Cardinal.mk_iUnion_le_lift s
    _ ≤ Cardinal.lift.{u} #κ * ℵ₀ := mul_le_mul_of_nonneg_left (ciSup_le fun j ↦
          Cardinal.lift_le_aleph0.2 (Cardinal.le_aleph0_iff_set_countable.2
            (hv.countable_support_inner_left (w j)))) zero_le
    _ = Cardinal.lift.{u} #κ := Cardinal.mul_eq_left hκ hκ Cardinal.aleph0_ne_zero

/-- Any orthonormal family in {lean}`E` has index cardinality at most that of any Hilbert basis of
{lean}`E` in the same universe. -/
theorem mk_le {ι κ : Type u} {v : ι → E} (hv : Orthonormal 𝕜 v) (c : HilbertBasis κ 𝕜 E) :
    #ι ≤ #κ := by
  simpa using hv.lift_mk_le_of_forall_inner_eq_zero fun _ ↦ c.eq_zero_of_forall_inner_eq_zero

/-- Any orthonormal family $`v : \iota \to E` has lifted index cardinality at most that of any
Hilbert basis {lean}`c : HilbertBasis κ 𝕜 E`. -/
theorem lift_mk_le {ι : Type u} {κ : Type v} {v : ι → E} (hv : Orthonormal 𝕜 v)
    (c : HilbertBasis κ 𝕜 E) :
    Cardinal.lift.{v} #ι ≤ Cardinal.lift.{u} #κ :=
  hv.lift_mk_le_of_forall_inner_eq_zero fun _ ↦ c.eq_zero_of_forall_inner_eq_zero

end Orthonormal

namespace HilbertBasis

section Cardinality

variable {𝕜 : Type*} {E : Type*} {F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- *Invariance of Hilbert basis cardinality (same universe).* Any two Hilbert bases of {lean}`E`
indexed by types in the same universe have equal index cardinalities. -/
theorem mk_eq {ι κ : Type u} (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 E) :
    #ι = #κ :=
  le_antisymm (b.orthonormal.mk_le c) (c.orthonormal.mk_le b)

/-- *Invariance of Hilbert basis cardinality.* Any two Hilbert bases {lean}`b : HilbertBasis ι 𝕜 E`
and {lean}`c : HilbertBasis κ 𝕜 E` of the same inner product space have index types of equal lifted
cardinality. -/
theorem lift_mk_eq {ι : Type u} {κ : Type v} (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 E) :
    Cardinal.lift.{v} #ι = Cardinal.lift.{u} #κ :=
  le_antisymm (b.orthonormal.lift_mk_le c) (c.orthonormal.lift_mk_le b)

/-- Any two Hilbert bases of the same space have equivalent index types. -/
theorem nonempty_equiv {ι : Type u} {κ : Type v} (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 E) : Nonempty (ι ≃ κ) :=
  Cardinal.lift_mk_eq'.1 (b.lift_mk_eq c)

/-- *Unitary classification of Hilbert spaces via Hilbert bases.* Two spaces carrying Hilbert bases
{lean}`b : HilbertBasis ι 𝕜 E` and {lean}`c : HilbertBasis κ 𝕜 F` are linearly isometric if and only
if their basis index types have the same lifted cardinality. -/
theorem nonempty_linearIsometryEquiv_iff_lift_mk_eq {ι : Type u} {κ : Type v}
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    Nonempty (E ≃ₗᵢ[𝕜] F) ↔ Cardinal.lift.{v} #ι = Cardinal.lift.{u} #κ :=
  ⟨fun ⟨U⟩ ↦ (b.mapₗᵢ U).lift_mk_eq c,
   fun h ↦ let ⟨e⟩ := Cardinal.lift_mk_eq'.1 h; ⟨b.equiv c e⟩⟩

/-- Same-universe form of {name}`HilbertBasis.nonempty_linearIsometryEquiv_iff_lift_mk_eq`. -/
theorem nonempty_linearIsometryEquiv_iff_mk_eq {ι κ : Type u}
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    Nonempty (E ≃ₗᵢ[𝕜] F) ↔ #ι = #κ := by
  simpa using b.nonempty_linearIsometryEquiv_iff_lift_mk_eq c

/-- Two spaces carrying Hilbert bases {lean}`b` and {lean}`c` are linearly isometric if and only if
the index types of {lean}`b` and {lean}`c` are equivalent. -/
theorem nonempty_linearIsometryEquiv_iff_nonempty_equiv {ι : Type u} {κ : Type v}
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    Nonempty (E ≃ₗᵢ[𝕜] F) ↔ Nonempty (ι ≃ κ) := by
  rw [b.nonempty_linearIsometryEquiv_iff_lift_mk_eq c, Cardinal.lift_mk_eq']

end Cardinality

end HilbertBasis

namespace TauCeti

/-- The *Hilbert dimension* (or orthogonal dimension) of a complete inner product space {lean}`E`
over {lean}`𝕜`: the cardinality of any Hilbert basis of {lean}`E`. Unlike the algebraic Hamel rank
{lean}`Module.rank 𝕜 E`, {lean}`hilbertDim 𝕜 E` is {lean}`ℵ₀` on
$`\mathcal{l}^2(\mathbb{N}, \mathbb{k})` and classifies Hilbert spaces up to linear isometric
equivalence ({forward}`TauCeti.nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq`). -/
noncomputable def hilbertDim (𝕜 : Type*) (E : Type u) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] : Cardinal.{u} :=
  #(exists_hilbertBasis 𝕜 E).choose

end TauCeti

namespace HilbertBasis

/-- Every Hilbert basis {lean}`b : HilbertBasis ι 𝕜 E` has lifted index cardinality equal to
{lean}`TauCeti.hilbertDim 𝕜 E`. -/
theorem lift_hilbertDim_eq {𝕜 : Type*} {E : Type u} {ι : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (b : HilbertBasis ι 𝕜 E) :
    Cardinal.lift.{v} (TauCeti.hilbertDim 𝕜 E) = Cardinal.lift.{u} #ι := by
  rw [TauCeti.hilbertDim]
  exact (exists_hilbertBasis 𝕜 E).choose_spec.choose.lift_mk_eq b

/-- Same-universe form of {name}`HilbertBasis.lift_hilbertDim_eq`. -/
theorem hilbertDim_eq {𝕜 : Type*} {E ι : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (b : HilbertBasis ι 𝕜 E) :
    TauCeti.hilbertDim 𝕜 E = #ι := by
  simpa using b.lift_hilbertDim_eq

end HilbertBasis

namespace Orthonormal

/-- Every orthonormal family in a Hilbert space {lean}`E` has lifted index cardinality at most
{lean}`TauCeti.hilbertDim 𝕜 E`. -/
theorem cardinal_lift_le_hilbertDim {𝕜 : Type*} {E : Type u} {ι : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {v : ι → E} (hv : Orthonormal 𝕜 v) :
    Cardinal.lift.{u} #ι ≤ Cardinal.lift.{v} (TauCeti.hilbertDim 𝕜 E) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  simpa only [← b.hilbertDim_eq] using hv.lift_mk_le b

/-- Same-universe form of {name}`Orthonormal.cardinal_lift_le_hilbertDim`. -/
theorem cardinal_le_hilbertDim {𝕜 : Type*} {E ι : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {v : ι → E} (hv : Orthonormal 𝕜 v) :
    #ι ≤ TauCeti.hilbertDim 𝕜 E := by
  simpa using hv.cardinal_lift_le_hilbertDim

end Orthonormal

namespace LinearIsometry

/-- A linear isometry between Hilbert spaces does not increase the lifted Hilbert dimension. -/
theorem lift_hilbertDim_le {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (f : E →ₗᵢ[𝕜] F) :
    Cardinal.lift.{v} (TauCeti.hilbertDim 𝕜 E) ≤ Cardinal.lift.{u} (TauCeti.hilbertDim 𝕜 F) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [b.hilbertDim_eq]
  exact (b.orthonormal.comp_linearIsometry f).cardinal_lift_le_hilbertDim

/-- Same-universe form of {name}`LinearIsometry.lift_hilbertDim_le`. -/
theorem hilbertDim_le {𝕜 : Type*} {E F : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (f : E →ₗᵢ[𝕜] F) :
    TauCeti.hilbertDim 𝕜 E ≤ TauCeti.hilbertDim 𝕜 F := by
  simpa using f.lift_hilbertDim_le

end LinearIsometry

namespace Submodule

/-- A complete subspace of a Hilbert space has Hilbert dimension at most that of the ambient
space. -/
theorem hilbertDim_le {𝕜 : Type*} {E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (K : Submodule 𝕜 E) [CompleteSpace K] :
    TauCeti.hilbertDim 𝕜 K ≤ TauCeti.hilbertDim 𝕜 E :=
  K.subtypeₗᵢ.hilbertDim_le

end Submodule

namespace ContinuousLinearMap

/-- *Operators with dense range do not increase Hilbert dimension.* If {lean}`T : E →L[𝕜] F` has
dense range, then the lifted Hilbert dimension of {lean}`F` is at most that of {lean}`E`. -/
theorem lift_hilbertDim_le_of_denseRange {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : DenseRange T) :
    Cardinal.lift.{u} (TauCeti.hilbertDim 𝕜 F) ≤ Cardinal.lift.{v} (TauCeti.hilbertDim 𝕜 E) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨w', c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [b.hilbertDim_eq, c.hilbertDim_eq]
  refine c.orthonormal.lift_mk_le_of_forall_inner_eq_zero (w := fun i ↦ T (b i)) fun x hx ↦ ?_
  have h : (innerSL 𝕜 x).comp T = 0 := b.ext_continuousLinearMap fun i ↦ by
    simpa [innerSL_apply_apply] using hx i
  exact hT.eq_zero_of_inner_left 𝕜 fun y ↦ by
    simpa [innerSL_apply_apply] using DFunLike.congr_fun h y

end ContinuousLinearMap

namespace ContinuousLinearEquiv

/-- *Invariance of Hilbert dimension.* Hilbert spaces that are isomorphic as topological vector
spaces have equal lifted Hilbert dimensions. -/
theorem lift_hilbertDim_eq {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (e : E ≃L[𝕜] F) :
    Cardinal.lift.{v} (TauCeti.hilbertDim 𝕜 E) = Cardinal.lift.{u} (TauCeti.hilbertDim 𝕜 F) :=
  le_antisymm
    (ContinuousLinearMap.lift_hilbertDim_le_of_denseRange (T := (e.symm : F →L[𝕜] E))
      e.symm.surjective.denseRange)
    (ContinuousLinearMap.lift_hilbertDim_le_of_denseRange (T := (e : E →L[𝕜] F))
      e.surjective.denseRange)

/-- Hilbert spaces in the same universe that are isomorphic as topological vector spaces have equal
Hilbert dimensions. -/
theorem hilbertDim_eq {𝕜 : Type*} {E F : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (e : E ≃L[𝕜] F) :
    TauCeti.hilbertDim 𝕜 E = TauCeti.hilbertDim 𝕜 F := by
  simpa using e.lift_hilbertDim_eq

end ContinuousLinearEquiv

namespace TauCeti

section Classification

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A Hilbert space {lean}`E` admits a Hilbert basis indexed by {lean}`ι` if and only if {lean}`#ι`
equals {lean}`hilbertDim 𝕜 E` (up to universe lift). -/
theorem nonempty_hilbertBasis_iff_lift_mk_eq {E : Type u} {ι : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    Nonempty (HilbertBasis ι 𝕜 E) ↔ Cardinal.lift.{u} #ι = Cardinal.lift.{v} (hilbertDim 𝕜 E) := by
  refine ⟨fun ⟨b⟩ ↦ b.lift_hilbertDim_eq.symm, fun h ↦ ?_⟩
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [b.hilbertDim_eq] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.1 h
  exact ⟨b.reindex e.symm⟩

/-- Same-universe specialization of {name}`TauCeti.nonempty_hilbertBasis_iff_lift_mk_eq`. -/
theorem nonempty_hilbertBasis_iff_mk_eq {E ι : Type u}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    Nonempty (HilbertBasis ι 𝕜 E) ↔ #ι = hilbertDim 𝕜 E := by
  simpa using nonempty_hilbertBasis_iff_lift_mk_eq (𝕜 := 𝕜) (E := E) (ι := ι)

/-- *Unitary classification of Hilbert spaces.* Two Hilbert spaces {lean}`E` and {lean}`F` over
{lean}`𝕜` admit a linear isometric equivalence if and only if their lifted Hilbert dimensions are
equal. -/
theorem nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] :
    Nonempty (E ≃ₗᵢ[𝕜] F) ↔
      Cardinal.lift.{v} (hilbertDim 𝕜 E) = Cardinal.lift.{u} (hilbertDim 𝕜 F) := by
  obtain ⟨_, bE, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨_, bF, -⟩ := exists_hilbertBasis 𝕜 F
  rw [bE.hilbertDim_eq, bF.hilbertDim_eq]
  exact bE.nonempty_linearIsometryEquiv_iff_lift_mk_eq bF

/-- Two Hilbert spaces in the same universe are linearly isometric if and only if they have the
same Hilbert dimension. -/
theorem nonempty_linearIsometryEquiv_iff_hilbertDim_eq {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] :
    Nonempty (E ≃ₗᵢ[𝕜] F) ↔ hilbertDim 𝕜 E = hilbertDim 𝕜 F := by
  simpa using nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq (𝕜 := 𝕜) (E := E) (F := F)

/-- Two Hilbert spaces with distinct lifted Hilbert dimensions admit no linear isometric
equivalence. -/
theorem isEmpty_linearIsometryEquiv_of_lift_hilbertDim_ne {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (h : Cardinal.lift.{v} (hilbertDim 𝕜 E) ≠ Cardinal.lift.{u} (hilbertDim 𝕜 F)) :
    IsEmpty (E ≃ₗᵢ[𝕜] F) :=
  ⟨fun e ↦ h e.toContinuousLinearEquiv.lift_hilbertDim_eq⟩

/-- Two Hilbert spaces in the same universe with distinct Hilbert dimensions admit no linear
isometric equivalence. -/
theorem isEmpty_linearIsometryEquiv_of_hilbertDim_ne {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (h : hilbertDim 𝕜 E ≠ hilbertDim 𝕜 F) :
    IsEmpty (E ≃ₗᵢ[𝕜] F) :=
  ⟨fun e ↦ h e.toContinuousLinearEquiv.hilbertDim_eq⟩

/-- The Hilbert dimension of $`\mathcal{l}^2(\iota, \mathbb{k})` is the lifted cardinality of
{lean}`ι`. -/
@[simp]
theorem hilbertDim_lp (𝕜 : Type w) (ι : Type v) [RCLike 𝕜] :
    hilbertDim 𝕜 ℓ²(ι, 𝕜) = Cardinal.lift.{w} #ι := by
  have h := (default : HilbertBasis ι 𝕜 ℓ²(ι, 𝕜)).lift_hilbertDim_eq
  rw [Cardinal.lift_id'.{v, w}, Cardinal.lift_umax.{v, w}] at h
  exact h

/-- When {lean}`ι` and {lean}`𝕜` lie in the same universe, {lean}`hilbertDim 𝕜 ℓ²(ι, 𝕜) = #ι`. -/
theorem hilbertDim_lp' (𝕜 ι : Type u) [RCLike 𝕜] :
    hilbertDim 𝕜 ℓ²(ι, 𝕜) = #ι := by
  simp

/-- The Hilbert dimension of {lean}`EuclideanSpace 𝕜 ι` is {lean}`Fintype.card ι`. -/
@[simp]
theorem hilbertDim_euclideanSpace (𝕜 : Type w) (ι : Type v) [RCLike 𝕜] [Fintype ι] :
    hilbertDim 𝕜 (EuclideanSpace 𝕜 ι) = Fintype.card ι := by
  simpa using (EuclideanSpace.basisFun ι 𝕜).toHilbertBasis.lift_hilbertDim_eq

end Classification

section Properties

variable {𝕜 : Type*} {E : Type u} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- A trivial Hilbert space has Hilbert dimension $`0`. -/
@[simp]
theorem hilbertDim_of_subsingleton [Subsingleton E] : hilbertDim 𝕜 E = 0 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  have : IsEmpty w := b.subsingleton_iff_isEmpty.1 ‹_›
  rw [b.hilbertDim_eq, Cardinal.mk_eq_zero]

/-- The Hilbert dimension of {lean}`E` vanishes if and only if {lean}`E` is trivial. -/
theorem hilbertDim_eq_zero_iff : hilbertDim 𝕜 E = 0 ↔ Subsingleton E := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [b.hilbertDim_eq, Cardinal.mk_eq_zero_iff, b.subsingleton_iff_isEmpty]

/-- The Hilbert dimension of {lean}`E` is positive if and only if {lean}`E` is nontrivial. -/
theorem hilbertDim_pos_iff : 0 < hilbertDim 𝕜 E ↔ Nontrivial E := by
  rw [pos_iff_ne_zero, ne_eq, hilbertDim_eq_zero_iff, not_subsingleton_iff_nontrivial]

/-- In finite dimension, {lean}`hilbertDim 𝕜 E` agrees with {lean}`Module.finrank 𝕜 E`. -/
theorem hilbertDim_eq_finrank [FiniteDimensional 𝕜 E] :
    hilbertDim 𝕜 E = Module.finrank 𝕜 E := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  have : Finite w := b.finiteDimensional_iff_finite.1 ‹_›
  cases nonempty_fintype w
  rw [b.hilbertDim_eq, b.finrank_eq_card, Cardinal.mk_fintype]

/-- Every Hilbert basis is linearly independent, so the Hilbert dimension never exceeds the
algebraic Hamel rank {lean}`Module.rank 𝕜 E`. -/
theorem hilbertDim_le_rank : hilbertDim 𝕜 E ≤ Module.rank 𝕜 E := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [b.hilbertDim_eq]
  exact b.orthonormal.linearIndependent.cardinal_le_rank

/-- In finite dimension, the Hilbert dimension agrees with the algebraic rank
{lean}`Module.rank 𝕜 E`. -/
theorem hilbertDim_eq_rank_of_finiteDimensional [FiniteDimensional 𝕜 E] :
    hilbertDim 𝕜 E = Module.rank 𝕜 E := by
  rw [hilbertDim_eq_finrank, Module.finrank_eq_rank]

/-- Viewing a scalar field {lean}`𝕜` ($`\mathbb{R}` or $`\mathbb{C}`) as a one-dimensional Hilbert
space over itself gives {lean}`hilbertDim 𝕜 𝕜 = 1`. -/
@[simp]
theorem hilbertDim_self (𝕜 : Type u) [RCLike 𝕜] : hilbertDim 𝕜 𝕜 = 1 := by
  rw [hilbertDim_eq_finrank, Module.finrank_self, Nat.cast_one]

/-- A Hilbert space is finite-dimensional if and only if its Hilbert dimension is strictly less
than {lean}`ℵ₀`. -/
theorem hilbertDim_lt_aleph0_iff : hilbertDim 𝕜 E < ℵ₀ ↔ FiniteDimensional 𝕜 E := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [b.hilbertDim_eq, Cardinal.mk_lt_aleph0_iff, b.finiteDimensional_iff_finite]

/-- A Hilbert space is infinite-dimensional if and only if its Hilbert dimension is at least
{lean}`ℵ₀`.
-/
theorem aleph0_le_hilbertDim_iff : ℵ₀ ≤ hilbertDim 𝕜 E ↔ ¬ FiniteDimensional 𝕜 E := by
  rw [← not_lt, hilbertDim_lt_aleph0_iff]

/-- *Hilbert-dimension characterization of separability.* A Hilbert space {lean}`E` is separable if
and only if {lean}`hilbertDim 𝕜 E ≤ ℵ₀`. -/
theorem hilbertDim_le_aleph0_iff :
    hilbertDim 𝕜 E ≤ ℵ₀ ↔ TopologicalSpace.SeparableSpace E := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [b.hilbertDim_eq, Cardinal.mk_le_aleph0_iff, b.separableSpace_iff_countable]

/-- A Hilbert space has Hilbert dimension {lean}`ℵ₀` if and only if it is separable and
infinite-dimensional. -/
theorem hilbertDim_eq_aleph0_iff :
    hilbertDim 𝕜 E = ℵ₀ ↔ TopologicalSpace.SeparableSpace E ∧ ¬ FiniteDimensional 𝕜 E := by
  rw [le_antisymm_iff, hilbertDim_le_aleph0_iff, aleph0_le_hilbertDim_iff]

/-- *Classification of separable Hilbert spaces by Hilbert dimension.* Every separable Hilbert
space has Hilbert dimension $`0` (the trivial space), a positive natural number $`n` (finite
dimension $`n`), or {lean}`ℵ₀` (separable infinite-dimensional). -/
theorem hilbertDim_eq_zero_or_pos_natCast_or_aleph0 [TopologicalSpace.SeparableSpace E] :
    hilbertDim 𝕜 E = 0 ∨ (∃ n : ℕ, 0 < n ∧ hilbertDim 𝕜 E = n) ∨ hilbertDim 𝕜 E = ℵ₀ := by
  by_cases hfin : FiniteDimensional 𝕜 E
  · by_cases hsub : Subsingleton E
    · exact Or.inl hilbertDim_of_subsingleton
    · have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
      exact Or.inr (Or.inl ⟨Module.finrank 𝕜 E, Module.finrank_pos, hilbertDim_eq_finrank⟩)
  · exact Or.inr (Or.inr (hilbertDim_eq_aleph0_iff.2 ⟨‹_›, hfin⟩))

end Properties

/-- If $`f : E \to F` is continuous with dense range, then
$`\operatorname{hilbertDim}(\mathbb{k}, F) \le \max(\operatorname{hilbertDim}(\mathbb{k}, E), \aleph_0)`
(up to universe lift). -/
theorem lift_hilbertDim_le_max_aleph0_of_denseRange {𝕜 : Type*} {E : Type u} {F : Type v}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {f : E → F} (hf : Continuous f) (hd : DenseRange f) :
    Cardinal.lift.{u} (hilbertDim 𝕜 F) ≤ max (Cardinal.lift.{v} (hilbertDim 𝕜 E)) ℵ₀ := by
  obtain ⟨_, bE, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨_, bF, -⟩ := exists_hilbertBasis 𝕜 F
  rw [bE.hilbertDim_eq, bF.hilbertDim_eq]
  exact bF.orthonormal.lift_mk_le_max_aleph0_of_denseRange
    (Submodule.dense_iff_topologicalClosure_eq_top.2 bE.dense_span) hf hd

end TauCeti

namespace Submodule

/-- A complete subspace of an inner product space has Hilbert dimension $`0` if and only if it is
{lean}`(⊥ : Submodule 𝕜 E)`. -/
@[simp]
theorem hilbertDim_eq_zero {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {K : Submodule 𝕜 E} [CompleteSpace K] :
    TauCeti.hilbertDim 𝕜 K = 0 ↔ K = ⊥ := by
  rw [TauCeti.hilbertDim_eq_zero_iff, Submodule.subsingleton_iff_eq_bot]

end Submodule

namespace TauCeti

section Separable

/-- Two finite-dimensional inner product spaces over {lean}`𝕜` admit a linear isometric equivalence
if and only if they have the same {name}`Module.finrank`. -/
theorem nonempty_linearIsometryEquiv_iff_finrank_eq {𝕜 : Type*} {E : Type u} {F : Type v}
    [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] :
    Nonempty (E ≃ₗᵢ[𝕜] F) ↔ Module.finrank 𝕜 E = Module.finrank 𝕜 F :=
  ⟨fun ⟨e⟩ ↦ e.toLinearEquiv.finrank_eq,
   fun h ↦ ⟨(stdOrthonormalBasis 𝕜 E).equiv (stdOrthonormalBasis 𝕜 F) (finCongr h)⟩⟩

/-- Two finite-dimensional inner product spaces over {lean}`𝕜` admit no linear isometric equivalence
if and only if their {name}`Module.finrank`s differ. -/
theorem isEmpty_linearIsometryEquiv_iff_finrank_ne {𝕜 : Type*} {E : Type u} {F : Type v}
    [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] :
    IsEmpty (E ≃ₗᵢ[𝕜] F) ↔ Module.finrank 𝕜 E ≠ Module.finrank 𝕜 F := by
  rw [← not_nonempty_iff, nonempty_linearIsometryEquiv_iff_finrank_eq]

example (𝕜 : Type u) (ι : Type v) [RCLike 𝕜] [Fintype ι] (hι : Fintype.card ι ≠ 1) :
    IsEmpty (𝕜 ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) :=
  isEmpty_linearIsometryEquiv_iff_finrank_ne.2 (by simpa using hι.symm)

/-- A Hilbert space admits a Hilbert basis indexed by $`\mathbb{N}` if and only if it is separable
and infinite-dimensional. -/
theorem nonempty_hilbertBasis_nat_iff {𝕜 : Type*} {E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    Nonempty (HilbertBasis ℕ 𝕜 E) ↔
      TopologicalSpace.SeparableSpace E ∧ ¬ FiniteDimensional 𝕜 E := by
  rw [nonempty_hilbertBasis_iff_lift_mk_eq, Cardinal.mk_nat, eq_comm]
  simp [hilbertDim_eq_aleph0_iff]

/-- *Classification of separable infinite-dimensional Hilbert spaces.* A Hilbert space {lean}`E`
over {lean}`𝕜` is linearly isometric to $`\mathcal{l}^2(\mathbb{N}, \mathbb{k})` if and only if
{lean}`E` is separable and infinite-dimensional. -/
theorem nonempty_linearIsometryEquiv_lp_nat_iff {𝕜 : Type w} {E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    Nonempty (E ≃ₗᵢ[𝕜] ℓ²(ℕ, 𝕜)) ↔
      TopologicalSpace.SeparableSpace E ∧ ¬ FiniteDimensional 𝕜 E := by
  rw [nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq, hilbertDim_lp, Cardinal.mk_nat]
  simp [Cardinal.lift_eq_aleph0, hilbertDim_eq_aleph0_iff]

/-- Any two separable infinite-dimensional Hilbert spaces over the same scalar field {lean}`𝕜` are
linearly isometric. -/
theorem nonempty_linearIsometryEquiv_of_separableSpace_of_not_finiteDimensional
    {𝕜 : Type*} {E : Type*} {F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F]
    (hE : ¬ FiniteDimensional 𝕜 E) (hF : ¬ FiniteDimensional 𝕜 F) :
    Nonempty (E ≃ₗᵢ[𝕜] F) := by
  obtain ⟨eE⟩ := nonempty_linearIsometryEquiv_lp_nat_iff.2 ⟨inferInstance, hE⟩
  obtain ⟨eF⟩ := nonempty_linearIsometryEquiv_lp_nat_iff.2 ⟨inferInstance, hF⟩
  exact ⟨eE.trans eF.symm⟩

/-- Every separable inner product space {lean}`E` over {lean}`𝕜`, complete or not, embeds linearly
and isometrically into $`\mathcal{l}^2(\iota, \mathbb{k})` for some countable index type $`\iota`,
namely the index type of a Hilbert basis of the completion of {lean}`E`. -/
theorem exists_countable_linearIsometry_lp_of_separableSpace (𝕜 : Type*) (E : Type u) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [TopologicalSpace.SeparableSpace E] :
    ∃ (ι : Type u) (_ : Countable ι), Nonempty (E →ₗᵢ[𝕜] ℓ²(ι, 𝕜)) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion E)
  exact ⟨w, b.orthonormal.countable_of_separableSpace,
    ⟨b.repr.toLinearIsometry.comp UniformSpace.Completion.toComplₗᵢ⟩⟩

/-- $`\mathcal{l}^2(\mathbb{N}, \mathbb{k})` and $`\mathcal{l}^2(\mathbb{Z}, \mathbb{k})` both have
Hilbert dimension {lean}`ℵ₀` and are linearly isometrically equivalent. -/
theorem nonempty_linearIsometryEquiv_lp_nat_int (𝕜 : Type*) [RCLike 𝕜] :
    Nonempty (ℓ²(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ²(ℤ, 𝕜)) := by
  rw [nonempty_linearIsometryEquiv_iff_hilbertDim_eq]
  simp

/-- $`\mathcal{l}^2(\mathbb{N}, \mathbb{k})` (Hilbert dimension {lean}`ℵ₀`) and
$`\mathcal{l}^2(\mathbb{R}, \mathbb{k})` (Hilbert dimension $`\mathfrak{c}`) admit no linear
isometric equivalence. -/
theorem isEmpty_linearIsometryEquiv_lp_nat_real (𝕜 : Type*) [RCLike 𝕜] :
    IsEmpty (ℓ²(ℕ, 𝕜) ≃ₗᵢ[𝕜] ℓ²(ℝ, 𝕜)) := by
  refine isEmpty_linearIsometryEquiv_of_hilbertDim_ne ?_
  simp [Cardinal.mk_real, Cardinal.aleph0_lt_continuum.ne]

end Separable

/-- The Hilbert dimension of the $`L^2` product {lean}`WithLp 2 (E × F)` is the sum of the lifted
Hilbert dimensions of {lean}`E` and {lean}`F`. -/
@[simp]
theorem hilbertDim_prodLp {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] :
    hilbertDim 𝕜 (WithLp 2 (E × F)) =
      Cardinal.lift.{v} (hilbertDim 𝕜 E) + Cardinal.lift.{u} (hilbertDim 𝕜 F) := by
  obtain ⟨_, bE, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨_, bF, -⟩ := exists_hilbertBasis 𝕜 F
  rw [(bE.prodLp bF).hilbertDim_eq, Cardinal.mk_sum, bE.hilbertDim_eq, bF.hilbertDim_eq]

end TauCeti

namespace TauCeti

/-- Two Hilbert spaces over {lean}`𝕜` are isomorphic as topological vector spaces if and only if
their lifted Hilbert dimensions are equal. By
{name}`TauCeti.nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq`, this happens exactly when they
are unitarily equivalent. -/
theorem nonempty_continuousLinearEquiv_iff_lift_hilbertDim_eq {𝕜 : Type*} {E : Type u}
    {F : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] :
    Nonempty (E ≃L[𝕜] F) ↔
      Cardinal.lift.{v} (hilbertDim 𝕜 E) = Cardinal.lift.{u} (hilbertDim 𝕜 F) :=
  ⟨fun ⟨e⟩ ↦ e.lift_hilbertDim_eq, fun h ↦
    let ⟨e⟩ := nonempty_linearIsometryEquiv_iff_lift_hilbertDim_eq.2 h
    ⟨e.toContinuousLinearEquiv⟩⟩

end TauCeti

namespace Submodule

/-- *Hilbert dimension of an orthogonal decomposition.* For a complete subspace {lean}`K` of a
Hilbert space {lean}`E`, the Hilbert dimensions of {lean}`K` and {lean}`Kᗮ` add up to that of
{lean}`E`. -/
theorem hilbertDim_add_hilbertDim_orthogonal {𝕜 : Type*} {E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (K : Submodule 𝕜 E) [CompleteSpace K] :
    TauCeti.hilbertDim 𝕜 K + TauCeti.hilbertDim 𝕜 Kᗮ = TauCeti.hilbertDim 𝕜 E := by
  obtain ⟨w₁, b₁, -⟩ := exists_hilbertBasis 𝕜 K
  obtain ⟨w₂, b₂, -⟩ := exists_hilbertBasis 𝕜 Kᗮ
  let v : w₁ ⊕ w₂ → E := Sum.elim (fun i ↦ (b₁ i : E)) fun j ↦ (b₂ j : E)
  have hv : Orthonormal 𝕜 v := by
    classical
    have h₁ := orthonormal_iff_ite.1 b₁.orthonormal
    have h₂ := orthonormal_iff_ite.1 b₂.orthonormal
    refine orthonormal_iff_ite.2 ?_
    rintro (i | i) (j | j)
    · simpa [v, Submodule.coe_inner] using h₁ i j
    · simpa [v] using K.inner_right_of_mem_orthogonal (b₁ i).property (b₂ j).property
    · simpa [v] using K.inner_left_of_mem_orthogonal (b₁ j).property (b₂ i).property
    · simpa [v, Submodule.coe_inner] using h₂ i j
  have hsp : (span 𝕜 (Set.range v))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    have h : ∀ i, ⟪x, v i⟫_𝕜 = 0 := fun i ↦
      inner_eq_zero_symm.1 ((Submodule.mem_orthogonal _ x).1 hx _ (subset_span ⟨i, rfl⟩))
    have hxK : x ∈ Kᗮ := (K.mem_orthogonal' x).2 fun u hu ↦
      b₁.inner_eq_zero_of_forall_inner_eq_zero (fun i ↦ h (.inl i)) hu
    have hxK' : x ∈ K := by
      rw [← K.orthogonal_orthogonal]
      exact (Kᗮ.mem_orthogonal' x).2 fun u hu ↦
        b₂.inner_eq_zero_of_forall_inner_eq_zero (fun j ↦ h (.inr j)) hu
    exact inner_self_eq_zero.1 (K.inner_right_of_mem_orthogonal hxK' hxK)
  rw [b₁.hilbertDim_eq, b₂.hilbertDim_eq, (HilbertBasis.mkOfOrthogonalEqBot hv hsp).hilbertDim_eq,
    Cardinal.add_def]

section DirectSums

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The quotient $`E / K` by a closed submodule {lean}`K` of a Hilbert space {lean}`E` has the same
Hilbert dimension as {lean}`Kᗮ`. -/
@[simp]
theorem hilbertDim_quotient_eq_orthogonal {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (K : Submodule 𝕜 E) [IsClosed (K : Set E)] :
    TauCeti.hilbertDim 𝕜 (E ⧸ K) = TauCeti.hilbertDim 𝕜 Kᗮ :=
  K.quotientEquivOrthogonal.toContinuousLinearEquiv.hilbertDim_eq

/-- For a closed submodule {lean}`K` of a Hilbert space {lean}`E`, the Hilbert dimensions of
{lean}`K` and $`E / K` sum to the Hilbert dimension of {lean}`E`. -/
theorem hilbertDim_add_hilbertDim_quotient {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (K : Submodule 𝕜 E) [IsClosed (K : Set E)] :
    TauCeti.hilbertDim 𝕜 K + TauCeti.hilbertDim 𝕜 (E ⧸ K) = TauCeti.hilbertDim 𝕜 E := by
  rw [K.hilbertDim_quotient_eq_orthogonal, K.hilbertDim_add_hilbertDim_orthogonal]

/-- Taking the orthogonal complement of a finite-dimensional subspace in an infinite-dimensional
Hilbert space does not change the Hilbert dimension. -/
theorem hilbertDim_orthogonal_eq_of_finiteDimensional {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (K : Submodule 𝕜 E) [FiniteDimensional 𝕜 K] (hE : ¬ FiniteDimensional 𝕜 E) :
    TauCeti.hilbertDim 𝕜 Kᗮ = TauCeti.hilbertDim 𝕜 E := by
  have hK : TauCeti.hilbertDim 𝕜 K < ℵ₀ := TauCeti.hilbertDim_lt_aleph0_iff.2 inferInstance
  have hsum : TauCeti.hilbertDim 𝕜 K + TauCeti.hilbertDim 𝕜 Kᗮ = TauCeti.hilbertDim 𝕜 E :=
    K.hilbertDim_add_hilbertDim_orthogonal
  have hinf : ℵ₀ ≤ TauCeti.hilbertDim 𝕜 E := TauCeti.aleph0_le_hilbertDim_iff.2 hE
  exact Cardinal.eq_of_add_eq_of_aleph0_le hsum (hK.trans_le hinf) hinf

/-- A complete subspace of finite codimension (meaning finite-dimensional orthogonal complement) in
an infinite-dimensional Hilbert space has the same Hilbert dimension as the ambient space. -/
theorem hilbertDim_eq_of_finiteDimensional_orthogonal {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (K : Submodule 𝕜 E) [CompleteSpace K] [FiniteDimensional 𝕜 Kᗮ]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    TauCeti.hilbertDim 𝕜 K = TauCeti.hilbertDim 𝕜 E := by
  rw [← (LinearIsometryEquiv.ofEq _ _ K.orthogonal_orthogonal).toContinuousLinearEquiv
    |>.hilbertDim_eq]
  exact Kᗮ.hilbertDim_orthogonal_eq_of_finiteDimensional hE

/-- A closed subspace of finite codimension (meaning finite-dimensional quotient $`E / K`) in an
infinite-dimensional Hilbert space has the same Hilbert dimension as the ambient space. -/
theorem hilbertDim_eq_of_finiteDimensional_quotient {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (K : Submodule 𝕜 E) [IsClosed (K : Set E)] [FiniteDimensional 𝕜 (E ⧸ K)]
    (hE : ¬ FiniteDimensional 𝕜 E) :
    TauCeti.hilbertDim 𝕜 K = TauCeti.hilbertDim 𝕜 E := by
  have : FiniteDimensional 𝕜 Kᗮ := K.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  exact K.hilbertDim_eq_of_finiteDimensional_orthogonal hE

end DirectSums

end Submodule
