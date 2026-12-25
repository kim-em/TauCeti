/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Units
public import Mathlib.Analysis.Quaternion
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.Algebra.Quaternion.ComplexSubfield
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Subgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The archimedean Weil groups

The Weil group of $`\mathbb{C}` is $`W_{\mathbb{C}} = \mathbb{C}^x`. The Weil group of $`\mathbb{R}`
is the nonsplit extension
$`1 \to \mathbb{C}^x \to W_{\mathbb{R}} \to \operatorname{Gal}(\mathbb{C}/\mathbb{R}) \to 1`
realised inside the unit group of Hamilton's quaternions $`\mathbb{H}` as
$`W_{\mathbb{R}} = \mathbb{C}^x \cup j\mathbb{C}^x`, where $`\mathbb{C} \subseteq \mathbb{H}` is
spanned by $`1` and $`i`. In $`W_{\mathbb{R}}` we have $`j^2 = -1` and
$`j z j^{-1} = \operatorname{conj}(z)` for $`z \in \mathbb{C}^x`. It is a topological group with the
subspace topology of $`\mathbb{H}^x`, and $`\mathbb{C}^x` is an open subgroup whose complement is
$`j\mathbb{C}^x`.

The norm $`W_{\mathbb{R}} \to \mathbb{R}^x` sends $`z \mapsto |z|^2` and $`j \mapsto -1`; on a
quaternion $`q \in W_{\mathbb{R}}` it is
$`\operatorname{re}(q)^2 + \operatorname{imI}(q)^2 - \operatorname{imJ}(q)^2 - \operatorname{imK}(q)^2`.
It is a surjective continuous homomorphism whose kernel is the commutator subgroup, so it identifies
the abelianization of $`W_{\mathbb{R}}` with $`\mathbb{R}^x`, both algebraically
({name}`Group.Abelianization`) and as topological groups ({name}`TopologicalAbelianization`). The
extension does not split: every element outside $`\mathbb{C}^x` squares to its norm, a negative real
number, so no element outside $`\mathbb{C}^x` has order two and
$`W_{\mathbb{R}} \to \operatorname{Gal}(\mathbb{C}/\mathbb{R})` has no homomorphic section.

The archimedean Weil groups play the role for $`\mathbb{R}` and $`\mathbb{C}` that the Weil group
$`W_K` plays for a nonarchimedean local field: the norm realizes archimedean local reciprocity
$`W_{\mathbb{R}}^{ab} \simeq_{t*} \mathbb{R}^x`, and continuous representations of $`W_{\mathbb{R}}`
and $`W_{\mathbb{C}}` are the archimedean Langlands parameters. Homomorphisms out of
$`W_{\mathbb{R}}` are built from a homomorphism out of $`\mathbb{C}^x` and an image of
{forward (full := TauCeti.ClassFieldTheory.WeilGroupReal.j)}`j` by
{forward (full := TauCeti.ClassFieldTheory.WeilGroupReal.lift)}`WeilGroupReal.lift`, are determined
by these data
({forward (full := TauCeti.ClassFieldTheory.WeilGroupReal.hom_ext)}`WeilGroupReal.hom_ext`), and are
continuous when they are continuous on $`\mathbb{C}^x`
({forward (full := TauCeti.ClassFieldTheory.WeilGroupReal.continuous_iff_continuous_comp_includeComplex)}`WeilGroupReal.continuous_iff_continuous_comp_includeComplex`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.WeilGroupComplex`: the Weil group $`\mathbb{C}^x` of
  $`\mathbb{C}`.
* {forward}`TauCeti.ClassFieldTheory.realWeilSubgroup`: the subgroup
  $`\mathbb{C}^x \cup j\mathbb{C}^x` of $`\mathbb{H}^x`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal`: the Weil group of $`\mathbb{R}`, the subgroup
  above as a type.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.includeComplex`: the inclusion
  $`W_{\mathbb{C}} \to W_{\mathbb{R}}`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.j`: the element
  {forward (full := TauCeti.ClassFieldTheory.WeilGroupReal.j)}`j`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.lift`: the homomorphism out of $`W_{\mathbb{R}}`
  given by a homomorphism out of $`W_{\mathbb{C}}` and an image of
  {forward (full := TauCeti.ClassFieldTheory.WeilGroupReal.j)}`j` satisfying the relations.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.norm`: the norm
  $`W_{\mathbb{R}} \to \mathbb{R}^x`, and {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.normHom`,
  the same map as a continuous homomorphism.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.abelianizationEquiv`:
  $`W_{\mathbb{R}}^{ab} \simeq_{*} \mathbb{R}^x`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.topologicalAbelianizationEquiv`: the topological
  abelianization of $`W_{\mathbb{R}}` is $`\mathbb{R}^x` as a topological group.

## Main results

* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.j_sq`,
  {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.j_mul_includeComplex_mul_inv_j`: $`j^2 = -1` and
  $`j z j^{-1} = \operatorname{conj}(z)`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.exists_includeComplex_or_j_mul`,
  {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.j_mul_includeComplex_notMem_range_includeComplex`:
  $`W_{\mathbb{R}}` is the disjoint union of $`\mathbb{C}^x` and $`j\mathbb{C}^x`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.hom_ext`: homomorphisms out of $`W_{\mathbb{R}}`
  are determined on $`\mathbb{C}^x` and
  {forward (full := TauCeti.ClassFieldTheory.WeilGroupReal.j)}`j`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.isOpenEmbedding_includeComplex`,
  {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.index_range_includeComplex`: $`\mathbb{C}^x` is
  an open subgroup of $`W_{\mathbb{R}}` of index two, with its own topology.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.continuous_iff_continuous_comp_includeComplex`: a
  homomorphism out of $`W_{\mathbb{R}}` is continuous when it is continuous on $`\mathbb{C}^x`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.coe_norm_pos_iff`: the norm is positive exactly
  on $`\mathbb{C}^x`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.ker_norm`,
  {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.isQuotientMap_norm`: the norm is a quotient map
  with kernel the commutator subgroup.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.sq_eq_norm_of_notMem_range_includeComplex`,
  {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.sq_ne_one_of_notMem_range_includeComplex`: an
  element outside $`\mathbb{C}^x` squares to its norm, which is negative, so it does not have order
  two.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.not_rightInverse_mk'_range_includeComplex`: the
  quotient map $`W_{\mathbb{R}} \to W_{\mathbb{R}} / \mathbb{C}^x` has no homomorphic section.

## References

* J. Tate, _Number theoretic background_, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.3.
* A. W. Knapp, _Local Langlands correspondence: the archimedean case_, in _Motives_,
  Proc. Sympos. Pure Math. 55, Part 2 (1994), §3.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.Quaternion Topology
open scoped commutatorElement

/-- *The Weil group of $`\mathbb{C}`*: the multiplicative group $`\mathbb{C}^x`. -/
abbrev WeilGroupComplex : Type := ℂˣ

example : IsTopologicalGroup WeilGroupComplex := inferInstance

example : LocallyCompactSpace WeilGroupComplex := inferInstance

/-- The quaternions in $`\mathbb{C}^x \cup j\mathbb{C}^x`, the subgroup of $`\mathbb{H}^x`
underlying the Weil group of $`\mathbb{R}`. Here $`\mathbb{C} \subseteq \mathbb{H}` is spanned by
$`1` and $`i`, and $`j\mathbb{C}` by {forward (full := TauCeti.ClassFieldTheory.WeilGroupReal.j)}`j`
and $`k`. -/
def realWeilSubgroup : Subgroup ℍˣ where
  carrier := {q | ((q : ℍ).imJ = 0 ∧ (q : ℍ).imK = 0) ∨ ((q : ℍ).re = 0 ∧ (q : ℍ).imI = 0)}
  mul_mem' := by
    rintro a b (⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩) (⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩) <;> simp [*]
  one_mem' := by simp
  inv_mem' := by
    rintro a (⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩) <;> simp [Quaternion.inv_def, *]

/-- An invertible quaternion lies in {name}`realWeilSubgroup` exactly when it lies in $`\mathbb{C}`
or in $`j\mathbb{C}`. -/
theorem mem_realWeilSubgroup_iff {q : ℍˣ} :
    q ∈ realWeilSubgroup ↔
      ((q : ℍ).imJ = 0 ∧ (q : ℍ).imK = 0) ∨ ((q : ℍ).re = 0 ∧ (q : ℍ).imI = 0) :=
  Iff.rfl

/-- $`\mathbb{C}^x \cup j\mathbb{C}^x` is closed in $`\mathbb{H}^x`. -/
theorem isClosed_realWeilSubgroup : IsClosed (realWeilSubgroup : Set ℍˣ) := by
  have hc (f : ℍ → ℝ) (hf : Continuous f) : IsClosed {q : ℍˣ | f q = 0} :=
    isClosed_eq (hf.comp Units.continuous_val) continuous_const
  exact ((hc _ continuous_imJ).inter (hc _ continuous_imK)).union
    ((hc _ continuous_re).inter (hc _ continuous_imI))

/-- *The Weil group of $`\mathbb{R}`*: the group
$`\mathbb{C}^x \cup j\mathbb{C}^x \subseteq \mathbb{H}^x`, with the subspace topology. -/
abbrev WeilGroupReal : Type := realWeilSubgroup

example : IsTopologicalGroup WeilGroupReal := inferInstance

/-- $`W_{\mathbb{R}}` is locally compact. -/
instance instLocallyCompactSpaceWeilGroupReal : LocallyCompactSpace WeilGroupReal :=
  -- a closed subgroup of the locally compact group `ℍˣ`
  isClosed_realWeilSubgroup.locallyCompactSpace

namespace WeilGroupReal

/-- Elements of $`W_{\mathbb{R}}` are equal when the underlying quaternions are. -/
theorem ext_iff {v w : WeilGroupReal} : v = w ↔ ((v : ℍˣ) : ℍ) = ((w : ℍˣ) : ℍ) :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext (Units.ext h)⟩

/-- $`W_{\mathbb{R}}` carries the subspace topology of $`\mathbb{H}`. -/
theorem isEmbedding_coe_quaternion : IsEmbedding fun w : WeilGroupReal ↦ ((w : ℍˣ) : ℍ) :=
  Units.isEmbedding_val₀.comp IsEmbedding.subtypeVal

/-- The underlying quaternion of an element of $`W_{\mathbb{R}}` depends continuously on it. -/
@[fun_prop]
theorem continuous_coe_quaternion : Continuous fun w : WeilGroupReal ↦ ((w : ℍˣ) : ℍ) :=
  isEmbedding_coe_quaternion.continuous

/-- *The inclusion $`W_{\mathbb{C}} \to W_{\mathbb{R}}`*, through
$`\mathbb{C} \subseteq \mathbb{H}`. -/
def includeComplex : WeilGroupComplex →* WeilGroupReal :=
  (Units.map (Quaternion.ofComplex : ℂ →* ℍ)).codRestrict realWeilSubgroup fun _ ↦ by
    simp [mem_realWeilSubgroup_iff]

/-- The inclusion $`W_{\mathbb{C}} \to W_{\mathbb{R}}` is $`\mathbb{C} \subseteq \mathbb{H}` on
underlying quaternions. -/
@[simp]
theorem coe_includeComplex (z : WeilGroupComplex) :
    ((includeComplex z : ℍˣ) : ℍ) = ((z : ℂ) : ℍ) := by
  simp [includeComplex]

/-- The element {name}`j` of $`W_{\mathbb{R}}`: the quaternion unit
{name}`TauCeti.Quaternion.jUnit`. -/
def j : WeilGroupReal :=
  ⟨TauCeti.Quaternion.jUnit, Or.inr (by rw [TauCeti.Quaternion.coe_jUnit]; exact ⟨rfl, rfl⟩)⟩

/-- The underlying quaternion of {name}`j` is the quaternion unit {name}`j`. -/
@[simp]
theorem coe_j : ((j : ℍˣ) : ℍ) = ⟨0, 0, 1, 0⟩ :=
  TauCeti.Quaternion.coe_jUnit

/-- The underlying unit of {name}`j` is {name}`TauCeti.Quaternion.jUnit`. -/
private theorem val_j : (j : ℍˣ) = TauCeti.Quaternion.jUnit :=
  rfl

/-- The underlying quaternion of $`j^{-1}` is $`-j`. -/
theorem coe_inv_j : ((j⁻¹ : WeilGroupReal) : ℍˣ) = (⟨0, 0, -1, 0⟩ : ℍ) := by
  rw [Subgroup.coe_inv, val_j]
  exact TauCeti.Quaternion.coe_inv_jUnit

/-- The inclusion $`W_{\mathbb{C}} \to W_{\mathbb{R}}` is injective. -/
theorem includeComplex_injective : Function.Injective includeComplex := fun z w h ↦ by
  rw [ext_iff, coe_includeComplex, coe_includeComplex] at h
  exact Units.ext (Quaternion.ofComplex.toRingHom.injective h)

/-- The inclusion $`W_{\mathbb{C}} \to W_{\mathbb{R}}` is injective, stated as an equivalence. -/
@[simp]
theorem includeComplex_inj {z w : WeilGroupComplex} : includeComplex z = includeComplex w ↔ z = w :=
  includeComplex_injective.eq_iff

/-- *$`j^2 = -1`* in $`W_{\mathbb{R}}`. -/
@[simp]
theorem j_sq : j ^ 2 = includeComplex (-1) := by
  rw [ext_iff, pow_two]
  ext <;> simp

/-- $`j \cdot j = -1` in $`W_{\mathbb{R}}`. -/
@[simp]
theorem j_mul_j : j * j = includeComplex (-1) := by
  rw [← pow_two, j_sq]

/-- $`j^{-1} = -j` in $`W_{\mathbb{R}}`. -/
theorem inv_j : j⁻¹ = j * includeComplex (-1) := by
  rw [ext_iff, coe_inv_j]
  ext <;> simp

/-- *Conjugation by {name}`j` is complex conjugation*: $`j z j^{-1} = \operatorname{conj}(z)`. -/
@[simp]
theorem j_mul_includeComplex_mul_inv_j (z : WeilGroupComplex) :
    j * includeComplex z * j⁻¹ = includeComplex (star z) := by
  rw [ext_iff]
  simpa [val_j, Complex.star_def, ← Complex.conjAe_coe] using
    (TauCeti.Quaternion.ofComplex_conjAe (z : ℂ)).symm

/-- Moving {name}`j` past $`z \in \mathbb{C}^x` conjugates {lean}`z`. -/
@[simp]
theorem includeComplex_mul_j (z : WeilGroupComplex) :
    includeComplex z * j = j * includeComplex (star z) := by
  conv_lhs => rw [← star_star z, ← j_mul_includeComplex_mul_inv_j]
  rw [inv_mul_cancel_right]

/-- Conjugation by $`j^{-1}` is complex conjugation: $`j^{-1} z j = \operatorname{conj}(z)`. -/
@[simp]
theorem inv_j_mul_includeComplex_mul_j (z : WeilGroupComplex) :
    j⁻¹ * includeComplex z * j = includeComplex (star z) := by
  rw [mul_assoc, includeComplex_mul_j, inv_mul_cancel_left]

/-- *Multiplication on $`j\mathbb{C}^x`*: $`(j a)(j b) = -\operatorname{conj}(a) b`. -/
@[simp]
theorem j_mul_includeComplex_mul_j_mul_includeComplex (a b : WeilGroupComplex) :
    j * includeComplex a * (j * includeComplex b) = includeComplex (-1 * star a * b) := by
  rw [map_mul, map_mul, ← j_mul_j, mul_assoc j, ← mul_assoc (includeComplex a),
    includeComplex_mul_j]
  group

/-- An element of $`W_{\mathbb{R}}` lies in $`\mathbb{C}^x` exactly when its {name}`j`- and
$`k`-coordinates vanish. -/
theorem mem_range_includeComplex_iff {w : WeilGroupReal} :
    w ∈ includeComplex.range ↔ ((w : ℍˣ) : ℍ).imJ = 0 ∧ ((w : ℍˣ) : ℍ).imK = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    simp
  · obtain ⟨h₁, h₂⟩ := h
    refine ⟨Units.mk0 ⟨((w : ℍˣ) : ℍ).re, ((w : ℍˣ) : ℍ).imI⟩ fun h ↦ (w : ℍˣ).ne_zero ?_, ?_⟩
    · ext <;> simp_all [Complex.ext_iff]
    · rw [ext_iff]
      ext <;> simp [h₁, h₂]

/-- *$`W_{\mathbb{R}} = \mathbb{C}^x \cup j\mathbb{C}^x`*: every element of $`W_{\mathbb{R}}` lies
in $`\mathbb{C}^x` or in $`j\mathbb{C}^x`. -/
theorem exists_includeComplex_or_j_mul (w : WeilGroupReal) :
    (∃ z, includeComplex z = w) ∨ ∃ z, j * includeComplex z = w := by
  obtain ⟨q, (h | ⟨h₁, h₂⟩)⟩ := w
  · exact Or.inl (MonoidHom.mem_range.1 (mem_range_includeComplex_iff.2 h))
  · refine Or.inr ⟨Units.mk0 ⟨(q : ℍ).imJ, -(q : ℍ).imK⟩ fun h ↦ q.ne_zero ?_, ?_⟩
    · ext <;> simp_all [Complex.ext_iff]
    · rw [ext_iff]
      ext <;> simp [h₁, h₂]

/-- *$`\mathbb{C}^x` and $`j\mathbb{C}^x` are disjoint*: no element of $`j\mathbb{C}^x` lies in
$`\mathbb{C}^x`. -/
theorem j_mul_includeComplex_notMem_range_includeComplex (z : WeilGroupComplex) :
    j * includeComplex z ∉ includeComplex.range := by
  rw [mem_range_includeComplex_iff]
  rintro ⟨h₁, h₂⟩
  exact z.ne_zero (Complex.ext (by simpa using h₁) (by simpa using h₂))

/-- {name}`j` does not lie in $`\mathbb{C}^x`. -/
theorem j_notMem_range_includeComplex : j ∉ includeComplex.range := by
  simpa using j_mul_includeComplex_notMem_range_includeComplex 1

/-- *Homomorphisms out of $`W_{\mathbb{R}}` are determined on $`\mathbb{C}^x` and {name}`j`.* -/
theorem hom_ext {G : Type*} [MulOneClass G] {f g : WeilGroupReal →* G}
    (h : f.comp includeComplex = g.comp includeComplex) (hj : f j = g j) : f = g := by
  ext w
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
  · exact DFunLike.congr_fun h z
  · rw [map_mul, map_mul, hj]
    exact congrArg _ (DFunLike.congr_fun h z)

section lift

variable {G : Type*} [Monoid G] (f : WeilGroupComplex →* G) (g : G)

open scoped Classical in
/-- The function underlying {forward}`WeilGroupReal.lift`: $`z \mapsto f z` on $`\mathbb{C}^x` and
$`jz \mapsto g \cdot f(z)` on $`j\mathbb{C}^x`. -/
private def liftFun (w : WeilGroupReal) : G :=
  if h : ∃ z, includeComplex z = w then f h.choose
  else g * f ((exists_includeComplex_or_j_mul w).resolve_left h).choose

private theorem liftFun_includeComplex (z : WeilGroupComplex) :
    liftFun f g (includeComplex z) = f z := by
  have h : ∃ x, includeComplex x = includeComplex z := ⟨z, rfl⟩
  rw [liftFun, dite_eq_left h, includeComplex_injective h.choose_spec]

private theorem liftFun_j_mul (z : WeilGroupComplex) :
    liftFun f g (j * includeComplex z) = g * f z := by
  have h : ¬∃ x, includeComplex x = j * includeComplex z := fun ⟨x, hx⟩ ↦
    j_mul_includeComplex_notMem_range_includeComplex z ⟨x, hx⟩
  rw [liftFun, dite_eq_right h]
  congr 2
  exact includeComplex_injective
    (mul_left_cancel ((exists_includeComplex_or_j_mul _).resolve_left h).choose_spec)

/-- *The universal property of $`W_{\mathbb{R}}`*: a homomorphism $`f` from $`W_{\mathbb{C}}` to
$`G` together with $`g : G` satisfying $`g^2 = f (-1)` and $`g(f(z)) = f(\operatorname{conj}(z), g)`
extends uniquely ({name}`hom_ext`) to $`W_{\mathbb{R}}`, sending {name}`j` to {lean}`g`. The target
need only be a monoid, such as $`\operatorname{End}_{\mathbb{C}}(V)`. -/
def lift (hg : g ^ 2 = f (-1)) (hgf : ∀ z, g * f z = f (star z) * g) :
    WeilGroupReal →* G where
  toFun := liftFun f g
  map_one' := by rw [← map_one includeComplex, liftFun_includeComplex, map_one]
  map_mul' v w := by
    -- The commutation and square relations, associated to the right.
    have hc (z : WeilGroupComplex) (x : G) : f z * (g * x) = g * (f (star z) * x) := by
      rw [← mul_assoc, ← mul_assoc, hgf, star_star]
    have hgg (x : G) : g * (g * x) = f (-1) * x := by
      rw [← mul_assoc, ← sq, hg]
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_includeComplex_or_j_mul v <;>
    obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := exists_includeComplex_or_j_mul w
    -- Write each product as `z` or `j * z` with `z ∈ ℂˣ`, then evaluate both sides.
    on_goal 1 => rw [← map_mul]
    on_goal 2 => rw [← mul_assoc, includeComplex_mul_j, mul_assoc, ← map_mul]
    on_goal 3 => rw [mul_assoc, ← map_mul]
    on_goal 4 => rw [j_mul_includeComplex_mul_j_mul_includeComplex]
    all_goals simp only [liftFun_includeComplex, liftFun_j_mul, map_mul f, mul_assoc, hc, hgg]

variable {f g} {hg : g ^ 2 = f (-1)} {hgf : ∀ z, g * f z = f (star z) * g}

/-- {lean}`WeilGroupReal.lift f g` restricts to {lean}`f` on $`\mathbb{C}^x`. -/
@[simp]
theorem lift_includeComplex (z : WeilGroupComplex) :
    lift f g hg hgf (includeComplex z) = f z :=
  liftFun_includeComplex f g z

/-- {lean}`WeilGroupReal.lift f g` sends {name}`j` to {lean}`g`. -/
@[simp]
theorem lift_j : lift f g hg hgf j = g := by
  have h := liftFun_j_mul f g 1
  simp only [map_one, mul_one] at h
  exact h

/-- {lean}`WeilGroupReal.lift f g` restricts to {lean}`f` on $`\mathbb{C}^x`, as homomorphisms. -/
@[simp]
theorem lift_comp_includeComplex : (lift f g hg hgf).comp includeComplex = f :=
  MonoidHom.ext fun z ↦ lift_includeComplex (hg := hg) (hgf := hgf) z

end lift

/-! ### The norm -/

/-- The quadratic form
$`\operatorname{re}(q)^2 + \operatorname{imI}(q)^2 - \operatorname{imJ}(q)^2 - \operatorname{imK}(q)^2`
on $`W_{\mathbb{R}}` is nowhere zero. -/
private theorem normForm_ne_zero (w : WeilGroupReal) :
    ((w : ℍˣ) : ℍ).re ^ 2 + ((w : ℍˣ) : ℍ).imI ^ 2 - ((w : ℍˣ) : ℍ).imJ ^ 2 -
      ((w : ℍˣ) : ℍ).imK ^ 2 ≠ 0 := by
  -- On `ℂˣ ∪ jℂˣ` the form is `±|q|²`.
  obtain ⟨q, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)⟩ := w <;>
  · have h := Quaternion.normSq_ne_zero.2 q.ne_zero
    rw [Quaternion.normSq_def'] at h
    simp only [h₁, h₂] at h ⊢
    contrapose h
    linarith

/-- *The norm $`W_{\mathbb{R}} \to \mathbb{R}^x`*, sending $`z \in \mathbb{C}^x` to $`|z|^2` and
{name}`j` to $`-1`. On a quaternion $`q` it is
$`\operatorname{re}(q)^2 + \operatorname{imI}(q)^2 - \operatorname{imJ}(q)^2 - \operatorname{imK}(q)^2`.
-/
def norm : WeilGroupReal →* ℝˣ where
  toFun w := Units.mk0 _ (normForm_ne_zero w)
  map_one' := by ext; simp
  map_mul' := by
    rintro ⟨a, (⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩)⟩ ⟨b, (⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩)⟩ <;>
    · ext
      simp [ha₁, ha₂, hb₁, hb₂]
      ring

/-- The norm of $`q \in W_{\mathbb{R}}` is
$`\operatorname{re}(q)^2 + \operatorname{imI}(q)^2 - \operatorname{imJ}(q)^2 - \operatorname{imK}(q)^2`.
-/
theorem coe_norm (w : WeilGroupReal) :
    (norm w : ℝ) = ((w : ℍˣ) : ℍ).re ^ 2 + ((w : ℍˣ) : ℍ).imI ^ 2 - ((w : ℍˣ) : ℍ).imJ ^ 2 -
      ((w : ℍˣ) : ℍ).imK ^ 2 :=
  (rfl)

/-- The norm of $`z \in \mathbb{C}^x` is $`|z|^2`. -/
@[simp]
theorem coe_norm_includeComplex (z : WeilGroupComplex) :
    (norm (includeComplex z) : ℝ) = Complex.normSq z := by
  simp [coe_norm, Complex.normSq_apply, sq]

/-- On $`\mathbb{C}^x` the norm is $`z \mapsto |z|^2`, as a unit. -/
theorem norm_includeComplex (z : WeilGroupComplex) :
    norm (includeComplex z) = Units.map (Complex.normSq : ℂ →* ℝ) z :=
  Units.ext (by simp)

/-- The norm of {name}`j` is $`-1`. -/
@[simp]
theorem norm_j : norm j = -1 := by
  ext
  simp [coe_norm]

/-- The norm is continuous. -/
@[fun_prop]
theorem continuous_norm : Continuous norm := by
  rw [Units.isEmbedding_val₀.continuous_iff]
  simp only [Function.comp_def, coe_norm]
  have h := continuous_coe_quaternion
  exact ((((continuous_re.comp h).pow 2).add ((continuous_imI.comp h).pow 2)).sub
    ((continuous_imJ.comp h).pow 2)).sub ((continuous_imK.comp h).pow 2)

/-- The norm $`W_{\mathbb{R}} \to \mathbb{R}^x`, $`z \mapsto |z|^2`, $`j \mapsto -1`, as a
continuous homomorphism. -/
def normHom : WeilGroupReal →ₜ* ℝˣ :=
  ⟨norm, continuous_norm⟩

@[simp]
theorem normHom_apply (w : WeilGroupReal) : normHom w = norm w :=
  (rfl)

/-- As a function, {name}`normHom` is {name}`norm`. -/
theorem coe_normHom : ⇑normHom = ⇑norm :=
  (rfl)

/-- The underlying homomorphism of {name}`normHom` is {name}`norm`. -/
@[simp]
theorem toMonoidHom_normHom : (normHom : WeilGroupReal →* ℝˣ) = norm :=
  (rfl)

/-- *The norm is negative exactly on $`j\mathbb{C}^x`.* -/
theorem coe_norm_neg_iff {w : WeilGroupReal} : (norm w : ℝ) < 0 ↔ w ∉ includeComplex.range := by
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
  · simpa using Complex.normSq_nonneg _
  · simp only [j_mul_includeComplex_notMem_range_includeComplex, not_false_eq_true, iff_true]
    simp

/-- *The norm is positive exactly on $`\mathbb{C}^x`.* -/
theorem coe_norm_pos_iff {w : WeilGroupReal} : 0 < (norm w : ℝ) ↔ w ∈ includeComplex.range := by
  rw [← not_iff_not, not_lt, ← coe_norm_neg_iff, le_iff_lt_or_eq, or_iff_left (norm w).ne_zero]

/-- $`\mathbb{C}^x` is the preimage under the norm of the positive reals. -/
theorem range_includeComplex_eq_comap_norm :
    includeComplex.range = (Units.posSubgroup ℝ).comap norm := by
  ext w
  rw [Subgroup.mem_comap, Units.mem_posSubgroup, coe_norm_pos_iff]

/-- $`\mathbb{C}^x` is a normal subgroup of $`W_{\mathbb{R}}`. -/
instance instNormalRangeIncludeComplex : includeComplex.range.Normal := by
  rw [range_includeComplex_eq_comap_norm]
  infer_instance

/-- A continuous section of the norm, $`r \mapsto \sqrt{r}` for $`r > 0` and $`r \mapsto j\sqrt{-r}`
for $`r < 0`, written in coordinates as {lean}`(⟨√(max (r : ℝ) 0), 0, √(max (-r : ℝ) 0), 0⟩ : ℍ)`.
-/
private def normSection (r : ℝˣ) : WeilGroupReal :=
  ⟨Units.mk0 ⟨√(max (r : ℝ) 0), 0, √(max (-r : ℝ) 0), 0⟩ fun h ↦ r.ne_zero (by
      have h₁ := congrArg QuaternionAlgebra.re h
      have h₂ := congrArg QuaternionAlgebra.imJ h
      simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imJ_zero, Real.sqrt_eq_zero',
        max_le_iff] at h₁ h₂
      exact le_antisymm h₁.1 (by linarith [h₂.1])),
    by
      rcases lt_or_gt_of_ne r.ne_zero with h | h
      · exact Or.inr ⟨by simp [max_eq_right h.le], rfl⟩
      · exact Or.inl ⟨by simp [max_eq_right (neg_nonpos.2 h.le)], rfl⟩⟩

/-- {name}`normSection` is a section of the norm. -/
private theorem norm_normSection (r : ℝˣ) : norm (normSection r) = r := by
  ext
  simp only [coe_norm, normSection, Units.val_mk0]
  rw [Real.sq_sqrt (le_max_right _ 0), Real.sq_sqrt (le_max_right _ 0)]
  rcases le_total (r : ℝ) 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]

/-- {name}`normSection` is continuous. -/
private theorem continuous_normSection : Continuous normSection := by
  refine Continuous.subtype_mk ?_ _
  rw [Units.isEmbedding_val₀.continuous_iff]
  have h : (fun r : ℝˣ ↦ (⟨√(max (r : ℝ) 0), 0, √(max (-r : ℝ) 0), 0⟩ : ℍ)) = fun r : ℝˣ ↦
      ((√(max (r : ℝ) 0) : ℝ) : ℍ) + √(max (-r : ℝ) 0) • (⟨0, 0, 1, 0⟩ : ℍ) := by
    ext r <;> simp
  simp only [Function.comp_def, Units.val_mk0]
  rw [h]
  have hv : Continuous fun r : ℝˣ ↦ (r : ℝ) := Units.continuous_val
  exact (Quaternion.continuous_coe.comp (hv.max continuous_const).sqrt).add
    (((hv.neg.max continuous_const).sqrt).smul continuous_const)

/-- *The norm is a quotient map.* -/
theorem isQuotientMap_norm : IsQuotientMap norm :=
  .of_inverse continuous_normSection continuous_norm norm_normSection

/-- The norm is a quotient map, as a continuous homomorphism. -/
theorem isQuotientMap_normHom : IsQuotientMap normHom := by
  rw [coe_normHom]
  exact isQuotientMap_norm

/-- *The norm is surjective.* -/
theorem norm_surjective : Function.Surjective norm :=
  isQuotientMap_norm.surjective

/-- The norm is an open quotient map. -/
theorem isOpenQuotientMap_norm : IsOpenQuotientMap norm :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap isQuotientMap_norm

/-- $`\mathbb{C}^x` has index two in $`W_{\mathbb{R}}`. -/
theorem index_range_includeComplex : includeComplex.range.index = 2 := by
  rw [range_includeComplex_eq_comap_norm, Subgroup.index_comap_of_surjective _ norm_surjective,
    Units.index_posSubgroup]

/-- An element {lean}`w` of $`W_{\mathbb{R}}` outside $`\mathbb{C}^x` squares to its norm in
$`\mathbb{C}^x`, which is negative by {name}`coe_norm_neg_iff`. -/
theorem sq_eq_norm_of_notMem_range_includeComplex {w : WeilGroupReal}
    (hw : w ∉ includeComplex.range) :
    w ^ 2 = includeComplex (Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) (norm w)) := by
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
  · exact absurd ⟨z, rfl⟩ hw
  · rw [sq, j_mul_includeComplex_mul_j_mul_includeComplex, includeComplex_inj, map_mul, norm_j]
    ext
    simp [Complex.normSq_eq_conj_mul_self]

/-- *No element outside $`\mathbb{C}^x` squares to $`1`.* -/
theorem sq_ne_one_of_notMem_range_includeComplex {w : WeilGroupReal}
    (hw : w ∉ includeComplex.range) : w ^ 2 ≠ 1 := by
  rw [sq_eq_norm_of_notMem_range_includeComplex hw, ← map_one includeComplex,
    includeComplex_injective.ne_iff]
  intro h
  have : (norm w : ℝ) = 1 := by simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ).re) h
  linarith [coe_norm_neg_iff.2 hw]

/-- *The extension $`1 \to \mathbb{C}^x \to W_{\mathbb{R}} \to W_{\mathbb{R}} / \mathbb{C}^x \to 1`
does not split*: the quotient map by $`\mathbb{C}^x` has no homomorphic section. -/
theorem not_rightInverse_mk'_range_includeComplex
    (s : WeilGroupReal ⧸ includeComplex.range →* WeilGroupReal) :
    ¬Function.RightInverse s (QuotientGroup.mk' includeComplex.range) := by
  intro hs
  -- `s` sends the class of `j`, which has order two, to an element of order two outside `ℂˣ`.
  have hj : (j : WeilGroupReal ⧸ includeComplex.range) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff]
    exact j_notMem_range_includeComplex
  have hmem : s j ∉ includeComplex.range := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, hs]
    exact hj
  refine sq_ne_one_of_notMem_range_includeComplex hmem ?_
  rw [← map_pow, ← QuotientGroup.mk_pow, j_sq,
    (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨_, rfl⟩), map_one]

/-- The commutator of {name}`j` and $`z \in \mathbb{C}^x` is $`\operatorname{conj}(z) / z`. -/
theorem commutatorElement_j_includeComplex (z : WeilGroupComplex) :
    (⁅j, includeComplex z⁆ : WeilGroupReal) = includeComplex (star z * z⁻¹) := by
  rw [commutatorElement_def, j_mul_includeComplex_mul_inv_j, map_mul, map_inv]

/-- *The norm induces the abelianization*: its kernel is the commutator subgroup of
$`W_{\mathbb{R}}`. -/
theorem ker_norm : norm.ker = commutator WeilGroupReal := by
  refine le_antisymm (fun w hw ↦ ?_) (Group.Abelianization.commutator_le_ker norm)
  rw [MonoidHom.mem_ker] at hw
  -- The kernel is the unit circle in `ℂˣ`.
  obtain ⟨z, rfl⟩ := coe_norm_pos_iff.1 (by rw [hw, Units.val_one]; exact one_pos)
  obtain ⟨s, rfl, hs⟩ := Complex.exists_sq_eq_and_star_mul_self_eq_one (z := z)
    (by rw [← coe_norm_includeComplex, hw, Units.val_one])
  -- `s ^ 2 = s / conj s = ⁅j, conj s⁆`, since `conj s = s⁻¹`.
  have h : ⁅j, includeComplex (star s)⁆ = includeComplex (s ^ 2) := by
    rw [commutatorElement_j_includeComplex, star_star, eq_inv_of_mul_eq_one_left hs, inv_inv, sq]
  rw [← h]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- *The abelianization of $`W_{\mathbb{R}}` is $`\mathbb{R}^x`*, through the norm. -/
def abelianizationEquiv : Group.Abelianization WeilGroupReal ≃* ℝˣ :=
  -- `W_ℝ^{ab} ≃* W_ℝ ⧸ ker of = W_ℝ ⧸ ker norm ≃* ℝˣ`
  let e := QuotientGroup.quotientKerEquivOfSurjective _ (Group.Abelianization.surjective_of _)
  e.symm.trans <|
    (QuotientGroup.quotientMulEquivOfEq ((Group.Abelianization.ker_of _).trans ker_norm.symm)).trans
      (QuotientGroup.quotientKerEquivOfSurjective norm norm_surjective)

/-- {name}`abelianizationEquiv` sends the class of {lean}`w` to its norm. -/
@[simp]
theorem abelianizationEquiv_of (w : WeilGroupReal) :
    abelianizationEquiv (Group.Abelianization.of w) = norm w := by
  simp [abelianizationEquiv]

/-- The inverse of {name}`abelianizationEquiv` sends the norm of {lean}`w` to the class of
{lean}`w`. -/
@[simp]
theorem abelianizationEquiv_symm_norm (w : WeilGroupReal) :
    abelianizationEquiv.symm (norm w) = Group.Abelianization.of w := by
  rw [MulEquiv.symm_apply_eq, abelianizationEquiv_of]

/-- The commutator subgroup of $`W_{\mathbb{R}}` is closed. -/
theorem isClosed_commutator : IsClosed (commutator WeilGroupReal : Set WeilGroupReal) := by
  rw [← ker_norm, MonoidHom.coe_ker]
  exact isClosed_singleton.preimage continuous_norm

/-- *The topological abelianization of $`W_{\mathbb{R}}` is $`\mathbb{R}^x`*, through the norm. -/
def topologicalAbelianizationEquiv : TopologicalAbelianization WeilGroupReal ≃ₜ* ℝˣ :=
  (Subgroup.quotientContinuousMulEquivOfEq
      (isClosed_commutator.subgroup_topologicalClosure_eq.trans ker_norm.symm)).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective norm isQuotientMap_norm.isStrictMap
      norm_surjective)

/-- {name}`topologicalAbelianizationEquiv` sends the class of {lean}`w` to its norm. -/
@[simp]
theorem topologicalAbelianizationEquiv_mk (w : WeilGroupReal) :
    topologicalAbelianizationEquiv (w : TopologicalAbelianization WeilGroupReal) = norm w := by
  simp [topologicalAbelianizationEquiv]

/-- The inverse of {name}`topologicalAbelianizationEquiv` sends the norm of {lean}`w` to the class
of {lean}`w`. -/
@[simp]
theorem topologicalAbelianizationEquiv_symm_norm (w : WeilGroupReal) :
    topologicalAbelianizationEquiv.symm (norm w) =
      (w : TopologicalAbelianization WeilGroupReal) := by
  rw [ContinuousMulEquiv.symm_apply_eq, topologicalAbelianizationEquiv_mk]

/-! ### Topology -/

/-- *$`\mathbb{C}^x` is an open subgroup of $`W_{\mathbb{R}}`.* -/
theorem isOpen_range_includeComplex : IsOpen (includeComplex.range : Set WeilGroupReal) := by
  -- `ℂˣ` is where the norm is positive.
  have h : (includeComplex.range : Set WeilGroupReal) =
      (fun w ↦ (norm w : ℝ)) ⁻¹' Set.Ioi 0 := by
    ext w
    exact coe_norm_pos_iff.symm
  rw [h]
  exact isOpen_Ioi.preimage (Units.continuous_val.comp continuous_norm)

/-- *$`\mathbb{C}^x` is an open subgroup of $`W_{\mathbb{R}}`, with its own topology*: the inclusion
is an open embedding. -/
theorem isOpenEmbedding_includeComplex : IsOpenEmbedding includeComplex := by
  refine ⟨⟨?_, includeComplex_injective⟩, isOpen_range_includeComplex⟩
  rw [← isEmbedding_coe_quaternion.isInducing.of_comp_iff]
  have hcomp : (fun w : WeilGroupReal ↦ ((w : ℍˣ) : ℍ)) ∘ includeComplex =
      Quaternion.ofComplex.toLinearMap ∘ ((↑) : ℂˣ → ℂ) := by
    ext z <;> simp
  rw [hcomp]
  exact ((LinearMap.isClosedEmbedding_of_injective (f := Quaternion.ofComplex.toLinearMap)
    (LinearMap.ker_eq_bot_of_injective Quaternion.ofComplex.toRingHom.injective)).isEmbedding.comp
    Units.isEmbedding_val₀).isInducing

/-- The inclusion $`W_{\mathbb{C}} \to W_{\mathbb{R}}` is continuous. -/
@[fun_prop]
theorem continuous_includeComplex : Continuous includeComplex :=
  isOpenEmbedding_includeComplex.continuous

/-- *A homomorphism out of $`W_{\mathbb{R}}` is continuous exactly when it is continuous on
$`\mathbb{C}^x`.* -/
theorem continuous_iff_continuous_comp_includeComplex {G : Type*} [MulOneClass G]
    [TopologicalSpace G] [ContinuousMul G] (φ : WeilGroupReal →* G) :
    Continuous φ ↔ Continuous (φ.comp includeComplex) := by
  refine ⟨fun h ↦ h.comp continuous_includeComplex, fun h ↦ continuous_of_continuousAt_one φ ?_⟩
  rw [← map_one includeComplex, ← isOpenEmbedding_includeComplex.continuousAt_iff]
  exact h.continuousAt

end WeilGroupReal

end TauCeti.ClassFieldTheory
