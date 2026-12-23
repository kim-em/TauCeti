/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
-- Private: adapted orthonormal bases of an orthogonal complex structure are used only in proofs.
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The compatible complex structure of a self-dual two-form in dimension four

Let $`V` be a finite-dimensional real inner product space with inner product $`g`, and let
$`F \in \textstyle\bigwedge^2 V` represent the two-form
$`\omega(u, w) = \langle F, u \wedge w \rangle`. The operator $`A` with $`g(A u, w) = \omega(u, w)`
is the contraction $`u \mapsto u \lrcorner F` ({name}`TauCeti.twoVectorContraction`); it is
skew-adjoint. For an almost complex structure $`J`, the identity $`g(u, v) = \omega(u, J v)` says
that $`J` is compatible with $`\omega` and that $`g` is the metric $`\omega(\cdot, J \cdot)` of the
compatible pair. It holds exactly when $`J = A` and $`A^2 = -1`; in particular such a $`J` is unique
({name}`TauCeti.AlmostComplexStructure.toLinearMap_eq_twoVectorContraction`, in
{module}`TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic`). It is then orthogonal, and
$`F` is the Kähler two-vector of $`J`.

In dimension four, for an orientation $`o` with Hodge star $`\star`, a self-dual or anti-self-dual
two-vector, $`\star F = \pm F`, satisfies $`\|u \lrcorner F\|^2 = (\|F\|^2 / 2) \|u\|^2`, hence
$`A^2 = -(\|F\|^2 / 2)` ({forward}`TauCeti.twoVectorContraction_comp_self`). For instance, in an
oriented orthonormal coframe a self-dual form is
$`a (e^{12} + e^{34}) + b (e^{13} - e^{24}) + c (e^{14} + e^{23})`, with
$`\|F\|^2 = 2 (a^2 + b^2 + c^2)` and $`A^2 = -(a^2 + b^2 + c^2)`. The argument is coordinate free:
for a unit vector $`s`, the pointwise energy identity
$`\langle s \wedge a, F + \star F \rangle = \|a\|^2 + \operatorname{vol}(F \wedge F) / 2` with
$`a = s \lrcorner F` ({name}`Orientation.inner_ιMulti_twoVectorContraction_add_hodgeStar`) reduces,
for $`\star F = \pm F`, to $`\|a\|^2 = \|F\|^2 / 2`.

Conversely, a $`J` with $`g(u, v) = \omega(u, J v)` is orthogonal and $`F` is its Kähler two-vector,
which has $`\|F\|^2 = 2` and is self-dual for the orientation of a unitary frame
({name}`TauCeti.AlmostComplexStructure.hodgeStar_kahlerForm`), so $`\star F = \pm F`. The
orientation is the symplectic orientation of $`\omega` exactly when
$`\operatorname{vol}(F \wedge F) = \langle \star F, F \rangle` is positive. Together, for the
symplectic orientation, a $`J` with $`g(u, v) = \omega(u, J v)` exists if and only if $`\star F = F`
and $`\|F\| = \sqrt{2}` ({forward}`TauCeti.exists_almostComplexStructure_inner_eq_iff_of_pos`). This
is the pointwise statement of the characterization of the metrics compatible with a symplectic form
on a four-manifold.

## Main definitions

* {forward}`TauCeti.AlmostComplexStructure.ofSelfDual`: for $`\star F = \pm F` and $`\|F\|^2 = 2`,
  the almost complex structure $`u \mapsto u \lrcorner F`.

## Main results

* {forward}`TauCeti.AlmostComplexStructure.norm_sq_eq_two_of_inner_eq` and
  {forward}`TauCeti.AlmostComplexStructure.hodgeStar_eq_or_eq_neg_of_inner_eq`: in dimension four, a
  $`J` with $`\langle u, v \rangle = \langle F, u \wedge J v \rangle` forces $`\|F\|^2 = 2` and
  $`\star F = \pm F`.
* {forward}`TauCeti.norm_twoVectorContraction_apply_sq`: for $`\star F = \pm F` in dimension four,
  $`\|u \lrcorner F\|^2 = (\|F\|^2 / 2) \|u\|^2`.
* {forward}`TauCeti.twoVectorContraction_comp_self`: for $`\star F = \pm F`,
  $`A^2 = -(\|F\|^2 / 2)`.
* {forward}`TauCeti.exists_almostComplexStructure_inner_eq_iff`: in dimension four, a $`J` with
  $`\langle u, v \rangle = \langle F, u \wedge J v \rangle` exists if and only if $`\star F = \pm F`
  and $`\|F\|^2 = 2`.
* {forward}`TauCeti.exists_almostComplexStructure_inner_eq_iff_of_pos`: for the symplectic
  orientation, $`0 < \operatorname{vol} (F \land F)`, it exists if and only if $`\star F = F` and
  $`\|F\|^2 = 2`.
* {forward}`TauCeti.AlmostComplexStructure.existsUnique_inner_eq_inner_ιMulti_apply`: for
  $`\star F = \pm F` and $`\|F\|^2 = 2`,
  {forward (full := TauCeti.AlmostComplexStructure.ofSelfDual)}`ofSelfDual` is the unique $`J` with
  $`\langle u, v \rangle = \langle F, u \wedge J v \rangle`, and $`F` is its Kähler two-vector
  ({forward}`TauCeti.AlmostComplexStructure.kahlerForm_ofSelfDual`).
* {forward}`TauCeti.AlmostComplexStructure.exists_orthonormalBasis_of_inner_eq`: for the symplectic
  orientation, a $`J` with $`\langle u, v \rangle = \langle F, u \wedge J v \rangle` has a
  positively oriented unitary frame.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford (2017).
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford (1990).
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti

/-! ### Compatible complex structures in dimension four -/

namespace AlmostComplexStructure

variable {F : ⋀[ℝ]^2 V} {J : AlmostComplexStructure V}
  (hJ : ∀ u v, ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, J v]⟫)
include hJ

variable [Fact (finrank ℝ V = 4)]

/-- In dimension four, a two-vector {lean}`F` with $`g(u, v) = \omega(u, J v)` has $`\|F\|^2 = 2`.
-/
theorem norm_sq_eq_two_of_inner_eq : ‖F‖ ^ 2 = 2 := by
  rw [← kahlerForm_eq_of_inner_eq hJ, norm_kahlerForm_sq (inner_apply_apply_of_inner_eq hJ),
    (Fact.out : finrank ℝ V = 4)]
  norm_num

/-- In dimension four, a two-vector {lean}`F` with $`g(u, v) = \omega(u, J v)` is self-dual or
anti-self-dual for every orientation: it is self-dual for the orientation of a unitary frame of
{lean}`J`. -/
theorem hodgeStar_eq_or_eq_neg_of_inner_eq (o : Orientation ℝ V (Fin 4))
    (hkl : 2 + 2 = finrank ℝ V) : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F := by
  have hJn (v : V) : ‖J v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, inner_apply_apply_of_inner_eq hJ, ← norm_eq_sqrt_real_inner]
  obtain ⟨b, hb⟩ := J.exists_adapted_orthonormalBasis hJn 2 (by rw [(Fact.out : finrank ℝ V = 4)])
  -- A unitary frame `e₀, e₁ = J e₀, e₂, e₃ = J e₂`.
  have h₀ : J (b 0) = b 1 := (hb 0).symm
  have h₂ : J (b 2) = b 3 := (hb 1).symm
  rw [← kahlerForm_eq_of_inner_eq hJ]
  have hω := hodgeStar_kahlerForm h₀ h₂ hkl rfl
  rcases b.toBasis.orientation_eq_or_eq_neg o with rfl | rfl
  · exact Or.inl hω
  · exact Or.inr (by rw [Orientation.hodgeStar_neg_orientation, hω])

end AlmostComplexStructure

/-! ### Self-dual two-vectors in dimension four -/

section Four

variable [Fact (finrank ℝ V = 4)] (o : Orientation ℝ V (Fin 4)) (hkl : 2 + 2 = finrank ℝ V)
  {F : ⋀[ℝ]^2 V}

/-- For a unit vector {lean}`s` and $`\star F = \pm F`, the energy identity
$`\langle s \wedge a, F + \star F \rangle = \|a\|^2 + \operatorname{vol}(F \wedge F) / 2`,
$`a = s \lrcorner F`, reduces to $`\|a\|^2 = \|F\|^2 / 2`. -/
private theorem norm_twoVectorContraction_apply_sq_of_norm_eq_one
    (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) {s : V} (hs : ‖s‖ = 1) :
    ‖twoVectorContraction F s‖ ^ 2 = ‖F‖ ^ 2 / 2 := by
  have h := o.inner_ιMulti_twoVectorContraction_add_hodgeStar hkl hs F
  rw [← o.inner_hodgeStar_apply hkl] at h
  have h₁ : ⟪ιMulti ℝ 2 ![s, twoVectorContraction F s], F⟫ =
      ‖twoVectorContraction F s‖ ^ 2 := by
    rw [real_inner_comm, ← inner_twoVectorContraction_apply, real_inner_self_eq_norm_sq]
  rcases hF with hF | hF
  · rw [hF, inner_add_right, h₁, real_inner_self_eq_norm_sq] at h
    linarith
  · rw [hF, add_neg_cancel, inner_zero_right, inner_neg_left, real_inner_self_eq_norm_sq] at h
    linarith

/-- *The contraction by a self-dual or anti-self-dual two-vector is conformal*: in dimension
four, if $`\star F = \pm F` then $`\|u \lrcorner F\|^2 = (\|F\|^2 / 2) \|u\|^2`. -/
theorem norm_twoVectorContraction_apply_sq
    (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (u : V) :
    ‖twoVectorContraction F u‖ ^ 2 = ‖F‖ ^ 2 / 2 * ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hs : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu']
  have h := norm_twoVectorContraction_apply_sq_of_norm_eq_one o hkl hF hs
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_norm, inv_pow] at h
  field_simp at h ⊢
  linarith

/-- In dimension four, for $`\star F = \pm F`, the contraction by {lean}`F` scales inner products by
$`\|F\|^2 / 2`:
$`\langle u \lrcorner F, v \lrcorner F \rangle = (\|F\|^2 / 2) \langle u, v \rangle`. -/
theorem inner_twoVectorContraction_apply_twoVectorContraction_apply
    (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (u v : V) :
    ⟪twoVectorContraction F u, twoVectorContraction F v⟫ = ‖F‖ ^ 2 / 2 * ⟪u, v⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v, ← map_add]
  simp only [← sq, norm_twoVectorContraction_apply_sq o hkl hF]
  ring

/-- *The square of the contraction by a self-dual two-vector*: in dimension four, if
$`\star F = \pm F` then $`A^2 = -(\|F\|^2 / 2)` for $`A u = u \lrcorner F`. In an oriented
orthonormal coframe, with $`F = a (e^{12} + e^{34}) + b (e^{13} - e^{24}) + c (e^{14} + e^{23})`,
this is $`A^2 = -(a^2 + b^2 + c^2)`. -/
theorem twoVectorContraction_comp_self
    (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) :
    twoVectorContraction F ∘ₗ twoVectorContraction F = -(‖F‖ ^ 2 / 2) • LinearMap.id := by
  refine LinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [LinearMap.comp_apply, inner_twoVectorContraction_apply_left,
    inner_twoVectorContraction_apply_twoVectorContraction_apply o hkl hF]
  simp [real_inner_smul_left]

/-- *The compatible complex structure of a self-dual two-vector.* In dimension four, if
$`\star F = \pm F` and $`\|F\|^2 = 2`, the contraction $`J u = u \lrcorner F` squares to $`-1` and
satisfies $`g(u, v) = \omega(u, J v)`, where $`\omega(u, w) = \langle F, u \wedge w \rangle`. -/
theorem inner_eq_inner_ιMulti_twoVectorContraction
    (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (hF₂ : ‖F‖ ^ 2 = 2) (u v : V) :
    ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, twoVectorContraction F v]⟫ := by
  rw [← inner_twoVectorContraction_apply,
    inner_twoVectorContraction_apply_twoVectorContraction_apply o hkl hF, hF₂]
  ring

end Four

/-! ### The compatible complex structure of a self-dual two-vector -/

namespace AlmostComplexStructure

variable [Fact (finrank ℝ V = 4)] {o : Orientation ℝ V (Fin 4)} (hkl : 2 + 2 = finrank ℝ V)
  {F : ⋀[ℝ]^2 V}

/-- The *almost complex structure of a self-dual two-vector* {lean}`F` with $`\|F\|^2 = 2` in an
oriented four-dimensional inner product space: the contraction $`u \mapsto u \lrcorner F`, which
squares to $`-1` by {name}`TauCeti.twoVectorContraction_comp_self`. An anti-self-dual {lean}`F`,
with $`\star F = -F`, is self-dual for the opposite orientation, and is allowed too. It is the
unique almost complex structure with $`\langle u, v \rangle = \langle F, u \wedge J v \rangle`
({name}`TauCeti.inner_eq_inner_ιMulti_twoVectorContraction`,
{forward}`TauCeti.AlmostComplexStructure.eq_ofSelfDual`). -/
def ofSelfDual (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (hF₂ : ‖F‖ ^ 2 = 2) :
    AlmostComplexStructure V where
  toLinearMap := twoVectorContraction F
  square_neg := by
    rw [twoVectorContraction_comp_self o hkl hF, hF₂]
    ext u
    simp

variable {hkl}

/-- {name}`ofSelfDual` is the contraction by {lean}`F`. -/
theorem ofSelfDual_apply (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (hF₂ : ‖F‖ ^ 2 = 2)
    (u : V) : ofSelfDual hkl hF hF₂ u = twoVectorContraction F u :=
  (rfl)

/-- The underlying linear map of {name}`ofSelfDual` is the contraction by {lean}`F`. -/
@[simp]
theorem toLinearMap_ofSelfDual (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F)
    (hF₂ : ‖F‖ ^ 2 = 2) : (ofSelfDual hkl hF hF₂).toLinearMap = twoVectorContraction F :=
  (rfl)

/-- *{name}`ofSelfDual` is compatible with {lean}`F`*:
$`\langle u, v \rangle = \langle F, u \wedge J v \rangle`. -/
theorem inner_eq_inner_ιMulti_ofSelfDual_apply
    (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (hF₂ : ‖F‖ ^ 2 = 2) (u v : V) :
    ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, ofSelfDual hkl hF hF₂ v]⟫ :=
  inner_eq_inner_ιMulti_twoVectorContraction o hkl hF hF₂ u v

/-- {name}`ofSelfDual` is orthogonal. -/
theorem inner_ofSelfDual_apply_ofSelfDual_apply
    (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (hF₂ : ‖F‖ ^ 2 = 2) (u v : V) :
    ⟪ofSelfDual hkl hF hF₂ u, ofSelfDual hkl hF hF₂ v⟫ = ⟪u, v⟫ :=
  inner_apply_apply_of_inner_eq (inner_eq_inner_ιMulti_ofSelfDual_apply hF hF₂) u v

/-- {lean}`F` is the Kähler two-vector of {name}`ofSelfDual`. -/
@[simp]
theorem kahlerForm_ofSelfDual (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F)
    (hF₂ : ‖F‖ ^ 2 = 2) : (ofSelfDual hkl hF hF₂).kahlerForm = F :=
  kahlerForm_eq_of_inner_eq (inner_eq_inner_ιMulti_ofSelfDual_apply hF hF₂)

/-- *Uniqueness of the compatible complex structure*: an almost complex structure {lean}`J` with
$`\langle u, v \rangle = \langle F, u \wedge J v \rangle` is {name}`ofSelfDual`. -/
theorem eq_ofSelfDual (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (hF₂ : ‖F‖ ^ 2 = 2)
    {J : AlmostComplexStructure V} (hJ : ∀ u v, ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, J v]⟫) :
    J = ofSelfDual hkl hF hF₂ :=
  toLinearMap_injective (toLinearMap_eq_twoVectorContraction hJ)

/-- *The compatible complex structure of a self-dual two-vector of norm $`\sqrt{2}` is unique.* -/
theorem existsUnique_inner_eq_inner_ιMulti_apply
    (hF : o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) (hF₂ : ‖F‖ ^ 2 = 2) :
    ∃! J : AlmostComplexStructure V, ∀ u v, ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, J v]⟫ :=
  ⟨ofSelfDual hkl hF hF₂, inner_eq_inner_ιMulti_ofSelfDual_apply hF hF₂,
    fun _ hJ ↦ eq_ofSelfDual hF hF₂ hJ⟩

end AlmostComplexStructure

/-! ### Existence of compatible complex structures in dimension four -/

section Four

variable [Fact (finrank ℝ V = 4)] (o : Orientation ℝ V (Fin 4)) (hkl : 2 + 2 = finrank ℝ V)
  {F : ⋀[ℝ]^2 V}

/-- *Two-vectors with a compatible complex structure.* In dimension four, there is an almost complex
structure $`J` with $`g(u, v) = \omega(u, J v)`, where
$`\omega(u, w) = \langle F, u \wedge w \rangle`, if and only if {lean}`F` is self-dual or
anti-self-dual and $`\|F\|^2 = 2`. Such a $`J` is unique
({name}`TauCeti.AlmostComplexStructure.toLinearMap_eq_twoVectorContraction`). -/
theorem exists_almostComplexStructure_inner_eq_iff :
    (∃ J : AlmostComplexStructure V, ∀ u v, ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, J v]⟫) ↔
      (o.hodgeStar hkl F = F ∨ o.hodgeStar hkl F = -F) ∧ ‖F‖ ^ 2 = 2 :=
  ⟨fun ⟨_, hJ⟩ ↦ ⟨AlmostComplexStructure.hodgeStar_eq_or_eq_neg_of_inner_eq hJ o hkl,
    AlmostComplexStructure.norm_sq_eq_two_of_inner_eq hJ⟩, fun ⟨hF, hF₂⟩ ↦ ⟨.ofSelfDual hkl hF hF₂,
      AlmostComplexStructure.inner_eq_inner_ιMulti_ofSelfDual_apply hF hF₂⟩⟩

/-- *Compatible complex structures for the symplectic orientation.* In dimension four, let the
orientation be that of the two-form $`\omega(u, w) = \langle F, u \wedge w \rangle`, in the sense
that $`\operatorname{vol}(F \wedge F) = \langle \star F, F \rangle` is positive. Then there is an
almost complex structure $`J` with $`g(u, v) = \omega(u, J v)` if and only if $`\star F = F` and
$`\|F\| = \sqrt{2}`, that is $`\|F\|^2 = 2`. -/
theorem exists_almostComplexStructure_inner_eq_iff_of_pos (ho : 0 < ⟪o.hodgeStar hkl F, F⟫) :
    (∃ J : AlmostComplexStructure V, ∀ u v, ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, J v]⟫) ↔
      o.hodgeStar hkl F = F ∧ ‖F‖ ^ 2 = 2 := by
  rw [exists_almostComplexStructure_inner_eq_iff o hkl]
  refine ⟨fun ⟨hF, hF₂⟩ ↦ ⟨hF.resolve_right fun h ↦ ?_, hF₂⟩, fun ⟨hF, hF₂⟩ ↦ ⟨Or.inl hF, hF₂⟩⟩
  rw [h, inner_neg_left, real_inner_self_eq_norm_sq] at ho
  have := sq_nonneg ‖F‖
  linarith

end Four

namespace AlmostComplexStructure

variable [Fact (finrank ℝ V = 4)] {o : Orientation ℝ V (Fin 4)} {hkl : 2 + 2 = finrank ℝ V}
  {F : ⋀[ℝ]^2 V}

/-- *A two-vector with a compatible complex structure is self-dual* for its symplectic orientation:
if $`\langle u, v \rangle = \langle F, u \wedge J v \rangle` and $`\langle \star F, F \rangle > 0`,
then $`\star F = F`. -/
theorem hodgeStar_eq_self_of_inner_eq {J : AlmostComplexStructure V}
    (hJ : ∀ u v, ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, J v]⟫) (hpos : 0 < ⟪o.hodgeStar hkl F, F⟫) :
    o.hodgeStar hkl F = F :=
  ((exists_almostComplexStructure_inner_eq_iff_of_pos o hkl hpos).1 ⟨J, hJ⟩).1

/-- *A compatible complex structure has a positively oriented unitary frame* for the symplectic
orientation: if $`\langle u, v \rangle = \langle F, u \wedge J v \rangle` and
$`\langle \star F, F \rangle > 0`, then some positively oriented orthonormal basis $`e` has
$`J e_0 = e_1` and $`J e_2 = e_3`. So the complex orientation of {lean}`J` is the symplectic
orientation of {lean}`F`. -/
theorem exists_orthonormalBasis_of_inner_eq {J : AlmostComplexStructure V}
    (hJ : ∀ u v, ⟪u, v⟫ = ⟪F, ιMulti ℝ 2 ![u, J v]⟫) (hpos : 0 < ⟪o.hodgeStar hkl F, F⟫) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      e.toBasis.orientation = o ∧ J (e 0) = e 1 ∧ J (e 2) = e 3 := by
  set b := o.finOrthonormalBasis (by norm_num) (Fact.out : finrank ℝ V = 4)
  obtain ⟨e, -, h₀, h₂⟩ :=
    exists_unitary_orthonormalBasis_of_norm_eq_one (inner_apply_apply_of_inner_eq hJ)
      (b.orthonormal.1 0)
  refine ⟨e, ?_, h₀, h₂⟩
  -- For the opposite orientation `F` would be both self-dual and anti-self-dual, so `F = 0`.
  rcases Orientation.eq_or_eq_neg e.toBasis.orientation o
      ((Nat.card_fin 4).trans (Fact.out : finrank ℝ V = 4).symm) with he | he
  · exact he
  · have h := hodgeStar_kahlerForm h₀ h₂ hkl he
    rw [kahlerForm_eq_of_inner_eq hJ, Orientation.hodgeStar_neg_orientation,
      hodgeStar_eq_self_of_inner_eq hJ hpos] at h
    have hF : F = 0 := by linear_combination (norm := module) (-2⁻¹ : ℝ) • h
    have := norm_sq_eq_two_of_inner_eq hJ
    simp [hF] at this

/-- {name}`ofSelfDual` has a positively oriented unitary frame: its complex orientation is the given
one. -/
theorem exists_orthonormalBasis_ofSelfDual (hF : o.hodgeStar hkl F = F) (hF₂ : ‖F‖ ^ 2 = 2) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ V, e.toBasis.orientation = o ∧
      ofSelfDual hkl (.inl hF) hF₂ (e 0) = e 1 ∧ ofSelfDual hkl (.inl hF) hF₂ (e 2) = e 3 :=
  exists_orthonormalBasis_of_inner_eq (inner_eq_inner_ιMulti_ofSelfDual_apply (.inl hF) hF₂)
    (by rw [hF, real_inner_self_eq_norm_sq, hF₂]; norm_num)

end AlmostComplexStructure

end TauCeti
