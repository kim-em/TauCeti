/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal subspaces and null hyperplanes

Let $`b` be a bilinear form on a finite-dimensional space $`V` over a linearly ordered field. For
nondegenerate reflexive $`b`, Mathlib supplies $`\dim W + \dim W^{\perp} = \dim V` and
$`(W^{\perp})^{\perp} = W`; for reflexive $`b` whose restriction $`b|W` is nondegenerate, it gives
$`V = W \oplus W^{\perp}`. The radical $`W \cap W^{\perp}` of $`b|W`
({name}`LinearMap.BilinForm.map_subtype_ker_restrict_eq_inf_orthogonal`) and the additivity of the
inertia indices over $`W` and $`W^{\perp}`
({name}`LinearMap.BilinForm.sigPos_toQuadraticMap_eq_add_restrict_orthogonal`) are in the general
orthogonal-complement and signature files. This file treats hyperplanes.

For a reflexive form and a vector $`x` of nonzero square, the inertia indices of $`b` split over the
line $`K x` and the hyperplane $`x^{\perp}`, so a vector of negative square gives $`x^{\perp}` the
indices $`(p, q - 1)` and one of positive square $`(p - 1, q)`, where $`(p, q)` are the indices of
$`b`.

For a nondegenerate $`b` and a covector $`\xi`, write
$`\xi^\sharp = (b.\operatorname{toDual}(hb))^{-1}(\xi)` for the vector with $`b(\xi^\sharp) = \xi`.
Then $`\ker \xi = (K \xi^\sharp)^{\perp}`. The remaining results need $`b` reflexive as well as
nondegenerate. Then $`(\ker \xi)^{\perp} = K \xi^\sharp`; for $`\xi \ne 0`, the restriction of $`b`
to the hyperplane $`\ker \xi` is degenerate exactly when $`\xi^\sharp` is null, and then its radical
is the line $`K \xi^\sharp`. A negative normal ($`b(\xi^\sharp, \xi^\sharp) < 0`) gives $`\ker \xi`
the indices $`(p, q - 1)` and a positive normal $`(p - 1, q)`. For symmetric nondegenerate $`b`, a
null normal gives $`(p - 1, q - 1)`; these are also the indices of the quotient of $`\ker \xi` by
its radical, by {name}`QuadraticForm.sigPos_lift_radical` and
{name}`QuadraticForm.sigNeg_lift_radical`.

## Main results

* {forward}`LinearMap.BilinForm.sigPos_sigNeg_eq_add_restrict_orthogonal_span`: for $`b x x \ne 0`,
  the indices of $`b` split over $`K x` and $`x^{\perp}`.
* {forward}`LinearMap.BilinForm.sigPos_sigNeg_restrict_orthogonal_span_of_neg` and
  {forward}`LinearMap.BilinForm.sigPos_sigNeg_restrict_orthogonal_span_of_pos`: the indices of
  $`x^{\perp}` for a vector $`x` of negative or positive square.
* {forward}`LinearMap.BilinForm.ker_eq_orthogonal_span_toDual_symm` and
  {forward}`LinearMap.BilinForm.orthogonal_ker_eq_span_toDual_symm`:
  $`\ker \xi = (K \xi^\sharp)^{\perp}` and $`(\ker \xi)^{\perp} = K \xi^\sharp`.
* {forward}`LinearMap.BilinForm.restrict_ker_nondegenerate_iff` and
  {forward}`LinearMap.BilinForm.map_subtype_ker_restrict_ker_eq_span`: $`b|\ker \xi` is degenerate
  iff $`\xi^\sharp` is null, and then its radical is $`K \xi^\sharp`.
* {forward}`LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_neg`,
  {forward}`LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_pos` and
  {forward}`LinearMap.BilinForm.sigPos_sigNeg_restrict_ker_of_null`: the indices of $`\ker \xi` for
  a negative, positive or null normal.
-/

public section

open Module QuadraticMap

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {b : LinearMap.BilinForm K V}

section Index

variable [LinearOrder K] [IsStrictOrderedRing K] [FiniteDimensional K V]

/-- For a reflexive form and a vector {lean}`x` of nonzero square, each inertia index of {lean}`b`
is the sum of those of the line $`K x` and of the hyperplane $`x^{\perp}`. -/
theorem sigPos_sigNeg_eq_add_restrict_orthogonal_span (hb : b.IsRefl) {x : V} (hx : b x x ≠ 0) :
    sigPos b.toQuadraticMap = sigPos (b.restrict (K ∙ x)).toQuadraticMap +
        sigPos (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap ∧
      sigNeg b.toQuadraticMap = sigNeg (b.restrict (K ∙ x)).toQuadraticMap +
        sigNeg (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap := by
  have hW : (b.restrict (K ∙ x)).Nondegenerate :=
    b.nondegenerate_restrict_of_disjoint_orthogonal hb
      (isCompl_span_singleton_orthogonal hx).disjoint
  exact ⟨sigPos_toQuadraticMap_eq_add_restrict_orthogonal hb hW,
    sigNeg_toQuadraticMap_eq_add_restrict_orthogonal hb hW⟩

/-- For a reflexive form and a vector {lean}`x` of negative square, the hyperplane $`x^{\perp}`
keeps the positive index of {lean}`b` and has negative index one less. -/
theorem sigPos_sigNeg_restrict_orthogonal_span_of_neg (hb : b.IsRefl) {x : V} (hx : b x x < 0) :
    sigPos (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap = sigPos b.toQuadraticMap ∧
      sigNeg (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_eq_add_restrict_orthogonal_span hb hx.ne
  obtain ⟨h0, h1⟩ := sigPos_sigNeg_restrict_span_of_neg hx
  omega

/-- For a reflexive form and a vector {lean}`x` of positive square, the hyperplane $`x^{\perp}` has
positive index one less than {lean}`b` and keeps its negative index. -/
theorem sigPos_sigNeg_restrict_orthogonal_span_of_pos (hb : b.IsRefl) {x : V} (hx : 0 < b x x) :
    sigPos (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (b.orthogonal (K ∙ x))).toQuadraticMap = sigNeg b.toQuadraticMap := by
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_eq_add_restrict_orthogonal_span hb hx.ne'
  obtain ⟨h0, h1⟩ := sigPos_sigNeg_restrict_span_of_pos hx
  omega

end Index

section Covector

variable [FiniteDimensional K V] (hb : b.Nondegenerate)

include hb in
/-- The kernel of a covector {lean}`ξ` is the orthogonal complement of $`\xi^\sharp`. -/
theorem ker_eq_orthogonal_span_toDual_symm (ξ : Module.Dual K V) :
    LinearMap.ker ξ = b.orthogonal (K ∙ (b.toDual hb).symm ξ) := by
  rw [orthogonal_span_singleton_eq_toLin_ker]
  exact congrArg LinearMap.ker ((b.toDual hb).apply_symm_apply ξ).symm

include hb in
/-- The orthogonal complement of the kernel of a covector {lean}`ξ` is the line $`K \xi^\sharp`. -/
theorem orthogonal_ker_eq_span_toDual_symm (hr : b.IsRefl) (ξ : Module.Dual K V) :
    b.orthogonal (LinearMap.ker ξ) = K ∙ (b.toDual hb).symm ξ := by
  rw [ker_eq_orthogonal_span_toDual_symm hb, orthogonal_orthogonal hb hr]

include hb in
/-- The restriction of a reflexive nondegenerate form to the kernel of a nonzero covector {lean}`ξ`
is nondegenerate exactly when $`\xi^\sharp` is not null. -/
theorem restrict_ker_nondegenerate_iff (hr : b.IsRefl) {ξ : Module.Dual K V} (hξ : ξ ≠ 0) :
    (b.restrict (LinearMap.ker ξ)).Nondegenerate ↔
      b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) ≠ 0 := by
  rw [restrict_nondegenerate_iff_isCompl_orthogonal hr, orthogonal_ker_eq_span_toDual_symm hb hr]
  refine ⟨fun h hxx ↦ ?_, fun hxx ↦ ?_⟩
  · have hmem : (b.toDual hb).symm ξ ∈ LinearMap.ker ξ := by
      rwa [LinearMap.mem_ker, ← apply_toDual_symm_apply (hB := hb) ξ]
    have h0 := (Submodule.disjoint_def.mp h.disjoint) _ hmem (Submodule.mem_span_singleton_self _)
    exact hξ (by simpa using h0)
  · rw [ker_eq_orthogonal_span_toDual_symm hb]
    exact (isCompl_span_singleton_orthogonal hxx).symm

include hb in
/-- When $`\xi^\sharp` is null, the radical of the restriction of a reflexive nondegenerate form to
the kernel of {lean}`ξ` is the line $`K \xi^\sharp`. -/
theorem map_subtype_ker_restrict_ker_eq_span (hr : b.IsRefl) {ξ : Module.Dual K V}
    (hxx : b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) = 0) :
    (LinearMap.ker (b.restrict (LinearMap.ker ξ))).map (LinearMap.ker ξ).subtype =
      K ∙ (b.toDual hb).symm ξ := by
  rw [map_subtype_ker_restrict_eq_inf_orthogonal hr, orthogonal_ker_eq_span_toDual_symm hb hr,
    inf_eq_right, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
    ← apply_toDual_symm_apply (hB := hb) ξ]
  exact hxx

variable [LinearOrder K] [IsStrictOrderedRing K]

include hb in
/-- *Negative normal.* If $`\xi^\sharp` has negative square, the kernel of {lean}`ξ` keeps the
positive index of a reflexive nondegenerate form and has negative index one less. -/
theorem sigPos_sigNeg_restrict_ker_of_neg (hr : b.IsRefl) {ξ : Module.Dual K V}
    (hxx : b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) < 0) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  rw [ker_eq_orthogonal_span_toDual_symm hb ξ]
  exact sigPos_sigNeg_restrict_orthogonal_span_of_neg hr hxx

include hb in
/-- *Positive normal.* If $`\xi^\sharp` has positive square, the kernel of {lean}`ξ` has positive
index one less than a reflexive nondegenerate form and keeps its negative index. -/
theorem sigPos_sigNeg_restrict_ker_of_pos (hr : b.IsRefl) {ξ : Module.Dual K V}
    (hxx : 0 < b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ)) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap := by
  rw [ker_eq_orthogonal_span_toDual_symm hb ξ]
  exact sigPos_sigNeg_restrict_orthogonal_span_of_pos hr hxx

include hb in
/-- *Null normal.* If $`\xi \ne 0` and $`\xi^\sharp` is null, the kernel of {lean}`ξ` has both
indices one less than a symmetric nondegenerate form. These are also the indices of the quotient of
the kernel by its radical $`K \xi^\sharp` ({name}`QuadraticForm.sigPos_lift_radical`,
{name}`QuadraticForm.sigNeg_lift_radical`). -/
theorem sigPos_sigNeg_restrict_ker_of_null (hs : b.IsSymm) {ξ : Module.Dual K V} (hξ : ξ ≠ 0)
    (hxx : b ((b.toDual hb).symm ξ) ((b.toDual hb).symm ξ) = 0) :
    sigPos (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigPos b.toQuadraticMap - 1 ∧
      sigNeg (b.restrict (LinearMap.ker ξ)).toQuadraticMap = sigNeg b.toQuadraticMap - 1 := by
  have hx0 : (b.toDual hb).symm ξ ≠ 0 := by simpa using hξ
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hpq := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (hb.toQuadraticMap (isSymm_iff_flip.mp hs))
  have hkerdim := Module.Dual.finrank_ker_add_one_of_ne_zero hξ
  have hlp := QuadraticForm.sigPos_le_sigPos_restrict_add b.toQuadraticMap (LinearMap.ker ξ)
  have hln := QuadraticForm.sigNeg_le_sigNeg_restrict_add b.toQuadraticMap (LinearMap.ker ξ)
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (b.restrict (LinearMap.ker ξ)).toQuadraticMap)
  rw [BilinForm.radical_toQuadraticMap _ (hs.restrict _)] at hsum
  have hrad : finrank K (LinearMap.ker (b.restrict (LinearMap.ker ξ))) = 1 := by
    rw [← Submodule.finrank_map_subtype_eq, map_subtype_ker_restrict_ker_eq_span hb hs.isRefl hxx,
      finrank_span_singleton hx0]
  have heq : (b.restrict (LinearMap.ker ξ)).toQuadraticMap =
      b.toQuadraticMap.restrict (LinearMap.ker ξ) := by
    ext
    simp
  rw [heq] at hsum ⊢
  omega

end Covector

end LinearMap.BilinForm
