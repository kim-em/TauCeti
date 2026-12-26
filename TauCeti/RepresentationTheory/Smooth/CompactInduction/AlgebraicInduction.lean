/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Compact induction from an open subgroup is algebraic induction

Let $`H` be an open subgroup of a topological group $`G` and $`\sigma` a smooth representation of
$`H` over a commutative ring $`A`. Mathlib's algebraic induction $`\operatorname{ind}(H, \sigma)` is
the coinvariants $`(A[G] \otimes \sigma)_H`. This file identifies it with the compact induction the
representation {name}`Representation.compactInduction` of $`\sigma`, which consists of the smooth
functions $`f` on $`G` with $`f(h g) = \sigma(h)(f(g))` whose support is compact modulo $`H`. The
map from compact induction is the extension
{name}`Representation.IntertwiningMap.compactInductionLift` of $`w \mapsto [1 \otimes w]`, which
sums over the finitely many cosets $`H x` in the support of a function.

Both sides are characterized by Frobenius reciprocity: the map out of the algebraic induction is the
adjoint of the identity-coset embedding of $`\sigma`, and the map out of compact induction is its
extension {name}`Representation.IntertwiningMap.compactInductionLift` of the class $`[1 \otimes w]`.

## Main definitions

* {forward}`Representation.indToCompactInduction`: the intertwining map
  $`[x \otimes w] \mapsto x^{-1} \cdot 1_H w`, where $`1_H w` is the identity-coset vector of $`w`.
* {forward}`Representation.compactInductionToInd`: the intertwining map out of compact induction
  that sends the identity-coset vector of $`w` to $`[1 \otimes w]`.
* {forward}`Representation.compactInductionEquivInd`: the equivalence of representations of $`G`
  between compact induction and algebraic induction.

## Main results

* {forward}`Representation.indToCompactInduction_mk`: the value of
  {forward (full := Representation.indToCompactInduction)}`indToCompactInduction` on a class.
* {forward}`Representation.compactInductionToInd_compactInductionOfSmooth`,
  {forward}`Representation.compactInductionToInd_compactInductionUnit`: the value of
  {forward (full := Representation.compactInductionToInd)}`compactInductionToInd` on an
  identity-coset vector.
* {forward}`Representation.compactInductionToInd_eq_sum`: the explicit formula for
  {forward (full := Representation.compactInductionToInd)}`compactInductionToInd` as a finite sum
  over cosets.
* {forward}`Representation.compactInductionToInd_natural`:
  {forward (full := Representation.compactInductionToInd)}`compactInductionToInd` is natural in
  $`\sigma`.
* {forward}`Representation.indToCompactInduction_comp_compactInductionToInd`,
  {forward}`Representation.compactInductionToInd_comp_indToCompactInduction`: the two comparison
  maps are inverse to each other.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §2.4, Theorem 2.4.1(d).
* C. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, Grundlehren der
  mathematischen Wissenschaften *335*, Springer (2006), §2.5.
-/

public section

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {H : Subgroup G}
  {σ : Representation A H V} {τ : Representation A H W}

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth σ]

/-- The comparison map from algebraic induction $`(A[G] \otimes \sigma)_H` to compact induction. It
is the extension {name}`IndV.lift` to algebraic induction of the identity-coset embedding
{name}`compactInductionUnit` of {lean}`σ`, and sends $`[x \otimes w]` to the translate of the
identity-coset vector of $`w` by $`x^{-1}`. -/
noncomputable def indToCompactInduction (hH : IsOpen (H : Set G)) :
    (σ.ind H.subtype).IntertwiningMap σ.compactInduction.toRepresentation where
  toLinearMap := IndV.lift (B := σ.compactInduction.toSubmodule)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g
  isIntertwining' := IndV.lift_comp_ind (B := σ.compactInduction.toSubmodule)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g

/-- The comparison map from algebraic induction sends $`[x \otimes w]` to the translate by $`x^{-1}`
of the identity-coset vector of {lean}`w`. -/
theorem indToCompactInduction_mk (hH : IsOpen (H : Set G)) (x : G) (w : V) :
    indToCompactInduction hH (IndV.mk H.subtype σ x w) =
      σ.compactInduction.toRepresentation x⁻¹ (compactInductionUnit hH w) := by
  rw [indToCompactInduction, IntertwiningMap.coe_mk]
  exact IndV.lift_mk (B := σ.compactInduction.toSubmodule) (ρ := σ)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    (fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g) x w

/-- The comparison map on a generator of algebraic induction, in the form that {tactic}`simp` uses:
{name}`IndV.mk` is an abbreviation that {tactic}`simp` unfolds to the class of a pure tensor. -/
@[simp]
theorem indToCompactInduction_coinvariantsMk (hH : IsOpen (H : Set G)) (x : G) (w : V) :
    indToCompactInduction hH (Coinvariants.mk
        (Representation.tprod (MonoidHom.comp (leftRegular A G) H.subtype) σ)
        (MonoidAlgebra.single x 1 ⊗ₜ[A] w)) =
      σ.compactInduction.toRepresentation x⁻¹ (compactInductionUnit hH w) :=
  indToCompactInduction_mk hH x w

/-- The comparison map from compact induction to algebraic induction. It is the extension
{name (full := Representation.IntertwiningMap.compactInductionLift)}`compactInductionLift` to
compact induction of the embedding $`w \mapsto [1 \otimes w]`. -/
noncomputable def compactInductionToInd (hH : IsOpen (H : Set G)) :
    σ.compactInduction.toRepresentation.IntertwiningMap (σ.ind H.subtype) :=
  IntertwiningMap.compactInductionLift (τ := σ) (ρ := σ.ind H.subtype)
    { toLinearMap := IndV.mk H.subtype σ 1
      isIntertwining' g := LinearMap.ext fun w ↦ (ind_apply_map_mk_one H.subtype σ g w).symm } hH

omit [IsSmooth σ] in
/-- The comparison map from compact induction sends the identity-coset vector of a vector {lean}`w`
with open stabilizer to $`[1 \otimes w]`. The representation {lean}`σ` need not be smooth. -/
@[simp]
theorem compactInductionToInd_compactInductionOfSmooth (hH : IsOpen (H : Set G)) {w : V}
    (hw : IsOpen (σ.stabilizer w : Set H)) :
    compactInductionToInd hH (compactInductionOfSmooth hH hw) = IndV.mk H.subtype σ 1 w := by
  rw [compactInductionToInd, IntertwiningMap.compactInductionLift_apply_compactInductionOfSmooth,
    IntertwiningMap.coe_mk]

/-- The comparison map from compact induction sends the identity-coset vector of {lean}`w` to
$`[1 \otimes w]`. -/
@[simp]
theorem compactInductionToInd_compactInductionUnit (hH : IsOpen (H : Set G)) (w : V) :
    compactInductionToInd hH (compactInductionUnit hH w) = IndV.mk H.subtype σ 1 w := by
  rw [compactInductionUnit_apply hH w (IsSmooth.isOpen_stabilizer w),
    compactInductionToInd_compactInductionOfSmooth]

omit [IsSmooth σ] in
/-- *The explicit formula.* The comparison map from compact induction sends a function {lean}`v` to
the finite sum $`\sum [x^{-1} \otimes v(x^{-1})]` over representatives $`x` of the cosets $`x H`
with $`v (x^{-1}) \ne 0`. In Mathlib's convention $`[x^{-1} \otimes w]` is the class that is written
$`x \otimes w` in $`A[G] \otimes_{A[H]} \sigma`. -/
theorem compactInductionToInd_eq_sum (hH : IsOpen (H : Set G))
    (v : σ.compactInduction.toSubmodule) :
    compactInductionToInd hH v = ∑ q ∈ (finite_coindSupport_of_isOpen hH v).toFinset,
      IndV.mk H.subtype σ q.out⁻¹ (v.val.val q.out⁻¹) := by
  conv_lhs => rw [compactInduction_eq_sum_translate_compactInductionOfSmooth hH v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [IntertwiningMap.isIntertwining, compactInductionToInd_compactInductionOfSmooth, ind_mk,
    one_mul]

/-- The comparison map to algebraic induction followed by the comparison map back is the identity of
compact induction. -/
@[simp]
theorem indToCompactInduction_comp_compactInductionToInd (hH : IsOpen (H : Set G)) :
    (indToCompactInduction hH).comp (compactInductionToInd hH) =
      IntertwiningMap.id σ.compactInduction.toRepresentation := by
  refine IntertwiningMap.compactInduction_ext hH fun w hw ↦ ?_
  rw [← compactInductionUnit_apply hH w hw, IntertwiningMap.comp_apply,
    compactInductionToInd_compactInductionUnit, indToCompactInduction_mk]
  simp

/-- The comparison map to compact induction followed by the comparison map back is the identity of
algebraic induction. -/
@[simp]
theorem compactInductionToInd_comp_indToCompactInduction (hH : IsOpen (H : Set G)) :
    (compactInductionToInd hH).comp (indToCompactInduction hH) =
      IntertwiningMap.id (σ.ind H.subtype) := by
  -- Algebraic induction is spanned by the classes `⟦x ⊗ w⟧`.
  refine IntertwiningMap.ext (IndV.hom_ext H.subtype σ fun x ↦ LinearMap.ext fun w ↦ ?_)
  have h : compactInductionToInd hH (indToCompactInduction hH (IndV.mk H.subtype σ x w)) =
      IndV.mk H.subtype σ x w := by
    rw [indToCompactInduction_mk, IntertwiningMap.isIntertwining,
      compactInductionToInd_compactInductionUnit, ind_mk, one_mul, inv_inv]
  simpa using h

/-- The comparison map from algebraic induction is a left inverse of the one from compact
induction. -/
@[simp]
theorem indToCompactInduction_compactInductionToInd (hH : IsOpen (H : Set G))
    (f : σ.compactInduction.toSubmodule) :
    indToCompactInduction hH (compactInductionToInd hH f) = f :=
  DFunLike.congr_fun (indToCompactInduction_comp_compactInductionToInd hH) f

/-- The comparison map from compact induction is a left inverse of the one from algebraic
induction. -/
@[simp]
theorem compactInductionToInd_indToCompactInduction (hH : IsOpen (H : Set G))
    (z : IndV H.subtype σ) :
    compactInductionToInd hH (indToCompactInduction hH z) = z :=
  DFunLike.congr_fun (compactInductionToInd_comp_indToCompactInduction hH) z

/-- *Compact induction from an open subgroup is algebraic induction.* For an open subgroup {lean}`H`
of {lean}`G` and a smooth representation {lean}`σ` of {lean}`H` over a commutative ring, compact
induction $`c-\operatorname{Ind}_H^G \sigma` is equivalent, as a representation of {lean}`G`, to
Mathlib's algebraic induction $`(A[G] \otimes \sigma)_H` along {lean}`H.subtype`. The forward map is
{name}`compactInductionToInd`. -/
noncomputable def compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    σ.compactInduction.toRepresentation.Equiv (σ.ind H.subtype) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (compactInductionToInd hH).toLinearMap
      (indToCompactInduction hH).toLinearMap
      (congrArg IntertwiningMap.toLinearMap (compactInductionToInd_comp_indToCompactInduction hH))
      (congrArg IntertwiningMap.toLinearMap
        (indToCompactInduction_comp_compactInductionToInd hH)))
    fun g ↦ (compactInductionToInd hH).isIntertwining' g

/-- The equivalence is the comparison map {name}`compactInductionToInd`. -/
@[simp]
theorem coe_compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    ⇑(compactInductionEquivInd (σ := σ) hH) = compactInductionToInd hH :=
  (rfl)

/-- The inverse of the equivalence is the comparison map {name}`indToCompactInduction`. -/
@[simp]
theorem coe_compactInductionEquivInd_symm (hH : IsOpen (H : Set G)) :
    ⇑(compactInductionEquivInd (σ := σ) hH).symm = indToCompactInduction hH :=
  (rfl)

/-- As an intertwining map, the equivalence is the comparison map {name}`compactInductionToInd`. -/
@[simp]
theorem toIntertwiningMap_compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    (compactInductionEquivInd (σ := σ) hH).toIntertwiningMap = compactInductionToInd hH :=
  (rfl)

/-- As an intertwining map, the inverse of the equivalence is the comparison map
{name}`indToCompactInduction`. -/
@[simp]
theorem toIntertwiningMap_compactInductionEquivInd_symm (hH : IsOpen (H : Set G)) :
    (compactInductionEquivInd (σ := σ) hH).symm.toIntertwiningMap = indToCompactInduction hH :=
  (rfl)

omit [IsSmooth σ] in
/-- *Naturality in {lean}`σ`.* The comparison map from compact induction to algebraic induction
commutes with an intertwining map $`\varphi : \sigma \to \tau`, acting by
{lean}`compactInductionMap φ` on compact induction and by {name}`IntertwiningMap.ind` on algebraic
induction. The representations {lean}`σ` and {lean}`τ` need not be smooth. -/
theorem compactInductionToInd_natural (hH : IsOpen (H : Set G)) (φ : σ.IntertwiningMap τ) :
    (compactInductionToInd hH).comp (compactInductionMap φ) =
      (φ.ind H.subtype).comp (compactInductionToInd hH) := by
  refine IntertwiningMap.compactInduction_ext hH fun w hw ↦ ?_
  have hw' : IsOpen (τ.stabilizer (φ w) : Set H) := Subgroup.isOpen_mono (φ.stabilizer_le w) hw
  rw [IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
    compactInductionMap_compactInductionOfSmooth hH φ hw hw',
    compactInductionToInd_compactInductionOfSmooth, compactInductionToInd_compactInductionOfSmooth]
  exact (IntertwiningMap.ind_mk H.subtype φ 1 w).symm

end Representation
