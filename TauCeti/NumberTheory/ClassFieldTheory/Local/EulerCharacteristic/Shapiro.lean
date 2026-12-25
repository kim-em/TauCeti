/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed field in the finite-quotient Shapiro argument

Let $`V` be an open normal subgroup of the absolute Galois group $`G_F` and let $`C` be a subgroup
of the finite quotient $`G_F / V`. The subgroup of $`G_F` relevant to Shapiro's lemma is the
preimage of $`C`. This file constructs its fixed field $`\operatorname{shapiroField}(F, V, C)` and
proves

$$`[\operatorname{shapiroField}(F, V, C) : F] = [G_F / V : C].`

Consequently, induction from $`C` multiplies both dimension and the exponent in the cardinality of
a finite-vector-space coefficient module by this field degree. The degree formula in a scalar
tower gives the arithmetic factor used in the local Euler-characteristic argument.

The cohomological comparison itself is
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.FiniteQuotient")}`ContinuousCohomology.indInflationShapiroIso`;
this file supplies its fixed-field and coefficient- size interpretation.

## Main definitions

* {forward (full := TauCeti.ClassFieldTheory.shapiroOpenSubgroup)}`shapiroOpenSubgroup`: the
  preimage of $`C` in $`G_F`.
* {forward (full := TauCeti.ClassFieldTheory.shapiroField)}`shapiroField`: the fixed field of that
  preimage in an algebraic closure of $`F`.
* {forward (full := TauCeti.ClassFieldTheory.shapiroFieldEmbedding)}`shapiroFieldEmbedding`: its
  inclusion into the separable closure $`F^s`.

## Main results

* {forward (full := TauCeti.ClassFieldTheory.fixingSubgroup_shapiroField)}`fixingSubgroup_shapiroField`:
  the Shapiro fixed field is fixed exactly by the preimage of $`C`.
* {forward (full := TauCeti.ClassFieldTheory.finrank_shapiroField)}`finrank_shapiroField`: the
  fixed-field degree is the index of $`C`.
* {forward (full := TauCeti.ClassFieldTheory.index_eq_finrank_of_range_absoluteGaloisGroupExtend_eq_comap)}`index_eq_finrank_of_range_absoluteGaloisGroupExtend_eq_comap`:
  more generally, the index of $`C` is the degree of any finite extension whose absolute Galois
  group is the preimage of $`C`.
* {forward (full := TauCeti.ClassFieldTheory.range_absoluteGaloisGroupExtend_shapiroFieldEmbedding)}`range_absoluteGaloisGroupExtend_shapiroFieldEmbedding`:
  the absolute Galois group of the Shapiro fixed field, embedded in $`G_F` along
  {forward (full := TauCeti.ClassFieldTheory.shapiroFieldEmbedding)}`shapiroFieldEmbedding`, is the
  preimage of $`C`.
* {forward (full := TauCeti.ClassFieldTheory.finrank_ind_eq_finrank_shapiroField_mul)}`finrank_ind_eq_finrank_shapiroField_mul`:
  induction scales coefficient dimension by that degree.
* {forward (full := TauCeti.ClassFieldTheory.natCard_ind_eq_pow_finrank_shapiroField_mul)}`natCard_ind_eq_pow_finrank_shapiroField_mul`:
  the corresponding coefficient-cardinality formula over a prime field.
* {forward (full := TauCeti.ClassFieldTheory.finrank_base_shapiroField)}`finrank_base_shapiroField`:
  the degree formula in a finite scalar tower.
* {forward (full := TauCeti.ClassFieldTheory.finrank_base_mul_finrank_ind_eq_shapiroField)}`finrank_base_mul_finrank_ind_eq_shapiroField`:
  the equality of arithmetic exponents on the two sides of Shapiro's lemma.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, §VII.3,
  proof of (7.3.1).
* J. S. Milne, _Arithmetic Duality Theorems_, I, proof of Theorem 2.8.
-/

public section

namespace TauCeti.ClassFieldTheory

universe u v w

variable (F : Type u) [Field F]
  (V : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
  (C : Subgroup (Field.absoluteGaloisGroup F ⧸ V.toSubgroup))

/-- The open subgroup of $`G_F` obtained as the preimage of $`C \le G_F / V`. -/
noncomputable def shapiroOpenSubgroup : OpenSubgroup (Field.absoluteGaloisGroup F) :=
  (⟨C, by exact isOpen_discrete _⟩ : OpenSubgroup _).comap
    (QuotientGroup.mk' V.toSubgroup)
    QuotientGroup.continuous_mk

@[simp]
theorem shapiroOpenSubgroup_toSubgroup :
    (shapiroOpenSubgroup F V C).toSubgroup =
      C.comap (QuotientGroup.mk' V.toSubgroup) :=
  OpenSubgroup.toSubgroup_comap _ _ _

/-- The fixed field in an algebraic closure of the subgroup used by finite-quotient Shapiro. -/
noncomputable def shapiroField : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.fixedField (shapiroOpenSubgroup F V C).toSubgroup

/-- {lean}`shapiroField F V C` is the fixed field of {lean}`shapiroOpenSubgroup F V C`. -/
theorem shapiroField_def :
    shapiroField F V C = IntermediateField.fixedField (shapiroOpenSubgroup F V C).toSubgroup := by
  rw [shapiroField]

/-- An element lies in the Shapiro fixed field iff it is fixed by every element of $`G_F` whose
image in $`G_F / V` lies in {lean}`C`. -/
@[simp]
theorem mem_shapiroField {x : AlgebraicClosure F} :
    x ∈ shapiroField F V C ↔
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (QuotientGroup.mk (σ : Field.absoluteGaloisGroup F) :
          Field.absoluteGaloisGroup F ⧸ V.toSubgroup) ∈ C → σ x = x := by
  rw [shapiroField_def]
  -- `Gal(AlgebraicClosure F/F)` and `G_F` carry different (defeq) group instances, so the
  -- membership condition cannot be rewritten by `simp`; it holds by `Subgroup.mem_comap`.
  exact IntermediateField.mem_fixedField_iff _ x

/-- The index of the preimage of {lean}`C` in $`G_F` is the index of {lean}`C` in the finite
quotient. -/
theorem shapiroOpenSubgroup_index :
    (shapiroOpenSubgroup F V C).toSubgroup.index = C.index := by
  rw [shapiroOpenSubgroup_toSubgroup]
  exact C.index_comap_of_surjective (QuotientGroup.mk'_surjective V.toSubgroup)

variable {F V C} in
/-- *The index of {lean}`C` is the degree of a field whose absolute Galois group is the preimage of
{lean}`C`.* If $`L/F` is a finite extension embedded by {lean}`σ` and the image of $`G_L` in $`G_F`
is the preimage of {lean}`C`, then $`[G_F / V : C] = [L : F]`. -/
theorem index_eq_finrank_of_range_absoluteGaloisGroupExtend_eq_comap {L : Type*} [Field L]
    [Algebra F L] [FiniteDimensional F L] {σ : L →ₐ[F] SeparableClosure F}
    (hσ : (absoluteGaloisGroupExtend F L σ).range = C.comap (QuotientGroup.mk' V.toSubgroup)) :
    C.index = Module.finrank F L := by
  rw [← shapiroOpenSubgroup_index, shapiroOpenSubgroup_toSubgroup, ← hσ,
    index_range_absoluteGaloisGroupExtend]

/-- The Shapiro fixed field is fixed exactly by the preimage of {lean}`C`. -/
theorem fixingSubgroup_shapiroField :
    (shapiroField F V C).fixingSubgroup = (shapiroOpenSubgroup F V C).toSubgroup := by
  rw [shapiroField_def]
  exact fixingSubgroup_fixedField (shapiroOpenSubgroup F V C).isClosed

/-- The degree of the Shapiro fixed field over {lean}`F` is the index of {lean}`C` in $`G_F / V`. -/
theorem finrank_shapiroField [IsGalois F (AlgebraicClosure F)] :
    Module.finrank F (shapiroField F V C) = C.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_shapiroField]
  exact shapiroOpenSubgroup_index F V C

/-- The Shapiro fixed field is a finite extension of {lean}`F`, of degree the index of {lean}`C`. -/
instance [IsGalois F (AlgebraicClosure F)] : FiniteDimensional F (shapiroField F V C) :=
  Module.finite_of_finrank_pos <| by
    rw [finrank_shapiroField, ← shapiroOpenSubgroup_index]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- The inclusion of the Shapiro fixed field into the separable closure of {lean}`F`: when
{lean}`AlgebraicClosure F` is Galois over {lean}`F`, every element of it is separable over
{lean}`F`. -/
noncomputable def shapiroFieldEmbedding [IsGalois F (AlgebraicClosure F)] :
    shapiroField F V C →ₐ[F] SeparableClosure F :=
  IntermediateField.inclusion fun x _ ↦
    (mem_separableClosure_iff (F := F)).2 (Algebra.IsSeparable.isSeparable F x)

/-- {name}`shapiroFieldEmbedding` is the inclusion of subfields of {lean}`AlgebraicClosure F`. -/
@[simp]
theorem coe_shapiroFieldEmbedding_apply [IsGalois F (AlgebraicClosure F)]
    (x : shapiroField F V C) :
    (shapiroFieldEmbedding F V C x : AlgebraicClosure F) = x := by
  unfold shapiroFieldEmbedding
  exact IntermediateField.coe_inclusion _ x

/-- *The absolute Galois group of the Shapiro fixed field is the preimage of {lean}`C`.* Along the
inclusion {name}`shapiroFieldEmbedding`, the image of $`G_{K_C}` in $`G_F` is the preimage of
{lean}`C` in $`G_F`. -/
theorem range_absoluteGaloisGroupExtend_shapiroFieldEmbedding [IsGalois F (AlgebraicClosure F)] :
    (absoluteGaloisGroupExtend F (shapiroField F V C) (shapiroFieldEmbedding F V C)).range =
      C.comap (QuotientGroup.mk' V.toSubgroup) := by
  ext g
  rw [mem_range_absoluteGaloisGroupExtend_iff, mem_galoisSubgroup_iff,
    ← shapiroOpenSubgroup_toSubgroup, ← fixingSubgroup_shapiroField]
  -- `G_F` and `Gal(AlgebraicClosure F/F)` carry different (defeq) group instances, so the
  -- membership in the fixing subgroup is unfolded by `IntermediateField.mem_fixingSubgroup_iff`
  -- as a term, not rewritten.
  refine ⟨fun h ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_,
    fun h x ↦ Subtype.ext ?_⟩
  · exact (coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) g _).symm.trans
      (congrArg Subtype.val (h ⟨x, hx⟩))
  · exact (coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) g _).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.property)

variable {R : Type v} [Field R]

/-- Induction from {lean}`C` scales dimension by the degree of the associated fixed field. -/
theorem finrank_ind_eq_finrank_shapiroField_mul [IsGalois F (AlgebraicClosure F)]
    (B : Rep.{max u v} R C) :
    Module.finrank R (Rep.ind C.subtype B) =
      Module.finrank F (shapiroField F V C) * Module.finrank R B := by
  rw [Representation.finrank_indV, finrank_shapiroField]

/-- Over a prime field, the cardinality of an induced coefficient module is the prime raised to
the fixed-field degree times the dimension of the original module. -/
theorem natCard_ind_eq_pow_finrank_shapiroField_mul (p : ℕ) [Fact p.Prime]
    [IsGalois F (AlgebraicClosure F)] (B : Rep.{u} (ZMod p) C)
    [FiniteDimensional (ZMod p) B] :
    Nat.card (Rep.ind C.subtype B) =
      p ^ (Module.finrank F (shapiroField F V C) * Module.finrank (ZMod p) B) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := (Rep.ind C.subtype B).V), Nat.card_zmod,
    finrank_ind_eq_finrank_shapiroField_mul]

variable {k : Type w} [Field k]

/-- The Shapiro fixed-field degree satisfies the tower formula over any scalar subfield. -/
theorem finrank_base_shapiroField [Algebra k F] :
    Module.finrank k (shapiroField F V C) =
      Module.finrank F (shapiroField F V C) * Module.finrank k F := by
  rw [← Module.finrank_mul_finrank k F (shapiroField F V C), mul_comm]

/-- The arithmetic exponents on the two sides of finite-quotient Shapiro agree: induction scales
coefficient dimension by the same index by which passage to the fixed field scales base degree. -/
theorem finrank_base_mul_finrank_ind_eq_shapiroField
    [IsGalois F (AlgebraicClosure F)] [Algebra k F]
    (B : Rep.{max u v} R C) :
    Module.finrank k F * Module.finrank R (Rep.ind C.subtype B) =
      Module.finrank k (shapiroField F V C) * Module.finrank R B := by
  rw [finrank_ind_eq_finrank_shapiroField_mul,
    finrank_base_shapiroField (k := k) F V C]
  ac_rfl

end TauCeti.ClassFieldTheory
