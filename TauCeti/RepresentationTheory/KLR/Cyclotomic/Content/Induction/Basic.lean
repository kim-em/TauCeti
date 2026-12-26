/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Functors
public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclotomic induction and Frobenius reciprocity

Cyclotomic induction from content $`\beta` to content $`\beta + \nu` is tensoring with
$`R^{\Lambda}(\beta + \nu)e(\beta,\nu)` over $`R^{\Lambda}(\beta)`. The final block has prescribed
content $`\nu`, but its algebra does not act on the input. In particular, taking $`\nu` to be a
simple root gives the unshifted functor $`F_i`.

The initial-block scalar map takes values in the corner at $`e(\beta,\nu)` inside the fixed-content
algebra. Induction along this map is left adjoint to the existing cyclotomic restriction functor:
the generic corner adjunction is transported along
{forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.cornerFunctorCompRestrictScalarsIso`. Frobenius
reciprocity sends a map $`f` out of an induced module to $`m \mapsto f(e(\beta,\nu) \otimes m)`.
Tensors are the generic {name}`IsIdempotentElem.Induction.tmul`, so the generic tensor API applies
to them (for instance {name}`IsIdempotentElem.Induction.functor_map_tmul` evaluates induced maps),
and right exactness is the generic instance making corner induction a left adjoint.

These constructions require neither a field nor projectivity of the induction bimodule.
They hold for all parameters. Exactness of induction is a separate result.

For homogeneous parameters,
{forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedInductionFunctor)}`gradedInductionFunctor`
is graded cyclotomic induction: the tensor $`b e(\beta,\nu) \otimes m` of homogeneous elements has
degree $`|b| + |m|`, with no shift. For $`\nu = \alpha_i` it is the graded functor $`F_i`. It is
left adjoint to graded restriction
({forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedInductionAdjunction)}`gradedInductionAdjunction`),
with the same formulas as in the ungraded case, so degree-zero maps $`F_i M \to N` correspond to
degree-zero maps from $`M` to the unshifted restriction of $`N`. The graded restriction functor and
the graded corner functor followed by restriction of scalars along the induction map agree
({forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedCornerFunctorCompRestrictScalarsIso`);
this identification holds for all parameters. Forgetting the grading recovers ungraded induction by
the generic {name}`IsIdempotentElem.gradedInductionFunctorCompToModuleCatIso`.

Induction along $`m\alpha_i` sends sequence projectives to sequence projectives. The induction map
sends the compressed idempotent $`e(j)` of a sequence of content $`\beta` to $`e(j) \otimes 1`, the
sum of the $`e(jl)` over the sequences $`l` of content $`\nu`, so for general $`\nu` the induced
module is a sum of sequence projectives. For $`\nu = m\alpha_i` this is the single idempotent
$`e(j i^m)`, so
$`\operatorname{Ind}_{\beta,m\alpha_i} R^{\Lambda}(\beta)e(j) \cong R^{\Lambda}(\beta + m\alpha_i)e(j i^m)`
({forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.inductionSequenceEquiv)}`inductionSequenceEquiv`),
graded with no shift for homogeneous parameters
({forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedInductionSequenceIso)}`gradedInductionSequenceIso`).
For $`m = 1` this is $`F_i(R^{\Lambda}(\beta)e(j)) \cong R^{\Lambda}(\beta + \alpha_i)e(j i)`, the
cyclotomic counterpart of
{name (scope := "TauCeti.RepresentationTheory.KLR.Content.Induction")}`TauCeti.KLR.QuiverHeckeAlgebra.inductionSequenceEquiv`:
by induction on the length of $`j`, $`R^{\Lambda}(\beta)e(j)` is obtained from $`R^{\Lambda}(0)` by
applying the functors $`F_{j_1}, \ldots, F_{j_n}` in turn.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β ν : I →₀ ℕ)

/-- Cyclotomic induction $`R^{\Lambda}(\beta + \nu)e(\beta,\nu) \otimes_{R^{\Lambda}(\beta)} -`.
For {forward_lean}`ν = Finsupp.single i 1`, this is the unshifted cyclotomic functor $`F_i`. -/
abbrev inductionFunctor :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ⥤
    ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner :=
  IsIdempotentElem.Induction.functor
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν))

/-- Frobenius reciprocity for cyclotomic induction and unshifted restriction. -/
def inductionAdjunction : inductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β ν ⊣ restriction P Λ β ν :=
  (IsIdempotentElem.Induction.adjunction
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν))).ofNatIsoRight
      (cornerFunctorCompRestrictScalarsIso P Λ β ν)

section Reciprocity

variable {P Λ β ν}
  {M : ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree) (Λ := Λ) β).Corner}
  {N : ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner}

/-- Frobenius reciprocity evaluates a map on the tensors $`e(\beta,\nu) \otimes m`, read in the
original module by the restriction inclusion. This is not a simp lemma: simplification
unfolds the composite restriction functor in its left-hand side. -/
theorem restrictionInclusion_inductionAdjunction_homEquiv_apply
    (f : (inductionFunctor P Λ β ν).obj M ⟶ N) (m : M) :
    restrictionInclusion P Λ β ν N ((inductionAdjunction P Λ β ν).homEquiv M N f m) =
      f (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
        (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) 1 m) := by
  rw [inductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply, ModuleCat.comp_apply,
    restrictionInclusion_cornerFunctorCompRestrictScalarsIso_hom_app_apply]
  exact IsIdempotentElem.Induction.coe_adjunction_homEquiv_apply _ _ f m

/-- The inverse of Frobenius reciprocity extends $`g : M \to e(\beta,\nu)N` by left multiplication
on the tensor factor. This is not a simp lemma, for the same reason as the forward formula. -/
theorem inductionAdjunction_homEquiv_symm_apply_tmul
    (g : M ⟶ (restriction P Λ β ν).obj N)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) (m : M) :
    ((inductionAdjunction P Λ β ν).homEquiv M N).symm g
        (IsIdempotentElem.Induction.tmul
          (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
          (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) b m) =
      b • restrictionInclusion P Λ β ν N (g m) := by
  rw [inductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    IsIdempotentElem.Induction.adjunction_homEquiv_symm_apply_tmul, ModuleCat.comp_apply,
    coe_cornerFunctorCompRestrictScalarsIso_inv_app_apply]

end Reciprocity

/-! ### Graded induction -/

section Graded

open GradedModuleCat

variable [Fact P.IsHomogeneous]

/-- *Graded cyclotomic induction*
$`R^{\Lambda}(\beta + \nu)e(\beta,\nu) \otimes_{R^{\Lambda}(\beta)} -` for homogeneous parameters,
the tensor $`b e(\beta,\nu) \otimes m` of homogeneous elements having degree $`|b| + |m|`. For
{forward_lean}`ν = Finsupp.single i 1` this is the graded functor $`F_i`, with no shift. -/
abbrev gradedInductionFunctor :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)) :=
  (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).gradedInductionFunctor
    (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν)
    (contentInductionMap P Λ β.degree ν.degree β ν)
    (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx)

/-- *Graded Frobenius reciprocity* for cyclotomic induction and unshifted graded restriction:
degree-zero maps $`\operatorname{Ind} M \to N` correspond to degree-zero maps
$`M \to e(\beta,\nu)N`. -/
def gradedInductionAdjunction :
    gradedInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β ν ⊣ gradedRestriction P Λ β ν :=
  (IsIdempotentElem.gradedInductionAdjunction _ _ _ _).ofNatIsoRight
    (gradedCornerFunctorCompRestrictScalarsIso P Λ β ν)

section Reciprocity

variable {P Λ β ν}
  {M : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β)}
  {N : GradedModuleCat.{max u₁ u₂ v}
    (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))}

/-- Graded Frobenius reciprocity evaluates a map on the tensors $`e(\beta,\nu) \otimes m`, read in
the original module by the restriction inclusion. This is not a simp lemma: simplification unfolds
the composite restriction functor in its left-hand side. -/
theorem gradedRestrictionInclusion_gradedInductionAdjunction_homEquiv_apply
    (f : (gradedInductionFunctor P Λ β ν).obj M ⟶ N) (m : M) :
    gradedRestrictionInclusion P Λ β ν N
        (((gradedInductionAdjunction P Λ β ν).homEquiv M N f).hom m) =
      f.hom (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
        (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) 1 m) := by
  rw [gradedInductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply, GradedModuleCat.hom_comp,
    LinearMap.comp_apply,
    gradedRestrictionInclusion_gradedCornerFunctorCompRestrictScalarsIso_hom_app_apply]
  exact IsIdempotentElem.coe_gradedInductionAdjunction_homEquiv_apply _ _ _ _ f m

/-- The inverse of graded Frobenius reciprocity extends $`g : M \to e(\beta,\nu)N` by left
multiplication on the tensor factor. This is not a simp lemma, for the same reason as the
forward formula. -/
theorem gradedInductionAdjunction_homEquiv_symm_apply_tmul
    (g : M ⟶ (gradedRestriction P Λ β ν).obj N)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner) (m : M) :
    (((gradedInductionAdjunction P Λ β ν).homEquiv M N).symm g).hom
        (IsIdempotentElem.Induction.tmul
          (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
          (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) b m) =
      b • gradedRestrictionInclusion P Λ β ν N (g.hom m) := by
  rw [gradedInductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    IsIdempotentElem.gradedInductionAdjunction_homEquiv_symm_apply_tmul, GradedModuleCat.hom_comp,
    LinearMap.comp_apply, coe_gradedCornerFunctorCompRestrictScalarsIso_inv_app_apply]

end Reciprocity

end Graded

/-! ### Induction of sequence projectives -/

section Projectives

open QuiverHeckeAlgebra

variable {P Λ β ν} {n m : ℕ}

/-- *$`\operatorname{Ind}_{\beta,m\alpha_i} P(j) \cong P(j i^m)`.* For a sequence {lean}`j` of
content {lean}`β`, cyclotomic induction along $`m\alpha_i` sends the projective
$`R^{\Lambda}(\beta)e(j)` to the projective $`R^{\Lambda}(\beta + m\alpha_i)e(j i^m)` of the
sequence extended by {lean}`m` strands of colour {lean}`i`, by $`b \otimes x \mapsto b x`. For
$`m = 1` this is $`F_i(R^{\Lambda}(\beta)e(j)) \cong R^{\Lambda}(\beta + \alpha_i)e(j i)`. -/
def inductionSequenceEquiv {j : Fin n → I} (hj : content j = β) (i : I) (m : ℕ) :
    IsIdempotentElem.Induction
        (isIdempotentElem_contentConcatIdempotent P Λ n (Finsupp.single i m).degree β
          (Finsupp.single i m))
        (RingHomClass.toRingHom (contentInductionMap P Λ n (Finsupp.single i m).degree β
          (Finsupp.single i m)))
        (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
          (mkAlgHom (e (P := P) j)))}) ≃ₗ[
          (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
            (n := n + (Finsupp.single i m).degree) (Λ := Λ)
            (β + Finsupp.single i m)).Corner]
      (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
          (β + Finsupp.single i m)).compress (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))))} :
        Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := n + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) :=
  IsIdempotentElem.Induction.spanSingletonEquivOfEq _ _
    (isIdempotentElem_compress_mkAlgHom_e β j)
    (val_contentInductionMap_single_compress_mkAlgHom_e hj i m)

/-- $`\operatorname{Ind}_{\beta,m\alpha_i} P(j) \cong P(j i^m)` sends $`b \otimes x` to {lean}`b`
times the image of {lean}`x`. -/
@[simp]
theorem coe_inductionSequenceEquiv_tmul {j : Fin n → I} (hj : content j = β) (i : I)
    (m : ℕ)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := n + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner)
    (x : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
      (mkAlgHom (e (P := P) j)))} : Ideal (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := n) (Λ := Λ) β).Corner)) :
    (inductionSequenceEquiv hj i m (IsIdempotentElem.Induction.tmul _ _ b x) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := n + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (contentInductionMap P Λ n (Finsupp.single i m).degree β
        (Finsupp.single i m) x.val).val := by
  exact IsIdempotentElem.Induction.coe_spanSingletonEquivOfEq_tmul _ _ _ _ b x

/-- $`\operatorname{Ind}_{\beta,m\alpha_i} P(j) \cong P(j i^m)` sends $`b \otimes e(j)` to
$`b e(j i^m)`. Its priority is above that of {name}`coe_inductionSequenceEquiv_tmul`, so
{tactic}`simp` evaluates the generator all the way to $`b e(j i^m)`. -/
@[simp high]
theorem coe_inductionSequenceEquiv_tmul_spanSingletonGenerator {j : Fin n → I}
    (hj : content j = β) (i : I) (m : ℕ)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := n + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner) :
    (inductionSequenceEquiv hj i m
        (IsIdempotentElem.Induction.tmul _ _ b (spanSingletonGenerator _)) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := n + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) (β + Finsupp.single i m)).compress
        (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))) := by
  rw [coe_inductionSequenceEquiv_tmul, coe_spanSingletonGenerator]
  exact congrArg (b * ·) (val_contentInductionMap_single_compress_mkAlgHom_e hj i m)

/-- The inverse of $`\operatorname{Ind}_{\beta,m\alpha_i} P(j) \cong P(j i^m)` sends {name}`y` to
$`y \otimes e(j)`. -/
@[simp]
theorem inductionSequenceEquiv_symm_apply {j : Fin n → I} (hj : content j = β) (i : I)
    (m : ℕ)
    (y : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
      (β + Finsupp.single i m)).compress (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))))} :
        Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := n + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner)) :
    (inductionSequenceEquiv hj i m).symm y =
      IsIdempotentElem.Induction.tmul _ _ y.val (spanSingletonGenerator _) := by
  exact IsIdempotentElem.Induction.spanSingletonEquivOfEq_symm_apply _ _ _ _ y

/-- *Graded $`\operatorname{Ind}_{\beta,m\alpha_i} P(j) \cong P(j i^m)`.* For homogeneous parameters
and a sequence {lean}`j` of content {lean}`β`, graded cyclotomic induction along $`m\alpha_i` sends
the graded projective $`R^{\Lambda}(\beta)e(j)` to the graded projective
$`R^{\Lambda}(\beta + m\alpha_i)e(j i^m)`, with no shift. For $`m = 1` this is the graded
$`F_i(R^{\Lambda}(\beta)e(j)) \cong R^{\Lambda}(\beta + \alpha_i)e(j i)`, the step
$`[R^{\Lambda}(\beta + \alpha_i)e(j i)] = [F_i][R^{\Lambda}(\beta)e(j)]` on classes of projectives.
-/
def gradedInductionSequenceIso [Fact P.IsHomogeneous] {j : Fin β.degree → I}
    (hj : content j = β) (i : I) (m : ℕ) :
    (gradedInductionFunctor.{u₁, u₂, max u₁ u₂} P Λ β (Finsupp.single i m)).obj
        (GradedModuleCat.ofIdeal (contentGradedPiece P Λ β)
          (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
            (mkAlgHom (e (P := P) j)))})
          (Ideal.isHomogeneous_span_singleton _
            ⟨0, compress_mkAlgHom_e_mem_contentGradedPiece P Λ β j⟩)) ≅
      GradedModuleCat.ofIdeal (contentGradedPiece P Λ (β + Finsupp.single i m))
        (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
          (β + Finsupp.single i m)).compress (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))))})
        (Ideal.isHomogeneous_span_singleton _
          ⟨0, compress_mkAlgHom_e_mem_contentGradedPiece P Λ _ _⟩) :=
  IsIdempotentElem.gradedInductionSpanSingletonIso _ _ _ _
    (isIdempotentElem_compress_mkAlgHom_e β j) (compress_mkAlgHom_e_mem_contentGradedPiece P Λ β j)
    (val_contentInductionMap_single_compress_mkAlgHom_e hj i m)

/-- Graded $`\operatorname{Ind}_{\beta,m\alpha_i} P(j) \cong P(j i^m)` sends $`b \otimes x` to
{lean}`b` times the image of {lean}`x`. -/
@[simp]
theorem coe_gradedInductionSequenceIso_hom_hom_tmul [Fact P.IsHomogeneous]
    {j : Fin β.degree → I} (hj : content j = β) (i : I) (m : ℕ)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner)
    (x : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) β).compress
      (mkAlgHom (e (P := P) j)))} : Ideal (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner)) :
    ((gradedInductionSequenceIso hj i m).hom.hom (IsIdempotentElem.Induction.tmul _ _ b x) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (contentInductionMap P Λ β.degree (Finsupp.single i m).degree β
        (Finsupp.single i m) x.val).val :=
  IsIdempotentElem.coe_gradedInductionSpanSingletonIso_hom_tmul _ _ _ _ _ _ _ b x

/-- Graded $`\operatorname{Ind}_{\beta,m\alpha_i} P(j) \cong P(j i^m)` sends $`b \otimes e(j)` to
$`b e(j i^m)`. Its priority is above that of {name}`coe_gradedInductionSequenceIso_hom_hom_tmul`, so
{tactic}`simp` evaluates the generator all the way to $`b e(j i^m)`. -/
@[simp high]
theorem coe_gradedInductionSequenceIso_hom_hom_tmul_spanSingletonGenerator [Fact P.IsHomogeneous]
    {j : Fin β.degree → I} (hj : content j = β) (i : I) (m : ℕ)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner) :
    ((gradedInductionSequenceIso hj i m).hom.hom
        (IsIdempotentElem.Induction.tmul _ _ b (spanSingletonGenerator _)) :
        (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner) =
      b * (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) (β + Finsupp.single i m)).compress
        (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))) := by
  rw [coe_gradedInductionSequenceIso_hom_hom_tmul, coe_spanSingletonGenerator]
  exact congrArg (b * ·) (val_contentInductionMap_single_compress_mkAlgHom_e hj i m)

/-- The inverse of graded $`\operatorname{Ind}_{\beta,m\alpha_i} P(j) \cong P(j i^m)` sends
{name}`y` to $`y \otimes e(j)`. -/
@[simp]
theorem gradedInductionSequenceIso_inv_hom_apply [Fact P.IsHomogeneous]
    {j : Fin β.degree → I} (hj : content j = β) (i : I) (m : ℕ)
    (y : (Ideal.span {((isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ)
      (β + Finsupp.single i m)).compress (mkAlgHom (e (P := P) (Fin.append j fun _ ↦ i))))} :
        Ideal (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
          (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
          (β + Finsupp.single i m)).Corner)) :
    (gradedInductionSequenceIso hj i m).inv.hom y =
      IsIdempotentElem.Induction.tmul _ _ y.val (spanSingletonGenerator _) :=
  IsIdempotentElem.gradedInductionSpanSingletonIso_inv_apply _ _ _ _ _ _ _ y

end Projectives

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
