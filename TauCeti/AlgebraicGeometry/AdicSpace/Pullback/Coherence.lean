/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
public import TauCeti.RingTheory.Huber.TensorProduct.Coherence
public import TauCeti.RingTheory.Huber.TensorProduct.Symmetry
public import TauCeti.RingTheory.Huber.TensorProduct.Unit
import scripts.DocRoles

set_option doc.verso true

/-!
# Associativity, symmetry and unit of fibre products of adic spaces on affinoid charts

Fibre products of adic spaces do not exist in general. For $`f : X \longrightarrow S`,
$`g : Y \longrightarrow S` and $`h : Z \longrightarrow S`, the two parenthesizations
$`(X \times_S Y) \times_S Z` and $`X \times_S (Y \times_S Z)` of the ordered triple exist under the
hypotheses of
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType")}`TauCeti.AdicSpace.hasPullback_snd_comp`
and
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType")}`TauCeti.AdicSpace.hasPullback_fst_comp`.
Whenever these composites exist, Mathlib's $`\operatorname{pullbackAssoc}(f, g, g, h)`,
$`\operatorname{pullbackSymmetry}(f, g)` and
$`\operatorname{asIso}(\operatorname{pullback.fst}(f, \mathrm{id}_S))` are the associativity,
symmetry and unit isomorphisms. Each of them is determined by its composites with the projections to
the factors ({name (full := CategoryTheory.Limits.pullback.hom_ext)}`pullback.hom_ext`), so two
composites of these isomorphisms between the same existing fibre products agree as soon as they
induce the same maps to the factors.

This file computes these isomorphisms on affinoid charts, where they are isomorphisms of the
displayed $`\operatorname{Spa}` objects given by ring isomorphisms of completed tensor products.
Since $`\operatorname{Spa}` is contravariant, the associator
$`\operatorname{Spa}((B \mathbin{\hat\otimes}_A C) \mathbin{\hat\otimes}_A D) \cong \operatorname{Spa}(B \mathbin{\hat\otimes}_A (C \mathbin{\hat\otimes}_A D))`
is $`\operatorname{Spa}` of the inverse ring associator
({forward}`TauCeti.AdicSpace.associatorAffinoid`), the comparison of the two chart squares
$`\operatorname{Spa}(B \mathbin{\hat\otimes}_A C)` and
$`\operatorname{Spa}(C \mathbin{\hat\otimes}_A B)` is $`\operatorname{Spa}` of the exchange of the
two factors ({forward}`TauCeti.AdicSpace.affinoid_isoIsPullback_flip_hom`), and the right unitor
$`\operatorname{Spa}(B \mathbin{\hat\otimes}_A A) \cong \operatorname{Spa}(B)` is
$`\operatorname{Spa}` of the left coprojection, with inverse $`\operatorname{Spa}` of
$`b \otimes a \mapsto b\cdot a` ({forward}`TauCeti.AdicSpace.rightUnitorAffinoid`). When the chart
squares are pullback squares (for instance by {name}`TauCeti.AdicSpace.affinoid_isPullback`), the
projection formulas below identify these chart isomorphisms with the categorical comparisons above.
The sheafiness of the second parenthesization and of the unit tensor follow from that of the first
parenthesization and of $`B`
({forward}`TauCeti.Huber.IsSheafyForEveryPresentation.completedTensor_comm`,
{forward}`TauCeti.Huber.IsSheafyForEveryPresentation.completedTensor_assoc`,
{forward}`TauCeti.Huber.IsSheafyForEveryPresentation.completedTensor_rightUnitor`).

## Main results

* {forward}`TauCeti.AdicSpace.associatorAffinoid`,
  {forward}`TauCeti.AdicSpace.affinoid_isoIsPullback_flip_hom`,
  {forward}`TauCeti.AdicSpace.rightUnitorAffinoid`: the chart formulas.

## References

* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217
  (1994), §3, Proposition 3.7.
* S. Morel, _Adic spaces_, §II.3.2, Proposition II.3.2.1.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §8.6, Theorem 8.56.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Sheafiness of the rearranged completed tensor products -/

namespace TauCeti.Huber.IsSheafyForEveryPresentation

section Symmetry

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsHuberRing B] [IsHuberRing C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]

/-- Exchanging the two factors preserves {name}`IsSheafyForEveryPresentation` of a completed tensor
product of Huber pairs. -/
theorem completedTensor_comm {T : Pair B} {U : Pair C}
    (h : IsSheafyForEveryPresentation (T.completedTensor A U).plus) :
    IsSheafyForEveryPresentation (U.completedTensor A T).plus :=
  (isSheafyForEveryPresentation_iff_of_ringEquiv (CompletedTensor.comm A B C)
    (CompletedTensor.continuous_comm A B C)
    (by simpa only [CompletedTensor.comm_symm] using CompletedTensor.continuous_comm A C B)
    (Pair.completedTensor.comm_plus A T U)).mp h

end Symmetry

section Associator

variable {A B C D : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  [Algebra A B] [Algebra A C] [Algebra A D]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap A D)]

/-- Reassociating an iterated completed tensor product of Huber pairs preserves
{name}`IsSheafyForEveryPresentation`. -/
theorem completedTensor_assoc {T : Pair B} {U : Pair C} {V : Pair D}
    (h : IsSheafyForEveryPresentation ((T.completedTensor A U).completedTensor A V).plus) :
    IsSheafyForEveryPresentation (T.completedTensor A (U.completedTensor A V)).plus :=
  (isSheafyForEveryPresentation_iff_of_ringEquiv (CompletedTensor.assoc A B C D)
    (CompletedTensor.continuous_assoc A B C D) (CompletedTensor.continuous_assoc_symm A B C D)
    (Pair.completedTensor.assoc_plus A T U V)).mp h

end Associator

section Unit

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T2Space B] [IsHuberRing B] [Algebra A B] [IsAdicHom (algebraMap A B)]

/-- If $`A^+` maps into $`B^+`, then $`(B, B^+) \mathbin{\hat\otimes}_A (A, A^+)` satisfies
{name}`IsSheafyForEveryPresentation` whenever $`(B, B^+)` does, since the right unitor identifies
the two pairs. -/
theorem completedTensor_rightUnitor {T : Pair B} (h : IsSheafyForEveryPresentation T.plus)
    (S : Pair A) (hplus : ∀ a ∈ S.plus, algebraMap A B a ∈ T.plus) :
    IsSheafyForEveryPresentation (T.completedTensor A S).plus :=
  (isSheafyForEveryPresentation_iff_of_ringEquiv (CompletedTensor.rightUnitor A B)
    (CompletedTensor.continuous_rightUnitor A B) (CompletedTensor.continuous_rightUnitor_symm A B)
    (Pair.completedTensor.rightUnitor_plus S T hplus)).mpr h

end Unit

end TauCeti.Huber.IsSheafyForEveryPresentation

/-! ### Chart formulas -/

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

section Symmetry

variable {A B C : Type u}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsHuberRing B]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [CompleteSpace C] [T0Space C] [IsHuberRing C]
  [Algebra A B] [Algebra A C] [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]

/-- *Symmetry on affinoid charts*: the comparison of the two affinoid fibre product squares
$`\operatorname{Spa}((B, B^+) \mathbin{\hat\otimes}_A (C, C^+))` and
$`\operatorname{Spa}((C, C^+) \mathbin{\hat\otimes}_A (B, B^+))` of $`\operatorname{Spa}(B, B^+)`
and $`\operatorname{Spa}(C, C^+)` over $`\operatorname{Spa}(A, A^+)` is $`\operatorname{Spa}` of the
exchange of the two tensor factors. -/
theorem affinoid_isoIsPullback_flip_hom {S : Pair A} {T : Pair B} {U : Pair C}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (hU : IsSheafyForEveryPresentation U.plus)
    (hTU : IsSheafyForEveryPresentation (T.completedTensor A U).plus)
    (f : Pair.Hom S T) (g : Pair.Hom S U)
    (hf : f.toRingHom = algebraMap A B) (hg : g.toRingHom = algebraMap A C) :
    ((affinoid_isPullback hS hT hU hTU f g hf hg).isoIsPullback _ _
        (affinoid_isPullback hS hU hT hTU.completedTensor_comm g f hg hf).flip).hom =
      comapOfPair hTU.completedTensor_comm hTU (Pair.completedTensor.commHom A U T) := by
  apply (affinoid_isPullback hS hU hT hTU.completedTensor_comm g f hg hf).flip.hom_ext
  · rw [IsPullback.isoIsPullback_hom_fst, ← comapOfPair_comp,
      Pair.completedTensor.commHom_comp_inr]
  · rw [IsPullback.isoIsPullback_hom_snd, ← comapOfPair_comp,
      Pair.completedTensor.commHom_comp_inl]

end Symmetry

section Unit

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T2Space B] [IsHuberRing B] [Algebra A B] [IsAdicHom (algebraMap A B)]

/-- *Right unitor on affinoid charts*:
$`\operatorname{Spa}((B, B^+) \mathbin{\hat\otimes}_A (A, A^+)) \cong \operatorname{Spa}(B, B^+)` is
$`\operatorname{Spa}` of the left coprojection, with inverse $`\operatorname{Spa}` of the
multiplication $`b \otimes a \mapsto b\cdot a`. -/
noncomputable def rightUnitorAffinoid (S : Pair A) {T : Pair B}
    (hT : IsSheafyForEveryPresentation T.plus)
    (hplus : ∀ a ∈ S.plus, algebraMap A B a ∈ T.plus) :
    ofPair (T.completedTensor A S) (hT.completedTensor_rightUnitor S hplus) ≅ ofPair T hT where
  hom := comapOfPair hT _ (Pair.completedTensor.inl A T S)
  inv := comapOfPair _ hT (Pair.completedTensor.rightUnitorHom S T hplus)
  hom_inv_id := by
    rw [← comapOfPair_comp, Pair.completedTensor.inl_comp_rightUnitorHom, comapOfPair_id]
  inv_hom_id := by
    rw [← comapOfPair_comp, Pair.completedTensor.rightUnitorHom_comp_inl, comapOfPair_id]

/-- The affinoid right unitor is $`\operatorname{Spa}` of the left coprojection. -/
@[simp]
theorem rightUnitorAffinoid_hom (S : Pair A) {T : Pair B}
    (hT : IsSheafyForEveryPresentation T.plus)
    (hplus : ∀ a ∈ S.plus, algebraMap A B a ∈ T.plus) :
    (rightUnitorAffinoid S hT hplus).hom = comapOfPair hT _ (Pair.completedTensor.inl A T S) :=
  (rfl)

/-- The inverse affinoid right unitor is $`\operatorname{Spa}` of the multiplication
$`b \otimes a \mapsto b\cdot a`. -/
@[simp]
theorem rightUnitorAffinoid_inv (S : Pair A) {T : Pair B}
    (hT : IsSheafyForEveryPresentation T.plus)
    (hplus : ∀ a ∈ S.plus, algebraMap A B a ∈ T.plus) :
    (rightUnitorAffinoid S hT hplus).inv =
      comapOfPair _ hT (Pair.completedTensor.rightUnitorHom S T hplus) :=
  (rfl)

/-- The inverse affinoid right unitor composed with the second projection is the structure morphism
$`\operatorname{Spa}(B, B^+) \longrightarrow \operatorname{Spa}(A, A^+)`, as for the unit $`(𝟙, f)`
of a general fibre product. -/
@[reassoc]
theorem rightUnitorAffinoid_inv_comp_inr {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (f : Pair.Hom S T) (hf : f.toRingHom = algebraMap A B) :
    (rightUnitorAffinoid S hT (fun a ha ↦ hf ▸ f.map_mem_plus a ha)).inv ≫
        comapOfPair hS _ (Pair.completedTensor.inr A T S) =
      comapOfPair hS hT f := by
  rw [rightUnitorAffinoid_inv, ← comapOfPair_comp]
  congr 1
  ext a
  simp [Pair.Hom.toRingHom_comp, hf]

end Unit

section Associator

variable {A B C D : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  [Algebra A B] [Algebra A C] [Algebra A D]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)] [IsAdicHom (algebraMap A D)]

/-- *Associativity on affinoid charts*: the associator
$`\operatorname{Spa}(((B, B^+) \mathbin{\hat\otimes}_A (C, C^+)) \mathbin{\hat\otimes}_A (D, D^+)) \cong \operatorname{Spa}((B, B^+) \mathbin{\hat\otimes}_A ((C, C^+) \mathbin{\hat\otimes}_A (D, D^+)))`
is $`\operatorname{Spa}` of the inverse ring associator
$`b \otimes (c \otimes d) \mapsto (b \otimes c) \otimes d`; its inverse is $`\operatorname{Spa}` of
the ring associator. -/
noncomputable def associatorAffinoid (T : Pair B) (U : Pair C) (V : Pair D)
    (hTU_V : IsSheafyForEveryPresentation ((T.completedTensor A U).completedTensor A V).plus) :
    ofPair _ hTU_V ≅ ofPair _ hTU_V.completedTensor_assoc where
  hom := comapOfPair _ hTU_V (Pair.completedTensor.assocSymmHom A T U V)
  inv := comapOfPair hTU_V _ (Pair.completedTensor.assocHom A T U V)
  hom_inv_id := by
    rw [← comapOfPair_comp, Pair.completedTensor.assocSymmHom_comp_assocHom, comapOfPair_id]
  inv_hom_id := by
    rw [← comapOfPair_comp, Pair.completedTensor.assocHom_comp_assocSymmHom, comapOfPair_id]

/-- The affinoid associator is $`\operatorname{Spa}` of the inverse ring associator. -/
@[simp]
theorem associatorAffinoid_hom (T : Pair B) (U : Pair C) (V : Pair D)
    (hTU_V : IsSheafyForEveryPresentation ((T.completedTensor A U).completedTensor A V).plus) :
    (associatorAffinoid T U V hTU_V).hom =
      comapOfPair _ hTU_V (Pair.completedTensor.assocSymmHom A T U V) :=
  (rfl)

/-- The inverse affinoid associator is $`\operatorname{Spa}` of the ring associator. -/
@[simp]
theorem associatorAffinoid_inv (T : Pair B) (U : Pair C) (V : Pair D)
    (hTU_V : IsSheafyForEveryPresentation ((T.completedTensor A U).completedTensor A V).plus) :
    (associatorAffinoid T U V hTU_V).inv =
      comapOfPair hTU_V _ (Pair.completedTensor.assocHom A T U V) :=
  (rfl)

section AssociatorAffinoid

variable {T : Pair B} {U : Pair C} {V : Pair D}
  (hT : IsSheafyForEveryPresentation T.plus) (hU : IsSheafyForEveryPresentation U.plus)
  (hV : IsSheafyForEveryPresentation V.plus)
  (hTU : IsSheafyForEveryPresentation (T.completedTensor A U).plus)
  (hUV : IsSheafyForEveryPresentation (U.completedTensor A V).plus)
  (hTU_V : IsSheafyForEveryPresentation ((T.completedTensor A U).completedTensor A V).plus)

/-- The affinoid associator preserves the projection to $`\operatorname{Spa}(B, B^+)`. -/
@[reassoc]
theorem associatorAffinoid_hom_inl :
    (associatorAffinoid T U V hTU_V).hom ≫
        comapOfPair hT hTU_V.completedTensor_assoc
          (Pair.completedTensor.inl A T (U.completedTensor A V)) =
      comapOfPair hTU hTU_V (Pair.completedTensor.inl A (T.completedTensor A U) V) ≫
        comapOfPair hT hTU (Pair.completedTensor.inl A T U) := by
  simp only [associatorAffinoid_hom, ← comapOfPair_comp,
    Pair.completedTensor.assocSymmHom_comp_inl]

/-- The affinoid associator preserves the projection to $`\operatorname{Spa}(C, C^+)`. -/
@[reassoc]
theorem associatorAffinoid_hom_inr_inl :
    (associatorAffinoid T U V hTU_V).hom ≫
        comapOfPair hUV hTU_V.completedTensor_assoc
          (Pair.completedTensor.inr A T (U.completedTensor A V)) ≫
          comapOfPair hU hUV (Pair.completedTensor.inl A U V) =
      comapOfPair hTU hTU_V (Pair.completedTensor.inl A (T.completedTensor A U) V) ≫
        comapOfPair hU hTU (Pair.completedTensor.inr A T U) := by
  simp only [associatorAffinoid_hom, ← comapOfPair_comp,
    Pair.completedTensor.assocSymmHom_comp_inr_comp_inl]

/-- The affinoid associator preserves the projection to $`\operatorname{Spa}(D, D^+)`. -/
@[reassoc]
theorem associatorAffinoid_hom_inr_inr :
    (associatorAffinoid T U V hTU_V).hom ≫
        comapOfPair hUV hTU_V.completedTensor_assoc
          (Pair.completedTensor.inr A T (U.completedTensor A V)) ≫
          comapOfPair hV hUV (Pair.completedTensor.inr A U V) =
      comapOfPair hV hTU_V (Pair.completedTensor.inr A (T.completedTensor A U) V) := by
  simp only [associatorAffinoid_hom, ← comapOfPair_comp,
    Pair.completedTensor.assocSymmHom_comp_inr_comp_inr]

end AssociatorAffinoid

end Associator

end TauCeti.AdicSpace
