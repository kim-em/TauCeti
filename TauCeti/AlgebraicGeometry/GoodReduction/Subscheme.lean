/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Fiber
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GenericFiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Good reduction of closed subschemes of the generic fibre

Let $`p : X \longrightarrow S` be a morphism of schemes and $`\iota : X_{\eta} \longrightarrow X`
the base change of a morphism $`j : \eta \longrightarrow S`, typically the generic point
$`\operatorname{Spec} K(S) \longrightarrow S` of an integral scheme, so that $`X_{\eta}` is the
generic fibre of $`X`. In the arithmetic application $`S` is a Dedekind scheme, such as the spectrum
of a ring of integers, $`X` is an abelian scheme over $`S` and $`X_{\eta}` its generic fibre, an
abelian variety $`A` over $`K(S)`. A closed subscheme $`H = V(J)` of $`X_{\eta}`, for instance a
hypersurface or a finite set of points, has a canonical model over $`S`: its closure $`V(J')`, where
$`J'` is the {name}`AlgebraicGeometry.Scheme.IdealSheafData.map` of $`J` along $`\iota`, in $`X`,
the scheme-theoretic image of $`H \longrightarrow X_{\eta} \longrightarrow X`. Over a base whose
stalks are valuation rings it is the unique closed subscheme of $`X` flat over $`S` with generic
fibre $`H` ({name}`AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_flat_comap_eq`).

* $`H` has *good reduction at* $`s : S`
  ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReductionAt`) when the structure
  morphism of its closure is smooth at every point over $`s`;
* $`H` has *good reduction* over $`S`
  ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReduction`) when its closure is smooth
  over $`S`.

Good reduction is a property of the embedding $`H \subseteq X_{\eta}`, not of $`H` as a scheme over
the function field: two points of an elliptic curve with good reduction at $`s` whose reductions at
$`s` coincide form a reduced $`H` whose closure, two sections meeting over $`s`, is not smooth
there. The closure is the saturation of the ideal of $`H`, not the reduction of a chosen set of
equations.

Over an integral base whose stalks are valuation rings, for instance a Dedekind scheme, the closure
is flat, and good reduction at $`s` has two equivalent local forms: the special fibre of the closure
over $`s` is smooth over $`\kappa(s)`, and, when $`p` is universally closed (as it is for an abelian
scheme), the base change of the closure to $`\operatorname{Spec} \mathcal{O}_{S,s}` is smooth. When
$`p` is universally closed, a subscheme with good reduction at one point is smooth over the function
field. Good reduction over $`S` is good reduction at every point, and at every closed point when
$`p` is universally closed and $`S` is quasi-compact. Finally, good reduction over $`S` is the
existence of a closed subscheme of $`X`, smooth over $`S`, with generic fibre $`H`; such an
extension, being flat, is necessarily the closure
({name}`AlgebraicGeometry.Scheme.IdealSheafData.eq_map_iff_comap_eq_of_isPullback`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReductionAt`: good reduction at a point.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReduction`: good reduction over the base.

## Main results

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_iff_smooth_fiberToSpecResidueField`:
  good reduction at $`s` is smoothness of the fibre of the closure over $`s`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReductionAt_iff_smooth_pullback_fromSpecStalk`:
  good reduction at $`s` is smoothness of the closure over the local ring at $`s`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.HasGoodReductionAt.smooth_subschemeι_comp`: when
  $`p` is universally closed, a subscheme with good reduction somewhere is smooth over the function
  field.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_iff_forall_hasGoodReductionAt`
  and
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_iff_forall_isClosed_hasGoodReductionAt`:
  good reduction over $`S` is good reduction at every point, and at every closed point.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.hasGoodReduction_iff_exists_smooth`: good
  reduction over $`S` is the existence of a smooth closed model.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Oxford University Press, 2002, §10.1 (models
  and reduction of varieties over Dedekind schemes).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S Xη : Scheme.{u}} (p : X ⟶ S) (ι : Xη ⟶ X) (J : Xη.IdealSheafData)

/-- A closed subscheme $`V(J)` of $`X_{\eta}` has *good reduction at* $`s : S` when the structure
morphism to {lean}`S` of its closure $`V(J')`, where $`J'` is the
{name}`AlgebraicGeometry.Scheme.IdealSheafData.map` of $`J` along $`\iota`, in {lean}`X` is smooth
at every point over {lean}`s`. -/
def HasGoodReductionAt [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] (s : S) : Prop :=
  ((J.map ι).subschemeι ≫ p) ⁻¹' {s} ⊆ ((J.map ι).subschemeι ≫ p).smoothLocus

/-- A closed subscheme $`V(J)` of $`X_{\eta}` has *good reduction* over {lean}`S` when its closure
$`V(J')`, where $`J'` is the {name}`AlgebraicGeometry.Scheme.IdealSheafData.map` of $`J` along
$`\iota`, in {lean}`X` is smooth over {lean}`S`. -/
def HasGoodReduction : Prop :=
  Smooth ((J.map ι).subschemeι ≫ p)

variable {p ι J}

/-- Unfolding lemma for {name}`HasGoodReductionAt`. -/
theorem hasGoodReductionAt_iff [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)]
    {s : S} : J.HasGoodReductionAt p ι s ↔
      ((J.map ι).subschemeι ≫ p) ⁻¹' {s} ⊆ ((J.map ι).subschemeι ≫ p).smoothLocus :=
  Iff.rfl

/-- Unfolding lemma for {name}`HasGoodReduction`. -/
theorem hasGoodReduction_iff : J.HasGoodReduction p ι ↔ Smooth ((J.map ι).subschemeι ≫ p) :=
  Iff.rfl

/-- Good reduction over {lean}`S` is good reduction at every point of {lean}`S`. -/
theorem hasGoodReduction_iff_forall_hasGoodReductionAt
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] :
    J.HasGoodReduction p ι ↔ ∀ s, J.HasGoodReductionAt p ι s := by
  rw [hasGoodReduction_iff, ← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
  exact ⟨fun h s z _ ↦ h trivial, fun h z _ ↦ h _ rfl⟩

/-- A subscheme with good reduction over {lean}`S` has good reduction at every point of {lean}`S`.
-/
theorem HasGoodReduction.hasGoodReductionAt
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] (hJ : J.HasGoodReduction p ι)
    (s : S) : J.HasGoodReductionAt p ι s :=
  hasGoodReduction_iff_forall_hasGoodReductionAt.1 hJ s

/-- *Good reduction is tested at closed points.* If {lean}`p` is universally closed (for instance
proper, as for an abelian scheme) and {lean}`S` is quasi-compact, good reduction over {lean}`S` is
good reduction at every closed point of {lean}`S`. -/
theorem hasGoodReduction_iff_forall_isClosed_hasGoodReductionAt [UniversallyClosed p]
    [CompactSpace S] [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] :
    J.HasGoodReduction p ι ↔ ∀ s : S, IsClosed {s} → J.HasGoodReductionAt p ι s :=
  Scheme.Hom.smooth_iff_forall_isClosed_preimage_subset_smoothLocus _

section Base

variable {η : Scheme.{u}} {j : η ⟶ S} {q : Xη ⟶ η}

/-- *Good reduction is the existence of a smooth model.* Let $`\iota : X_{\eta} \longrightarrow X`
be the base change of a flat, quasi-compact, scheme-theoretically dominant monomorphism
$`j : \eta \longrightarrow S`, such as the generic point of an integral scheme, along
$`p : X \longrightarrow S`. A closed subscheme $`V(J)` of $`X_{\eta}` has good reduction over
{lean}`S` exactly when it extends to a closed subscheme of {lean}`X` that is smooth over {lean}`S`;
such an extension, being flat over {lean}`S`, is then the closure of $`V(J)` by
{name}`eq_map_iff_comap_eq_of_isPullback`. -/
theorem hasGoodReduction_iff_exists_smooth (h : IsPullback ι q p j) [Flat j] [Mono j]
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] :
    J.HasGoodReduction p ι ↔
      ∃ I : X.IdealSheafData, Smooth (I.subschemeι ≫ p) ∧ I.comap ι = J := by
  have : Flat ι := MorphismProperty.of_isPullback h.flip ‹_›
  have : Mono ι := h.mono_fst_of_mono
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip ‹_›
  refine ⟨fun hJ ↦ ⟨J.map ι, hJ, J.comap_map_of_flat_of_mono ι⟩, ?_⟩
  rintro ⟨I, hI, rfl⟩
  rwa [hasGoodReduction_iff, ← (eq_map_iff_comap_eq_of_isPullback h).2 rfl]

/-- *The whole generic fibre of a smooth morphism has good reduction*, its closure being the total
space. Here $`\iota : X_{\eta} \longrightarrow X` is the base change along {lean}`p` of a flat,
quasi-compact, scheme-theoretically dominant monomorphism $`j : \eta \longrightarrow S`. -/
theorem hasGoodReduction_bot (h : IsPullback ι q p j) [Flat j] [Mono j]
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] [Smooth p] :
    (⊥ : Xη.IdealSheafData).HasGoodReduction p ι :=
  (hasGoodReduction_iff_exists_smooth h).2 ⟨⊥, inferInstance, comap_bot ι⟩

end Base

section GenericFiber

variable [IsIntegral S] {q : Xη ⟶ Spec S.functionField}

/-- *Good reduction at a point is smoothness over the local ring.* Let
$`\iota : X_{\eta} \longrightarrow X` be the generic fibre of a universally closed
$`p : X \longrightarrow S` over an integral scheme {lean}`S` whose stalks are valuation rings, for
instance a Dedekind scheme. A closed subscheme $`V(J)` of $`X_{\eta}` has good reduction at
{lean}`s` exactly when the base change of its closure to $`\operatorname{Spec} \mathcal{O}_{S,s}` is
smooth. -/
theorem hasGoodReductionAt_iff_smooth_pullback_fromSpecStalk
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) [UniversallyClosed p]
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] {s : S} :
    J.HasGoodReductionAt p ι s ↔
      Smooth (pullback.snd ((J.map ι).subschemeι ≫ p) (S.fromSpecStalk s)) := by
  have := flat_subschemeι_map_comp hS h J
  exact Scheme.Hom.smooth_pullback_fromSpecStalk_iff _ |>.symm

/-- *Good reduction at a point is smoothness of the special fibre.* Let
$`\iota : X_{\eta} \longrightarrow X` be the generic fibre of $`p : X \longrightarrow S` over an
integral scheme {lean}`S` whose stalks are valuation rings, for instance a Dedekind scheme. A closed
subscheme $`V(J)` of $`X_{\eta}` has good reduction at {lean}`s` exactly when the fibre over
{lean}`s` of its closure is smooth over the residue field $`\kappa(s)`. -/
theorem hasGoodReductionAt_iff_smooth_fiberToSpecResidueField
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] {s : S} :
    J.HasGoodReductionAt p ι s ↔
      Smooth (((J.map ι).subschemeι ≫ p).fiberToSpecResidueField s) := by
  have := flat_subschemeι_map_comp hS h J
  exact Scheme.Hom.smooth_fiberToSpecResidueField_iff _ |>.symm

/-- *A subscheme with good reduction somewhere is smooth.* Let $`\iota : X_{\eta} \longrightarrow X`
be the generic fibre of a universally closed $`p : X \longrightarrow S` over an integral scheme
{lean}`S`. If a closed subscheme $`V(J)` of $`X_{\eta}` has good reduction at some point of
{lean}`S`, then $`V(J)` is smooth over the function field. -/
theorem HasGoodReductionAt.smooth_subschemeι_comp
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S))) [UniversallyClosed p]
    [LocallyOfFinitePresentation ((J.map ι).subschemeι ≫ p)] {s : S}
    (hs : J.HasGoodReductionAt p ι s) : Smooth (J.subschemeι ≫ q) := by
  have : Flat ι := MorphismProperty.of_isPullback h.flip inferInstance
  have : Mono ι := h.mono_fst_of_mono
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip inferInstance
  set g := (J.map ι).subschemeι ≫ p
  -- The closure is smooth over the generic point, which specializes to `s`.
  have hg : Smooth (pullback.snd g (S.fromSpecStalk (genericPoint S))) := by
    refine g.smooth_pullback_snd_of_range_subset_smoothLocus _ ?_
    rw [Scheme.Pullback.range_fst, range_fromSpecStalk]
    exact fun z (hz : g z ⤳ _) ↦ g.mem_smoothLocus_of_specializes hs
      (hz.trans (genericPoint_specializes s))
  -- The generic fibre of the closure is `V(J)`.
  have H : IsPullback (pullback.snd ι (J.map ι).subschemeι)
      (pullback.fst ι (J.map ι).subschemeι ≫ q) g (S.fromSpecStalk (genericPoint S)) :=
    (IsPullback.of_hasPullback ι (J.map ι).subschemeι).flip.paste_vert h
  rw [← J.comap_map_of_flat_of_mono ι, ← comapIso_hom_fst, Category.assoc,
    ← H.isoPullback_hom_snd]
  infer_instance

end GenericFiber

end AlgebraicGeometry.Scheme.IdealSheafData
