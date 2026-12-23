/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Image
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Closures of closed subschemes of the generic fibre

Let $`p : X \longrightarrow S` be a morphism of schemes and $`\iota : X_{\eta} \longrightarrow X`
the base change of a morphism $`j : \eta \longrightarrow S`, typically the generic point
$`\operatorname{Spec} K(S) \longrightarrow S` of an integral scheme, so that $`X_{\eta}` is the
generic fibre of $`X`. The closure in $`X` of a closed subscheme $`V(J)` of $`X_{\eta}` is its
scheme-theoretic image $`V` of {name}`AlgebraicGeometry.Scheme.IdealSheafData.map` applied to $`J`
and $`\iota`. This file proves the three properties that make the closure the canonical model of
$`V(J)` over $`S`.

* _Generic fibre._ When $`j` is a quasi-compact flat monomorphism, the generic fibre of the closure
  is $`V(J)` again, with its full scheme structure:
  {name}`AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_flat_of_mono`, applied to $`\iota`.
* _Flat closed subschemes are closures._ When $`j` is quasi-compact and scheme-theoretically
  dominant, a closed subscheme $`V(I)` of $`X` flat over $`S` is the closure of its own generic
  fibre ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isPullback_of_flat`),
  because the generic fibre of a flat scheme is scheme-theoretically dense in it. So the closure is
  the only $`S`-flat closed subscheme with generic fibre $`V(J)`, once it is itself flat
  ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.eq_map_iff_comap_eq_of_isPullback`).
* _Flatness._ When $`S` is integral with valuation rings as stalks (for instance a Dedekind scheme,
  whose stalks are fields and discrete valuation rings) and $`j` is its generic point, the closure
  is flat over $`S` ({name}`AlgebraicGeometry.Scheme.Hom.flat_imageι_comp_of_valuationRing`, applied
  to $`V(J) \longrightarrow X_{\eta} \longrightarrow X`): the sections of the closure embed into
  sections of $`V(J)`, on which the nonzero sections of $`S` act invertibly through the function
  field.

Together these say that the closure is the unique $`S`-flat closed subscheme of $`X` with generic
fibre $`V(J)` ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_flat_comap_eq`). Its
formation commutes with flat base change by
{name}`AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isPullback_of_flat`, and on affine opens
it is the contraction of ideals described by
{name}`AlgebraicGeometry.Scheme.IdealSheafData.ideal_map`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
* Q. Liu, _Algebraic Geometry and Arithmetic Curves_, Oxford University Press, 2002, §4.3
  (flatness over Dedekind schemes).
* The Stacks Project, Tag 0AUW (torsion-free modules over a Dedekind domain are flat).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X S Xη : Scheme.{u}} {p : X ⟶ S} {ι : Xη ⟶ X}

namespace Scheme.IdealSheafData

section Base

variable {η : Scheme.{u}} {j : η ⟶ S} {q : Xη ⟶ η}

/-- *A flat closed subscheme is the closure of its generic fibre.* Let
$`\iota : X_{\eta} \longrightarrow X` be the base change of a quasi-compact, scheme-theoretically
dominant $`j : \eta \longrightarrow S` along $`p : X \longrightarrow S`. If the closed subscheme
$`V(I)` of {lean}`X` is flat over {lean}`S`, then its generic fibre is scheme-theoretically dense in
it, so $`V(I)` is the scheme-theoretic image of its generic fibre $`V`({lean}`I.comap ι`). -/
theorem map_comap_of_isPullback_of_flat (h : IsPullback ι q p j)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] (I : X.IdealSheafData)
    [Flat (I.subschemeι ≫ p)] : (I.comap ι).map ι = I := by
  have hP : IsPullback (pullback.fst ι I.subschemeι ≫ q) (pullback.snd ι I.subschemeι) j
      (I.subschemeι ≫ p) := (IsPullback.of_hasPullback ι I.subschemeι).paste_horiz h.flip
  have := IsSchemeTheoreticallyDominant.of_isPullback hP
  rw [map, ← comapIso_hom_fst, Category.assoc, pullback.condition, Scheme.Hom.ker_comp_of_isIso,
    Scheme.Hom.ker_comp]
  simp [Scheme.Hom.ker_eq_bot]

/-- *Uniqueness of the flat closure.* Let $`\iota : X_{\eta} \longrightarrow X` be the base change
of a flat, quasi-compact, scheme-theoretically dominant monomorphism $`j : \eta \longrightarrow S`
along $`p : X \longrightarrow S`, such as the generic point of an integral scheme. A closed
subscheme $`V(I)` of {lean}`X` flat over {lean}`S` is the closure of a closed subscheme $`V(J)` of
$`X_{\eta}` exactly when its generic fibre is $`V(J)`. -/
theorem eq_map_iff_comap_eq_of_isPullback (h : IsPullback ι q p j) [Flat j] [Mono j]
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] {I : X.IdealSheafData}
    [Flat (I.subschemeι ≫ p)] {J : Xη.IdealSheafData} : I = J.map ι ↔ I.comap ι = J := by
  have : Flat ι := MorphismProperty.of_isPullback h.flip ‹_›
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip ‹_›
  have : Mono ι := h.mono_fst_of_mono
  constructor
  · rintro rfl
    exact J.comap_map_of_flat_of_mono ι
  · rintro rfl
    exact (map_comap_of_isPullback_of_flat h I).symm

end Base

variable [IsIntegral S] {q : Xη ⟶ Spec S.functionField}
  (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
include hS

/-- Over an integral scheme {lean}`S` whose stalks are valuation rings, for instance a Dedekind
scheme, the closure in {lean}`X` of a closed subscheme of the generic fibre of
$`p : X \longrightarrow S` is flat over {lean}`S`. -/
theorem flat_subschemeι_map_comp (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (J : Xη.IdealSheafData) : Flat ((J.map ι).subschemeι ≫ p) :=
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip inferInstance
  Scheme.Hom.flat_imageι_comp_of_valuationRing hS (J.subschemeι ≫ ι) (J.subschemeι ≫ q)
    (by simp [h.w])

/-- *The closure of a generic closed subscheme.* Over an integral scheme {lean}`S` whose stalks are
valuation rings, for instance a Dedekind scheme, every closed subscheme $`V(J)` of the generic fibre
of $`p : X \longrightarrow S` extends to exactly one closed subscheme of {lean}`X` that is flat over
{lean}`S` and has generic fibre $`V(J)`, namely its closure $`V` of
{name}`AlgebraicGeometry.Scheme.IdealSheafData.map` applied to $`J` and $`\iota`. -/
theorem existsUnique_flat_comap_eq (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (J : Xη.IdealSheafData) :
    ∃! I : X.IdealSheafData, Flat (I.subschemeι ≫ p) ∧ I.comap ι = J := by
  have : IsSchemeTheoreticallyDominant (S.fromSpecStalk (genericPoint S)) := .of_isDominant _
  have := flat_subschemeι_map_comp hS h J
  refine ⟨J.map ι, ⟨this, (eq_map_iff_comap_eq_of_isPullback h).1 rfl⟩, ?_⟩
  rintro I ⟨hI, rfl⟩
  exact (map_comap_of_isPullback_of_flat h I).symm

end Scheme.IdealSheafData

end AlgebraicGeometry
