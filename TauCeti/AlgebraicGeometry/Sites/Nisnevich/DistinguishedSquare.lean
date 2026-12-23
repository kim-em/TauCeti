/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.CategoryTheory.MorphismProperty.Limits
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary distinguished squares

An _elementary distinguished square_ over a scheme $`X` (Morel–Voevodsky, §3.1, Definition 1.3) is a
pair of morphisms $`j : U \longrightarrow X` and $`p : V \longrightarrow X` with
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.j)}`j` an open
immersion and
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` étale, such
that {forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` is an
isomorphism over the closed complement of
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.U)}`U`: the base
change of {forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` to
the reduced closed subscheme $`Z = (X \setminus U)_{\mathrm{red}}` is an isomorphism
$`p^{-1}(Z) \longrightarrow Z`. Since
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` is étale and
$`Z` is reduced, $`p^{-1}(Z)` is already reduced, so this is the condition
$`p^{-1}(Z)_{\mathrm{red}} \cong Z_{\mathrm{red}}` of Morel–Voevodsky. The square itself is the
fibre product square of
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.j)}`j` and
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p`.

The pair $`\{j, p\}` is a Nisnevich covering of $`X`
({forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isNisnevichCovering`):
points of {forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.U)}`U`
lift along the open immersion
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.j)}`j`, and a point
$`x` of the complement lifts to the point of $`p^{-1}(Z) \cong Z` over it, where
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` induces an
isomorphism of residue fields because the composite $`p^{-1}(Z) \longrightarrow Z \longrightarrow X`
does. Every open cover $`X = U \cup V` by two opens gives an elementary distinguished square
({forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.ofZariski`).

Elementary distinguished squares are stable under base change along any $`g : Y \longrightarrow X`
({forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.pullback`): $`g` maps the
reduced closed complement $`Z'` of $`U \times_X Y` in $`Y` into the complement of
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.U)}`U`, so, $`Z'`
being reduced, $`Z' \longrightarrow Y \longrightarrow X` factors through $`Z`, and the base change
of {forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` to $`Z'`
is the base change of the isomorphism $`p^{-1}(Z) \longrightarrow Z` along $`Z' \longrightarrow Z`.

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare X`: an elementary
  distinguished square over $`X`.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.ofZariski`: the square of
  an open cover $`X = U \cup V`, whose
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` is the
  open immersion of
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.V)}`V`.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.pullback`: the base
  change of a square along a morphism $`Y \longrightarrow X`.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isoOverComplement`: the
  isomorphism $`p^{-1}(Z) \cong Z`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isPullback`: the square
  $`U \times_X V \longrightarrow U`, $`U \times_X V \longrightarrow V`,
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.j)}`j`,
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` is
  cartesian.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.isNisnevichCovering`:
  $`\{j, p\}` is a Nisnevich covering.
* {forward}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.ofArrows_mem_nisnevichTopology`:
  it generates a covering sieve of the Nisnevich topology.

## References

* F. Morel and V. Voevodsky, _𝔸¹-homotopy theory of schemes_, Publ. Math. IHÉS 90 (1999),
  §3.1, Definition 1.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
  (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff)

universe u

namespace TauCeti.AlgebraicGeometry.Scheme

/-- An *elementary distinguished square* over {lean}`X` (Morel–Voevodsky, §3.1, Definition 1.3): an
open immersion $`j : U \longrightarrow X` and an étale morphism $`p : V \longrightarrow X` such that
the base change of
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` to the
reduced closed complement $`Z = (X \setminus U)_{\mathrm{red}}` of
{forward (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.U)}`U` is an
isomorphism $`p^{-1}(Z) \longrightarrow Z`. -/
structure ElementaryDistinguishedSquare (X : AlgebraicGeometry.Scheme.{u}) where
  /-- The open subscheme. -/
  U : AlgebraicGeometry.Scheme.{u}
  /-- The étale neighbourhood of the complement. -/
  V : AlgebraicGeometry.Scheme.{u}
  /-- The open immersion $`U \longrightarrow X`. -/
  j : U ⟶ X
  /-- The étale morphism $`V \longrightarrow X`. -/
  p : V ⟶ X
  [isOpenImmersion_j : IsOpenImmersion j]
  [etale_p : Etale p]
  /-- {name (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.p)}`p` is an
  isomorphism over the reduced closed complement of
  {name (full := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.U)}`U`. -/
  isIso_pullback_snd :
    IsIso (pullback.snd p
      (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal j.opensRange.compl).subschemeι)

namespace ElementaryDistinguishedSquare

attribute [instance] isOpenImmersion_j etale_p isIso_pullback_snd

variable {X : AlgebraicGeometry.Scheme.{u}} (Q : ElementaryDistinguishedSquare X)

/-- The two morphisms {name}`j` and {name}`p` of an elementary distinguished square, indexed by
{name}`Bool` ($`\mathrm{true} \mapsto j`, $`\mathrm{false} \mapsto p`). -/
abbrev arrows : ∀ b : Bool, (Bool.rec Q.V Q.U b : AlgebraicGeometry.Scheme.{u}) ⟶ X :=
  Bool.rec (motive := fun b ↦ (Bool.rec Q.V Q.U b : AlgebraicGeometry.Scheme.{u}) ⟶ X) Q.p Q.j

/-- Every point of {lean}`X` outside the image of {name}`j` has a preimage under {name}`p` at which
{name}`p` induces an isomorphism of residue fields. -/
theorem exists_isIso_residueFieldMap_p (x : X) (hx : x ∉ Set.range Q.j) :
    ∃ v : Q.V, Q.p v = x ∧ IsIso (Q.p.residueFieldMap v) := by
  set I := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Q.j.opensRange.compl
  have hxI : x ∈ Set.range I.subschemeι :=
    (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff _ x).2 hx
  obtain ⟨z, rfl⟩ := hxI
  obtain ⟨w, rfl⟩ : ∃ w, pullback.snd Q.p I.subschemeι w = z :=
    ⟨inv (pullback.snd Q.p I.subschemeι) z, by
      simp [← AlgebraicGeometry.Scheme.Hom.comp_apply]⟩
  refine ⟨pullback.fst Q.p I.subschemeι w, ?_, ?_⟩
  · rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, pullback.condition,
      AlgebraicGeometry.Scheme.Hom.comp_apply]
  · have : IsIso ((pullback.fst Q.p I.subschemeι ≫ Q.p).residueFieldMap w) := by
      rw [pullback.condition]
      infer_instance
    exact AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_comp _ _ w

/-- The square $`U \times_X V \longrightarrow U`, $`U \times_X V \longrightarrow V`, {name}`j`,
{name}`p` of an elementary distinguished square is cartesian. -/
theorem isPullback : IsPullback (pullback.fst Q.j Q.p) (pullback.snd Q.j Q.p) Q.j Q.p :=
  IsPullback.of_hasPullback _ _

/-- The isomorphism $`p^{-1}(Z) \cong Z` of an elementary distinguished square, where $`Z` is the
reduced closed complement of {name}`U`: the base change of {name}`p` to $`Z`. -/
noncomputable def isoOverComplement :
    Limits.pullback Q.p
        (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Q.j.opensRange.compl).subschemeι ≅
      (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Q.j.opensRange.compl).subscheme :=
  asIso (pullback.snd _ _)

@[simp]
lemma isoOverComplement_hom : Q.isoOverComplement.hom = pullback.snd _ _ :=
  (rfl)

/-- *An elementary distinguished square is a Nisnevich covering*: $`\{j, p\}` is a Nisnevich
covering of {lean}`X`. -/
theorem isNisnevichCovering : IsNisnevichCovering Q.arrows where
  etale b := by cases b <;> dsimp <;> infer_instance
  exists_isIso x := by
    by_cases hx : x ∈ Set.range Q.j
    · obtain ⟨u, rfl⟩ := hx
      exact ⟨true, u, rfl, inferInstance⟩
    · obtain ⟨v, hv, hiso⟩ := Q.exists_isIso_residueFieldMap_p x hx
      exact ⟨false, v, hv, hiso⟩

/-- The sieve generated by {name}`j` and {name}`p` covers {lean}`X` in the Nisnevich topology. -/
theorem ofArrows_mem_nisnevichTopology :
    Sieve.ofArrows _ Q.arrows ∈ nisnevichTopology X :=
  Precoverage.generate_mem_toGrothendieck
    (ofArrows_mem_nisnevichPrecoverage_iff.2 Q.isNisnevichCovering)

/-- The elementary distinguished square of an open cover $`X = U \cup V` by two opens: {name}`j` and
{name}`p` are the open immersions of {name}`U` and {name}`V`. -/
@[expose]
noncomputable def ofZariski (U V : X.Opens) (h : U ⊔ V = ⊤) : ElementaryDistinguishedSquare X where
  U := U
  V := V
  j := U.ι
  p := V.ι
  isIso_pullback_snd := by
    -- Over the complement of `U`, the open immersion of `V` is surjective, so its base change
    -- there is a surjective open immersion.
    set I := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal U.ι.opensRange.compl
    refine (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, ⟨fun z ↦ ?_⟩⟩
    have hz : I.subschemeι z ∈ V := by
      have hzU : I.subschemeι z ∉ U := by
        rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
        exact (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff _ _).1 ⟨z, rfl⟩
      have : I.subschemeι z ∈ U ⊔ V := h ▸ Opens.mem_top _
      exact (Opens.mem_sup.1 this).resolve_left hzU
    obtain ⟨v, hv⟩ : I.subschemeι z ∈ Set.range V.ι := by simpa using hz
    obtain ⟨w, -, hw⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback v z hv
    exact ⟨w, hw⟩

@[simp]
lemma ofZariski_j (U V : X.Opens) (h : U ⊔ V = ⊤) : (ofZariski U V h).j = U.ι :=
  rfl

@[simp]
lemma ofZariski_p (U V : X.Opens) (h : U ⊔ V = ⊤) : (ofZariski U V h).p = V.ι :=
  rfl

section Pullback

variable {Y : AlgebraicGeometry.Scheme.{u}} (g : Y ⟶ X)

/-- *Base change of an elementary distinguished square* along $`g : Y \longrightarrow X`: the open
immersion $`U \times_X Y \longrightarrow Y` and the étale morphism
$`V \times_X Y \longrightarrow Y`. -/
@[expose]
noncomputable def pullback : ElementaryDistinguishedSquare Y where
  U := Limits.pullback Q.j g
  V := Limits.pullback Q.p g
  j := Limits.pullback.snd Q.j g
  p := Limits.pullback.snd Q.p g
  isIso_pullback_snd := by
    set I := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Q.j.opensRange.compl
    set I' := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
      (Limits.pullback.snd Q.j g).opensRange.compl
    have hrange : Set.range (I'.subschemeι ≫ g) ⊆ (Q.j.opensRange.compl : Set X) := by
      rintro _ ⟨z, rfl⟩
      have hz : I'.subschemeι z ∉ Set.range (Limits.pullback.snd Q.j g) :=
        (mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff _ _).1 ⟨z, rfl⟩
      rw [AlgebraicGeometry.Scheme.Pullback.range_snd] at hz
      simpa using hz
    have hker : I.subschemeι.ker ≤ (I'.subschemeι ≫ g).ker := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
      exact AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ hrange
    -- `Z' ⟶ Y ⟶ X` factors through `Z ⟶ X`.
    have hh := IsClosedImmersion.lift_fac I.subschemeι (I'.subschemeι ≫ g) hker
    -- So the base change of `p` to `Z'` is a base change of the isomorphism `p⁻¹(Z) ⟶ Z`.
    exact MorphismProperty.pullback_snd_pullback_snd (P := .isomorphisms _) Q.p g I'.subschemeι
      I.subschemeι _ hh.symm Q.isIso_pullback_snd

@[simp]
lemma pullback_j : (Q.pullback g).j = Limits.pullback.snd Q.j g :=
  rfl

@[simp]
lemma pullback_p : (Q.pullback g).p = Limits.pullback.snd Q.p g :=
  rfl

end Pullback

end ElementaryDistinguishedSquare

end TauCeti.AlgebraicGeometry.Scheme
