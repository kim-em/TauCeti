/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Etale
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth
import TauCeti.Algebra.MonoidAlgebra.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.Torsion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth and étale diagonalizable group schemes over a base

For a finitely generated abelian group $`M` and a scheme $`S`, the diagonalizable group scheme
$`D_S(M)` is smooth over $`S` exactly when the order of the torsion subgroup of $`M` is invertible
on $`S`, and étale exactly when the order of $`M` itself is invertible on $`S`. Invertibility on
$`S` is {name}`AlgebraicGeometry.Scheme.IsInvertibleOn`: being a unit in $`\Gamma(S, \top)`,
equivalently nonzero in every residue field of $`S`. Since the order of an infinite group is $`0`,
over a nonempty base an étale $`D_S(M)` has $`M` finite. For example
$`\mathbb{G}_m = D_S(\mathbb{Z})` is smooth over every base and étale over no nonempty base, while
$`D_S(\mathbb{Z}/6)` is smooth, and étale, exactly where $`6` is invertible.

Smoothness is checked on fibres: $`D_S(M)` is flat and locally of finite presentation over $`S`, so
by Mathlib's {name}`AlgebraicGeometry.Smooth.of_smooth_fiberToSpecResidueField` it is smooth when
every fibre is, and the fibre at $`s` is $`\operatorname{Spec} \kappa(s)[M]`, which is smooth
exactly when $`M` has no $`p`-torsion for the exponential characteristic $`p` of $`\kappa(s)`
({name}`TauCeti.DiagonalizableGroup.smooth_groupScheme_iff`). Étaleness of the fibres is
{name}`TauCeti.MonoidAlgebra.etale_iff_isUnit_card`; conversely, when the order of $`M` is a unit of
$`\Gamma(S, \top)`, $`D_S(M)` is the base change along
$`S \longrightarrow \operatorname{Spec} \Gamma(S, \top)` of the spectrum of the group algebra
$`\Gamma(S, \top)[M]`, which is étale by {name}`TauCeti.MonoidAlgebra.etale_of_isUnit_card`.

## Main declarations

* {forward}`TauCeti.GroupScheme.smooth_diagonalizable_iff`: $`D_S(M)` is smooth over $`S` iff the
  order of the torsion subgroup of $`M` is invertible on $`S`.
* {forward}`TauCeti.GroupScheme.smooth_diagonalizable`: for torsion-free $`M`, such as
  $`\mathbb{Z}^n`, $`D_S(M)` is smooth over every base.
* {forward}`TauCeti.GroupScheme.algebraSmooth_monoidAlgebra`: for torsion-free $`M`, the group
  algebra $`R[M]` is smooth over every commutative ring $`R`.
* {forward}`TauCeti.GroupScheme.etale_diagonalizable_iff`: $`D_S(M)` is étale over $`S` iff the
  order of $`M` is invertible on $`S`.
* {forward}`TauCeti.GroupScheme.etale_mu_of_ne_zero`: over a field in which the positive integer
  $`N` is nonzero, $`\mu_N` is étale.
* {forward}`TauCeti.GroupScheme.finite_of_etale_diagonalizable`: over a nonempty base, if $`D_S(M)`
  is étale then $`M` is finite.

## References

* M. Demazure, A. Grothendieck et al., _Schémas en groupes_ (SGA 3), Exp. VIII, 2.1 c) and e).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} (M : Type u) [AddCommGroup M] [AddGroup.FG M]

/-- The fibre of $`D_S(M)` at {lean}`s` is smooth exactly when the order of the torsion subgroup of
{lean}`M` is invertible in the residue field $`\kappa(s)`. -/
private theorem smooth_fiberToSpecResidueField_diagonalizable_iff (s : S) :
    Smooth ((diagonalizable S M).X.hom.fiberToSpecResidueField s) ↔
      (Nat.card (AddCommGroup.torsion M) : S.residueField s) ≠ 0 := by
  have := AddCommGroup.finite_torsion_of_fg M
  obtain ⟨p, _⟩ := ExpChar.exists (S.residueField s)
  -- Unfolded, the fibre map is `pullback.snd _ (S.fromSpecResidueField s)`. By the definition of
  -- `Over.pullback` (`Over.pullback_obj_hom`), this is also the structure morphism of the base
  -- change of `D_S(M)` to `Spec κ(s)`, and that base change is `Spec κ(s)[M]`.
  dsimp only [Scheme.Hom.fiberToSpecResidueField, Scheme.Hom.fiber]
  refine (MorphismProperty.over_iso_iff (@Smooth)
    ((Grp.forget _).mapIso (diagonalizableFiberIso M s))).trans <|
      (DiagonalizableGroup.smooth_groupScheme_iff _ p _).trans ?_
  -- `κ(s)[M]` is smooth iff `M` has no `p`-torsion, iff `p` does not divide `#M_tors`.
  rcases ‹ExpChar (S.residueField s) p› with _ | ⟨hp⟩
  · simpa using Nat.card_pos.ne'
  · rw [ne_eq, CharP.cast_eq_zero_iff _ p, AddCommGroup.prime_dvd_natCard_torsion_iff hp]
    -- The character group `FGCommGrpCat.of (Multiplicative M)` has carrier `Multiplicative M`;
    -- unfold the carrier and transfer its `p`-torsion condition to `M`.
    simp only [FGCommGrpCat.carrier, Multiplicative.forall, ← ofAdd_nsmul, ofAdd_eq_one,
      not_exists, not_and, not_imp_not]

/-- *Smoothness of diagonalizable group schemes* (SGA 3, Exp. VIII, 2.1 e)). For a finitely
generated abelian group {lean}`M`, the diagonalizable group scheme $`D_S(M)` is smooth over
{lean}`S` exactly when the order of the torsion subgroup of {lean}`M` is invertible on {lean}`S`,
that is, nonzero in every residue field of {lean}`S`. For instance $`\mathbb{G}_m = D_S(\mathbb{Z})`
is smooth over every base, while for $`n \ge 1` the group $`\mu_n = D_S(\mathbb{Z}/n)` is smooth
exactly where $`n` is invertible. -/
theorem smooth_diagonalizable_iff :
    Smooth (diagonalizable S M).X.hom ↔ S.IsInvertibleOn (Nat.card (AddCommGroup.torsion M)) := by
  simp_rw [Scheme.isInvertibleOn_iff_forall_residueField_ne_zero,
    ← smooth_fiberToSpecResidueField_diagonalizable_iff]
  refine ⟨fun h s ↦ ?_, Smooth.of_smooth_fiberToSpecResidueField _⟩
  dsimp only [Scheme.Hom.fiberToSpecResidueField, Scheme.Hom.fiber]
  infer_instance

/-- For a torsion-free finitely generated abelian group {lean}`M`, such as $`\mathbb{Z}^n`, the
diagonalizable group scheme $`D_S(M)` is smooth over every base {lean}`S`. In particular
$`\mathbb{G}_m = D_S(\mathbb{Z})` is smooth. -/
instance smooth_diagonalizable [IsAddTorsionFree M] : Smooth (diagonalizable S M).X.hom := by
  rw [smooth_diagonalizable_iff, (AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot).mp ‹_›,
    AddSubgroup.card_bot]
  infer_instance

/-- *The group algebra of a torsion-free finitely generated abelian group is smooth over every
commutative ring.* For such {lean}`M`, such as $`\mathbb{Z}^n`, $`R[M]` is the coordinate algebra of
$`D_{\operatorname{Spec} R}(M)` ({name}`diagonalizableSpecIso`), which is smooth over
$`\operatorname{Spec} R` by {name}`smooth_diagonalizable`. -/
instance algebraSmooth_monoidAlgebra (R : Type u) [CommRing R] [IsAddTorsionFree M] :
    Algebra.Smooth R (MonoidAlgebra R (Multiplicative M)) := by
  have h := (MorphismProperty.over_iso_iff (@Smooth)
    ((Grp.forget _).mapIso (diagonalizableSpecIso M R))).mp
      (smooth_diagonalizable (S := Spec (CommRingCat.of R)) M)
  rw [DiagonalizableGroup.groupScheme_def] at h
  exact (smoothCommHopfAlgProperty_iff _).mp <| (algebraSmooth_iff_smooth_hopfSpec R _).mpr <|
    (smoothAffineGroupSchemeProperty_iff _ _).mpr h

/-- *Étale diagonalizable group schemes* (SGA 3, Exp. VIII, 2.1 c)). For a finitely generated
abelian group {lean}`M`, the diagonalizable group scheme $`D_S(M)` is étale over {lean}`S` exactly
when the order of {lean}`M` is invertible on {lean}`S`, that is, nonzero in every residue field of
{lean}`S`. For infinite {lean}`M` the order {lean}`Nat.card M` is $`0`, so over a nonempty base
$`D_S(M)` is étale only if {lean}`M` is finite ({forward}`finite_of_etale_diagonalizable`). -/
theorem etale_diagonalizable_iff :
    Etale (diagonalizable S M).X.hom ↔ S.IsInvertibleOn (Nat.card M) := by
  refine ⟨fun _ ↦ (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ S).mpr fun s ↦ ?_,
    fun h ↦ ?_⟩
  · -- The fibre at `s` is étale, and it is `Spec κ(s)[M]`.
    have : Etale ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj
        (diagonalizable S M)).X.hom := by
      rw [Functor.mapGrp_obj_X]
      exact MorphismProperty.baseChange_obj (P := @Etale) _ _ ‹_›
    exact ((MonoidAlgebra.etale_iff_isUnit_card _ _).mp <|
      (DiagonalizableGroup.etale_groupScheme_iff _ _).mp <|
        (MorphismProperty.over_iso_iff (@Etale)
          ((Grp.forget _).mapIso (diagonalizableFiberIso M s))).mp this).ne_zero
  · -- `D_S(M)` is the base change of `Spec Γ(S, ⊤)[M]` along `S ⟶ Spec Γ(S, ⊤)`, and the order
    -- of `M` is a unit in `Γ(S, ⊤)`.
    have hu : IsUnit (Nat.card M : Γ(S, ⊤)) := (Scheme.isInvertibleOn_iff_isUnit _ S).mp h
    have : Etale (diagonalizable (Spec Γ(S, ⊤)) M).X.hom :=
      (MorphismProperty.over_iso_iff (@Etale)
        ((Grp.forget _).mapIso (diagonalizableSpecIso M Γ(S, ⊤)))).mpr <|
          (DiagonalizableGroup.etale_groupScheme_iff _ _).mpr
            (MonoidAlgebra.etale_of_isUnit_card _ _ hu)
    have : Etale ((Over.pullback S.toSpecΓ).mapGrp.obj
        (diagonalizable (Spec Γ(S, ⊤)) M)).X.hom := by
      rw [Functor.mapGrp_obj_X]
      exact MorphismProperty.baseChange_obj (P := @Etale) _ _ ‹_›
    exact (MorphismProperty.over_iso_iff (@Etale)
      ((Grp.forget _).mapIso (diagonalizableBaseChangeIso M S.toSpecΓ))).mp this

/-- The group scheme of {lean}`N`-th roots of unity is étale over a field in which {lean}`N` is
nonzero. -/
theorem etale_mu_of_ne_zero {F : Type u} [Field F] {N : ℕ} [NeZero N] (hN : (N : F) ≠ 0) :
    Etale (mu (Spec (.of F)) N).X.hom := by
  rw [etale_diagonalizable_iff, Nat.card_ulift, Nat.card_zmod, Scheme.isInvertibleOn_Spec_iff]
  exact isUnit_iff_ne_zero.mpr hN

/-- Over a nonempty base, an étale diagonalizable group scheme $`D_S(M)` has finite character
group {lean}`M`. -/
theorem finite_of_etale_diagonalizable [Nonempty S] [Etale (diagonalizable S M).X.hom] :
    Finite M := by
  have := (etale_diagonalizable_iff M).mp ‹_›
  refine Nat.finite_of_card_ne_zero fun h ↦ ?_
  rw [h, Scheme.isInvertibleOn_zero_iff] at this
  exact not_isEmpty_of_nonempty S this

end TauCeti.GroupScheme
