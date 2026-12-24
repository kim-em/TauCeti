/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.ChangeDegree
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the positive degree function on consistent KS diagram classes

Two positive degree functions on the same allowed monoid determine equivalent spaces of consistent
completed Kontsevich–Soibelman diagram classes. The equivalence
{forward}`TauCeti.PositiveDegrees.consistentChangeDegreeEquiv` conjugates the completed BCH group
change-of-degree isomorphism {name}`TauCeti.PositiveDegrees.changeDegreeEquiv` by
{name}`TauCeti.PositiveDegrees.reconstructionEquiv`: it extracts the chamber transport of a
consistent completed diagram class, transports that element across the degree change, and
reconstructs a consistent completed diagram for the target degree function. Because it passes
through classification and reconstruction, it acts on consistent classes only and does not require a
common sequence of polyhedral complexes for the two degree filtrations.

The comparison respects identity, inverses, and composition and sends reconstructed classes to
reconstructed classes. For a positive scaling $`\operatorname{scale}(d, c)` of the degree function,
the order-$`k` class of the rescaled diagram corresponds to the order-$`\lfloor k / c\rfloor` class
of the original diagram via {name}`TauCeti.PositiveDegrees.truncatedScaleEquiv`; in particular,
scaling by $`2` shifts the first visible cutoff of a degree-$`1` homogeneous exponential from order
$`1` to order $`2`.

## References

* T. Bridgeland, _Scattering diagrams, Hall algebras and stability conditions_, §3,
  Propositions 3.3 and 3.4, [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from [Mei/Geometry/ScatteringDiagram/KS/ChangeDegree.lean][ChangeDegree] in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  [89e818a8131530bb5a695081c1a5b01653ff6fea][Mei-89e818a] (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.

[ChangeDegree]: https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8131530bb5a695081c1a5b01653ff6fea/Mei/Geometry/ScatteringDiagram/KS/ChangeDegree.lean
[Mei-89e818a]: https://github.com/yuma-mizuno-lean/Mei/tree/89e818a8131530bb5a695081c1a5b01653ff6fea
-/

public section

noncomputable section

open TauCeti.CompletedGroup (projection)

namespace TauCeti.PositiveDegrees

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d e p : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [IsPositiveGrading e ℒ]
  [IsPositiveGrading p ℒ]

/-- Change of positive degree function on consistent completed KS diagram classes, defined by
conjugating the completed BCH group comparison {name}`changeDegreeEquiv` by
{name}`reconstructionEquiv`. This acts on consistent classes only and does not act on arbitrary
inconsistent diagrams. -/
def consistentChangeDegreeEquiv (hP : d.monoid = e.monoid) :
    Quotient (CompletedDiagram.consistentSetoid s d ℒ) ≃
      Quotient (CompletedDiagram.consistentSetoid s e ℒ) :=
  (d.reconstructionEquiv s ℒ).trans
    ((d.changeDegreeEquiv e ℒ hP).toEquiv.trans (e.reconstructionEquiv s ℒ).symm)

/-- Under {name}`reconstructionEquiv`, changing degree on consistent diagram classes corresponds to
changing degree on the completed BCH group. -/
@[simp]
theorem reconstructionEquiv_consistentChangeDegreeEquiv (hP : d.monoid = e.monoid)
    (x : Quotient (CompletedDiagram.consistentSetoid s d ℒ)) :
    e.reconstructionEquiv s ℒ (d.consistentChangeDegreeEquiv s e ℒ hP x) =
      d.changeDegreeEquiv e ℒ hP (d.reconstructionEquiv s ℒ x) := by
  simp only [consistentChangeDegreeEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]

/-- On the class of a consistent completed diagram, changing degree reconstructs the
degree-changed chamber transport. -/
theorem consistentChangeDegreeEquiv_mk (hP : d.monoid = e.monoid)
    (D : {D : CompletedDiagram s d ℒ // D.IsConsistent}) :
    d.consistentChangeDegreeEquiv s e ℒ hP (Quotient.mk _ D) =
      Quotient.mk _
        ⟨e.reconstruct s ℒ
          (d.changeDegreeEquiv e ℒ hP
            (D.property.transport D.val.degreePoint D.val.negDegreePoint)),
         e.isConsistent_reconstruct s ℒ _⟩ := by
  apply (e.reconstructionEquiv s ℒ).injective
  simp

/-- Changing degree sends the class of a reconstructed diagram to the class of the reconstruction
of the degree-changed completed BCH group element. -/
@[simp]
theorem consistentChangeDegreeEquiv_reconstruct (hP : d.monoid = e.monoid)
    (g : d.completedBCHGroup ℒ) :
    d.consistentChangeDegreeEquiv s e ℒ hP
        (Quotient.mk _ ⟨d.reconstruct s ℒ g, d.isConsistent_reconstruct s ℒ g⟩) =
      Quotient.mk _
        ⟨e.reconstruct s ℒ (d.changeDegreeEquiv e ℒ hP g),
         e.isConsistent_reconstruct s ℒ _⟩ := by
  apply (e.reconstructionEquiv s ℒ).injective
  simp

/-- Two consistent completed diagrams correspond under change of degree precisely when their
positive-to-negative chamber transports correspond under {name}`changeDegreeEquiv`. -/
theorem consistentChangeDegreeEquiv_mk_eq_iff (hP : d.monoid = e.monoid)
    (D : {D : CompletedDiagram s d ℒ // D.IsConsistent})
    (E : {E : CompletedDiagram s e ℒ // E.IsConsistent}) :
    d.consistentChangeDegreeEquiv s e ℒ hP (Quotient.mk _ D) = Quotient.mk _ E ↔
      d.changeDegreeEquiv e ℒ hP (D.property.transport D.val.degreePoint D.val.negDegreePoint) =
        E.property.transport E.val.degreePoint E.val.negDegreePoint := by
  rw [← (e.reconstructionEquiv s ℒ).injective.eq_iff,
    reconstructionEquiv_consistentChangeDegreeEquiv, reconstructionEquiv_mk,
    reconstructionEquiv_mk]

/-- Changing to the same positive degree function gives the identity equivalence on consistent
diagram classes. -/
@[simp]
theorem consistentChangeDegreeEquiv_refl :
    d.consistentChangeDegreeEquiv s d ℒ rfl = Equiv.refl _ := by
  ext x
  apply (d.reconstructionEquiv s ℒ).injective
  simp

/-- Reversing the change of degree gives the inverse equivalence on consistent diagram classes. -/
@[simp]
theorem consistentChangeDegreeEquiv_symm (hP : d.monoid = e.monoid) :
    (d.consistentChangeDegreeEquiv s e ℒ hP).symm =
      e.consistentChangeDegreeEquiv s d ℒ hP.symm := by
  apply Equiv.symm_eq_iff_trans_eq_refl.mpr
  ext x
  apply (d.reconstructionEquiv s ℒ).injective
  simp only [Equiv.trans_apply, Equiv.refl_apply, reconstructionEquiv_consistentChangeDegreeEquiv]
  rw [← d.changeDegreeEquiv_symm e ℒ hP]
  exact (d.changeDegreeEquiv e ℒ hP).symm_apply_apply _

/-- Successive changes of degree on consistent diagram classes agree with the direct comparison. -/
@[simp]
theorem consistentChangeDegreeEquiv_trans (hde : d.monoid = e.monoid)
    (hep : e.monoid = p.monoid) :
    (d.consistentChangeDegreeEquiv s e ℒ hde).trans (e.consistentChangeDegreeEquiv s p ℒ hep) =
      d.consistentChangeDegreeEquiv s p ℒ (hde.trans hep) := by
  ext x
  apply (p.reconstructionEquiv s ℒ).injective
  simpa only [Equiv.trans_apply, reconstructionEquiv_consistentChangeDegreeEquiv,
    MulEquiv.trans_apply] using
    DFunLike.congr_fun (d.changeDegreeEquiv_trans e p ℒ hde hep) (d.reconstructionEquiv s ℒ x)

/-- After changing degree, the order-{lean}`k` class of a nonzero homogeneous exponential diagram is
trivial precisely when {lean}`k` lies strictly below the target degree. -/
theorem levelClass_consistentChangeDegreeEquiv_reconstruct_expToCompletion_eq_one_iff
    (hP : d.monoid = e.monoid) {n : N} {y : L} (hy : y ∈ ℒ n) (hy₀ : y ≠ 0) (k : ℕ) :
    CompletedDiagram.levelClass k
        (d.consistentChangeDegreeEquiv s e ℒ hP
          (Quotient.mk _
            ⟨d.reconstruct s ℒ (d.expToCompletion ℒ y), d.isConsistent_reconstruct s ℒ _⟩)) =
      (e.finiteReconstructionEquiv s ℒ k).symm 1 ↔ (k : ℤ) < e.degree n := by
  rw [← (e.finiteReconstructionEquiv s ℒ k).injective.eq_iff, finiteReconstructionEquiv_levelClass,
    reconstructionEquiv_consistentChangeDegreeEquiv, reconstructionEquiv_mk, transport_reconstruct,
    changeDegreeEquiv_expToCompletion, Equiv.apply_symm_apply]
  exact e.projection_expToCompletion_eq_one_iff ℒ hy hy₀

section Scale

variable (c : ℕ) [NeZero c]

/-- Under a positive scaling {lean}`d.scale c`, the order-{lean}`k` finite class corresponds to the
original order-$`\lfloor k / c\rfloor` class via the scaled truncation equivalence. -/
theorem finiteReconstructionEquiv_levelClass_consistentChangeDegreeEquiv_scale (k : ℕ)
    (x : Quotient (CompletedDiagram.consistentSetoid s d ℒ)) :
    (d.scale c).finiteReconstructionEquiv s ℒ k
        (CompletedDiagram.levelClass k
          (d.consistentChangeDegreeEquiv s (d.scale c) ℒ (d.scale_monoid c).symm x)) =
      BCHGroup.map ((d.truncatedScaleEquiv ℒ c k).toLieHom.restrictScalars ℚ)
        (d.finiteReconstructionEquiv s ℒ (k / c) (CompletedDiagram.levelClass (k / c) x)) := by
  rw [finiteReconstructionEquiv_levelClass, reconstructionEquiv_consistentChangeDegreeEquiv,
    projection_changeDegreeEquiv_scale, finiteReconstructionEquiv_levelClass]

/-- Under the reverse scaling from {lean}`d.scale c` back to {lean}`d`, the order-{lean}`k` finite
class is computed from the scaled order-$`c \cdot k` class. -/
theorem finiteReconstructionEquiv_levelClass_consistentChangeDegreeEquiv_scale_symm (k : ℕ)
    (x : Quotient (CompletedDiagram.consistentSetoid s (d.scale c) ℒ)) :
    d.finiteReconstructionEquiv s ℒ k
        (CompletedDiagram.levelClass k
          ((d.scale c).consistentChangeDegreeEquiv s d ℒ (d.scale_monoid c) x)) =
      BCHGroup.map
        (((GradedLieHom.changeDegree (d.scale c) d (d.scale_monoid c) ℒ).truncatedMap k
          (PositiveDegreeMap.changeDegree_scale_self_modulus_le d c k)).restrictScalars ℚ)
        ((d.scale c).finiteReconstructionEquiv s ℒ (c * k)
          (CompletedDiagram.levelClass (c * k) x)) := by
  rw [finiteReconstructionEquiv_levelClass, reconstructionEquiv_consistentChangeDegreeEquiv,
    projection_changeDegreeEquiv_scale_symm, finiteReconstructionEquiv_levelClass]

end Scale

end TauCeti.PositiveDegrees
