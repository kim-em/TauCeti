/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Rank-one reconstruction is a single labelled wall

In one real dimension each finite reconstruction labels its wall by the entire group element. The
completed label at cutoff $`k` is therefore
{forward_lean (ns := TauCeti.PositiveDegrees)}`CompletedGroup.projection k g`, and a nontrivial wall
exists exactly when that projection is nontrivial. For the integer lattice, apply
{forward (full := TauCeti.PositiveDegrees.reconstruct_level_label_of_finrank_eq_one)}`PositiveDegrees.reconstruct_level_label_of_finrank_eq_one`
with
{name (scope := "TauCeti.Geometry.Toric.Algebraic.Lattice.Basic")}`IsIntegralLattice.finrank_eq_one_intDual`
applied to $`h`.

## References

* T. Bridgeland, _Scattering diagrams, Hall algebras and stability conditions_, §§3.2–3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from [Mei/Geometry/ScatteringDiagram/KS/Reconstruction/RankOne.lean][RankOne] in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  [89e818a8131530bb5a695081c1a5b01653ff6fea][Mei-89e818a] (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Codex.

[RankOne]: https://github.com/yuma-mizuno-lean/Mei/blob/89e818a8131530bb5a695081c1a5b01653ff6fea/Mei/Geometry/ScatteringDiagram/KS/Reconstruction/RankOne.lean
[Mei-89e818a]: https://github.com/yuma-mizuno-lean/Mei/tree/89e818a8131530bb5a695081c1a5b01653ff6fea
-/

public section

noncomputable section

open Set SignType
open TauCeti.CompletedGroup (projection)

namespace TauCeti

/-! ### One-dimensional reconstruction -/

section Reconstruction

variable {N V R L : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  (s : KSSpace h) (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] {k : ℕ}

local notation "G" => BCHGroup (d.truncatedLie ℒ k)

namespace PositiveDegrees

/-- In a one-dimensional ambient space, every wall of a finite reconstruction carries the full
truncated group element. -/
theorem reconstructFinite_label_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (a : G) (P : (d.arrangementComplex h k).walls) :
    (d.reconstructFinite s ℒ a).label P = a := by
  have hP := ((d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim).mp P.property).1
  have hzero : (0 : V) ∈ intrinsicInterior ℝ (P : Set V) := by simp [hP]
  rw [d.reconstructFinite_label s ℒ a P hzero, SignType.zero_eq_zero, s.signFactor_zero_zero]

/-- In a one-dimensional ambient space, every wall of the order-{lean}`k` level of
$`\operatorname{reconstruct}(g)` carries the order-{lean}`k` projection of {lean}`g`. -/
theorem reconstruct_level_label_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (g : d.completedBCHGroup ℒ) (k : ℕ) (P : ((d.reconstruct s ℒ g).complex k).walls) :
    ((d.reconstruct s ℒ g).level k).label P = projection k g := by
  rw [d.reconstruct_level_label s ℒ g k P]
  exact d.reconstructFinite_label_of_finrank_eq_one s ℒ hdim (projection k g) _

/-- In a one-dimensional ambient space, cutoff {lean}`k` of $`\operatorname{reconstruct}(g)` has a
nontrivial wall if and only if {lean}`CompletedGroup.projection k g ≠ 1`. -/
theorem exists_reconstruct_level_label_ne_one_iff_of_finrank_eq_one (hdim : Module.finrank ℝ V = 1)
    (g : d.completedBCHGroup ℒ) (k : ℕ) :
    (∃ P : ((d.reconstruct s ℒ g).complex k).walls,
        ((d.reconstruct s ℒ g).level k).label P ≠ 1) ↔
      projection k g ≠ 1 := by
  constructor
  · rintro ⟨P, hP⟩
    rwa [d.reconstruct_level_label_of_finrank_eq_one s ℒ hdim g k P] at hP
  · intro hg
    have hmem : ({0} : Set V) ∈ ((d.reconstruct s ℒ g).complex k).walls := by
      rw [d.reconstruct_complex]
      exact (d.mem_arrangementComplex_walls_iff_of_finrank_eq_one h hdim).mpr
        ⟨rfl, d.nonempty_cutoff_sdiff_zero_of_ne_one ℒ hg⟩
    refine ⟨⟨{0}, hmem⟩, ?_⟩
    rwa [d.reconstruct_level_label_of_finrank_eq_one s ℒ hdim]

end PositiveDegrees

end Reconstruction

end TauCeti
