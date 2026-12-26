/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# Shapiro's lemma for Tate cohomology

Let $`G` be a finite group, $`S` a subgroup of $`G` and $`A` a representation of $`S`. This file
identifies the Tate cohomology of the coinduced representation $`\operatorname{Coind}_S^G A` with
that of $`A`:

$`\hat{H}^n(G, \operatorname{Coind}_S^G A) \cong \hat{H}^n(S, A)`.

Mathlib's Shapiro lemma {name}`groupCohomology.coindIso` gives this for ordinary cohomology, which
is Tate cohomology in positive degrees, so the isomorphism holds in every positive degree for every
finite group ({forward (full := TauCeti.TateCohomology.coindIsoPos)}`coindIsoPos`). When $`G` is
cyclic, so is $`S`, and two-periodicity of Tate cohomology
({name}`Rep.FiniteCyclicGroup.periodicIso`) carries every degree to a positive one, on both sides at
once ({forward (full := TauCeti.TateCohomology.coindIso)}`coindIso`).

This is how the Tate cohomology of a module whose summands are permuted transitively by $`G` is
computed from the stabilizer of one summand: for instance the units of a semi-local algebra
$`K_v \otimes_{K} L` of a cyclic extension of number fields, coinduced from the decomposition group
of one place above $`v`.

## Main definitions

* {forward}`TauCeti.TateCohomology.coindIsoPos`:
  $`\hat{H}^n(G, \operatorname{Coind}_S^G A) \cong \hat{H}^n(S, A)` for $`G` finite and every
  positive $`n : \mathbb{N}`.
* {forward}`TauCeti.TateCohomology.coindIso`:
  $`\hat{H}^n(G, \operatorname{Coind}_S^G A) \cong \hat{H}^n(S, A)` for $`G` finite cyclic and every
  $`n : \mathbb{Z}`.

## References

* J. S. Milne, _Class Field Theory_, Chapter II, Proposition 1.11 (Shapiro's lemma) and §3
  (Tate cohomology), and Chapter VII, §2.
-/

public section
noncomputable section

universe u

open CategoryTheory Rep

namespace TauCeti.TateCohomology

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (S : Subgroup G) [Fintype S]
  (A : Rep R S)

/-- *Shapiro's lemma for Tate cohomology in positive degrees.* For a subgroup {lean}`S` of a finite
group {lean}`G` and a representation {lean}`A` of {lean}`S`, the Tate cohomology of the coinduced
representation $`\operatorname{Coind}_S^G A` is that of {lean}`A`, in every positive degree
{lean}`n`. -/
def coindIsoPos (n : ℕ) [NeZero n] : tateCohomology (coind S.subtype A) n ≅ tateCohomology A n :=
  (_root_.TateCohomology.isoGroupCohomology n).app _ ≪≫ groupCohomology.coindIso A n ≪≫
    ((_root_.TateCohomology.isoGroupCohomology n).app A).symm

variable [IsCyclic G]

/-- Shapiro's isomorphism in a positive degree {lean}`m` congruent to {lean}`n` modulo two,
transported to degree {lean}`n` by two-periodicity on both sides. -/
private def coindIsoOfModEq (n : ℤ) (m : ℕ) [NeZero m] (h : n ≡ m [ZMOD 2]) :
    tateCohomology (coind S.subtype A) n ≅ tateCohomology A n :=
  Rep.FiniteCyclicGroup.periodicIso _ n m h ≪≫ coindIsoPos S A m ≪≫
    Rep.FiniteCyclicGroup.periodicIso A m n h.symm

/-- *Shapiro's lemma for Tate cohomology of a finite cyclic group.* For a subgroup {lean}`S` of a
finite cyclic group {lean}`G` and a representation {lean}`A` of {lean}`S`, the Tate cohomology of
the coinduced representation $`\operatorname{Coind}_S^G A` is that of {lean}`A`, in every degree
$`n : \mathbb{Z}`.
-/
def coindIso (n : ℤ) : tateCohomology (coind S.subtype A) n ≅ tateCohomology A n :=
  haveI : NeZero (n % 2 + 2).toNat := ⟨by omega⟩
  coindIsoOfModEq S A n (n % 2 + 2).toNat <| by
    unfold Int.ModEq
    omega

end TauCeti.TateCohomology
