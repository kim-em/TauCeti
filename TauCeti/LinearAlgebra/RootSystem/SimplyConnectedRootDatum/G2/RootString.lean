/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Chain
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# Root strings in the pinned $`G_2` root datum

This file records root-string calculations for the short-root span in characteristic three
and for the long–short Chevalley straightening relation. For the pinned datum
{name}`TauCeti.DynkinType.g2SimplyConnectedRootDatum` they say:

* a long root pairs by a multiple of three with every short coroot;
* whenever a long root plus a short root is a root, the resulting root is short;
* whenever two short roots add to a long root, their root string has bottom coefficient two;
* when a root sum is long, adding either summand again does not give a root.

The long-sum statement means that the corresponding Chevalley bracket coefficient is
$`\pm(2 + 1) = \pm3`, the sign depending on the choice of Chevalley basis. Thus the first three
results are the integral root-datum input for proving that the span of the short root spaces,
together with the short coroot directions, is an ideal after base change to characteristic three.
The absence of higher roots also gives the class-two Chevalley commutator relation at a long root
sum. The descending string lengths for a short pair with short sum and for a short–long pair are
those of {module -checked}`TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString`, which holds for
every finite crystallographic root pairing over a domain of characteristic zero.

Finally, a sum of two long roots that is a root is long, and the roots $`2\alpha + \beta`,
$`\alpha + 2\beta` (for two short roots with short sum) and $`2\alpha + \beta`, $`3\alpha + \beta`,
$`3\alpha + 2\beta` (for $`\alpha` short and $`\beta` long with $`\alpha + \beta` a root) exist.
Together with the long-sum statement, these sort every pair of roots whose sum is a root into one of
the shapes of the $`G_2` Chevalley commutator relations.

## Main results

* {forward}`TauCeti.DynkinType.three_dvd_g2_pairing_of_long_short`: a long root pairs with a short
  coroot by a multiple of three.
* {forward}`TauCeti.DynkinType.g2Length_eq_one_of_long_add_short_eq_root`: a root obtained by adding
  a long and a short root is short.
* {forward}`TauCeti.DynkinType.g2_chainBotCoeff_eq_two_of_short_add_short_eq_long`: two short roots
  whose sum is long have bottom root-string coefficient two.
* {forward}`TauCeti.DynkinType.g2_root_add_notMem_range_of_add_eq_long`: a long root sum has no
  higher roots.
* {forward}`TauCeti.DynkinType.g2Length_eq_three_of_long_add_long_eq_root`: a sum of two long roots
  that is a root is long.
* {forward}`TauCeti.DynkinType.g2_exists_root_eq_add_of_short_add_short_eq_short` and
  {forward}`TauCeti.DynkinType.g2_exists_root_eq_add_of_short_add_long_eq_root`: the roots
  $`i\alpha + j\beta` occurring in the three- and four-factor $`G_2` commutator relations exist.

## References

The coordinates and numbering follow Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_,
Plate IX.  The coefficient-three phenomenon is the type $`G_2` entry in the Chevalley commutator
relations; see R. W. Carter, _Simple Groups of Lie Type_, Chapter 5.
-/

public section

namespace TauCeti.DynkinType

open Function Set

/-- A long root of the pinned $`G_2` datum pairs by a multiple of three with every short coroot.

This is the toral coefficient that vanishes after base change to characteristic three. -/
theorem three_dvd_g2_pairing_of_long_short (i j : Fin 12) (hi : g2Length i = 3)
    (hj : g2Length j = 1) : (3 : ℤ) ∣ g2SimplyConnectedRootDatum.pairing i j := by
  rw [g2SimplyConnectedRootDatum_pairing, g2Root_apply, g2Coroot_apply]
  rw [g2Length_apply] at hi hj
  revert i j
  decide +kernel

/-- Adding a long root and a short root in the pinned $`G_2` datum can only produce a short root.

This is the root-space closure statement needed for the characteristic-three short-root ideal. -/
theorem g2Length_eq_one_of_long_add_short_eq_root (i j k : Fin 12)
    (hi : g2Length i = 3) (hj : g2Length j = 1)
    (hadd : g2SimplyConnectedRootDatum.root k =
      g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root j) :
      g2Length k = 1 := by
  simp only [g2SimplyConnectedRootDatum_root, g2Root_apply] at hadd
  rw [g2Length_apply] at hi hj ⊢
  revert i j k
  decide +kernel

private theorem g2Pairing_eq_one_of_short_add_short_eq_long (i j k : Fin 12)
    (hi : g2Length i = 1) (hj : g2Length j = 1) (hk : g2Length k = 3)
    (hadd : g2SimplyConnectedRootDatum.root k =
      g2SimplyConnectedRootDatum.root j + g2SimplyConnectedRootDatum.root i) :
      g2SimplyConnectedRootDatum.pairing j i = 1 := by
  simp only [g2SimplyConnectedRootDatum_root, g2SimplyConnectedRootDatum_pairing,
    g2Root_apply, g2Coroot_apply] at hadd ⊢
  rw [g2Length_apply] at hi hj hk
  revert i j k
  decide +kernel

private theorem g2Root_add_two_smul_ne_root_of_short_add_short_eq_long (i j k l : Fin 12)
    (hi : g2Length i = 1) (hj : g2Length j = 1) (hk : g2Length k = 3)
    (hadd : g2SimplyConnectedRootDatum.root k =
      g2SimplyConnectedRootDatum.root j + g2SimplyConnectedRootDatum.root i) :
      g2SimplyConnectedRootDatum.root l ≠
        g2SimplyConnectedRootDatum.root j + 2 • g2SimplyConnectedRootDatum.root i := by
  simp only [g2SimplyConnectedRootDatum_root, g2Root_apply] at hadd ⊢
  rw [g2Length_apply] at hi hj hk
  revert i j k l
  decide +kernel

/-- If two short roots of the pinned $`G_2` datum add to a long root, the bottom coefficient of
their root string is two.  Consequently the associated Chevalley bracket coefficient is $`\pm3`
(the sign depending on the choice of Chevalley basis), and vanishes in characteristic three. -/
theorem g2_chainBotCoeff_eq_two_of_short_add_short_eq_long (i j k : Fin 12)
    (hj : g2Length j = 1) (hk : g2Length k = 3)
    (hadd : g2SimplyConnectedRootDatum.root k =
      g2SimplyConnectedRootDatum.root j + g2SimplyConnectedRootDatum.root i) :
      g2SimplyConnectedRootDatum.chainBotCoeff i j = 2 := by
  let P := g2SimplyConnectedRootDatum
  have hi : g2Length i = 1 := by
    rcases g2Length_eq_one_or_eq_three i with h | h
    · exact h
    · have := g2Length_eq_one_of_long_add_short_eq_root i j k h hj (hadd.trans (add_comm _ _))
      omega
  have hadd_mem : P.root i + P.root j ∈ range P.root := by
    refine ⟨k, ?_⟩
    rw [hadd, add_comm]
  have hli : LinearIndependent ℤ ![P.root i, P.root j] :=
    P.linearIndependent_of_add_mem_range_root' hadd_mem
  have htop_ge : 1 ≤ P.chainTopCoeff i j := P.one_le_chainTopCoeff_of_root_add_mem hadd_mem
  have htop_le : P.chainTopCoeff i j ≤ 1 := by
    by_contra hnot
    have htwo : 2 ≤ P.chainTopCoeff i j := by omega
    obtain ⟨l, hl⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).2 htwo
    exact g2Root_add_two_smul_ne_root_of_short_add_short_eq_long i j k l hi hj hk hadd hl
  have hpair : P.pairing j i = 1 :=
    g2Pairing_eq_one_of_short_add_short_eq_long i j k hi hj hk hadd
  have hpairIn : P.pairingIn ℤ j i = 1 := by
    simpa using (P.algebraMap_pairingIn ℤ j i).trans hpair
  have hstring := P.chainBotCoeff_sub_chainTopCoeff hli
  rw [hpairIn] at hstring
  omega

/-- If the sum of two $`G_2` roots is long, adding either summand to that sum does not give a
root. This is the absence of higher roots in the corresponding class-two root string. -/
theorem g2_root_add_notMem_range_of_add_eq_long (i j k : Fin 12)
    (hk : g2Length k = 3)
    (hadd : g2SimplyConnectedRootDatum.root k =
      g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root j) :
    g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root k ∉
      range g2SimplyConnectedRootDatum.root := by
  rintro ⟨l, hl⟩
  simp only [g2SimplyConnectedRootDatum_root, g2Root_apply] at hadd hl
  rw [g2Length_apply] at hk
  revert i j k l
  decide +kernel

/-- A root obtained by adding two long roots in the pinned $`G_2` datum is long: the long roots
form a closed subsystem of type $`A_2`. -/
theorem g2Length_eq_three_of_long_add_long_eq_root (i j k : Fin 12)
    (hi : g2Length i = 3) (hj : g2Length j = 3)
    (hadd : g2SimplyConnectedRootDatum.root k =
      g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root j) :
    g2Length k = 3 := by
  simp only [g2SimplyConnectedRootDatum_root, g2Root_apply] at hadd
  rw [g2Length_apply] at hi hj ⊢
  revert i j k
  decide +kernel

/-- If two short roots of the pinned $`G_2` datum add to a short root {lean}`k`, then
$`2i + j = i + k` and $`i + 2j = k + j` are roots: the three-term configuration of the short-pair
commutator relation. -/
theorem g2_exists_root_eq_add_of_short_add_short_eq_short (i j k : Fin 12)
    (hi : g2Length i = 1) (hj : g2Length j = 1) (hk : g2Length k = 1)
    (hadd : g2SimplyConnectedRootDatum.root k =
      g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root j) :
    ∃ l m : Fin 12,
      g2SimplyConnectedRootDatum.root l =
          g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root k ∧
        g2SimplyConnectedRootDatum.root m =
          g2SimplyConnectedRootDatum.root k + g2SimplyConnectedRootDatum.root j := by
  simp only [g2SimplyConnectedRootDatum_root, g2Root_apply] at hadd ⊢
  rw [g2Length_apply] at hi hj hk
  revert i j k
  decide +kernel

/-- If a short root {lean}`i` and a long root {lean}`j` of the pinned $`G_2` datum add to a root
{lean}`k`, then $`2i + j = i + k`, $`3i + j` and $`3i + 2j` are roots: the configuration of the
four-factor short–long commutator relation. -/
theorem g2_exists_root_eq_add_of_short_add_long_eq_root (i j k : Fin 12)
    (hi : g2Length i = 1) (hj : g2Length j = 3)
    (hadd : g2SimplyConnectedRootDatum.root k =
      g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root j) :
    ∃ l m o : Fin 12,
      g2SimplyConnectedRootDatum.root l =
          g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root k ∧
        g2SimplyConnectedRootDatum.root m =
          g2SimplyConnectedRootDatum.root i + g2SimplyConnectedRootDatum.root l ∧
        g2SimplyConnectedRootDatum.root o =
          g2SimplyConnectedRootDatum.root l + g2SimplyConnectedRootDatum.root k := by
  simp only [g2SimplyConnectedRootDatum_root, g2Root_apply] at hadd ⊢
  rw [g2Length_apply] at hi hj
  revert i j k
  decide +kernel

end TauCeti.DynkinType
