/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke triple of $`\Gamma_1(N)`

The submonoid $`\Delta_0(N) \subseteq \operatorname{GL}_2(\mathbb{Q})` of integral matrices with
positive determinant that are upper-triangular modulo $`N` with unit upper-left entry, and the Hecke
triple it forms with the image of the congruence subgroup $`\Gamma_1(N)`. This is the level-$`N`
counterpart of the arithmetic triple $`(\Delta_n, \operatorname{SL}_n(\mathbb{Z}))`, and the setting
in which the Hecke operators on $`M_k(\Gamma_1(N))` live.

$`\Delta_0(N)` is the classical semigroup of Miyake, _Modular Forms_, §4.5: integral, of positive
determinant, with $`c \equiv 0` and $`a` coprime to $`N`, the coprimality spelled here as
{forward_lean}`IsUnit (a : ZMod N)`. Asking the upper-left entry to be a _unit_ rather than
$`\equiv 1` is what makes $`\Gamma_0(N) \le \Delta_0(N)`, so that the resulting Hecke ring carries
the diamond operators alongside the $`T_p`: an element of $`\Gamma_0(N)` has $`ad \equiv 1` modulo
$`N`, hence unit $`a`, but $`a \equiv 1` only for the elements of $`\Gamma_1(N)` itself. The smaller
classical semigroup $`\Delta_1(N)`, cut out by $`a \equiv 1`, is the sub-semigroup carrying the
$`T_p` alone.

Determinants divisible by $`N` are deliberately admitted: $`\operatorname{diag}(1, p)` lies in
$`\Delta_0(N)` even when $`p \mid N`, where it gives the bad-prime operator $`U_p`. Because of this,
the whole determinant-$`n` part of $`\Delta_0(N)` is the full diamond orbit of the classical $`T_n`,
not $`T_n` itself; an operator defined downstream must be cut out of the $`a \equiv 1` part rather
than taken as that entire fibre.

Ported from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Gamma1Pair.lean](https://github.com/CBirkbeck/AINTLIB),
Chris Birkbeck).

## Main results

* the Hecke triple
  $`(\Delta_0(N), \operatorname{map}(\operatorname{mapGL}(\mathbb{Q}), \Gamma_1(N)), \operatorname{map}(\operatorname{mapGL}(\mathbb{Q}), \Gamma_1(N)))`
  instance.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Chapter 3.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup Subgroup
  Subgroup.Commensurable HeckeRing.GLn

open scoped Pointwise MatrixGroups

namespace HeckeRing.GL2

variable (N : ℕ) [NeZero N]

/-- *The Hecke triple of $`\Gamma_1(N)`*:
$`\Gamma_1(N) \le \Delta_0(N) \le \operatorname{commensurator}(\Gamma_1(N))` inside
$`\operatorname{GL}_2(\mathbb{Q})` — the setting of the Hecke operators on modular forms of level
{lean}`N`.

Stated at the unfolded {lean}`(Gamma1 N).map (mapGL ℚ)`, which is the spelling consumers meet: the
level of a modular form of level {lean}`N` is written {lean}`(Gamma1 N).map (mapGL ℝ)` and its
rational companion arrives in the same shape. Instance search does not unfold a {lit}`def`, so an
abbreviation for this subgroup would not be found here anyway. -/
instance : IsHeckeTriple (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) :=
  IsHeckeTriple.of_diagonal
    (fun _ hg ↦ Gamma0Image_le_Delta0 N
      ((Gamma0Image_def N).symm ▸ Subgroup.map_mono (Gamma1_le_Gamma0 N) hg))
    (Delta0_le_commensurator_map N (Gamma1 N))

end HeckeRing.GL2
