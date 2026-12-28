/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Comparison
public import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Basic

set_option doc.verso true

/-!
# Shimura's generator $`T(p, \ldots, p)` in the local Hecke ring of $`\mathrm{GL}_n`

The Laurent presentation
{name (scope := "TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Localization")}`HeckeRing.GLn.laurentPolynomialRingEquiv`
of the $`p`-local rational Hecke ring of $`\mathrm{GL}_n` inverts the last of Shimura's generators
{name}`HeckeRing.GLn.heckeGen` of the $`p`-local subring $`R_p`, the operator $`T(p, \ldots, p)`.
The comparison {name}`HeckeRing.GLn.pLocalSubringPadicEquiv` of $`R_p` with the integral local
Hecke ring $`H(\mathrm{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \mathrm{GL}_n(\mathbb{Q}_p))`
sends it to the central coset $`[K (p I) K]` ({name}`HeckeRing.GLn.padicScalarElem`), which becomes
the unit {name}`HeckeRing.GLn.padicScalarUnit` of the rational local Hecke ring. This module links
the two presentations and so imports both.

## Main results

* {forward}`HeckeRing.GLn.pLocalSubringPadicEquiv_heckeGen_rev_zero`: the comparison sends
  $`T(p, \ldots, p)` to $`[K (p I) K]`.

## References

* \[J. A. Rhodes and T. R. Shemanske,
  _Rationality theorems for Hecke operators on GL\_n_\]\[rhodes1999\], §3.1.
-/

public section

open TauCeti

namespace HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

/-- {name}`pLocalSubringPadicEquiv` sends the last Shimura generator $`T(p, \ldots, p)`, the element
that the Laurent presentation {forward}`HeckeRing.GLn.laurentPolynomialRingEquiv` inverts, to the
central coset $`[K (p I) K]`, whose image in the rational local Hecke ring is the unit
{name}`padicScalarUnit`. -/
theorem pLocalSubringPadicEquiv_heckeGen_rev_zero [NeZero n] :
    pLocalSubringPadicEquiv n p ⟨heckeGen n p (Fin.rev 0), heckeGen_mem_pLocalSubring n p _⟩ =
      padicScalarElem n p ℤ := by
  have hT : (⟨heckeGen n p (Fin.rev 0), heckeGen_mem_pLocalSubring n p _⟩ : pLocalSubring n p) =
      ⟨diagElem (primePowDiag n p fun _ ↦ 1),
        diagElem_primePowDiag_mem_pLocalSubring n p _⟩ :=
    Subtype.ext ((heckeGen_rev_zero n p).trans (congrArg diagElem (primePowDiag_one n p).symm))
  rw [hT, pLocalSubringPadicEquiv_diagElem, padicScalarElem_def]
  exact congrArg (HeckeCosetModule.single ℤ · 1) (HeckeCoset.mk_congr_val (by
    simp only [pow_one]
    rw [diagGL_const, padicPrimeUnit_eq_mk0, padicScalar_def]))

end HeckeRing.GLn
