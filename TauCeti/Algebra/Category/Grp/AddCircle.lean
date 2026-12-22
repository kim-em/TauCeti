/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Topology.Instances.AddCircle.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The short exact sequence $`0 \to \mathbb{Z} \to \mathbb{k} \to \operatorname{AddCircle}(p) \to 0`

For an abelian group $`\mathbb{k}` and $`p : \mathbb{k}`, the map $`n \mapsto n \cdot p` from
$`\mathbb{Z}` to $`\mathbb{k}` followed by the quotient map
$`\mathbb{k} \to \operatorname{AddCircle}(p) = \mathbb{k} / p\mathbb{Z}` is a short complex of
abelian groups, {forward}`AddCommGrpCat.addCircleShortComplex` applied to $`p`. When $`\mathbb{k}`
is torsion-free and $`p \ne 0` it is short exact
({forward}`AddCommGrpCat.addCircleShortComplex_shortExact`). For $`\mathbb{k} = \mathbb{R}` and
$`p = 1` this is the sequence $`0 \to \mathbb{Z} \to \mathbb{R} \to \mathbb{R}/\mathbb{Z} \to 0`
whose constant sheaves on a space give the Bockstein connecting maps
$`H^n(X; \mathbb{R}/\mathbb{Z}) \to H^{n+1}(X; \mathbb{Z})`.

## Main definitions

* {forward}`AddCommGrpCat.addCircleShortComplex` applied to $`p`: the short complex
  $`\mathbb{Z} \to \mathbb{k} \to \operatorname{AddCircle}(p)`.

## Main results

* {forward}`AddCommGrpCat.addCircleShortComplex_shortExact`: it is short exact when $`\mathbb{k}` is
  torsion-free and $`p \ne 0`.
-/

public noncomputable section

open CategoryTheory

namespace AddCommGrpCat

variable {𝕜 : Type} [AddCommGroup 𝕜] (p : 𝕜)

/-- The short complex {lean}`ℤ → 𝕜 → AddCircle p` of abelian groups: the map $`n \mapsto n \cdot p`
followed by the quotient map modulo $`p\mathbb{Z}`. -/
@[expose, simps]
def addCircleShortComplex : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (ofHom (zmultiplesHom 𝕜 p))
    (ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples p)))
    (by ext; simp)

/-- *The sequence $`0 \to \mathbb{Z} \to \mathbb{k} \to \operatorname{AddCircle}(p) \to 0` is short
exact* when {lean}`𝕜` is torsion-free and $`p \ne 0`. -/
theorem addCircleShortComplex_shortExact [IsAddTorsionFree 𝕜] {p : 𝕜} (hp : p ≠ 0) :
    (addCircleShortComplex p).ShortExact where
  exact := (ShortComplex.ab_exact_iff _).2 fun x hx ↦
    AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff x).1 hx)
  mono_f := (mono_iff_injective _).2 (IsAddTorsionFree.zsmul_left_injective (G := 𝕜) hp)
  epi_g := (epi_iff_surjective _).2 QuotientAddGroup.mk_surjective

end AddCommGrpCat
