/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.Algebra.Category.Grp.NsmulShortComplex

-- The Tate short complex is not exposed, and its public lemmas give its first map only up to
-- `eqToHom`s that do not cancel without unfolding it; the commutativity of the first square of
-- the morphism out of it is checked by unfolding it.
import all TauCeti.Algebra.Category.Grp.KummerSequence

set_option doc.verso true

/-!
# The Kummer sequence maps to the sequence of the $`n`-th power

For a functor $`G` from $`C` to {name}`AddCommGrpCat` and $`n \ne 0`, evaluation at
$`(n : \mathbb{Q})^{-1}` maps the Tate short complex
$`0 \to \mathbb{T} \to \operatorname{Hom}(\mathbb{Q}, G) \to G \to 0` of
{name}`CategoryTheory.Functor.tateShortComplex` (the Kummer sequence for $`G = G_m`) to the short
complex $`0 \to G[n] \to G \to G \to 0` of multiplication by $`n`,
{name}`CategoryTheory.Functor.nsmulShortComplex` of $`G` and $`n`, by the identity on the last
term: $`n \cdot \chi((n : \mathbb{Q})^{-1}) = \chi(1)`
({name}`CategoryTheory.Functor.evalRatNatTrans_inv_comp_nsmul_id`). For $`G` the units of a
functor to rings, written additively, the target is the sequence
$`0 \to \mu_n \to G_m \to G_m \to 0` of the $`n`-th power.

## Main definitions

* {forward}`CategoryTheory.Functor.tateEvalInvNatTrans` of $`G` and $`n`: evaluation
  $`\chi \mapsto \chi((n : \mathbb{Q})^{-1})` on the Tate module functor, with values in the
  $`n`-torsion subfunctor {name}`CategoryTheory.Functor.torsionByFunctor` of $`G` and $`n`.
* {forward}`CategoryTheory.Functor.tateShortComplexToNsmulShortComplex` of $`G` and $`n`: for
  $`n \ne 0`, the morphism from the Tate short complex of $`G` to
  {name}`CategoryTheory.Functor.nsmulShortComplex` of $`G` and $`n` given by
  $`\chi \mapsto \chi((n : \mathbb{Q})^{-1})` on the first two terms and by the identity on the
  last.

## Main results

* {forward}`CategoryTheory.Functor.nsmulShortComplex_shortExact_of_isAbsolutelyIntegrallyClosed`:
  for $`n \ne 0` and a functor to absolutely integrally closed rings, the $`n`-th power sequence
  $`0 \to \mu_n \to G_m \to G_m \to 0` is short exact.

## References

* J. S. Milne, _Étale Cohomology_, Princeton University Press (1980), the Kummer sequence of the
  multiplicative group.
* ShortProof: the folder [grh][grh-folder] of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file
  [src/Lib/Cohomology/ProjectiveLine/ChernClass.lean][ChernClass] (declarations
  [New.Variety.kummerSeq][ChernClass-75], [New.Variety.tateModule][ChernClass-88] and
  [New.Variety.tateModule\_apply\_inv\_mem\_rootsOfUnity][ChernClass-174]), as cited by the
  References of {module}`TauCeti.Algebra.Category.Grp.KummerSequence`, the module of
  {name}`CategoryTheory.Functor.tateShortComplex`, {name}`CategoryTheory.Functor.tateFunctor` and
  {name}`CategoryTheory.Functor.tateFunctor_apply_inv_nsmul`, on which the evaluation maps here
  are built.

[grh-folder]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
[ChernClass]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean
[ChernClass-75]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean#L75
[ChernClass-88]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean#L88
[ChernClass-174]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/ProjectiveLine/ChernClass.lean#L174
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (G : C ⥤ AddCommGrpCat.{w})

/-- *The {lean}`n`-th power sequence $`0 \to \mu_n \to G_m \to G_m \to 0` is short exact* for a
functor {lean}`g` to absolutely integrally closed rings and $`n \ne 0`: every unit of such a ring is
an {lean}`n`-th power. -/
theorem nsmulShortComplex_shortExact_of_isAbsolutelyIntegrallyClosed (g : C ⥤ CommRingCat.{w})
    [∀ c, TauCeti.IsAbsolutelyIntegrallyClosed (g.obj c)] {n : ℕ} (hn : n ≠ 0) :
    ((g ⋙ CommRingCat.additiveUnits).nsmulShortComplex n).ShortExact :=
  (nsmulShortComplex_shortExact_iff _ n).mpr fun c ↦
    (tateShortComplex_shortExact_iff _).mp (kummerShortComplex_shortExact g) c n hn

/-! # Evaluation on the Tate module -/

variable (n : ℕ)

/-- Evaluation $`\chi \mapsto \chi (n : \mathbb{Q})^{-1}` on the Tate module at one object, with
values in the {lean}`n`-torsion. -/
private def tateEvalInvApp (c : C) : G.tateFunctor.obj c ⟶ (G.torsionByFunctor n).obj c :=
  AddCommGrpCat.ofHom <|
    ((AddMonoidHom.eval ((n : ℚ)⁻¹)).comp
      (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker.subtype).codRestrict _
        fun χ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (G.tateFunctor_apply_inv_nsmul χ n)

private theorem tateEvalInvApp_apply_val (c : C) (χ : G.tateFunctor.obj c) :
    (tateEvalInvApp G n c χ).val = χ.val (n : ℚ)⁻¹ :=
  rfl

/-- Evaluation $`\chi \mapsto \chi (n : \mathbb{Q})^{-1}` on the Tate module functor, with values in
the {lean}`n`-torsion subfunctor: $`n \cdot \chi (n : \mathbb{Q})^{-1} = 0` when $`\chi 1 = 0`. For
$`n = 0` it is zero, as $`(0 : \mathbb{Q})^{-1} = 0`. -/
def tateEvalInvNatTrans : G.tateFunctor ⟶ G.torsionByFunctor n where
  app := tateEvalInvApp G n
  naturality _ _ f := by
    ext χ
    apply Subtype.ext
    simp [tateEvalInvApp_apply_val, torsionByFunctor_map_apply_val, tateFunctor_map_apply_val]

/-- {lean}`G.tateEvalInvNatTrans n` sends {lean}`χ` to $`\chi (n : \mathbb{Q})^{-1}`. -/
@[simp]
theorem tateEvalInvNatTrans_app_apply_val (c : C) (χ : G.tateFunctor.obj c) :
    ((G.tateEvalInvNatTrans n).app c χ).val = χ.val (n : ℚ)⁻¹ :=
  (rfl)

/-! # The morphism of short complexes -/

variable [NeZero n]

/-- The morphism from the Tate short complex
$`0 \to \mathbb{T} \to \operatorname{Hom}(\mathbb{Q}, G) \to G \to 0` to the short complex
$`0 \to G[n] \to G \to G \to 0` of multiplication by {lean}`n`, for $`n \ne 0`: evaluation
$`\chi \mapsto \chi (n : \mathbb{Q})^{-1}` on the first two terms and the identity on the last. The
terms of the Tate short complex are {lean}`G.tateFunctor`, {lean}`G.homRatFunctor` and {lean}`G` up
to the equalities {name}`tateShortComplex_X₁`, {name}`tateShortComplex_X₂` and
{name}`tateShortComplex_X₃`, along which the components are composed with {name}`eqToHom`. For
{lean}`G` the units of a functor to rings, it sends the Kummer sequence to the sequence of the
{lean}`n`-th power. -/
def tateShortComplexToNsmulShortComplex : G.tateShortComplex ⟶ G.nsmulShortComplex n where
  τ₁ := eqToHom (tateShortComplex_X₁ G) ≫ G.tateEvalInvNatTrans n
  τ₂ := eqToHom (tateShortComplex_X₂ G) ≫ G.evalRatNatTrans (n : ℚ)⁻¹
  τ₃ := eqToHom (tateShortComplex_X₃ G)
  -- With the Tate short complex unfolded, the `eqToHom`s are identities and both composites
  -- send `χ` to `χ (n : ℚ)⁻¹`.
  comm₁₂ := rfl
  comm₂₃ := by
    rw [tateShortComplex_g, Category.assoc, evalRatNatTrans_inv_comp_nsmul_id G (NeZero.ne n)]
    simp

/-- The first component of {lean}`G.tateShortComplexToNsmulShortComplex n` is evaluation at
$`(n : \mathbb{Q})^{-1}`. -/
@[simp]
theorem tateShortComplexToNsmulShortComplex_τ₁ :
    (G.tateShortComplexToNsmulShortComplex n).τ₁ =
      eqToHom (tateShortComplex_X₁ G) ≫ G.tateEvalInvNatTrans n :=
  (rfl)

/-- The second component of {lean}`G.tateShortComplexToNsmulShortComplex n` is evaluation at
$`(n : \mathbb{Q})^{-1}`. -/
@[simp]
theorem tateShortComplexToNsmulShortComplex_τ₂ :
    (G.tateShortComplexToNsmulShortComplex n).τ₂ =
      eqToHom (tateShortComplex_X₂ G) ≫ G.evalRatNatTrans (n : ℚ)⁻¹ :=
  (rfl)

/-- The morphism from the Tate short complex to the {lean}`n`-th power sequence is the identity on
the last term, whose source {lean}`G.tateShortComplex.X₃` is {lean}`G`. -/
@[simp]
theorem tateShortComplexToNsmulShortComplex_τ₃ :
    (G.tateShortComplexToNsmulShortComplex n).τ₃ = eqToHom (tateShortComplex_X₃ G) :=
  (rfl)

end CategoryTheory.Functor
