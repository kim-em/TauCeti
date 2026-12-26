/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Rationality
public import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
public import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The branching rule from $`\operatorname{GL} (n + 1) \mathbb{C}` to
$`\operatorname{GL} n \mathbb{C}`

Restrict an irreducible rational representation $`V_{\lambda}` of
$`\operatorname{GL} (n + 1) \mathbb{C}` along the block inclusion
{name}`TauCeti.glBlockSucc` :
$`\operatorname{GL} n \mathbb{C} \to \operatorname{GL} (n + 1) \mathbb{C}`,
$`g \mapsto \operatorname{diag}(g, 1)`. The
*branching rule* says that the restriction is multiplicity free,

$`V_{\lambda}|_{\operatorname{GL} n} \cong \bigoplus_{\mu \prec \lambda} V_{\mu}`,

the sum running over the dominant weights $`\mu` of $`\operatorname{GL} n` interlacing $`\lambda`
($`\lambda_i \ge \mu_i \ge \lambda_{i+1}`, {name}`TauCeti.interlacingWeights`), each once. This file
proves it as an equivalence of representations
({forward}`TauCeti.nonempty_equiv_rationalWeylRep_comp_glBlockSucc`), and in the polynomial form for
the Weyl module of a Young diagram
({forward}`TauCeti.nonempty_equiv_weylRepOfShape_comp_glBlockSucc`), where the sum runs over the
diagrams interlacing the given one with at most $`n` rows.

Both sides are rational representations of $`\operatorname{GL} n \mathbb{C}`: the restriction by
{name}`TauCeti.IsRationalRep.comp_glBlockSucc`, the direct sum by
{name}`TauCeti.IsRationalRep.directSum`. Their characters agree on the diagonal torus by the
branching rule for characters ({name}`TauCeti.char_rationalWeylRep_glBlockSucc_diagGL` and
{name}`TauCeti.char_weylRepOfShape_glBlockSucc_diagGL`), and rational representations with equal
characters on the diagonal torus are equivalent
({name}`TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`).

## Main results

* {forward}`TauCeti.nonempty_equiv_rationalWeylRep_comp_glBlockSucc`: *the branching rule* for the
  rational Weyl modules, indexed by dominant weights.
* {forward}`TauCeti.nonempty_equiv_weylRepOfShape_comp_glBlockSucc`: the branching rule for the
  polynomial Weyl modules, indexed by Young diagrams.

Both are equivalences of representations; {name}`TauCeti.nonempty_fdRepIso_iff` reads them as
isomorphisms of the corresponding objects of {forward_lean}`FDRep ℂ (GL (Fin n) ℂ)`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
* R. Goodman and N. R. Wallach, _Symmetry, Representations, and Invariants_ (2009), Section 8.1:
  the branching law from $`\operatorname{GL} n` to $`\operatorname{GL} (n - 1)`.
-/

public section

namespace TauCeti

variable (n : ℕ)

/-- *The branching rule from $`\operatorname{GL} (n + 1) \mathbb{C}` to
$`\operatorname{GL} n \mathbb{C}`.* The rational Weyl module $`V_{\lambda}` of a dominant weight
$`\lambda` of $`\operatorname{GL} (n + 1)`, restricted along the block inclusion
$`g \mapsto \operatorname{diag}(g, 1)`, is the direct sum of the rational Weyl modules $`V_{\mu}` of
the dominant weights $`\mu` of $`\operatorname{GL} n` interlacing $`\lambda`, each occurring once.
-/
theorem nonempty_equiv_rationalWeylRep_comp_glBlockSucc (l : DominantWeight (n + 1)) :
    Nonempty (Representation.Equiv ((rationalWeylRep ℂ (n + 1) l).comp (glBlockSucc ℂ n))
      (Representation.directSum fun m : interlacingWeights l => rationalWeylRep ℂ n m)) := by
  -- Instance search does not find the additive groups of the summands under the binder of the
  -- direct sum, through the tensor power they are submodules of, so they are supplied here.
  let _ (m : interlacingWeights l) :
      AddCommGroup (weylModuleOfShape ℂ n (m : DominantWeight n).detShiftShape).toSubmodule :=
    inferInstance
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := (weylModuleOfShape ℂ (n + 1) l.detShiftShape).toSubmodule)
    (isRationalRep_rationalWeylRep_comp_glBlockSucc n l)
    (IsRationalRep.directSum fun m => isRationalRep_rationalWeylRep n m) fun t => ?_
  rw [Representation.char_directSum]
  exact (char_rationalWeylRep_glBlockSucc_diagGL ℂ n l t).trans
    (Finset.sum_coe_sort (interlacingWeights l) _).symm

/-- *The branching rule for polynomial representations.* The Weyl module of a Young diagram
{lean}`μ` for $`\operatorname{GL} (n + 1) \mathbb{C}`, restricted along the block inclusion
$`g \mapsto \operatorname{diag}(g, 1)`, is the direct sum of the Weyl modules for
$`\operatorname{GL} n \mathbb{C}` of the diagrams with at most {lean}`n` rows interlacing {lean}`μ`,
each occurring once. -/
theorem nonempty_equiv_weylRepOfShape_comp_glBlockSucc (μ : YoungDiagram) :
    Nonempty (Representation.Equiv ((weylRepOfShape ℂ (n + 1) μ).comp (glBlockSucc ℂ n))
      (Representation.directSum fun ν : YoungDiagram.interlacingShapes n μ =>
        weylRepOfShape ℂ n ν)) := by
  -- The additive groups of the summands are supplied as in
  -- `TauCeti.nonempty_equiv_rationalWeylRep_comp_glBlockSucc`.
  let _ (ν : YoungDiagram.interlacingShapes n μ) :
      AddCommGroup (weylModuleOfShape ℂ n (ν : YoungDiagram)).toSubmodule :=
    inferInstance
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := (weylModuleOfShape ℂ (n + 1) μ).toSubmodule)
    (isPolynomialRep_weylRepOfShape (n + 1) μ).isRationalRep.comp_glBlockSucc
    (IsRationalRep.directSum fun ν => (isPolynomialRep_weylRepOfShape n ν).isRationalRep)
    fun t => ?_
  rw [Representation.char_directSum]
  exact (char_weylRepOfShape_glBlockSucc_diagGL ℂ n μ t).trans
    (Finset.sum_coe_sort (YoungDiagram.interlacingShapes n μ) _).symm

end TauCeti
