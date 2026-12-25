/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The slash sum as an operator on slash-invariant forms

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance` proves that
$`\operatorname{heckeSlashSum}(k, D, f)` is $`\Gamma_2`-invariant when
$`f` is $`\Gamma_1`-invariant. This file packages the diagonal case of that into a map from
{name}`SlashInvariantForm` of weight $`k` for the image of $`G` under
{name}`Matrix.SpecialLinearGroup.mapGL` (over $`\mathbb{R}`) to itself, which is the point at which
the double coset finally acts on _forms_ rather than on raw functions $`\mathbb{H} \to \mathbb{C}`.

## The level

$`G` is an arbitrary subgroup of $`\operatorname{SL}(2, \mathbb{Z})`; taking $`G = \Gamma_1(N)`
gives the level at which the classical Hecke operators live, and $`G = \top` recovers level one. The
two flanks of the double coset are the _same_ group the image of $`G` under
{name}`Matrix.SpecialLinearGroup.mapGL` (over $`\mathbb{Q}`), which is what makes the hypothesis and
the conclusion of
{name (full := HeckeRing.GL2.heckeSlashSum_slash_invariant)}`heckeSlashSum_slash_invariant` the same
condition; no transpose-stability is needed anywhere, which is why the level is not confined to
$`\operatorname{SL}_2(\mathbb{Z})`.

## Crossing from $`\mathbb{Q}` to $`\mathbb{R}`

The two sides speak different languages, and reconciling them is what
{module}`TauCeti.NumberTheory.ModularForms.SlashActionRat` is for.
{forward_lean}`SlashInvariantForm Γ k` is indexed by a subgroup of
$`\operatorname{GL}(2, \mathbb{R})`, while the Hecke triples of HeckeRing/GL2 live in
$`\operatorname{GL}(2, \mathbb{Q})`; both levels here are images of the same
$`G \le \operatorname{SL}(2, \mathbb{Z})`, so {name}`Matrix.SpecialLinearGroup.map_mapGL` relates
them directly at $`\mathbb{Z} \to \mathbb{Q} \to \mathbb{R}`.
{name}`ModularForm.slash_eq_of_mem_map_mapGL` and its companion
{name}`ModularForm.slash_eq_of_mem_map_mapGL_real` are the two directions, and they are the only
bridging this file does.

## Main definitions

* {forward}`HeckeRing.GL2.heckeSlashEnd`: the double coset bundled as a $`\mathbb{C}`-linear
  endomorphism of
  {forward_lean}`SlashInvariantForm ((G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (k : ℤ)`.
  This is an intermediate step toward endomorphisms of {name}`ModularForm`; holomorphy and the cusp
  conditions are added in
  {module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm`.

## Main results

* {forward}`HeckeRing.GL2.coe_heckeSlashEnd`: the endomorphism is
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` on underlying functions.

## Provenance

The statement corresponds to the source's declaration of the same name in the AINTLIB
LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean](https://github.com/CBirkbeck/AINTLIB), commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck). AINTLIB's
glMap wrapper and its bridging helpers (a lemma on membership in the special linear group) and (an
existence lemma for preimages in the subgroup) have no counterpart here:
{lean}`Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)` is already the map, mathlib's
{name}`Matrix.SpecialLinearGroup.map_mapGL` is already the identity relating the two images, and the
statement is at a general $`G` rather than at $`\operatorname{SL}_2(\mathbb{Z})`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4, Proposition 3.37.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane DoubleCoset HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {G : Subgroup SL(2, ℤ)} (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ (G.map (mapGL ℚ)) (G.map (mapGL ℚ)))
  [Finite (DecompQuotient (G.map (mapGL ℚ)) (G.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]
  (hD : (D.out : GL (Fin 2) ℚ) ∈ Matrix.GLPos (Fin 2) ℚ)

/-- *The double coset acting on slash-invariant forms.* The underlying function is
{name}`heckeSlashSum`, and its invariance is {name}`heckeSlashSum_slash_invariant` transported
across the {lean}`G.map (mapGL ℚ)` ↔ {lean}`G.map (mapGL ℝ)` correspondence.

⚠ As in {Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance`, this is the sum
over the representatives {name}`heckeSlashSum` fixes. That any other decomposition of the double
coset into right cosets gives the same form is
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence")}`HeckeRing.GL2.heckeSlashSum_coe_eq_sum_of_rightCosets`
({Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence`),
whose hypothesis is exactly the slash-invariance carried here. -/
private noncomputable def heckeSlashInvariant (f : SlashInvariantForm (G.map (mapGL ℝ)) k) :
    SlashInvariantForm (G.map (mapGL ℝ)) k where
  toFun := heckeSlashSum k D f
  slash_action_eq' γ hγ := by
    refine ModularForm.slash_eq_of_mem_map_mapGL_real (fun δ hδ ↦ ?_) hγ
    exact heckeSlashSum_slash_invariant k D (⇑f)
      (fun _ hε ↦ SlashInvariantFormClass.slash_eq_of_mem_map_mapGL f hε) hδ

/-- *The double coset as a $`\mathbb{C}`-linear endomorphism of
{lean}`SlashInvariantForm (G.map (mapGL ℝ)) k`.* Bundling it as a {lean}`Module.End ℂ` is what lets
Hecke operators compose and later carry a ring structure. Linearity is {name}`heckeSlashSum_add`,
which needs no hypothesis, together with {name}`heckeSlashSum_smul`, which needs each representative
to have positive determinant: the flanking group consists of determinant-one matrices
({name}`ModularForm.map_mapGL_le_glpos`), so {lean}`hD` is all that is left to ask.

⚠ This is an intermediate step, not the Hecke operator on modular forms: that is an endomorphism of
{lean}`ModularForm (G.map (mapGL ℝ)) k`, which additionally requires holomorphy and the cusp
conditions to be preserved. The descent is
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm`. -/
noncomputable def heckeSlashEnd :
    Module.End ℂ (SlashInvariantForm (G.map (mapGL ℝ)) k) where
  toFun := heckeSlashInvariant k D
  map_add' f g := by ext τ; simp [heckeSlashInvariant, heckeSlashSum_add]
  map_smul' c f := by
    ext τ
    simp [heckeSlashInvariant,
      heckeSlashSum_smul k D (det_rightCosetRep_pos D (ModularForm.map_mapGL_le_glpos G) hD)]

/-- The endomorphism is {name}`heckeSlashSum` on underlying functions. This characterises it
directly, without exposing the bundling. -/
@[simp] lemma coe_heckeSlashEnd (f : SlashInvariantForm (G.map (mapGL ℝ)) k) :
    ⇑(heckeSlashEnd k D hD f) = heckeSlashSum k D f := (rfl)

end HeckeRing.GL2
