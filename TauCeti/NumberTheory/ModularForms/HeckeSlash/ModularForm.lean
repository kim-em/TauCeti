/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Cusps
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Form
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Holomorphic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence
import scripts.DocRoles

set_option doc.verso true

/-!
# The slash sum descends to modular forms and to cusp forms

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Form` bundles the double coset as an
endomorphism of
{forward_lean (ns := Matrix.SpecialLinearGroup)}`SlashInvariantForm ((G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).map (mapGL ℝ)) k`,
and flags that this is _not_ yet a Hecke operator on modular forms because holomorphy and the cusp
conditions are not carried along. This file supplies exactly that: the two remaining structure
fields.

Invariance comes from {forward_lean (ns := HeckeRing.GL2)}`heckeSlashEnd`, holomorphy from
{name (full := HeckeRing.GL2.mdifferentiable_heckeSlashSum)}`mdifferentiable_heckeSlashSum`, and
boundedness at the cusps from
{name (full := HeckeRing.GL2.isBoundedAt_heckeSlashSum)}`isBoundedAt_heckeSlashSum`. Because
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashEnd` is not {attr}`@[expose]`, a structure field's
{name}`SlashInvariantForm.toFun` does not reduce to the coercion by itself, so each such field names
the coercion form with {tactic}`change`, then rewrites by
{name (full := HeckeRing.GL2.coe_heckeSlashEnd)}`coe_heckeSlashEnd`. The cusp-form case is then
_derived_ from the modular-form one, adding only
{name (full := CuspForm.zero_at_cusps')}`zero_at_cusps'`, so neither invariance nor holomorphy is
proved twice.

Both maps are also bundled as {lean}`Module.End ℂ`, which is the form Hecke operators are consumed
in: bundling is what lets them compose and later carry a ring structure.

## The level, and what it has to satisfy

$`G` is any subgroup of $`\operatorname{SL}(2, \mathbb{Z})` whose image
{forward_lean (ns := Matrix.SpecialLinearGroup)}`(G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).map (mapGL ℝ)`
is arithmetic — the hypothesis the two cusp lemmas need, and one
{forward_lean (ns := Matrix.SpecialLinearGroup)}`(CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)`
carries through {name}`CongruenceSubgroup.instFiniteIndexGamma1` once $`N \ne 0`. At
$`G = \Gamma_1(N)` and $`\Delta = \Delta_0(N)` the endomorphisms below are the Hecke operators of a
double coset acting on $`M_k(\Gamma_1(N))` and on $`S_k(\Gamma_1(N))`, for an arbitrary double coset
of the Hecke triple, with no divisibility condition relating the level and the determinant. The
$`q`-expansion recurrences that identify particular cosets with the classical $`T_n` are separate
statements and are not proved here.

## Main definitions

* {forward}`HeckeRing.GL2.heckeSlashModularFormEnd`: the operator on
  {forward_lean (ns := Matrix.SpecialLinearGroup)}`ModularForm ((G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).map (mapGL ℝ)) k`.
* {forward}`HeckeRing.GL2.heckeSlashCuspFormEnd`: the operator on
  {forward_lean (ns := Matrix.SpecialLinearGroup)}`CuspForm ((G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).map (mapGL ℝ)) k`
  — the statement that the action preserves cuspidality.

## Main results

* {forward}`HeckeRing.GL2.coe_heckeSlashModularFormEnd`,
  {forward}`HeckeRing.GL2.coe_heckeSlashCuspFormEnd`: both are
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` on underlying functions.
* {forward}`HeckeRing.GL2.coe_heckeSlashModularFormEnd_eq_sum`,
  {forward}`HeckeRing.GL2.coe_heckeSlashCuspFormEnd_eq_sum`: both are the sum of the slashes over
  _any_ decomposition of the double coset into right cosets, so neither depends on the
  representatives it is assembled from. This is
  {name (full := HeckeRing.GL2.heckeSlashSum_coe_eq_sum_of_rightCosets)}`heckeSlashSum_coe_eq_sum_of_rightCosets`
  ({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence`) read off the two
  endomorphisms.

## Provenance

The shape corresponds to the source's Hecke action on modular forms, its Hecke action on cusp forms
and their bundlings in the AINTLIB LeanModularForms project
([file LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean](https://github.com/CBirkbeck/AINTLIB), commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck). No code is
transcribed, and the level is a general $`G` rather than $`\operatorname{SL}_2(\mathbb{Z})`.
AINTLIB's conversion from cusp forms to modular forms is not ported: mathlib already supplies the
coercion, as the {name}`CoeTC` instance of {name}`ModularFormClass`
({module}`Mathlib.NumberTheory.ModularForms.Basic`).

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4, Proposition 3.37: $`[\Gamma_1 \alpha \Gamma_2]_k` sends
  $`A_k(\Gamma_1), G_k(\Gamma_1), S_k(\Gamma_1)` into
  $`A_k(\Gamma_2), G_k(\Gamma_2), S_k(\Gamma_2)`, instantiated here at $`\Gamma_1 = \Gamma_2 = G`.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane DoubleCoset HeckeRing.GLn

open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable {G : Subgroup SL(2, ℤ)} (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ (G.map (mapGL ℚ)) (G.map (mapGL ℚ)))
  [Finite (DecompQuotient (G.map (mapGL ℚ)) (G.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]
  [(G.map (mapGL ℝ)).IsArithmetic]
  (hD : (D.out : GL (Fin 2) ℚ) ∈ Matrix.GLPos (Fin 2) ℚ)

/-- *The double coset acting on modular forms.* Invariance is {name}`heckeSlashEnd`, holomorphy is
{name}`mdifferentiable_heckeSlashSum`, and boundedness at the cusps is
{name}`isBoundedAt_heckeSlashSum`. The public interface is the bundled
{forward}`heckeSlashModularFormEnd`. -/
private noncomputable def heckeSlashModularForm (f : ModularForm (G.map (mapGL ℝ)) k) :
    ModularForm (G.map (mapGL ℝ)) k where
  toSlashInvariantForm := heckeSlashEnd k D hD f.toSlashInvariantForm
  holo' := by
    rw [coe_heckeSlashEnd]; exact mdifferentiable_heckeSlashSum k D f.holo'
  -- `heckeSlashEnd` is unexposed, so the field's `.toFun` does not reduce to the coercion on
  -- its own; `change` names the coercion form, after which `coe_heckeSlashEnd` applies.
  bdd_at_cusps' := fun {c} hc ↦ by
    change c.IsBoundedAt (⇑(heckeSlashEnd k D hD f.toSlashInvariantForm)) k
    rw [coe_heckeSlashEnd]
    exact isBoundedAt_heckeSlashSum k D (fun _ h ↦ f.bdd_at_cusps' h) hc

private lemma coe_heckeSlashModularForm (f : ModularForm (G.map (mapGL ℝ)) k) :
    ⇑(heckeSlashModularForm k D hD f) = heckeSlashSum k D f :=
  coe_heckeSlashEnd k D hD f.toSlashInvariantForm

/-- *The double coset acting on cusp forms* — the action preserves cuspidality. Only the
vanishing field is new: invariance and holomorphy come from {name}`heckeSlashModularForm` at the
underlying modular form, so neither is proved twice. -/
private noncomputable def heckeSlashCuspForm (f : CuspForm (G.map (mapGL ℝ)) k) :
    CuspForm (G.map (mapGL ℝ)) k :=
  { heckeSlashModularForm k D hD (f : ModularForm (G.map (mapGL ℝ)) k) with
    zero_at_cusps' := fun {c} hc ↦ by
      change c.IsZeroAt
        (⇑(heckeSlashModularForm k D hD (f : ModularForm (G.map (mapGL ℝ)) k))) k
      rw [coe_heckeSlashModularForm]
      exact isZeroAt_heckeSlashSum k D (fun _ h ↦ f.zero_at_cusps' h) hc }

private lemma coe_heckeSlashCuspForm (f : CuspForm (G.map (mapGL ℝ)) k) :
    ⇑(heckeSlashCuspForm k D hD f) = heckeSlashSum k D f :=
  coe_heckeSlashModularForm k D hD (f : ModularForm (G.map (mapGL ℝ)) k)

/-- *The double coset as a $`\mathbb{C}`-linear endomorphism of
{lean}`ModularForm (G.map (mapGL ℝ)) k`.* This is the form Hecke operators are consumed in: bundling
is what lets them compose and later carry a ring structure. At $`G = \Gamma_1(N)` this is the Hecke
operator of a double coset on $`M_k(\Gamma_1(N))`. -/
noncomputable def heckeSlashModularFormEnd :
    Module.End ℂ (ModularForm (G.map (mapGL ℝ)) k) where
  toFun := heckeSlashModularForm k D hD
  map_add' f g := by ext τ; simp [coe_heckeSlashModularForm, heckeSlashSum_add]
  map_smul' c f := by
    ext τ
    simp [coe_heckeSlashModularForm,
      heckeSlashSum_smul k D (det_rightCosetRep_pos D (ModularForm.map_mapGL_le_glpos G) hD)]

/-- *The double coset as a $`\mathbb{C}`-linear endomorphism of
{lean}`CuspForm (G.map (mapGL ℝ)) k`* — the action preserves cuspidality. -/
noncomputable def heckeSlashCuspFormEnd :
    Module.End ℂ (CuspForm (G.map (mapGL ℝ)) k) where
  toFun := heckeSlashCuspForm k D hD
  map_add' f g := by ext τ; simp [coe_heckeSlashCuspForm, heckeSlashSum_add]
  map_smul' c f := by
    ext τ
    simp [coe_heckeSlashCuspForm,
      heckeSlashSum_smul k D (det_rightCosetRep_pos D (ModularForm.map_mapGL_le_glpos G) hD)]

/-- The endomorphism is {name}`heckeSlashSum` on underlying functions. -/
@[simp] lemma coe_heckeSlashModularFormEnd (f : ModularForm (G.map (mapGL ℝ)) k) :
    ⇑(heckeSlashModularFormEnd k D hD f) = heckeSlashSum k D f :=
  coe_heckeSlashModularForm k D hD f

/-- The endomorphism is {name}`heckeSlashSum` on underlying functions. -/
@[simp] lemma coe_heckeSlashCuspFormEnd (f : CuspForm (G.map (mapGL ℝ)) k) :
    ⇑(heckeSlashCuspFormEnd k D hD f) = heckeSlashSum k D f :=
  coe_heckeSlashCuspForm k D hD f

/-- *The operator on modular forms is the sum over any decomposition of the double coset into right
cosets*: if the right cosets $`G a_i` are pairwise distinct and cover the double coset, then
$`\operatorname{heckeSlashModularFormEnd}(k, D, hD, f) = \sum_i f \mid_k a_i`. So it is attached to
the double coset, not to the representatives {name}`heckeSlashSum` is assembled from; the
choice-independence itself is {name}`heckeSlashSum_coe_eq_sum_of_rightCosets`
({Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence`). -/
lemma coe_heckeSlashModularFormEnd_eq_sum {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ)
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) (G.map (mapGL ℚ)) (G.map (mapGL ℚ)) =
      ⋃ i, MulOpposite.op (a i) • (G.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      MulOpposite.op (a i) • (G.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (f : ModularForm (G.map (mapGL ℝ)) k) :
    ⇑(heckeSlashModularFormEnd k D hD f) = ∑ i, ⇑f ∣[k] a i :=
  (coe_heckeSlashModularFormEnd k D hD f).trans
    (heckeSlashSum_coe_eq_sum_of_rightCosets k D a hcover hinj f)

/-- *The operator on cusp forms is the sum over any decomposition of the double coset into right
cosets*, exactly as for modular forms. -/
lemma coe_heckeSlashCuspFormEnd_eq_sum {ι : Type*} [Fintype ι] (a : ι → GL (Fin 2) ℚ)
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) (G.map (mapGL ℚ)) (G.map (mapGL ℚ)) =
      ⋃ i, MulOpposite.op (a i) • (G.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      MulOpposite.op (a i) • (G.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (f : CuspForm (G.map (mapGL ℝ)) k) :
    ⇑(heckeSlashCuspFormEnd k D hD f) = ∑ i, ⇑f ∣[k] a i :=
  (coe_heckeSlashCuspFormEnd k D hD f).trans
    (heckeSlashSum_coe_eq_sum_of_rightCosets k D a hcover hinj f)

end HeckeRing.GL2

end
