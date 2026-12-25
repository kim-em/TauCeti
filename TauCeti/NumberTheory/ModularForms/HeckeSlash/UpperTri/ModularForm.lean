/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Holomorphic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Cusps
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-triangular Hecke operator on $`M_k(\Gamma_1(N))` and $`S_k(\Gamma_1(N))`

The three analytic inputs for {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri` are in place
— holomorphy ({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Holomorphic`),
boundedness and vanishing at every cusp
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Cusps`), and
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Invariance` supplies the missing
algebraic one: at $`p \mid N` the sum preserves $`\Gamma_1(N)`-invariance. This file assembles them
into the operator itself, a $`\mathbb{C}`-linear endomorphism of
{forward_lean (ns := HeckeRing.GL2)}`ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k`
and of
{forward_lean (ns := HeckeRing.GL2)}`CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k`.
Nebentypus preservation and the $`q`-expansion recurrence for the canonical
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported")}`HeckeRing.GL2.heckeTNat`
operator are recorded at every level-supported index in
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported`.

This is the Hecke operator at a level divisible by $`p`. When $`p` is prime,
the classical $`T_p` for $`p \nmid N` needs one further coset representative and is not built here;
at $`p \mid N` the classical $`T_p` _is_ this operator, which is why the corresponding prime Hecke
recurrence carries no $`\chi(p) p^{k-1}` term. Following Miyake, Diamond–Shurman and Shimura, no
separate $`U_p` is introduced.

## Where the level enters

{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm` already descends the
_general double-coset_ sum to forms, but only at level $`\mathcal{S}\mathcal{L}`, where invariance
is Shimura's Proposition 3.37 and no congruence condition is involved. Neither file implies the
other: that one has an arbitrary double coset and the full modular group, this one has a fixed
family of representatives and a congruence subgroup, and it is the congruence condition $`p \mid N`
that makes the upper-triangular representatives suffice.

The cusp conditions ask for {name}`Subgroup.IsArithmetic` on the level, which
{forward_lean (ns := HeckeRing.GL2)}`(CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)`
carries through {name}`CongruenceSubgroup.instFiniteIndexGamma1` once $`N \ne 0`. Invariance is
carried rationally throughout
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Invariance`, so the one place the
$`\mathbb{Q}`/$`\mathbb{R}` bridge is needed is {name}`ModularForm.rat_slash_mapGL`, from
{module}`TauCeti.NumberTheory.ModularForms.SlashActionRat`.

## Main definitions

* {forward}`HeckeRing.GL2.heckeSlashUpperTriModularFormEnd`: the operator on $`M_k(\Gamma_1(N))`,
  bundled as a {lean}`Module.End ℂ`.
* {forward}`HeckeRing.GL2.heckeSlashUpperTriCuspFormEnd`: the operator on $`S_k(\Gamma_1(N))` — the
  statement that it preserves cuspidality.

## Main results

* {forward}`HeckeRing.GL2.coe_heckeSlashUpperTriModularFormEnd`,
  {forward}`HeckeRing.GL2.coe_heckeSlashUpperTriCuspFormEnd`: both are
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri` on underlying functions.
## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  §5.2–5.3.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm Manifold

namespace HeckeRing.GL2

variable {N p : ℕ} (k : ℤ)

variable [NeZero N]

/-- *The upper-triangular sum acting on modular forms of level $`\Gamma_1(N)`*, for $`p \mid N`.
Invariance is {name}`heckeSlashUpperTri_slash_mapGL_of_mem_Gamma1`, holomorphy is
{name}`mdifferentiable_heckeSlashUpperTri`, and boundedness at the cusps is
{name}`isBoundedAt_heckeSlashUpperTri`. The public interface is the bundled
{forward}`heckeSlashUpperTriModularFormEnd`. -/
private noncomputable def heckeSlashUpperTriModularForm (hpN : p ∣ N)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k where
  toFun := heckeSlashUpperTri k p f
  slash_action_eq' γ hγ := by
    obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.mp hγ
    rw [← ModularForm.rat_slash_mapGL]
    exact heckeSlashUpperTri_slash_mapGL_of_mem_Gamma1 k hpN hδ
      fun _ hε ↦ SlashInvariantFormClass.slash_eq_of_mem_map_mapGL f (Subgroup.mem_map_of_mem _ hε)
  holo' := mdifferentiable_heckeSlashUpperTri k p (ModularFormClass.holo f)
  bdd_at_cusps' hc :=
    isBoundedAt_heckeSlashUpperTri k p (fun _ h ↦ ModularFormClass.bdd_at_cusps f h) hc

private lemma coe_heckeSlashUpperTriModularForm (hpN : p ∣ N)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashUpperTriModularForm k hpN f) = heckeSlashUpperTri k p f := (rfl)

/-- *The upper-triangular sum acting on cusp forms of level $`\Gamma_1(N)`* — the statement that the
action preserves cuspidality. Only the vanishing field is new: invariance and holomorphy come
from the underlying modular form, so neither is proved twice. -/
private noncomputable def heckeSlashUpperTriCuspForm (hpN : p ∣ N)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  { heckeSlashUpperTriModularForm k hpN (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) with
    zero_at_cusps' := fun {c} hc ↦ by
      -- Reduce the cusp-form structure literal to its bundled modular-form field.
      change c.IsZeroAt
        (⇑(heckeSlashUpperTriModularForm k hpN (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k))) k
      rw [coe_heckeSlashUpperTriModularForm]
      exact isZeroAt_heckeSlashUpperTri k p (fun _ h ↦ CuspFormClass.zero_at_cusps f h) hc }

private lemma coe_heckeSlashUpperTriCuspForm (hpN : p ∣ N)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashUpperTriCuspForm k hpN f) = heckeSlashUpperTri k p f := (rfl)

/-- *The upper-triangular Hecke operator on $`M_k(\Gamma_1(N))`*, for $`p \mid N`, as a
$`\mathbb{C}`-linear endomorphism. Bundling is what lets Hecke operators compose and later carry a
ring structure. -/
noncomputable def heckeSlashUpperTriModularFormEnd (hpN : p ∣ N) :
    Module.End ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) where
  toFun := heckeSlashUpperTriModularForm k hpN
  map_add' f g := by
    ext τ; simp [coe_heckeSlashUpperTriModularForm, heckeSlashUpperTri_add]
  map_smul' c f := by
    ext τ; simp [coe_heckeSlashUpperTriModularForm, heckeSlashUpperTri_smul]

/-- *The upper-triangular Hecke operator on $`S_k(\Gamma_1(N))`*, for $`p \mid N`. -/
noncomputable def heckeSlashUpperTriCuspFormEnd (hpN : p ∣ N) :
    Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) where
  toFun := heckeSlashUpperTriCuspForm k hpN
  map_add' f g := by
    ext τ; simp [coe_heckeSlashUpperTriCuspForm, heckeSlashUpperTri_add]
  map_smul' c f := by
    ext τ; simp [coe_heckeSlashUpperTriCuspForm, heckeSlashUpperTri_smul]

/-- The operator is {name}`heckeSlashUpperTri` on underlying functions. -/
@[simp] lemma coe_heckeSlashUpperTriModularFormEnd (hpN : p ∣ N)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashUpperTriModularFormEnd k hpN f) = heckeSlashUpperTri k p f := (rfl)

/-- The operator is {name}`heckeSlashUpperTri` on underlying functions. -/
@[simp] lemma coe_heckeSlashUpperTriCuspFormEnd (hpN : p ∣ N)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashUpperTriCuspFormEnd k hpN f) = heckeSlashUpperTri k p f := (rfl)

end HeckeRing.GL2

end
