/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import TauCeti.CategoryTheory.Endofunctor.Identity
public import TauCeti.CategoryTheory.Endofunctor.NilpotentPair
public import TauCeti.CategoryTheory.Groupoid.Mass.Basic

import Mathlib.GroupTheory.GroupAction.SubMulAction
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Endomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Masses of objects with an endomorphism, and of nilpotent pairs

An object of {name (full := CategoryTheory.Endofunctor.Algebra)}`Endofunctor.Algebra` for the
identity functor {name (full := CategoryTheory.Functor.id)}`Functor.id` of $`C` is a pair
$`(x, \theta)` of an object $`x` of $`C` and an endomorphism $`\theta : x \longrightarrow x`; a
morphism $`(x, \theta) \longrightarrow (y, \theta')` is an arrow
$`f : x \longrightarrow y` with $`\theta \gg f = f \gg \theta'`. Two pairs on the same object $`x`
are isomorphic exactly when the endomorphisms are conjugate under $`\operatorname{Aut} x`, and the
automorphisms of $`(x, \theta)` form the centralizer of $`\theta` in $`\operatorname{Aut} x`.
By orbit–stabilizer, for a category $`C` with finitely many isomorphism
classes and finite endomorphism sets and a property $`P` of pairs closed under isomorphism, the full
subcategory of pairs satisfying $`P` has mass

  $`\operatorname{mass}(P) = \sum_{[x]} \#\{\theta : \operatorname{End} x \mid P(x, \theta)\} / \#\operatorname{Aut} x`,

the sum running over the isomorphism classes of $`C`
({forward}`TauCeti.groupoidMass_fullSubcategory_endofunctorAlgebra`). It is an action-groupoid mass:
each endomorphism is counted with weight $`1 / \#\operatorname{Aut} x`, not each conjugacy class
with weight $`1`.

In a preadditive category the *nilpotent pairs* $`(x, \theta)`, those with $`\theta` nilpotent, form
such a full subcategory {forward}`TauCeti.NilpotentPair` $`C`, and under the same finiteness
conditions its mass is

  $`\operatorname{mass}(\operatorname{NilpotentPair}(C)) = \sum_{[x]} \#\operatorname{End}_{\mathrm{nil}}(x) / \#\operatorname{Aut} x`

({forward}`TauCeti.groupoidMass_nilpotentPair`). For sheaves on a curve over a finite field, with
$`C` the category $`\operatorname{Coh}_\alpha^{\ge 0}` of coherent sheaves of a fixed rank and
degree whose Harder–Narasimhan slopes are all $`\ge 0`, this is the weighted count of sheaves with a
nilpotent endomorphism with which Schiffmann counts absolutely indecomposable vector bundles: the
ratio $`\#\operatorname{End}_{\mathrm{nil}}(x) / \#\operatorname{Aut} x` is then evaluated summand
by summand through the Krull–Schmidt decomposition and the Fine–Herstein count of nilpotent matrices
over a finite field. The slope condition is needed, not optional: it makes the isomorphism classes
finitely many, as the theorem assumes, whereas for rank at least $`2` the coherent sheaves of a
fixed rank and degree have infinitely many isomorphism classes, such as those of
$`O(n) \oplus O(-n)` for $`n \ge 0`.

When every object of $`C` is zero, as for the coherent sheaves of rank and degree zero, the only
nilpotent pair is a zero object with its zero endomorphism, and the mass is $`1`
({forward}`TauCeti.groupoidMass_nilpotentPair_of_isZero`); this is the constant term of the
generating series of nilpotent-pair masses.

For $`C` the finite-dimensional vector spaces of a fixed dimension over a finite field, the mass is
the orbit mass of the general linear group on nilpotent endomorphisms computed in
{name (scope := "TauCeti.LinearAlgebra.Matrix.Nilpotent.Mass")}`TauCeti.nilpotentMass_eq`.

## Main results

* {forward}`TauCeti.groupoidMass_fullSubcategory_endofunctorAlgebra`: with finitely many isomorphism
  classes and finite endomorphism sets, the mass of an isomorphism-closed full subcategory of
  pairs is $`\sum_{[x]} \#\{\theta \mid P(x, \theta)\} / \#\operatorname{Aut} x`.
* {forward}`TauCeti.groupoidMass_nilpotentPair`: the mass of the nilpotent pairs is
  $`\sum_{[x]} \#\operatorname{End}_{\mathrm{nil}}(x) / \#\operatorname{Aut} x`.
* {forward}`TauCeti.groupoidMass_nilpotentPair_of_isZero`: if every object is zero, the nilpotent
  pairs have mass $`1`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. (2) 183 (2016), §2.2, Proposition 2.2 and its proof, pp. 308–312.
-/

public section

open CategoryTheory Function MulAction

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C]

section Mass

open Endofunctor.Algebra

attribute [local instance] Aut.conjMulAction

variable (P : ObjectProperty (Endofunctor.Algebra (𝟭 C))) [P.IsClosedUnderIsomorphisms]

/-- The endomorphisms $`\theta` of {lean}`x` for which the pair $`(x, \theta)` satisfies {lean}`P`,
a set stable under conjugation by {lean}`Aut x`. -/
private def propSubMulAction (x : C) : SubMulAction (Aut x) (End x) where
  carrier := {θ | P (ofEnd x θ)}
  smul_mem' e θ hθ := P.prop_of_iso (ofEndIsoMk e.asIso (Aut.conj_smul_def e θ).symm) hθ

private theorem mem_propSubMulAction {x : C} {θ : End x} :
    θ ∈ propSubMulAction P x ↔ P (ofEnd x θ) :=
  Iff.rfl

/-- The pair on the chosen representative of an isomorphism class $`c` of {lean}`C` whose
endomorphism is the chosen representative of an orbit of
$`\operatorname{Aut}(\operatorname{out}(c))`. -/
private noncomputable def pairOfOrbit (i : Σ c : _root_.Quotient (isIsomorphicSetoid C),
    orbitRel.Quotient (Aut c.out) (propSubMulAction P c.out)) : P.FullSubcategory :=
  ⟨ofEnd i.fst.out i.snd.out.val, (mem_propSubMulAction P).mp i.snd.out.property⟩

private theorem pairOfOrbit_obj (i : Σ c : _root_.Quotient (isIsomorphicSetoid C),
    orbitRel.Quotient (Aut c.out) (propSubMulAction P c.out)) :
    (pairOfOrbit P i).obj = ofEnd i.fst.out i.snd.out.val :=
  rfl

/-- Each isomorphism class of pairs lies over one class $`c` of {lean}`C`, and the classes over $`c`
are the orbits of $`\operatorname{Aut}(\operatorname{out}(c))` on the endomorphisms of
$`\operatorname{out}(c)` satisfying {lean}`P`. -/
private theorem bijective_mk_pairOfOrbit : Bijective fun i =>
    (⟦pairOfOrbit P i⟧ : _root_.Quotient (isIsomorphicSetoid P.FullSubcategory)) := by
  refine ⟨fun ⟨c, ω⟩ ⟨c', ω'⟩ h => ?_, fun q => ?_⟩
  · obtain ⟨e⟩ := _root_.Quotient.exact h
    -- The carriers of the two pairs are `c.out` and `c'.out` (`pairOfOrbit_obj`).
    have hcc' : Nonempty (c.out ≅ c'.out) := by
      simpa only [ObjectProperty.ι_obj, pairOfOrbit_obj, ofEnd_a] using
        Nonempty.intro (carrierIso (P.ι.mapIso e))
    obtain rfl : c = c' := _root_.Quotient.out_equiv_out.mp hcc'
    have hω : ω = ω' := by
      refine _root_.Quotient.out_equiv_out.mp (orbitRel_apply.mpr (mem_orbit_iff.mpr
        ⟨.of (carrierIso (P.ι.mapIso e.symm)), Subtype.ext ?_⟩))
      rw [SubMulAction.val_smul, Aut.conj_smul_def]
      -- `P.ι.mapIso e.symm` is an isomorphism of pairs `ofEnd c.out ω'.out ≅ ofEnd c.out ω.out`
      -- (`pairOfOrbit_obj`).
      exact carrierIso_conj (P.ι.mapIso e.symm)
    rw [hω]
  · induction q using _root_.Quotient.inductionOn with
    | h A =>
      let c : _root_.Quotient (isIsomorphicSetoid C) := ⟦A.obj.a⟧
      let i : c.out ≅ A.obj.a := (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) A.obj.a).some
      have hA : P (ofEnd A.obj.a (End.of A.obj.str)) := by rw [ofEnd_eta]; exact A.property
      let θ : propSubMulAction P c.out := ⟨i.symm.conj (End.of A.obj.str),
        (mem_propSubMulAction P).mpr (P.prop_of_iso (ofEndIsoMk i.symm rfl) hA)⟩
      let ω : orbitRel.Quotient (Aut c.out) (propSubMulAction P c.out) := ⟦θ⟧
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
        (_root_.Quotient.exact (_root_.Quotient.out_eq ω)))
      have ha' : a.asIso.conj θ.val = ω.out.val := by
        rw [← Aut.conj_smul_def, ← SubMulAction.val_smul, ha]
      have e : ofEnd c.out ω.out.val ≅ ofEnd A.obj.a (End.of A.obj.str) :=
        ofEndIsoMk (a.asIso.symm ≪≫ i) (by
          rw [Iso.trans_conj, ← ha', Iso.symm_self_conj]
          exact i.self_symm_conj _)
      -- `ofEnd A.obj.a (End.of A.obj.str)` is `A.obj` by structure eta (`ofEnd_eta`).
      exact ⟨⟨c, ω⟩, _root_.Quotient.sound ⟨ObjectProperty.isoMk _ e⟩⟩

/-- *The mass of pairs with a property.* For a category {lean}`C` with finitely many isomorphism
classes and finite endomorphism sets, and a property {lean}`P` of pairs $`(x, \theta)` of an object
of {lean}`C` and an endomorphism, closed under isomorphism, the full subcategory of pairs satisfying
{lean}`P` has mass
$`\sum_{[x]} \#\{\theta : \operatorname{End} x \mid P(x, \theta)\} / \#\operatorname{Aut} x`, the
sum running over the isomorphism classes of {lean}`C`. Each isomorphism class $`[x]` contributes the
action-groupoid mass of $`\operatorname{Aut} x` acting by conjugation on these endomorphisms. -/
theorem groupoidMass_fullSubcategory_endofunctorAlgebra
    [Finite (_root_.Quotient (isIsomorphicSetoid C))] [∀ x : C, Finite (x ⟶ x)] :
    groupoidMass P.FullSubcategory =
      ∑ᶠ c : _root_.Quotient (isIsomorphicSetoid C),
        (Nat.card {θ : End c.out // P (ofEnd c.out θ)} : ℚ) / Nat.card (Aut c.out) := by
  have (x : C) : Finite (End x) := .of_equiv _ End.homEquiv.symm
  rw [groupoidMass_eq_finsum_of_orbits _ (bijective_mk_pairOfOrbit P) fun c ω => ?_]
  · exact finsum_congr fun c => by
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun θ => mem_propSubMulAction P (θ := θ))]
  · rw [← P.fullyFaithfulι.natCard_aut_obj, ObjectProperty.ι_obj, pairOfOrbit_obj,
      SubMulAction.stabilizer_of_subMul]
    exact Nat.card_congr (autOfEndMulEquivStabilizer c.out ω.out.val).toEquiv

end Mass

section Nilpotent

variable (C) [Preadditive C]

/-- *The mass of nilpotent pairs.* For a category {lean}`C` with finitely many isomorphism classes
and finite endomorphism sets, the nilpotent pairs have mass
$`\sum_{[x]} \#\operatorname{End}_{\mathrm{nil}}(x) / \#\operatorname{Aut} x`, the sum running over
the isomorphism classes of {lean}`C`. -/
theorem groupoidMass_nilpotentPair [Finite (_root_.Quotient (isIsomorphicSetoid C))]
    [∀ x : C, Finite (x ⟶ x)] :
    groupoidMass (NilpotentPair C) =
      ∑ᶠ c : _root_.Quotient (isIsomorphicSetoid C),
        (Nat.card {θ : End c.out // IsNilpotent θ} : ℚ) / Nat.card (Aut c.out) := by
  simp [groupoidMass_fullSubcategory_endofunctorAlgebra]

/-- *The unit pair.* If every object of the nonempty category {lean}`C` is zero, the only nilpotent
pair is a zero object with its zero endomorphism, up to isomorphism, and it has no nontrivial
automorphisms: the nilpotent pairs have mass $`1`. -/
theorem groupoidMass_nilpotentPair_of_isZero [Nonempty C] (h : ∀ x : C, Limits.IsZero x) :
    groupoidMass (NilpotentPair C) = 1 := by
  have : Subsingleton (_root_.Quotient (isIsomorphicSetoid C)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound ⟨(h x).iso (h y)⟩⟩
  have : Unique (_root_.Quotient (isIsomorphicSetoid C)) :=
    ⟨⟨⟦Classical.arbitrary C⟧⟩, fun _ => Subsingleton.elim _ _⟩
  have (x : C) : Subsingleton (x ⟶ x) := ⟨(h x).eq_of_src⟩
  have (x : C) : Subsingleton (End x) := (h x).subsingleton_end
  have (x : C) : Unique {θ : End x // IsNilpotent θ} :=
    ⟨⟨⟨0, .zero⟩⟩, fun _ => Subsingleton.elim _ _⟩
  have (x : C) : Unique (Aut x) := ⟨⟨1⟩, fun _ => Aut.ext (Iso.ext (Subsingleton.elim _ _))⟩
  rw [groupoidMass_nilpotentPair, finsum_unique]
  simp

end Nilpotent

end TauCeti
