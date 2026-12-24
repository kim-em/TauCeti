/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Groupoid.Basic
public import TauCeti.CategoryTheory.Groupoid.Mass.Basic

import Mathlib.Algebra.BigOperators.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Masses of homotopy fibres and the mass Fubini formula

For a functor $`F : C \to D` and an object $`d : D`, the category
$`\operatorname{CostructuredArrow}(F, d)` has as objects the pairs
$`(x, \varphi : F(x) \longrightarrow d)`, and as morphisms
$`(x, \varphi) \longrightarrow (x', \varphi')` the arrows $`a : x \longrightarrow x'` with
$`\varphi' \circ F(a) = \varphi`. When $`C` and $`D` are groupoids every $`\varphi` is an
isomorphism, and this is the homotopy fibre of $`F` over $`d`; its projection to $`C` forgetting
$`\varphi` is {name}`CategoryTheory.CostructuredArrow.proj`. Mathlib already shows that it is
invariant under equivalences of the source
({name}`CategoryTheory.CostructuredArrow.isEquivalence_pre`), fully faithful functors on the target
({name}`CategoryTheory.CostructuredArrow.isEquivalence_post`) and isomorphisms of the base point
({name}`CategoryTheory.CostructuredArrow.mapIso`), so by
{name}`CategoryTheory.Equivalence.groupoidMass_eq` all of these preserve its mass.

Two pairs with the same first component $`x` are isomorphic exactly when the arrows lie in one orbit
of the automorphism group $`\operatorname{Aut} x` acting on $`F(x) \longrightarrow d` by
precomposition, and the automorphisms of $`(x, \varphi)` form the stabilizer of $`\varphi`.
Orbit–stabilizer then computes the mass of the fibre as

  $`\operatorname{mass}(\operatorname{CostructuredArrow}(F, d)) = \sum_{[x]} \#(F(x) \longrightarrow d) / \#\operatorname{Aut}(x)`

({forward}`CategoryTheory.Functor.groupoidMass_costructuredArrow`). If $`D` is a groupoid,
$`F(x) \longrightarrow d` is empty unless $`F(x) \cong d`, in which case it has
$`\#\operatorname{Aut}(d)` elements. Summing over the isomorphism classes of $`D` gives the *mass
Fubini formula*
({forward}`CategoryTheory.Functor.groupoidMass_eq_finsum_groupoidMass_costructuredArrow`)

  $`\operatorname{mass}(C) = \sum_{[d]} \operatorname{mass}(\operatorname{CostructuredArrow}(F, d)) / \#\operatorname{Aut}(d)`.

Counting a groupoid of points by first counting the fibres of a map to another groupoid is how
the masses of moduli groupoids are decomposed: for instance, sheaves with a nilpotent endomorphism
are counted by summing the fibres of the functor forgetting the endomorphism, and flags of
sheaves by summing the fibres of the functor taking the associated graded object.

For a homomorphism $`f` from $`G` to $`H` into a finite group the objects of the homotopy fibre of
the induced functor from $`\operatorname{SingleObj}(G)` to $`\operatorname{SingleObj}(H)` are the
elements of $`H`, permuted by $`G` through $`f`, and its mass is $`\#H / \#G`
({forward}`MonoidHom.groupoidMass_costructuredArrow_mapHom`).

## Main results

* {forward}`CategoryTheory.Functor.groupoidMass_costructuredArrow`: the mass of a fibre is
  $`\sum_{[x]} \#(F(x) \longrightarrow d) / \#\operatorname{Aut}(x)`.
* {forward}`CategoryTheory.Functor.groupoidMass_eq_finsum_groupoidMass_costructuredArrow`: the mass
  Fubini formula for a functor into a groupoid.
* {forward}`MonoidHom.groupoidMass_costructuredArrow_mapHom`: the homotopy fibre of a homomorphism
  from $`G` to $`H` into a finite group has mass $`\#H / \#G`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. (2) 183 (2016), §§2.1–2.2 and §§3.2–3.3, for this use of fibre masses.
* J. C. Baez, J. Dolan, _From finite sets to Feynman diagrams_, in Mathematics Unlimited — 2001
  and Beyond, Springer (2001), for groupoid cardinality.
-/

public section

open CategoryTheory Function MulAction

universe v₁ v₂ u₁ u₂

namespace TauCeti

section Fibre

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (d : D)

/-- The automorphisms of {lean}`x` act on the arrows {lean}`F.obj x ⟶ d` by precomposition with the
image of the inverse. Two objects of {lean}`CostructuredArrow F d` over {lean}`x` are isomorphic
exactly when their arrows lie in one orbit. -/
@[instance_reducible]
private def precompMulAction (x : C) : MulAction (Aut x) (F.obj x ⟶ d) where
  smul a φ := F.map a.asIso.inv ≫ φ
  -- The ascriptions unfold the `smul` just defined.
  one_smul φ := (by simp : F.map (1 : Aut x).asIso.inv ≫ φ = φ)
  mul_smul a b φ :=
    (by simp : F.map (a * b).asIso.inv ≫ φ = F.map a.asIso.inv ≫ F.map b.asIso.inv ≫ φ)

attribute [local instance] precompMulAction

private theorem precomp_smul_def {x : C} (a : Aut x) (φ : F.obj x ⟶ d) :
    a • φ = F.map a.asIso.inv ≫ φ := (rfl)

/-- The automorphisms of $`(x, \varphi)` in {lean}`CostructuredArrow F d` are the stabilizer of
{lean}`φ` in {lean}`Aut x`. -/
private def autMkEquivStabilizer {x : C} (φ : F.obj x ⟶ d) :
    Aut (CostructuredArrow.mk φ) ≃ stabilizer (Aut x) φ where
  toFun e := ⟨.of ((CostructuredArrow.proj F d).mapIso e.asIso.symm), by
    rw [mem_stabilizer_iff, precomp_smul_def]
    simpa using CostructuredArrow.w e.asIso.hom⟩
  invFun a := .of (CostructuredArrow.isoMk a.val.asIso.symm
    (by simpa [precomp_smul_def] using mem_stabilizer_iff.mp a.property))
  left_inv e := by
    ext
    simp
  right_inv a := by
    ext
    simp

end Fibre

/-- In a groupoid, an arrow {lean}`a ⟶ h.out` into the representative of an isomorphism class
{lean}`h` forces {lean}`a` to lie in {lean}`h`, so there are no such arrows when it does not. -/
private theorem isEmpty_hom_out {D : Type u₂} [Groupoid.{v₂} D] {a : D}
    {h : _root_.Quotient (isIsomorphicSetoid D)} (hh : h ≠ ⟦a⟧) : IsEmpty (a ⟶ h.out) :=
  ⟨fun f => hh (by rw [← h.out_eq]; exact Quotient.sound ⟨(asIso f).symm⟩)⟩

/-- In a groupoid with finite automorphism groups, the arrows from {lean}`a` to the representatives
of the isomorphism classes, each weighted by the inverse order of the automorphism group of its
target, have total weight one: only the class of {lean}`a` contributes, and there the arrows form a
torsor under the automorphisms of the target. -/
private theorem finsum_natCard_hom_div_natCard_aut {D : Type u₂} [Groupoid.{v₂} D]
    [∀ y : D, Finite (Aut y)] (a : D) :
    ∑ᶠ h : _root_.Quotient (isIsomorphicSetoid D),
      (Nat.card (a ⟶ h.out) : ℚ) / Nat.card (Aut h.out) = 1 := by
  rw [finsum_eq_single _ ⟦a⟧]
  · rw [Groupoid.natCard_hom_eq_natCard_aut
      (Quotient.mk_out (s := isIsomorphicSetoid D) a).some.inv]
    exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · intro h hh
    have := isEmpty_hom_out hh
    simp

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

section Fibre

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (d : D)

attribute [local instance] precompMulAction

/-- *The mass of a homotopy fibre.* For a functor {lean}`F : C ⥤ D` and $`d : D`, the category of
pairs $`(x, \varphi : F(x) \longrightarrow d)` has mass
$`\sum_{[x]} \#(F(x) \longrightarrow d) / \#\operatorname{Aut}(x)`, the sum running over the
isomorphism classes of {lean}`C`. An object $`x` with infinitely many automorphisms contributes $`0`
to both sides. -/
theorem groupoidMass_costructuredArrow [Finite (_root_.Quotient (isIsomorphicSetoid C))]
    [∀ x : C, Finite (F.obj x ⟶ d)] :
    groupoidMass (CostructuredArrow F d) =
      ∑ᶠ c : _root_.Quotient (isIsomorphicSetoid C),
        (Nat.card (F.obj c.out ⟶ d) : ℚ) / Nat.card (Aut c.out) := by
  -- Each isomorphism class of the fibre lies over one class `c` of `C`, and the classes over `c`
  -- are the orbits of `Aut c.out` on `F.obj c.out ⟶ d`.
  let s : (Σ c : _root_.Quotient (isIsomorphicSetoid C),
      orbitRel.Quotient (Aut c.out) (F.obj c.out ⟶ d)) → CostructuredArrow F d :=
    fun i => CostructuredArrow.mk i.2.out
  have hs : Bijective fun i =>
      (⟦s i⟧ : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow F d))) := by
    refine ⟨fun ⟨c, ω⟩ ⟨c', ω'⟩ h => ?_, fun q => ?_⟩
    · obtain ⟨e⟩ := _root_.Quotient.exact h
      obtain rfl : c = c' :=
        _root_.Quotient.out_equiv_out.mp ⟨(CostructuredArrow.proj F d).mapIso e⟩
      have hω : ω = ω' := by
        refine _root_.Quotient.out_equiv_out.mp (orbitRel_apply.mpr (mem_orbit_iff.mpr
          ⟨.of ((CostructuredArrow.proj F d).mapIso e).symm, ?_⟩))
        rw [precomp_smul_def]
        exact CostructuredArrow.w e.hom
      rw [hω]
    · induction q using _root_.Quotient.inductionOn with
      | h e =>
        let i : (⟦e.left⟧ : _root_.Quotient (isIsomorphicSetoid C)).out ≅ e.left :=
          (_root_.Quotient.mk_out (s := isIsomorphicSetoid C) e.left).some
        let φ : F.obj (⟦e.left⟧ : _root_.Quotient (isIsomorphicSetoid C)).out ⟶ d :=
          F.map i.hom ≫ e.hom
        obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
          (_root_.Quotient.exact (_root_.Quotient.out_eq (⟦φ⟧ : orbitRel.Quotient
            (Aut (⟦e.left⟧ : _root_.Quotient (isIsomorphicSetoid C)).out) _))))
        refine ⟨⟨⟦e.left⟧, ⟦φ⟧⟩, _root_.Quotient.sound ⟨CostructuredArrow.isoMk
          (a.asIso.symm ≪≫ i) ?_⟩⟩
        refine Eq.trans ?_ ha
        rw [precomp_smul_def]
        simp [φ]
  exact groupoidMass_eq_finsum_of_orbits s hs fun c ω =>
    Nat.card_congr (autMkEquivStabilizer F d ω.out)

end Fibre

section Groupoid

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Groupoid.{v₂} D]

/-- *Mass Fubini.* For a functor {lean}`F` from a category {lean}`C` with finitely many isomorphism
classes to a groupoid {lean}`D` with finite automorphism groups,

  $`\operatorname{mass}(C) = \sum_{[d]} \operatorname{mass}(\operatorname{CostructuredArrow}(F, d)) / \#\operatorname{Aut}(d)`,

the sum running over the isomorphism classes of {lean}`D`. Only the finitely many classes met by
{lean}`F` contribute. An object of {lean}`C` with infinitely many automorphisms contributes $`0` to
both sides. -/
theorem groupoidMass_eq_finsum_groupoidMass_costructuredArrow (F : C ⥤ D)
    [Finite (_root_.Quotient (isIsomorphicSetoid C))] [∀ y : D, Finite (Aut y)] :
    groupoidMass C = ∑ᶠ h : _root_.Quotient (isIsomorphicSetoid D),
      groupoidMass (CostructuredArrow F h.out) / Nat.card (Aut h.out) := by
  have := Fintype.ofFinite (_root_.Quotient (isIsomorphicSetoid C))
  rw [finsum_congr fun h => by
    rw [groupoidMass_costructuredArrow F h.out, finsum_eq_sum_of_fintype, Finset.sum_div]]
  rw [groupoidMass_eq_finsum_out, finsum_eq_sum_of_fintype, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun c _ => ?_
    -- Only the class of `F.obj c.out` contributes, with weight `1 / #Aut c.out`.
    simp_rw [div_right_comm _ (Nat.card (Aut c.out) : ℚ),
      div_eq_mul_inv _ (Nat.card (Aut c.out) : ℚ)]
    rw [← finsum_mul, finsum_natCard_hom_div_natCard_aut, one_mul]
  · intro c _
    refine (Set.finite_singleton (⟦F.obj c.out⟧ : _root_.Quotient (isIsomorphicSetoid D))).subset
      fun h hh => ?_
    by_contra hne
    have := isEmpty_hom_out (a := F.obj c.out) hne
    simp at hh

end Groupoid

end CategoryTheory.Functor

namespace MonoidHom

open TauCeti

/-- The homotopy fibre of the functor {lean}`SingleObj G ⥤ SingleObj H` induced by a homomorphism
{lean}`f : G →* H` into a finite group has mass $`\#H / \#G`: its objects are the elements of
{lean}`H`, permuted by {lean}`G` through {lean}`f`. For instance the fibre of the identity of a
finite group has mass one, the fibre of the inclusion of a subgroup has mass its index, and the
fibre of a surjection with kernel $`K` has mass $`1 / \#K`. -/
theorem groupoidMass_costructuredArrow_mapHom {G : Type u₁} {H : Type u₂} [Group G] [Group H]
    [Finite H] (f : G →* H) :
    groupoidMass (CostructuredArrow (SingleObj.mapHom G H f) (SingleObj.star H)) =
      Nat.card H / Nat.card G := by
  have : Unique (_root_.Quotient (isIsomorphicSetoid (SingleObj G))) :=
    ⟨⟨⟦SingleObj.star G⟧⟩, fun c => Quotient.inductionOn c fun _ => rfl⟩
  have hG (x : SingleObj G) : Nat.card (Aut x) = Nat.card G :=
    Nat.card_congr ((Units.toAut G).toEquiv.symm.trans toUnits.toEquiv.symm)
  -- The arrows `F.obj x ⟶ SingleObj.star H` are the elements of `H`.
  have hH (x : SingleObj G) :
      Nat.card ((SingleObj.mapHom G H f).obj x ⟶ SingleObj.star H) = Nat.card H :=
    Nat.card_congr ((End.homEquiv (X := SingleObj.star H)).symm.trans
      (SingleObj.toEnd H).toEquiv.symm)
  have (x : SingleObj G) : Finite ((SingleObj.mapHom G H f).obj x ⟶ SingleObj.star H) :=
    Nat.finite_of_card_ne_zero (by rw [hH]; exact Nat.card_pos.ne')
  rw [Functor.groupoidMass_costructuredArrow, finsum_unique, hG, hH]

end MonoidHom
