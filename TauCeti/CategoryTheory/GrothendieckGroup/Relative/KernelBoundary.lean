/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Relative.Boundary

import TauCeti.CategoryTheory.GrothendieckGroup.Relative.StableClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the boundary map without fullness

Let $`T : C \to D` be a functor preserving zero morphisms and binary biproducts, such as an additive
functor between additive categories, and let $`K_0(T)` be its relative group
({name}`TauCeti.RelativeK0`). This file proves that for every summand-dense $`T` the sequence

```
K₁ᴮ(C) ──▶ K₁ᴮ(D) ──δ──▶ K₀(T)
```

is exact at $`K_1^B(D)` ({forward}`TauCeti.RelativeK0.exact_bassK1Map_boundary`), where $`\delta` is
the boundary map {name}`TauCeti.RelativeK0.boundary`. Together with
{name}`TauCeti.RelativeK0.exact_boundary_toSplitK0` and
{name (scope := "TauCeti.CategoryTheory.GrothendieckGroup.Relative.Exact")}`TauCeti.RelativeK0.exact_toSplitK0_splitK0Map`,
the sequence $`K_1^B(C) \to K_1^B(D) \to K_0(T) \to K_0(C) \to K_0(D)` is then exact at its three
interior terms for every summand-dense $`T` out of a category with a zero object. No fullness of
$`T` is assumed.

The input is a criterion for a triple to have class zero
({forward}`TauCeti.RelativeK0.of_eq_zero_iff_exists_bassK1_mem_range`): $`(P, \alpha, Q)` has class
zero in $`K_0(T)` iff, after adding an identity triple $`(S, 1, S)`, there is an isomorphism
$`g : Q \oplus S \cong P \oplus S` of $`C` such that the automorphism
$`T(g) \circ (\alpha \oplus 1)` of $`T(P \oplus S)` has a class in $`K_1^B(D)` which comes from
$`K_1^B(C)`. For a full $`T` the stronger stable isomorphism criterion
{name (scope := "TauCeti.CategoryTheory.GrothendieckGroup.Relative.StableIso")}`TauCeti.RelativeK0.of_eq_zero_iff`
holds, but without fullness it fails: for base change from finitely generated free
$`\mathbb{Z}`-modules to $`\mathbb{Q}`-modules, the triple
$`(\mathbb{Z}^2, \operatorname{diag}(2, 1/2), \mathbb{Z}^2)` has class zero without being stably
isomorphic to an identity triple. The criterion accepts it with $`S = 0` and $`g = 1`: the
automorphism $`\operatorname{diag}(2, 1/2)` of $`\mathbb{Q}^2` has determinant one, so its class in
$`K_1^B(D)` is zero, since $`K_1` of a field is detected by the determinant.

## Implementation notes

The criterion comes from a relation on triples. Call two triples $`x` and $`y` related when there
are isomorphisms $`u` from the first end of $`x` to the first end of $`y` and $`v` from the second
end of $`x` to the second end of $`y` in $`C` whose square with the isomorphisms of the triples
commutes up to an automorphism of $`T(x.\mathrm{fst})`, the _defect_
$`T u^{-1} \circ y^{-1} \circ T v \circ x`, whose class in $`K_1^B(D)` comes from $`K_1^B(C)`. When
the square commutes the triples are isomorphic. This relation is a triple congruence
({name}`TauCeti.RelativeK0.TripleCongruence`), so triples of the same class in $`K_0(T)` become
related after adding identity triples
({name}`TauCeti.RelativeK0.TripleCongruence.exists_r_of_of_eq`). Unlike isomorphism of triples,
which gives
{name (scope := "TauCeti.CategoryTheory.GrothendieckGroup.Relative.StableIso")}`TauCeti.RelativeK0.of_eq_of_iff`,
it satisfies the composition relation without fullness: $`(P, \alpha, Q) \oplus (Q, \beta, S)` and
$`(P, \beta \circ \alpha, S) \oplus (Q, 1, Q)` are related by the identity of $`P \oplus Q` and the
braiding $`Q \oplus S \cong S \oplus Q`, with defect the automorphism
$`[[0, \alpha^{-1}], [\alpha, 0]]` of $`T(P) \oplus T(Q)`. Transporting it along $`\alpha \oplus 1`
gives the braiding of $`T(Q) \oplus T(Q)`, the image of the braiding of $`Q \oplus Q`.

## Main results

* {forward}`TauCeti.RelativeK0.of_eq_zero_iff_exists_bassK1_mem_range`: the zero criterion for
  $`K_0(T)`.
* {forward}`TauCeti.RelativeK0.exact_bassK1Map_boundary`: for summand-dense $`T`, the sequence
  $`K_1^B(C) \to K_1^B(D) \to K_0(T)` is exact at $`K_1^B(D)`.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II,
  Definition 2.10, (2.10.2) and Exercise 2.17 (the relative group of a cofinal functor and its
  exact sequence).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback

universe w v v' u u'

namespace RelativeK0

section Defect

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]
  {T : C ⥤ D} [T.PreservesZeroMorphisms] [PreservesBiproductsOfShape WalkingPair T]

/-- The defect of a pair of isomorphisms {lean}`u : x.fst ≅ y.fst` and {lean}`v : x.snd ≅ y.snd`
between the ends of two triples: the automorphism $`T u^{-1} \circ y^{-1} \circ T v \circ x` of
{lean}`T.obj x.fst`, which is the identity exactly when $`(u, v)` is an isomorphism of triples. -/
private noncomputable def defect {x y : T ⊡ T} (u : x.fst ≅ y.fst) (v : x.snd ≅ y.snd) :
    T.obj x.fst ≅ T.obj x.fst :=
  x.iso ≪≫ T.mapIso v ≪≫ y.iso.symm ≪≫ T.mapIso u.symm

/-- Two triples are related when isomorphisms of their ends have a defect whose class in $`K_1^B(D)`
comes from $`K_1^B(C)`. -/
private def DefectIso (x y : T ⊡ T) : Prop :=
  ∃ (u : x.fst ≅ y.fst) (v : x.snd ≅ y.snd), BassK1.of (defect u v) ∈ (BassK1.map T).range

/-- Isomorphic triples are related, with trivial defect. -/
private lemma defectIso_of_iso {x y : T ⊡ T} (e : x ≅ y) : DefectIso x y := by
  let u : x.fst ≅ y.fst := ⟨e.hom.fst, e.inv.fst, by simp [← comp_fst], by simp [← comp_fst]⟩
  let v : x.snd ≅ y.snd := ⟨e.hom.snd, e.inv.snd, by simp [← comp_snd], by simp [← comp_snd]⟩
  refine ⟨u, v, ?_⟩
  have h : defect u v = Iso.refl _ := by
    ext
    simp [defect, u, v, ← T.map_comp, ← comp_fst]
  rw [h, BassK1.of_refl]
  exact zero_mem _

private lemma DefectIso.symm {x y : T ⊡ T} : DefectIso x y → DefectIso y x
  | ⟨u, v, h⟩ => by
    refine ⟨u.symm, v.symm, ?_⟩
    have he : defect u.symm v.symm = (T.mapIso u).symm ≪≫ (defect u v).symm ≪≫ T.mapIso u := by
      ext
      simp [defect]
    rw [he, BassK1.of_conjugate, BassK1.of_symm]
    exact neg_mem h

private lemma DefectIso.trans {x y z : T ⊡ T} : DefectIso x y → DefectIso y z → DefectIso x z
  | ⟨u, v, h⟩, ⟨u', v', h'⟩ => by
    refine ⟨u ≪≫ u', v ≪≫ v', ?_⟩
    have he : defect (u ≪≫ u') (v ≪≫ v') =
        defect u v ≪≫ (T.mapIso u.symm).symm ≪≫ defect u' v' ≪≫ T.mapIso u.symm := by
      ext
      simp [defect]
    rw [he, BassK1.of_trans, BassK1.of_conjugate]
    exact add_mem h h'

/-- The relation is compatible with direct sums of triples: the defect of a direct sum is the
direct sum of the defects. -/
private lemma DefectIso.tripleBiprod {x x' y y' : T ⊡ T} :
    DefectIso x x' → DefectIso y y' →
      DefectIso (RelativeK0.tripleBiprod T x y) (RelativeK0.tripleBiprod T x' y')
  | ⟨u, v, h⟩, ⟨u', v', h'⟩ => by
    have := preservesBinaryBiproducts_of_preservesBiproducts T
    refine ⟨biprod.mapIso u u', biprod.mapIso v v', ?_⟩
    have hc : BassK1.of (defect (x := RelativeK0.tripleBiprod T x y)
        (y := RelativeK0.tripleBiprod T x' y')
        (biprod.mapIso u u') (biprod.mapIso v v')) =
          BassK1.of (biprod.mapIso (defect u v) (defect u' v')) := by
      refine BassK1.of_congr (T.mapBiprod x.fst y.fst) ?_
      dsimp only [defect, RelativeK0.tripleBiprod]
      have hf {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
          T.map (biprod.map f g) ≫ T.map biprod.fst = T.map biprod.fst ≫ T.map f := by
        rw [← T.map_comp, ← T.map_comp, biprod.map_fst]
      have hs {A B A' B' : C} (f : A ⟶ A') (g : B ⟶ B') :
          T.map (biprod.map f g) ≫ T.map biprod.snd = T.map biprod.snd ≫ T.map g := by
        rw [← T.map_comp, ← T.map_comp, biprod.map_snd]
      apply biprod.hom_ext <;>
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom,
          biprod.mapIso_hom, biprod.mapIso_inv, Iso.symm_inv, Category.assoc, Functor.mapBiprod_hom,
          biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, hf, hs,
          reassoc_of% hf, reassoc_of% hs, Functor.mapBiprod_inv_map_fst_assoc,
          Functor.mapBiprod_inv_map_snd_assoc, biprod.map_fst_assoc, biprod.map_snd_assoc,
          biprod.map_fst, biprod.map_snd]
    rw [hc, BassK1.of_mapIso]
    exact add_mem h h'

/-- *The composition relation up to defect.* The triples $`(P, \alpha, Q) \oplus (Q, \beta, S)` and
$`(P, \beta \circ \alpha, S) \oplus (Q, 1, Q)` are related through the identity of {lean}`P ⊞ Q` and
the braiding of {lean}`Q ⊞ S`. The defect is the automorphism $`[[0, \alpha^{-1}], [\alpha, 0]]` of
$`T(P) \oplus T(Q)`, which is the braiding of $`T(Q) \oplus T(Q)` transported along
$`\alpha \oplus 1`. -/
private lemma defectIso_trans {P Q S : C} (α : T.obj P ≅ T.obj Q) (β : T.obj Q ≅ T.obj S) :
    DefectIso (tripleBiprod T ⟨P, Q, α⟩ ⟨Q, S, β⟩)
      (tripleBiprod T ⟨P, S, α ≪≫ β⟩ ⟨Q, Q, Iso.refl _⟩) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts T
  refine ⟨Iso.refl _, biprod.braiding Q S, ?_⟩
  let e : T.obj (Q ⊞ Q) ≅ T.obj (P ⊞ Q) :=
    T.mapBiprod Q Q ≪≫ biprod.mapIso α.symm (Iso.refl _) ≪≫ (T.mapBiprod P Q).symm
  have he : defect (x := tripleBiprod T ⟨P, Q, α⟩ ⟨Q, S, β⟩)
      (y := tripleBiprod T ⟨P, S, α ≪≫ β⟩ ⟨Q, Q, Iso.refl _⟩) (Iso.refl _)
      (biprod.braiding Q S) = e.symm ≪≫ T.mapIso (biprod.braiding Q Q) ≪≫ e := by
    ext
    dsimp only [defect, RelativeK0.tripleBiprod, e]
    refine Functor.map_biprod_hom_ext ?_ ?_ <;>
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
        biprod.mapIso_hom, biprod.mapIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc,
        Functor.mapBiprod_hom, Functor.mapBiprod_inv_map_fst, Functor.mapBiprod_inv_map_snd,
        Functor.mapBiprod_inv_map_snd_assoc, biprod.map_fst, biprod.map_snd, biprod.map_snd_assoc,
        biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        ← T.map_comp, ← T.map_comp_assoc, biprod.braiding_hom, T.map_id, Category.comp_id,
        Category.id_comp, Iso.hom_inv_id_assoc]
  rw [he]
  exact ⟨BassK1.of (biprod.braiding Q Q), (BassK1.map_of T _).trans (BassK1.of_conjugate e _).symm⟩

variable (T) in
/-- Isomorphism of triples up to a defect coming from $`K_1^B(C)`, as a triple congruence. -/
private noncomputable def defectTripleCongruence : TripleCongruence T where
  r := DefectIso
  r_of_iso := defectIso_of_iso
  r_symm := DefectIso.symm
  r_trans := DefectIso.trans
  r_tripleBiprod := DefectIso.tripleBiprod
  r_comp := defectIso_trans

end Defect

section Criterion

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]
  {T : C ⥤ D} [T.PreservesZeroMorphisms] [PreservesBiproductsOfShape WalkingPair T]
  [T.IsSummandDense] [EssentiallySmall.{w} C] [LocallySmall.{w} D]

/-- *The zero criterion for the relative group.* For a summand-dense functor {lean}`T`, a triple
$`(P, \alpha, Q)` has class zero in $`K_0(T)` iff, for some object $`S` of {lean}`C` and some
isomorphism $`g : Q \oplus S \cong P \oplus S` of {lean}`C`, the automorphism
$`T(g) \circ (\alpha \oplus 1_S)` of $`T(P \oplus S)` has a class in $`K_1^B(D)` which is the image
of a class in $`K_1^B(C)`. Here $`\alpha \oplus 1_S` is read through the identifications
$`T(X \oplus S) \cong T(X) \oplus T(S)`. -/
theorem of_eq_zero_iff_exists_bassK1_mem_range {P Q : C} (α : T.obj P ≅ T.obj Q) :
    (of ⟨P, Q, α⟩ : RelativeK0.{w} T) = 0 ↔ ∃ (S : C) (g : Q ⊞ S ≅ P ⊞ S),
      BassK1.of (T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫ (T.mapBiprod Q S).symm ≪≫
        T.mapIso g) ∈ (BassK1.map T).range := by
  refine ⟨fun h ↦ ?_, fun ⟨S, g, z, hz⟩ ↦ ?_⟩
  · rw [← of_refl (T := T) P] at h
    obtain ⟨S, S', u, v, hd⟩ := (defectTripleCongruence T).exists_r_of_of_eq h
    -- The ends of the two direct sums of triples are `P ⊞ S`, `Q ⊞ S` and `P ⊞ S'`.
    let u' : P ⊞ S ≅ P ⊞ S' := u
    let v' : Q ⊞ S ≅ P ⊞ S' := v
    refine ⟨S, v' ≪≫ u'.symm, ?_⟩
    -- The defect of `(u, v)` is `(α ⊞ 1_S)`, followed by `T v` and the return along `T u⁻¹`.
    have he : BassK1.of (T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫
        (T.mapBiprod Q S).symm ≪≫ T.mapIso (v' ≪≫ u'.symm)) = BassK1.of (defect u v) := by
      refine congrArg BassK1.of ?_
      rw [Functor.mapIso_trans, defect, tripleBiprod_refl_iso]
      ext
      dsimp only [tripleBiprod]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Category.id_comp, Category.assoc]
      -- The two sides differ only in writing `u` and `v` as `u'` and `v'`.
      rfl
    rw [he]
    exact hd
  · -- After adding `(S, 1, S)`, the isomorphism `T g` turns `(P, α, Q)` into the triple of an
    -- automorphism, whose class is the boundary of a class coming from `K₁ᴮ(C)`.
    have he : T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫ (T.mapBiprod Q S).symm =
        (T.mapBiprod P S ≪≫ biprod.mapIso α (Iso.refl _) ≪≫ (T.mapBiprod Q S).symm ≪≫
          T.mapIso g) ≪≫ T.mapIso g.symm := by
      ext
      simp
    rw [← of_biprod_refl α S, he, of_trans, of_mapIso, add_zero, ← boundary_of_obj, ← hz,
      boundary_bassK1Map_eq_zero]

variable (T) in
/-- *Exactness of $`K_1^B(C) \to K_1^B(D) \to K_0(T)` at $`K_1^B(D)`* for a summand-dense functor
{lean}`T`, which need not be full: a class in $`K_1^B(D)` has zero boundary exactly when it is the
image of a class in $`K_1^B(C)`. -/
theorem exact_bassK1Map_boundary : Function.Exact (BassK1.map T) (boundary.{w} T) := by
  intro z
  refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ boundary_bassK1Map_eq_zero T y⟩
  rcases isEmpty_or_nonempty D with hD | hD
  · -- Without objects the Bass group is zero.
    refine ⟨0, ?_⟩
    have h : AddMonoidHom.id (BassK1 D) = 0 := BassK1.hom_ext fun {X} _ ↦ (IsEmpty.false X).elim
    rw [map_zero, ← AddMonoidHom.id_apply (BassK1 D) z, h, AddMonoidHom.zero_apply]
  obtain ⟨X, α, rfl⟩ := BassK1.exists_eq_of z
  obtain ⟨Y, P, ⟨e⟩⟩ := Functor.IsSummandDense.exists_biprod_iso T X
  rw [boundary_of e, of_eq_zero_iff_exists_bassK1_mem_range] at hz
  obtain ⟨S, g, y, hy⟩ := hz
  refine ⟨y - BassK1.of g, ?_⟩
  have hc := BassK1.of_conjugate (T.mapBiprod P S).symm
    (biprod.mapIso (e.symm ≪≫ biprod.mapIso α (Iso.refl Y) ≪≫ e) (Iso.refl _))
  rw [Iso.symm_symm_eq] at hc
  rw [map_sub, hy, BassK1.map_of, ← Iso.trans_assoc, ← Iso.trans_assoc, BassK1.of_trans,
    Iso.trans_assoc, hc]
  simp

end Criterion

end RelativeK0

end TauCeti
