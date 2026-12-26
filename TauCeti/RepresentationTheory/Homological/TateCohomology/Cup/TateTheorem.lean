/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TrivialInt
public import TauCeti.RepresentationTheory.Homological.TateCohomology.IsoCriterion
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate's theorem: cup product with a degree-two class

Let $`G` be a finite group, $`N` a representation of $`G` over $`\mathbb{Z}` and $`u \in H^2(G, N)`
a class which generates $`H^2(G, N)`, a group of order $`|G|`. Suppose that for every subgroup $`S`
of $`G` of prime-power order, $`H^1(S, N) = 0` and $`H^2(S, N)` has order $`|S|`. Then cup product
with $`u` is a bijection $`H^r(G, \mathbb{Z}) \to H^{r+2}(G, \mathbb{Z} \otimes N)` in every integer
degree $`r` ({forward}`TauCeti.TateCohomology.cup_bijective_of_forall_isPGroup`). This is Tate's
theorem (J. Tate, _The higher dimensional cohomology groups of class field theory_, Ann. of Math.
56, 1952), in the form used to derive the reciprocity isomorphisms of class field theory. Throughout
this file, $`H^n(G, M)` denotes Tate cohomology in the integer degree $`n`.

The classical statement also asks that the restriction of $`u` to each subgroup $`S` generate
$`H^2(S, N)`. That hypothesis is not needed: corestriction after restriction is multiplication by
the index, so the restricted class already has order $`|S|` in a group of order $`|S|`. The proof
here makes exactly this observation, in degree zero after dimension shifting.

## Proof

The cup product with a degree-two class is not induced by a morphism of representations, but after
two upward dimension shifts it is: writing $`N_2` for the twice-shifted representation, $`u`
corresponds to the class of an invariant $`a \in H^0(G, N_2)`, and cup product with $`u` is, up to
the dimension-shifting isomorphisms, the map induced on Tate cohomology by
$`\mathbb{Z} \longrightarrow \mathbb{Z} \otimes N_2`, $`1 \mapsto 1 \otimes a`
({name}`TauCeti.TateCohomology.cup_dimensionShiftUpTwoIso_hom`). Tate's isomorphism criterion for a
morphism of representations ({name}`TauCeti.TateCohomology.map_bijective_of_forall_isPGroup`) then
reduces the theorem to the three degrees $`-1`, $`0`, $`1` on subgroups of prime-power order. In
degree $`-1` the target vanishes because $`H^1(S, N) = 0`, in degree $`1` the source
$`H^1(S, \mathbb{Z})` vanishes
({name}`TauCeti.TateCohomology.isZero_tateCohomology_one_res_trivial_int`), and in degree $`0` the
map $`H^0(S, \mathbb{Z}) \to H^0(S, \mathbb{Z} \otimes N_2)` is a bijection between groups of order
$`|S|` by the corestriction argument above. On the whole group only the injectivity of the
degree-zero cup product is used, so that is the hypothesis of the generic statement.

## Main statements

* {forward}`TauCeti.TateCohomology.map_res_zero_bijective_of_injective`: the degree-zero step on a
  subgroup, by the corestriction argument.
* {forward}`TauCeti.TateCohomology.cup_bijective_of_cupTrivialInt_injective`,
  {forward}`TauCeti.TateCohomology.cup_bijective_of_forall_isPGroup`: Tate's theorem, with the
  degree-zero injection respectively the generation and order of $`H^2(G, N)` as hypothesis.

## References

* J. Tate, _The higher dimensional cohomology groups of class field theory_, Ann. of Math. 56
  (1952), 294–297.
* E. Artin and J. Tate, _Class Field Theory_, Preliminaries §2, Theorem A, and Chapter XIV §4,
  Theorem 1.
* J. W. S. Cassels and A. Fröhlich (eds.), _Algebraic Number Theory_, Chapter IV (Atiyah–Wall),
  §10.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

section TateTheorem

variable {G : Type} [Group G] [Fintype G]

attribute [local instance] Subgroup.fintypeOfFinite

/-! ### The degree-zero step on a subgroup -/

/-- The degree-zero step of Tate's theorem on a subgroup {lean}`S`. Let
$`f : \mathbb{Z} \longrightarrow B` be a morphism from the trivial integral representation which is
injective on $`H^0(G, \mathbb{Z}) \to H^0(G, B)`, and suppose $`H^0(S, B)` has order $`|S|`. Then
{lean}`f` is bijective on $`H^0(S, \mathbb{Z}) \to H^0(S, B)`: the image of the class of $`1` on
{lean}`S` is the restriction of the image of the class of $`1` on {lean}`G`, which has order $`|G|`,
and corestriction after restriction is multiplication by $`[G : S]`, so the restricted class has
order $`|S|` in a group of order $`|S|`. -/
theorem map_res_zero_bijective_of_injective {B : Rep ℤ G} (f : Rep.trivial ℤ G ℤ ⟶ B)
    (hinj : Function.Injective ((tateCohomologyFunctor 0).map f)) (S : Subgroup G)
    (hcard : Nat.card (tateCohomology (Rep.res S.subtype B) 0) = Nat.card S) :
    Function.Bijective ((tateCohomologyFunctor 0).map ((resFunctor S.subtype).map f)) := by
  -- The invariant `1` of the trivial representation of `G`.
  let one : (Rep.trivial ℤ G ℤ).ρ.invariants := ⟨1, fun _ ↦ rfl⟩
  -- The image of the class of `1` on `S` is the restriction of the image of the class of `1`.
  have hy : (tateCohomologyFunctor 0).map ((resFunctor S.subtype).map f)
        (resTrivialTateHZeroOne S) =
      H0Res B S ((tateCohomologyFunctor 0).map f (H0π _ one)) := by
    rw [resTrivialTateHZeroOne_def, H0π_comp_tateCohomologyFunctor_map_apply,
      H0π_comp_tateCohomologyFunctor_map_apply, H0π_comp_H0Res_apply]
    -- Both sides are the class of the invariant `f 1`, viewed as an invariant of `S`.
    rfl
  -- If `n` kills the image of the class of `1` on `S`, then `|S|` divides `n`.
  have key : ∀ n : ℤ, n • (tateCohomologyFunctor 0).map ((resFunctor S.subtype).map f)
      (resTrivialTateHZeroOne S) = 0 → (Nat.card S : ℤ) ∣ n := by
    intro n hn
    rw [hy, ← map_zsmul] at hn
    have hcor := congrArg (H0Cor B S) hn
    rw [H0Cor_comp_H0Res_apply, map_zero, ← natCast_zsmul, smul_smul, ← map_zsmul] at hcor
    have h0 := hinj (hcor.trans (map_zero _).symm)
    have hz := congrArg (H0LinearEquivTrivialIntZModCard G) h0
    rw [map_zsmul, H0LinearEquivTrivialIntZModCard_H0π, map_zero, zsmul_eq_mul] at hz
    simp only [one, Int.cast_one, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← S.index_mul_card, Nat.cast_mul] at hz
    exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 S.index_ne_zero_of_finite)).1 hz
  have hinjS : Function.Injective
      ((tateCohomologyFunctor 0).map ((resFunctor S.subtype).map f)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨n, rfl⟩ := exists_zsmul_resTrivialTateHZeroOne_eq S x
    rw [map_zsmul] at hx
    obtain ⟨c, rfl⟩ := key n hx
    rw [mul_comm, mul_smul, natCard_zsmul_resTrivialTateHZeroOne, zsmul_zero]
  have : Finite (tateCohomology (Rep.res S.subtype B) 0) :=
    Nat.finite_of_card_ne_zero (hcard.trans_ne Nat.card_pos.ne')
  exact (Nat.bijective_iff_injective_and_card _).2
    ⟨hinjS, (natCard_tateCohomology_zero_res_trivial_int_eq_card S).trans hcard.symm⟩

/-! ### Tate's theorem -/

/-- *Tate's theorem*, with the degree-zero injection as hypothesis. Let {lean}`G` be a finite group,
{lean}`N` a representation of {lean}`G` over $`\mathbb{Z}` and $`u \in H^2(G, N)`. Suppose that

* cup product with {lean}`u` is injective $`H^0(G, \mathbb{Z}) \to H^2(G, N)`;
* for every subgroup $`S` of {lean}`G` of prime-power order, $`H^1(S, N) = 0` and $`H^2(S, N)` has
  order $`|S|`.

Then cup product with {lean}`u` is a bijection
$`H^r(G, \mathbb{Z}) \to H^{r+2}(G, \mathbb{Z} \otimes N)` in every integer degree {lean}`r`. -/
theorem cup_bijective_of_cupTrivialInt_injective (N : Rep ℤ G) (u : tateCohomology N 2)
    (hinj₀ : Function.Injective (cupTrivialInt N u))
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      IsZero (tateCohomology (Rep.res S.subtype N) 1))
    (hcard : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      Nat.card (tateCohomology (Rep.res S.subtype N) 2) = Nat.card S)
    (r r' : ℤ) (h : r + 2 = r') :
    Function.Bijective fun x : tateCohomology (Rep.trivial ℤ G ℤ) r ↦
      cup (Rep.trivial ℤ G ℤ) N r 2 r' h x u := by
  subst h
  -- `u` is the double shift of the class of an invariant `a` of the twice-shifted `N`.
  obtain ⟨a, ha⟩ := H0_induction_on
    (C := fun z ↦ ∃ a, H0π (dimensionShiftUp (dimensionShiftUp N)) a = z)
    ((dimensionShiftUpTwoIso N).inv u) fun y ↦ ⟨y, rfl⟩
  have hu : u = (dimensionShiftUpTwoIso N).hom (H0π _ a) := by
    rw [ha, Iso.inv_hom_id_apply]
  set f := Rep.tensorInvariant (Rep.trivial ℤ G ℤ) a with hf
  -- In every degree, cup product with `u` is the map induced by `f`, followed by isomorphisms.
  have hcup : ∀ p : ℤ,
      (fun x : tateCohomology (Rep.trivial ℤ G ℤ) p ↦
        cup (Rep.trivial ℤ G ℤ) N p 2 (p + 2) rfl x u) =
      ⇑(tensorDimensionShiftUpIso N (Rep.trivial ℤ G ℤ) (p + 1) (p + 2) (by omega)).hom ∘
        ⇑(tensorDimensionShiftUpIso (dimensionShiftUp N) (Rep.trivial ℤ G ℤ) p (p + 1) rfl).hom ∘
        ⇑((tateCohomologyFunctor p).map f) := fun p ↦ funext fun x ↦ by
    rw [hu, cup_dimensionShiftUpTwoIso_hom, cupH0_H0π]
    -- Unfold the function composition.
    rfl
  -- In degree zero on `G`, cup product with `u` is injective, so the map induced by `f` is
  -- injective there.
  have hinj : Function.Injective ((tateCohomologyFunctor 0).map f) := by
    have : ⇑(cupTrivialInt N u) = ⇑((tateCohomologyFunctor 2).map (λ_ N).hom) ∘
        fun x : tateCohomology (Rep.trivial ℤ G ℤ) 0 ↦
          cup (Rep.trivial ℤ G ℤ) N 0 2 (0 + 2) rfl x u :=
      funext fun x ↦ cupTrivialInt_apply N u x
    rw [this, hcup 0] at hinj₀
    exact hinj₀.of_comp.of_comp.of_comp
  rw [hcup r]
  refine (ConcreteCategory.bijective_of_isIso _).comp
    ((ConcreteCategory.bijective_of_isIso _).comp ?_)
  -- The three hypotheses of the criterion quantify over an arbitrary `Fintype` structure on `S`,
  -- which is replaced by the one attached to the finiteness of `G`.
  refine map_bijective_of_forall_isPGroup f (q := 0) ?_ ?_ ?_ r
  · -- Degree `-1`: the target `H^{-1}(S, ℤ ⊗ N₂) ≅ H¹(S, N)` vanishes.
    intro p _ S inst hS
    obtain rfl : inst = Subgroup.fintypeOfFinite S := Subsingleton.elim _ _
    have : Subsingleton (tateCohomology
        (Rep.res S.subtype (Rep.trivial ℤ G ℤ ⊗ dimensionShiftUp (dimensionShiftUp N))) (0 - 1)) :=
      ModuleCat.subsingleton_of_isZero ((h1 p S hS).of_iso
        ((tateCohomologyFunctor (0 - 1)).mapIso
          ((resFunctor S.subtype).mapIso (λ_ (dimensionShiftUp (dimensionShiftUp N)))) ≪≫
        dimensionShiftUpTwoResIso N S (0 - 1)))
    exact Function.surjective_to_subsingleton _
  · -- Degree `0`: the corestriction argument, with `H⁰(S, ℤ ⊗ N₂) ≅ H²(S, N)` of order `|S|`.
    intro p _ S inst hS
    obtain rfl : inst = Subgroup.fintypeOfFinite S := Subsingleton.elim _ _
    exact map_res_zero_bijective_of_injective f hinj S
      ((Nat.card_congr ((tateCohomologyFunctor 0).mapIso
          ((resFunctor S.subtype).mapIso (λ_ (dimensionShiftUp (dimensionShiftUp N)))) ≪≫
        dimensionShiftUpTwoResIso N S 0).toLinearEquiv.toEquiv).trans (hcard p S hS))
  · -- Degree `1`: the source `H¹(S, ℤ)` vanishes.
    intro p _ S inst _
    obtain rfl : inst = Subgroup.fintypeOfFinite S := Subsingleton.elim _ _
    have : Subsingleton (tateCohomology (Rep.res S.subtype (Rep.trivial ℤ G ℤ)) (0 + 1)) :=
      ModuleCat.subsingleton_of_isZero (isZero_tateCohomology_one_res_trivial_int S)
    exact Function.injective_of_subsingleton _

/-- *Tate's theorem.* Let {lean}`G` be a finite group, {lean}`N` a representation of {lean}`G` over
$`\mathbb{Z}` and $`u \in H^2(G, N)`. Suppose that

* {lean}`u` generates $`H^2(G, N)`, a group of order $`|G|`;
* for every subgroup $`S` of {lean}`G` of prime-power order, $`H^1(S, N) = 0` and $`H^2(S, N)` has
  order $`|S|`.

Then cup product with {lean}`u` is a bijection
$`H^r(G, \mathbb{Z}) \to H^{r+2}(G, \mathbb{Z} \otimes N)` in every integer degree {lean}`r`. The
classical hypothesis that the restriction of {lean}`u` to each subgroup generates its $`H^2` is a
consequence of these and is not assumed. -/
theorem cup_bijective_of_forall_isPGroup (N : Rep ℤ G) (u : tateCohomology N 2)
    (hgen : ∀ y : tateCohomology N 2, ∃ m : ℤ, m • u = y)
    (hcardG : Nat.card (tateCohomology N 2) = Nat.card G)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      IsZero (tateCohomology (Rep.res S.subtype N) 1))
    (hcard : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      Nat.card (tateCohomology (Rep.res S.subtype N) 2) = Nat.card S)
    (r r' : ℤ) (h : r + 2 = r') :
    Function.Bijective fun x : tateCohomology (Rep.trivial ℤ G ℤ) r ↦
      cup (Rep.trivial ℤ G ℤ) N r 2 r' h x u :=
  cup_bijective_of_cupTrivialInt_injective N u
    (cupTrivialInt_bijective N u hgen (hcardG.trans Nat.card_eq_fintype_card)).injective h1 hcard
    r r' h

end TateTheorem

end TauCeti.TateCohomology
