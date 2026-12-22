/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.RingTheory.Etale.Coordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal point of étale coordinates on Hodge pairs

Let $`R` be a $`k`-algebra with coordinates $`x : \iota \to R` that are étale, in the sense that
{name}`MvPolynomial.aeval` $`x` as a map $`k[X_i] \to R` is formally étale. Maps out of $`R` then
lift uniquely along the square-zero extension $`R \oplus R^{\iota} \to R` once the images of the
$`x(i)` are prescribed ({name}`RingHom.FormallyEtale.existsUnique_algHom_trivSqZeroExt_aeval`). The
lift of the identity with $`x i \mapsto (x i, e i)` is the _universal point_
$`u : R \to R \oplus R^{\iota}`, and the Hodge pair $`(R, R^{\iota})` together with $`u` represents
the functor $`(A, M) \mapsto \operatorname{Hom}_k(R, A \oplus M)` on Hodge pairs: every $`k`-algebra
map {forward_lean (ns := TauCeti.CommAlgCat.HodgePair)}`R ⟶ sqZeroExt.obj P` is $`u` followed by
{forward_lean (ns := TauCeti.CommAlgCat.HodgePair)}`sqZeroExt.map f` for exactly one morphism
$`f : (R, R^{\iota}) \longrightarrow P`.

## Main definitions and results

* {forward}`TauCeti.CommAlgCat.HodgePair.univPoint`: the universal point
  $`u : R \to R \oplus R^{\iota}`, with
  {forward (full := TauCeti.CommAlgCat.HodgePair.fst_univPoint)}`fst_univPoint`,
  {forward (full := TauCeti.CommAlgCat.HodgePair.univPoint_coord)}`univPoint_coord` and
  {forward (full := TauCeti.CommAlgCat.HodgePair.snd_univPoint_coord)}`snd_univPoint_coord`; it is
  the only such lift of the identity
  ({forward (full := TauCeti.CommAlgCat.HodgePair.eq_univPoint)}`eq_univPoint`).
* {forward}`TauCeti.CommAlgCat.HodgePair.univPoint_comp_sqZeroExt_map_apply`: the point
  {forward_lean (ns := TauCeti.CommAlgCat.HodgePair)}`u ≫ sqZeroExt.map f` attached to a morphism
  $`f : (R, R^{\iota}) \longrightarrow P`, with
  {forward (full := TauCeti.CommAlgCat.HodgePair.fst_univPoint_comp_sqZeroExt_map)}`fst_univPoint_comp_sqZeroExt_map`
  and
  {forward (full := TauCeti.CommAlgCat.HodgePair.snd_univPoint_comp_sqZeroExt_map_coord)}`snd_univPoint_comp_sqZeroExt_map_coord`.
* {forward}`TauCeti.CommAlgCat.HodgePair.univPoint_comp_sqZeroExt_map_bijective` and
  {forward}`TauCeti.CommAlgCat.HodgePair.univPointCorepresentableBy`: $`(R, R^{\iota})` with $`u`
  corepresents
  {forward_lean (ns := TauCeti.CommAlgCat.HodgePair)}`fun P ↦ R ⟶ sqZeroExt.obj P` on Hodge pairs.

## Provenance

Adapted from [New.Variety.EtaleChart.existsUnique\_univPoint][Site-329], the source's definition
of the universal point, the source's lemma on the universal point at a coordinate and the source's
bijectivity lemma for the point map of the universal point in
[grh/src/Lib/Cohomology/Hodge/Site.lean][Site] of grh-lean (https://github.com/lsernau/grh-lean,
commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
étale charts over a field to formally étale coordinates over a commutative ring.

[Site-329]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/Site.lean#L329
[Site]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/Site.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open CategoryTheory MvPolynomial TrivSqZeroExt

namespace TauCeti.CommAlgCat.HodgePair

universe u

variable {k : Type u} [CommRing k] {R : _root_.CommAlgCat.{u} k} {ι : Type u} [Fintype ι]
  [LinearOrder ι] {x : ι → R} (hx : (aeval (R := k) x).toRingHom.FormallyEtale)

/-- The *universal point* $`u : R \to R \oplus R^{\iota}` of formally étale coordinates
$`x : \iota \to R`: the lift of the identity of {lean}`R` with $`u(x(i)) = (x(i), e(i))`. -/
noncomputable def univPoint : R ⟶ sqZeroExt.obj ((withIndex ι).obj R) :=
  _root_.CommAlgCat.ofHom (hx.existsUnique_algHom_trivSqZeroExt_aeval (AlgHom.id k R)
    (fun i ↦ (Pi.single i 1 : ι → R))).exists.choose

/-- The defining property of the universal point: it lifts the identity of {lean}`R` and sends each
$`x(i)` to $`(x(i), e(i))`. -/
private theorem univPoint_spec :
    (fstHom k R (ι → R)).comp (univPoint hx).hom = AlgHom.id k R ∧
      ∀ i, (univPoint hx).hom (x i) = (inl (x i) + inr (Pi.single i 1) : TrivSqZeroExt R (ι → R)) :=
  (hx.existsUnique_algHom_trivSqZeroExt_aeval (AlgHom.id k R)
    (fun i ↦ (Pi.single i 1 : ι → R))).exists.choose_spec

/-- The universal point lifts the identity: its first component is the identity of {lean}`R`. -/
@[simp]
theorem fst_univPoint (r : R) : ((univPoint hx).hom r).fst = r :=
  DFunLike.congr_fun (univPoint_spec hx).1 r

/-- The universal point sends the coordinate {lean}`x i` to $`(x(i), e(i))`. -/
theorem univPoint_coord (i : ι) :
    (univPoint hx).hom (x i) = (inl (x i) + inr (Pi.single i 1) : TrivSqZeroExt R (ι → R)) :=
  (univPoint_spec hx).2 i

/-- The second component of the universal point at the coordinate {lean}`x i` is the basis vector
$`e(i)`. -/
@[simp]
theorem snd_univPoint_coord (i : ι) : ((univPoint hx).hom (x i)).snd = Pi.single i 1 := by
  have h := congrArg (TrivSqZeroExt.snd (R := R) (M := ι → R)) (univPoint_coord hx i)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h
  -- `h` is stated in `TrivSqZeroExt R (ι → R)`; `exact` uses `sqZeroExt_obj` and
  -- `withIndex_obj_baseAlg`, `withIndex_obj_Index` definitionally.
  exact h

/-- *Uniqueness of the universal point.* A lift of the identity of {lean}`R` to
$`R \oplus R^{\iota}` sending each $`x(i)` to $`(x(i), e(i))` is the universal point. -/
theorem eq_univPoint {u : R ⟶ sqZeroExt.obj ((withIndex ι).obj R)}
    (h₁ : ∀ r, (u.hom r).fst = r) (h₂ : ∀ i, u.hom (x i) = inl (x i) + inr (Pi.single i 1)) :
    u = univPoint hx :=
  _root_.CommAlgCat.hom_ext <|
    (hx.existsUnique_algHom_trivSqZeroExt_aeval (AlgHom.id k R)
      (fun i ↦ (Pi.single i 1 : ι → R))).unique ⟨AlgHom.ext h₁, h₂⟩
      ⟨AlgHom.ext (fst_univPoint hx), univPoint_coord hx⟩

/-- Composing the universal point with {lean}`sqZeroExt.map f` gives the map sending $`r` to the
pair of {lean}`f.alg` at $`r` and {lean}`f.mod` at the second component of $`u(r)`.
-/
theorem univPoint_comp_sqZeroExt_map_apply {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (r : R) : (univPoint hx ≫ sqZeroExt.map f).hom r =
      (inl (f.alg r) + inr (f.mod ((univPoint hx).hom r).snd) :
        TrivSqZeroExt P.baseAlg (P.Index → P.baseAlg)) := by
  rw [_root_.CommAlgCat.hom_comp, AlgHom.comp_apply]
  have h := sqZeroExt_map_hom_apply f ((univPoint hx).hom r)
  rw [fst_univPoint] at h
  -- `exact` uses the definitional carrier equalities `sqZeroExt_obj` and `withIndex_obj_baseAlg`.
  exact h

/-- The first component of {lean}`univPoint hx ≫ sqZeroExt.map f` is {lean}`f.alg`. -/
theorem fst_univPoint_comp_sqZeroExt_map {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (r : R) : ((univPoint hx ≫ sqZeroExt.map f).hom r).fst = f.alg r := by
  rw [univPoint_comp_sqZeroExt_map_apply, fst_add, fst_inl, fst_inr, add_zero]

/-- The second component of {lean}`univPoint hx ≫ sqZeroExt.map f` at {lean}`x i` is
{lean}`f.mod` applied to $`e(i)`. -/
theorem snd_univPoint_comp_sqZeroExt_map_coord {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P)
    (i : ι) : ((univPoint hx ≫ sqZeroExt.map f).hom (x i)).snd = f.mod (Pi.single i 1) := by
  have h := congrArg TrivSqZeroExt.snd (univPoint_comp_sqZeroExt_map_apply hx f (x i))
  rw [snd_add, snd_inl, snd_inr, zero_add, snd_univPoint_coord] at h
  -- `exact` uses the definitional equality `withIndex_obj_Index` to match the two `Pi.single i 1`.
  exact h

/-- *The universal point represents $`(A, M) \mapsto \operatorname{Hom}_k(R, A \oplus M)`.* For
formally étale coordinates $`x : \iota \to R` and every Hodge pair {lean}`P`, the map sending a
morphism $`f : (R, R^{\iota}) \longrightarrow P` to {forward_lean}`univPoint hx ≫ sqZeroExt.map f`
is a bijection onto the {lean}`k`-algebra maps {lean}`R → sqZeroExt.obj P`. -/
theorem univPoint_comp_sqZeroExt_map_bijective (P : HodgePair k) :
    Function.Bijective fun f : (withIndex ι).obj R ⟶ P ↦ univPoint hx ≫ sqZeroExt.map f := by
  refine ⟨fun f g hfg ↦ ?_, fun s ↦ ?_⟩
  · -- The first component recovers `f.alg`, and the values at the coordinates recover `f.mod`.
    have h (r : R) := congrArg (fun φ : R ⟶ sqZeroExt.obj P ↦ φ.hom r) hfg
    refine hom_ext ?_ fun i ↦ ?_
    · ext r
      exact (fst_univPoint_comp_sqZeroExt_map hx f r).symm.trans
        ((congrArg TrivSqZeroExt.fst (h r)).trans (fst_univPoint_comp_sqZeroExt_map hx g r))
    · exact (snd_univPoint_comp_sqZeroExt_map_coord hx f i).symm.trans
        ((congrArg TrivSqZeroExt.snd (h (x i))).trans
          (snd_univPoint_comp_sqZeroExt_map_coord hx g i))
  · -- Take `a = fst ∘ s` and the `a`-semilinear map with `e i ↦ snd (s (x i))`; compare lifts.
    set a : R →ₐ[k] P.baseAlg := (fstHom k P.baseAlg (P.Index → P.baseAlg)).comp s.hom
    set v : ι → P.Index → P.baseAlg := fun i ↦ (s.hom (x i)).snd
    let f : (withIndex ι).obj R ⟶ P := ⟨_root_.CommAlgCat.ofHom a,
      ((Pi.basisFun R ι).semilinearMapEquivFun P.baseAlg (a : R →+* P.baseAlg)).symm v⟩
    have hf : f.alg.hom = a := _root_.CommAlgCat.hom_ofHom a
    have hm (i : ι) : f.mod (Pi.single i 1) = v i :=
      (congrArg f.mod (Pi.basisFun_apply R ι i).symm).trans
        ((Pi.basisFun R ι).semilinearMapEquivFun_symm_apply_basis P.baseAlg _ v i)
    refine ⟨f, _root_.CommAlgCat.hom_ext ?_⟩
    refine (hx.existsUnique_algHom_trivSqZeroExt_aeval a v).unique ⟨?_, fun i ↦ ?_⟩
      ⟨rfl, fun i ↦ ?_⟩
    · ext r
      exact fst_univPoint_comp_sqZeroExt_map hx f r
    · refine TrivSqZeroExt.ext ((fst_univPoint_comp_sqZeroExt_map hx f (x i)).trans ?_)
        ((snd_univPoint_comp_sqZeroExt_map_coord hx f i).trans ?_)
      · simp only [fst_add, fst_inl, fst_inr, add_zero]
        -- `exact` uses `withIndex_obj_baseAlg` to read `x i : R` in the domain of `f.alg`.
        exact DFunLike.congr_fun hf (x i)
      · simp [hm]
    · -- `a (x i)` and `v i` unfold to the components of `s.hom (x i)`, whose carrier is
      -- `TrivSqZeroExt P.baseAlg _` by `sqZeroExt_obj`.
      exact (inl_fst_add_inr_snd_eq (s.hom (x i))).symm

/-- $`(R, R^{\iota})` with the universal point corepresents
{lean}`fun P : HodgePair k ↦ R ⟶ sqZeroExt.obj P` on Hodge pairs. -/
noncomputable def univPointCorepresentableBy :
    (sqZeroExt ⋙ coyoneda.obj (Opposite.op R)).CorepresentableBy ((withIndex ι).obj R) where
  homEquiv {P} := Equiv.ofBijective _ (univPoint_comp_sqZeroExt_map_bijective hx P)
  homEquiv_comp g f := by simp

/-- The corepresentation sends a morphism $`f : (R, R^{\iota}) \longrightarrow P` to
{lean}`univPoint hx ≫ sqZeroExt.map f`. -/
theorem univPointCorepresentableBy_homEquiv {P : HodgePair k} (f : (withIndex ι).obj R ⟶ P) :
    (univPointCorepresentableBy hx).homEquiv f = univPoint hx ≫ sqZeroExt.map f :=
  (rfl)

end TauCeti.CommAlgCat.HodgePair
