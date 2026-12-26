/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Pullback
public import TauCeti.RingTheory.Extension.SquareZero.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibre products of square-zero extensions

Given two square-zero extensions $`E \to B` (kernel $`M`) and $`F \to B` (kernel $`N`) over a
commutative ring $`A`, their fibre product ({name}`AlgHom.pullback` of the two projections to
$`B`) is a square-zero extension of $`B` by $`M \times N`
({forward}`TauCeti.SquareZeroExtension.prod`). Taking $`F = \operatorname{squareZero}(A, B, N)`
yields $`E \times_B (B \oplus N)` as a square-zero extension of $`B` by $`M \times N`, so
$`E \times_B (B \oplus N) \to B` is surjective with square-zero kernel.

## Main definitions

* {forward}`TauCeti.SquareZeroExtension.prod`,
  {forward (full := TauCeti.SquareZeroExtension.prodMk)}`prodMk`: the fibre product $`E \times_B F`
  on {name}`AlgHom.pullback` of the projections to $`B`, as a square-zero extension of $`B` by
  $`M \times N`, and its element constructor.
* {forward}`TauCeti.SquareZeroExtension.prodMap`: functoriality of
  {forward}`TauCeti.SquareZeroExtension.prod` on morphisms of extensions.
* {forward}`TauCeti.SquareZeroExtension.Splitting.prod`: product of splittings of $`E` and $`F`.

## Main results

* {forward}`TauCeti.SquareZeroExtension.coe_prodMk`,
  {forward (full := TauCeti.SquareZeroExtension.pullbackFst_prodMk)}`pullbackFst_prodMk`,
  {forward (full := TauCeti.SquareZeroExtension.pullbackSnd_prodMk)}`pullbackSnd_prodMk`,
  {forward (full := TauCeti.SquareZeroExtension.π_prodMk)}`π_prodMk`,
  {forward (full := TauCeti.SquareZeroExtension.prodMk_coe)}`prodMk_coe`,
  {forward (full := TauCeti.SquareZeroExtension.π_prod_pullbackFst)}`π_prod_pullbackFst`,
  {forward (full := TauCeti.SquareZeroExtension.π_prod_pullbackSnd)}`π_prod_pullbackSnd`,
  {forward (full := TauCeti.SquareZeroExtension.coe_prod_ι)}`coe_prod_ι`,
  {forward (full := TauCeti.SquareZeroExtension.prod_pullbackFst_ι)}`prod_pullbackFst_ι`,
  {forward (full := TauCeti.SquareZeroExtension.prod_pullbackSnd_ι)}`prod_pullbackSnd_ι`:
  constructor, projection, and kernel lemmas.
* {forward}`TauCeti.SquareZeroExtension.coe_prodMap`,
  {forward (full := TauCeti.SquareZeroExtension.pullbackFst_prodMap)}`pullbackFst_prodMap`,
  {forward (full := TauCeti.SquareZeroExtension.pullbackSnd_prodMap)}`pullbackSnd_prodMap`,
  {forward (full := TauCeti.SquareZeroExtension.prodMap_id)}`prodMap_id`,
  {forward (full := TauCeti.SquareZeroExtension.prodMap_comp)}`prodMap_comp`: functoriality laws for
  {forward (full := TauCeti.SquareZeroExtension.prodMap)}`prodMap`.
* {forward}`TauCeti.SquareZeroExtension.Splitting.coe_prod`,
  {forward (full := TauCeti.SquareZeroExtension.Splitting.pullbackFst_prod)}`Splitting.pullbackFst_prod`,
  {forward (full := TauCeti.SquareZeroExtension.Splitting.pullbackSnd_prod)}`Splitting.pullbackSnd_prod`:
  projections of the product splitting.

## Provenance

Adapted and generalized from the source's pair-ring structure PairRing in New.Variety.HodgeTatePair
and the source's lemma that the generic map of New.Variety.HodgeTatePair has square-zero kernel in
[src/Lib/PadicComparison/HodgeTate/Map.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/PadicComparison/HodgeTate/Map.lean)
of grh-lean (https://github.com/lsernau/grh-lean at commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

universe w w' u v t s

namespace TauCeti.SquareZeroExtension

open CategoryTheory

variable {A : Type u} {B : Type v} {M : Type t} {N : Type s}
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

section Prod

variable (E : SquareZeroExtension.{w} A B M) (F : SquareZeroExtension.{w'} A B N)

/-- The fibre product $`E \times_B F` of two square-zero extensions of {lean}`B` by {lean}`M` and
{lean}`N`. -/
-- Reducible so that `(E.prod F).Ring`, with its instances, is `AlgHom.pullback E.π F.π`.
abbrev prod : SquareZeroExtension.{max w w'} A B (M × N) where
  Ring := AlgHom.pullback E.π F.π
  π := E.π.comp (AlgHom.pullbackFst E.π F.π)
  π_surjective b := by
    obtain ⟨x, hx⟩ := E.π_surjective b
    obtain ⟨y, hy⟩ := F.π_surjective b
    exact ⟨⟨(x, y), AlgHom.mem_pullback_iff.2 (hx.trans hy.symm)⟩, hx⟩
  ι :=
    { toFun p := ⟨(E.ι p.fst, F.ι p.snd), AlgHom.mem_pullback_iff.2 (by simp)⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero E.ι) (map_zero F.ι))
      map_add' p q := Subtype.ext (Prod.ext (map_add E.ι p.fst q.fst) (map_add F.ι p.snd q.snd)) }
  ι_injective p q h := Prod.ext (E.ι_injective (congrArg (fun x ↦ x.val.fst) h))
    (F.ι_injective (congrArg (fun x ↦ x.val.snd) h))
  exact x := by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [AlgHom.comp_apply, AlgHom.pullbackFst_apply] at hx
      have heq := AlgHom.pullback_comm_sq_apply E.π F.π x
      obtain ⟨m, hm⟩ := (E.exact x.val.fst).mp hx
      obtain ⟨n, hn⟩ := (F.exact x.val.snd).mp (heq.symm.trans hx)
      exact ⟨(m, n), Subtype.ext (Prod.ext hm hn)⟩
    · rintro ⟨p, rfl⟩
      simp
  mul_ι x p := Subtype.ext <| Prod.ext (E.mul_ι x.val.fst p.fst) <|
    (F.mul_ι x.val.snd p.snd).trans <| by
      simp [AlgHom.pullback_comm_sq_apply E.π F.π x]

/-- Construct an element of the fibre product $`E \times_B F` from compatible elements of {lean}`E`
and {lean}`F`. -/
def prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) : (E.prod F).Ring :=
  ⟨(x, y), AlgHom.mem_pullback_iff.2 h⟩

@[simp] theorem coe_prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) :
    (prodMk E F x y h : E.Ring × F.Ring) = (x, y) := (rfl)
@[simp] theorem pullbackFst_prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) :
    AlgHom.pullbackFst E.π F.π (prodMk E F x y h) = x := (rfl)
@[simp] theorem pullbackSnd_prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) :
    AlgHom.pullbackSnd E.π F.π (prodMk E F x y h) = y := (rfl)
theorem π_prodMk (x : E.Ring) (y : F.Ring) (h : E.π x = F.π y) :
    (E.prod F).π (prodMk E F x y h) = E.π x := (rfl)
@[simp] theorem prodMk_coe (z : (E.prod F).Ring)
    (h : E.π (z : E.Ring × F.Ring).fst = F.π (z : E.Ring × F.Ring).snd) :
    prodMk E F (z : E.Ring × F.Ring).fst (z : E.Ring × F.Ring).snd h = z := (rfl)

@[simp] theorem π_prod_pullbackFst (x : (E.prod F).Ring) :
    E.π (AlgHom.pullbackFst E.π F.π x) = (E.prod F).π x := (rfl)
theorem π_prod_pullbackSnd (x : (E.prod F).Ring) :
    F.π (AlgHom.pullbackSnd E.π F.π x) = (E.prod F).π x :=
  (AlgHom.congr_fun (AlgHom.pullback_comm_sq E.π F.π) x).symm
@[simp] theorem coe_prod_ι (p : M × N) :
    ((E.prod F).ι p : E.Ring × F.Ring) = (E.ι p.fst, F.ι p.snd) := (rfl)
@[simp] theorem prod_pullbackFst_ι (p : M × N) :
    AlgHom.pullbackFst E.π F.π ((E.prod F).ι p) = E.ι p.fst := (rfl)
@[simp] theorem prod_pullbackSnd_ι (p : M × N) :
    AlgHom.pullbackSnd E.π F.π ((E.prod F).ι p) = F.ι p.snd := (rfl)

end Prod

section Splitting

variable {E : SquareZeroExtension.{w} A B M} {F : SquareZeroExtension.{w'} A B N}
  (s : E.Splitting) (t : F.Splitting)

/-- Product of splittings of {lean}`E` and {lean}`F`, giving a splitting of $`E \times_B F`. -/
def Splitting.prod : (E.prod F).Splitting where
  toAlgHom := AlgHom.pullbackLift E.π F.π s.toAlgHom t.toAlgHom (AlgHom.ext fun _ ↦ by simp)
  π_toAlgHom b := by simp

@[simp]
theorem Splitting.coe_prod (b : B) :
    ((s.prod t).toAlgHom b : E.Ring × F.Ring) = (s.toAlgHom b, t.toAlgHom b) :=
  AlgHom.coe_pullbackLift_apply _ _ _ b

theorem Splitting.pullbackFst_prod (b : B) :
    AlgHom.pullbackFst E.π F.π ((s.prod t).toAlgHom b) = s.toAlgHom b := by
  simp [Splitting.prod]

theorem Splitting.pullbackSnd_prod (b : B) :
    AlgHom.pullbackSnd E.π F.π ((s.prod t).toAlgHom b) = t.toAlgHom b := by
  simp [Splitting.prod]

end Splitting

section Map

variable {E E' : SquareZeroExtension.{w} A B M} {F F' : SquareZeroExtension.{w'} A B N}
  (e : E ⟶ E') (f : F ⟶ F')

/-- Functoriality of {name}`prod` on morphisms of square-zero extensions. -/
def prodMap : E.prod F ⟶ E'.prod F' where
  toAlgHom := AlgHom.pullbackMap E.π F.π E'.π F'.π e.toAlgHom f.toAlgHom (AlgHom.id A B)
    (AlgHom.ext fun x ↦ by simp) (AlgHom.ext fun x ↦ by simp)
  π_toAlgHom x := by simp
  toAlgHom_ι p := by
    ext <;> simp

@[simp]
theorem coe_prodMap (x : AlgHom.pullback E.π F.π) :
    ((prodMap e f).toAlgHom x : E'.Ring × F'.Ring) =
      (e.toAlgHom (x : E.Ring × F.Ring).1, f.toAlgHom (x : E.Ring × F.Ring).2) :=
  AlgHom.coe_pullbackMap_apply _ _ _ _ _ x

theorem pullbackFst_prodMap (x : AlgHom.pullback E.π F.π) :
    AlgHom.pullbackFst E'.π F'.π ((prodMap e f).toAlgHom x) =
      e.toAlgHom (AlgHom.pullbackFst E.π F.π x) := by
  simp [prodMap]

theorem pullbackSnd_prodMap (x : AlgHom.pullback E.π F.π) :
    AlgHom.pullbackSnd E'.π F'.π ((prodMap e f).toAlgHom x) =
      f.toAlgHom (AlgHom.pullbackSnd E.π F.π x) := by
  simp [prodMap]

end Map

@[simp]
theorem prodMap_id (E : SquareZeroExtension.{w} A B M) (F : SquareZeroExtension.{w'} A B N) :
    prodMap (𝟙 E) (𝟙 F) = 𝟙 (E.prod F) := by
  ext x : 1
  exact AlgHom.congr_fun (AlgHom.pullbackMap_id E.π F.π _ _) x

theorem prodMap_comp {E E' E'' : SquareZeroExtension.{w} A B M}
    {F F' F'' : SquareZeroExtension.{w'} A B N}
    (e : E ⟶ E') (e' : E' ⟶ E'') (f : F ⟶ F') (f' : F' ⟶ F'') :
    prodMap (e ≫ e') (f ≫ f') = prodMap e f ≫ prodMap e' f' := by
  ext x : 1
  exact (AlgHom.congr_fun (AlgHom.pullbackMap_comp e.toAlgHom f.toAlgHom (AlgHom.id A B) _ _
    e'.toAlgHom f'.toAlgHom (AlgHom.id A B) _ _ _ _) x).symm

end TauCeti.SquareZeroExtension
