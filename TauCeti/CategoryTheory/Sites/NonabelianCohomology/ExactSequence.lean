/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact sequence of nonabelian cohomology

Let $`1 \to A \to B \to Q \to 1` be a short exact sequence of sheaves of groups on a site $`(C, J)`,
given by $`i : A \longrightarrow B` and $`\pi : B \longrightarrow Q`. This file proves that the
sequence of pointed sets $`1 \to A(C) \to B(C) \to Q(C) \to H^1(A) \to H^1(B) \to H^1(Q)` is exact,
where $`Q(C) \to H^1(A)` is the connecting map
{name (full := CategoryTheory.Sheaf.NonabelianH1.connecting)}`NonabelianH1.connecting` sending a
global section of $`Q` to its torsor of lifts. Exactness at $`A(C)` and $`B(C)` is
{name (scope := "TauCeti.Algebra.Category.Grp.Limits")}`GrpCat.existsUnique_sections_iff` and
exactness at $`Q(C)` is
{name (full := CategoryTheory.Sheaf.NonabelianH1.connecting_eq_one_iff)}`NonabelianH1.connecting_eq_one_iff`;
this file adds the other positions.

* At $`H^1(A)`: an $`A`-torsor $`P` becomes trivial as a $`B`-torsor if and only if it is a torsor
  of lifts. A trivialisation of $`P \times^A B` is an $`i`-equivariant morphism $`u : P \to B`, and
  $`\pi \circ u` is constant on $`P`, so it is a global section $`q` of $`Q`; then $`u` identifies
  $`P` with the torsor of lifts of $`q`.
* At $`H^1(B)`: a $`B`-torsor $`P` becomes trivial as a $`Q`-torsor if and only if it comes from an
  $`A`-torsor. A trivialisation of $`P \times^B Q` is a $`\pi`-equivariant morphism $`u : P \to Q`,
  and the fibre $`u^{-1}(1)` is an $`A`-torsor whose contracted product along $`i` is $`P`.

## Main declarations

* {forward}`CategoryTheory.Sheaf.NonabelianH1.map_eq_one_iff_mem_range_connecting`: exactness at
  $`H^1(A)`.
* {forward}`CategoryTheory.Sheaf.NonabelianH1.map_eq_one_iff_mem_range_map`: exactness at $`H^1(B)`.

## References

* J.-P. Serre, _Galois cohomology_, Chapter I, §5.5, Proposition 38, for the analogous exact
  sequence in the nonabelian cohomology of profinite groups.
* J. Giraud, _Cohomologie non abélienne_, Chapitre III, §3.3, for the exact sequence of an
  extension of sheaves of groups.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B Q : Sheaf J GrpCat.{w}} {i : A ⟶ B} {π : B ⟶ Q}

namespace Torsor

variable {P : Torsor B}

/-- The subpresheaf of a {lean}`B`-torsor {lean}`P` of the sections $`p` with $`u(p) = 1`, for a
$`\pi`-equivariant morphism {lean}`u` from {lean}`P` to {lean}`Q`. -/
private def fibreSubfunctor (u : P.sheaf ⟶ (Torsor.trivial Q).sheaf) :
    Subfunctor P.sheaf.obj where
  obj U := {p | u.hom.app U p = (1 : Q.obj.obj U)}
  map f p hp := Set.mem_preimage.2 <| Set.mem_ofPred.2 <|
    (NatTrans.naturality_apply u.hom f p).trans
      ((congrArg _ (Set.mem_ofPred.1 hp)).trans (map_one (Q.obj.map f).hom))

/-- Membership in the fibre over $`1`. -/
private lemma mem_fibreSubfunctor_iff (u : P.sheaf ⟶ (Torsor.trivial Q).sheaf) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) :
    p ∈ (fibreSubfunctor u).obj U ↔ u.hom.app U p = (1 : Q.obj.obj U) :=
  Iff.rfl

/-- The fibre over $`1` of a morphism to the sheaf {lean}`Q` is a sheaf, because {lean}`Q` is
separated. -/
private lemma isSheaf_fibreSubfunctor (u : P.sheaf ⟶ (Torsor.trivial Q).sheaf) :
    Presheaf.IsSheaf J (fibreSubfunctor u).toFunctor := by
  have hP := (isSheaf_iff_isSheaf_of_type J _).1 P.sheaf.property
  have hQ := (isSheaf_iff_isSheaf_of_type J _).1 (Torsor.trivial Q).sheaf.property
  refine (isSheaf_iff_isSheaf_of_type J _).2 (((fibreSubfunctor u).isSheaf_iff hP).2 ?_)
  intro U p hp
  refine (hQ.isSeparated _ hp).ext fun V f hf ↦ ?_
  exact (NatTrans.naturality_apply u.hom f.op p).symm.trans
    (hf.trans (map_one (Q.obj.map f.op).hom).symm)

variable (hE : IsGroupExtension i π)

/-- The reduction of a {lean}`B`-torsor {lean}`P` to an {lean}`A`-torsor along a
{lean}`π`-equivariant morphism $`u : P \to Q`: the fibre of {lean}`u` over $`1`, on which {lean}`A`
acts through {lean}`i`. -/
private def reduction (u : P.sheaf ⟶ (Torsor.trivial Q).sheaf)
    (hu : ∀ (U : Cᵒᵖ) (b : B.obj.obj U) (p : P.sheaf.obj.obj U),
      u.hom.app U (b • p) = π.hom.app U b • u.hom.app U p) : Torsor A where
  sheaf := ⟨(fibreSubfunctor u).toFunctor, isSheaf_fibreSubfunctor u⟩
  mulAction U :=
    { smul a p := ⟨i.hom.app U a • p.val, by
        rw [mem_fibreSubfunctor_iff, hu, trivial_smul, hE.app_app_eq_one,
          (mem_fibreSubfunctor_iff u p.val).1 p.property, mul_one]⟩
      one_smul p := Subtype.ext ((congrArg (· • p.val) (map_one _)).trans (one_smul _ _))
      mul_smul a a' p := Subtype.ext ((congrArg (· • p.val) (map_mul _ a a')).trans
        (mul_smul _ _ _)) }
  map_smul U V f a p := Subtype.ext ((P.map_smul f _ p.val).trans
    (congrArg (· • P.sheaf.obj.map f p.val) (NatTrans.naturality_apply i.hom f a).symm))
  coversTop X := by
    have := hE.isLocallySurjective
    refine J.transitive (P.coversTop X) _ fun V f ⟨j, ⟨g⟩⟩ ↦ ?_
    -- Over `V` the torsor `P` has a section `p`. Locally `(u p)⁻¹ = π b` for a section `b` of
    -- `B`, and then `b • p` lies in the fibre over `1`.
    let p := P.sheaf.obj.map g.op j.property.some
    let q₀ : Q.obj.obj (op V) := u.hom.app (op V) p
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J π.hom q₀⁻¹)
    rintro W h ⟨b, hb⟩
    refine ⟨⟨W, ⟨⟨b • P.sheaf.obj.map h.op p, ?_⟩⟩⟩, ⟨𝟙 W⟩⟩
    have hnat : @Eq (Q.obj.obj (op W)) (u.hom.app (op W) (P.sheaf.obj.map h.op p))
        (Q.obj.map h.op q₀) :=
      NatTrans.naturality_apply u.hom h.op p
    rw [mem_fibreSubfunctor_iff, hu, trivial_smul, hb, hnat, map_inv, inv_mul_cancel]
  bijective U := by
    refine ⟨fun ⟨a, p⟩ ⟨a', p'⟩ h ↦ ?_, fun ⟨p, p'⟩ ↦ ?_⟩
    · obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
      exact Prod.ext (hE.injective U (P.smul_left_injective p.val (congrArg Subtype.val h₁))) rfl
    · obtain ⟨b, hb⟩ := MulAction.exists_smul_eq (B.obj.obj U) p'.val p.val
      -- `u p = π b * u p'`, and `u p = u p' = 1`, so `π b = 1` and `b` comes from `A`.
      have hπb : π.hom.app U b = 1 := by
        have h := (hu U b p'.val).symm.trans (congrArg (u.hom.app U) hb)
        rw [(mem_fibreSubfunctor_iff u p.val).1 p.property] at h
        exact (mul_one _).symm.trans ((congrArg (π.hom.app U b * ·)
          ((mem_fibreSubfunctor_iff u p'.val).1 p'.property).symm).trans h)
      obtain ⟨a, rfl⟩ := hE.exists_app_eq hπb
      exact ⟨(a, p'), Prod.ext (Subtype.ext hb) rfl⟩

end Torsor

namespace NonabelianH1

variable [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  (hE : IsGroupExtension i π)

/-- Exactness of $`Q(C) \to H^1(A) \to H^1(B)` at $`H^1(A)`: an {lean}`A`-torsor becomes trivial as
a {lean}`B`-torsor if and only if it is isomorphic to the torsor of lifts of a global section of
{lean}`Q`. -/
theorem map_eq_one_iff_mem_range_connecting (x : NonabelianH1 A) :
    map i x = 1 ↔ x ∈ Set.range (connecting hE) := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ map_connecting hE q⟩
  induction x using ind with | h P => ?_
  obtain ⟨u, hu⟩ := map_mk_eq_mk_iff.1 (h.trans one_def)
  exact mk_mem_range_connecting hE u hu

include hE in
/-- Exactness of $`H^1(A) \to H^1(B) \to H^1(Q)` at $`H^1(B)`: a {lean}`B`-torsor becomes trivial as
a {lean}`Q`-torsor if and only if it comes from an {lean}`A`-torsor. -/
theorem map_eq_one_iff_mem_range_map (y : NonabelianH1 B) :
    map π y = 1 ↔ y ∈ Set.range (map i) := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ (map_map i π x).trans
    (map_eq_one_of_forall_app_eq_one (fun U a ↦ hE.app_app_eq_one a) x)⟩
  induction y using ind with | h P => ?_
  obtain ⟨u, hu⟩ := map_mk_eq_mk_iff.1 (h.trans one_def)
  -- The fibre of `u` over `1` is an `A`-torsor, and its inclusion into `P` is `i`-equivariant.
  exact ⟨mk (Torsor.reduction hE u hu), map_mk_eq_mk (ObjectProperty.homMk
    (Subfunctor.ι (Torsor.fibreSubfunctor u))) fun _ _ _ ↦ rfl⟩

end NonabelianH1

end CategoryTheory.Sheaf
