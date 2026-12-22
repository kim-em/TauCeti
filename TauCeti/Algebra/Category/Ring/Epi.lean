/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import TauCeti.Algebra.Algebra.Epi
public import TauCeti.Algebra.Category.Ring.Coequalizer
public import TauCeti.RingTheory.Congruence.Subsemiring

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import scripts.DocRoles

set_option doc.verso true

/-!
# Epimorphisms and regular epimorphisms of commutative semirings

This file identifies the epimorphisms and the regular epimorphisms of {name}`CommSemiRingCat`.

* {forward}`CommSemiRingCat.epi_iff_isEpi`: an algebra map $`R \to S` is an epimorphism of
  commutative semirings exactly when $`S` is epi over $`R` ({name}`Algebra.IsEpi` $`R` $`S`), that
  is, when the codiagonal $`S \otimes_{R} S \to S` is bijective. This generalises Mathlib's
  {name (scope := "Mathlib.Algebra.Category.Ring.Epi")}`CommRingCat.epi_iff_epi` from rings to
  semirings. Equivalently ({forward}`CommSemiRingCat.mono_op_iff_isEpi`), the opposite morphism is a
  monomorphism of affine semiring schemes {lean}`CommSemiRingCatᵒᵖ`.
* {forward}`CommSemiRingCat.epi_of_isLocalization`: localizations are epimorphisms.
* {forward}`CommSemiRingCat.kernelPairCone`, {forward}`CommSemiRingCat.kernelPairConeIsLimit`: the
  kernel pair of a morphism $`f : A \longrightarrow B` is the subsemiring of $`A \times A` given by
  the kernel congruence of $`f` ({name}`RingCon.subsemiring` of {name}`RingCon.ker`), with its two
  projections.
* {forward}`CommSemiRingCat.kernelPairCoforkIsColimit`: a surjective morphism is the coequalizer of
  its kernel pair.
* {forward}`CommSemiRingCat.isRegularEpi_iff_surjective`: the regular epimorphisms are exactly the
  surjective morphisms.

Surjective morphisms are epimorphisms by
{name (full := CategoryTheory.ConcreteCategory.epi_of_surjective)}`ConcreteCategory.epi_of_surjective`,
and epimorphisms are stable under composition and pushout in any category; for algebra maps these
are {name}`Algebra.IsEpi.trans` and {name}`Algebra.IsEpi.baseChange`. Without additive inverses
there are many epimorphisms which are not surjective, such as $`\mathbb{N} \to \mathbb{Z}`,
$`\mathbb{N} \to \mathbb{Q}\ge0` and $`\mathbb{N} \to \mathbb{Z}[1/2]` ({name}`Int.isEpi_nat`,
{name}`NNRat.isEpi_nat`, {name}`Localization.Away.isEpi_nat_two`), and the map
$`\mathbb{N}[x] \to \mathbb{N}[x, y] / (x + y \sim 0)`
({forward}`CommSemiRingCat.epi_ofHom_polynomial_to_quotient_X_add_X`): the image of $`y` under any
semiring map is the additive inverse of the image of $`x`, and additive inverses are unique.
-/

public section

open CategoryTheory Limits

universe u

namespace CommSemiRingCat

section Epi

variable {R S : Type u} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- An algebra map of commutative semirings is an epimorphism of {name}`CommSemiRingCat` exactly
when the algebra is epi. This generalises
{name (scope := "Mathlib.Algebra.Category.Ring.Epi")}`CommRingCat.epi_iff_epi`. -/
theorem epi_iff_isEpi : Epi (ofHom (algebraMap R S)) ↔ Algebra.IsEpi R S := by
  rw [Algebra.isEpi_iff_ringHom_ext]
  refine ⟨fun _ T _ f g h ↦ ?_, fun H ↦ ⟨fun f g e ↦ hom_ext (H _ _ _ congr(Hom.hom $e))⟩⟩
  have : ofHom (algebraMap R S) ≫ ofHom f = ofHom (algebraMap R S) ≫ ofHom (S := T) g := by
    rw [← ofHom_comp, ← ofHom_comp, h]
  exact congrArg Hom.hom ((cancel_epi _).mp this)

/-- An algebra map of commutative semirings is an epimorphism exactly when the corresponding
morphism of affine semiring schemes, its opposite, is a monomorphism. -/
theorem mono_op_iff_isEpi : Mono (ofHom (algebraMap R S)).op ↔ Algebra.IsEpi R S :=
  (op_mono_iff _).trans epi_iff_isEpi

/-- The algebra map of an epi algebra is an epimorphism of commutative semirings. -/
instance epi_ofHom_algebraMap [Algebra.IsEpi R S] : Epi (ofHom (algebraMap R S)) :=
  epi_iff_isEpi.mpr ‹_›

variable (M : Submonoid R) [IsLocalization M S]

include M in
/-- A localization map is an epimorphism of commutative semirings. -/
theorem epi_of_isLocalization : Epi (ofHom (algebraMap R S)) :=
  epi_iff_isEpi.mpr (IsLocalization.isEpi M S)

end Epi

section KernelPair

variable {A B : CommSemiRingCat.{u}} (f : A ⟶ B)

/-- The kernel pair of $`f : A \longrightarrow B` as a pullback cone: the subsemiring
{lean}`(RingCon.ker f.hom).subsemiring` of $`A \times A`, of pairs with the same image under
{lean}`f`, with its two projections. -/
@[expose] def kernelPairCone : PullbackCone f f :=
  PullbackCone.mk (W := of (RingCon.ker f.hom).subsemiring)
    (ofHom ((RingHom.fst A A).comp (RingCon.ker f.hom).subsemiring.subtype))
    (ofHom ((RingHom.snd A A).comp (RingCon.ker f.hom).subsemiring.subtype))
    (by
      ext x
      exact (RingCon.ker_apply f.hom).mp (RingCon.mem_subsemiring.mp x.property))

@[simp]
theorem kernelPairCone_pt : (kernelPairCone f).pt = of (RingCon.ker f.hom).subsemiring :=
  rfl

@[simp]
theorem kernelPairCone_fst : (kernelPairCone f).fst =
    ofHom ((RingHom.fst A A).comp (RingCon.ker f.hom).subsemiring.subtype) :=
  rfl

@[simp]
theorem kernelPairCone_snd : (kernelPairCone f).snd =
    ofHom ((RingHom.snd A A).comp (RingCon.ker f.hom).subsemiring.subtype) :=
  rfl

/-- The subsemiring {lean}`(RingCon.ker f.hom).subsemiring` of $`A \times A` is the kernel pair of
{lean}`f`.
-/
def kernelPairConeIsLimit : IsLimit (kernelPairCone f) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦ ofHom ((s.fst.hom.prod s.snd.hom).codRestrict _ fun x ↦ RingCon.mem_subsemiring.mpr
      ((RingCon.ker_apply f.hom).mpr (ConcreteCategory.congr_hom s.condition x))))
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun s m h₁ h₂ ↦ by
      ext x
      · exact ConcreteCategory.congr_hom h₁ x
      · exact ConcreteCategory.congr_hom h₂ x

/-- The universal map into the kernel pair sends {lean}`x` to the pair {lean}`(s.fst x, s.snd x)`.
-/
theorem kernelPairConeIsLimit_lift_apply (s : PullbackCone f f) (x : s.pt) :
    Subtype.val ((kernelPairConeIsLimit f).lift s x : (RingCon.ker f.hom).subsemiring) =
      (s.fst x, s.snd x) :=
  (rfl)

/-- The two projections from {lean}`(RingCon.ker f.hom).subsemiring` form a kernel pair of
{lean}`f`. -/
theorem isKernelPair_kernelPairCone :
    IsKernelPair f (kernelPairCone f).fst (kernelPairCone f).snd :=
  IsPullback.of_isLimit (kernelPairConeIsLimit f)

variable {f}

/-- Morphisms out of {lean}`A` that coequalize the kernel pair of {lean}`f` identify the pairs
related by the kernel congruence of {lean}`f`. -/
theorem ker_le_ker_of_cofork (s : Cofork (kernelPairCone f).fst (kernelPairCone f).snd) :
    RingCon.ker f.hom ≤ RingCon.ker s.π.hom := fun a b h ↦
  (RingCon.ker_apply _).mpr
    (ConcreteCategory.congr_hom s.condition ⟨(a, b), RingCon.mem_subsemiring.mpr h⟩)

/-- A surjective morphism of commutative semirings is the coequalizer of its kernel pair. The
universal map is induced by {name}`RingCon.lift` through the first isomorphism theorem
{name}`RingCon.quotientKerEquivOfSurjective`. -/
noncomputable def kernelPairCoforkIsColimit (hf : Function.Surjective f) :
    IsColimit (Cofork.ofπ f (kernelPairCone f).condition) :=
  Cofork.IsColimit.mk' _ fun s ↦
    let e := RingCon.quotientKerEquivOfSurjective f.hom hf
    let l : B ⟶ s.pt := ofHom (((RingCon.ker f.hom).lift s.π.hom (ker_le_ker_of_cofork s)).comp
      e.symm.toRingHom)
    have fac : f ≫ l = s.π := by
      ext a
      have : e.symm (f a) = (a : (RingCon.ker f.hom).Quotient) :=
        e.symm_apply_eq.mpr (RingCon.quotientKerEquivOfSurjective_mk f.hom hf a).symm
      simp [l, this]
    let _ : Epi f := ConcreteCategory.epi_of_surjective f hf
    ⟨l, fac, fun hm ↦ (cancel_epi f).mp (hm.trans fac.symm)⟩

/-- The map out of a surjective {lean}`f` given by {name}`kernelPairCoforkIsColimit` sends
{lean}`f a` to {lean}`s.π a`. -/
@[simp]
theorem kernelPairCoforkIsColimit_desc_apply (hf : Function.Surjective f)
    (s : Cofork (kernelPairCone f).fst (kernelPairCone f).snd) (a : A) :
    (kernelPairCoforkIsColimit hf).desc s (f a) = s.π a :=
  ConcreteCategory.congr_hom ((kernelPairCoforkIsColimit hf).fac s WalkingParallelPair.one) a

/-- The morphisms of commutative semirings that are coequalizers of some parallel pair are exactly
the surjective ones. -/
theorem isRegularEpi_iff_surjective : IsRegularEpi f ↔ Function.Surjective f := by
  refine ⟨fun _ ↦ ?_, fun hf ↦ ⟨⟨Cofork.IsColimit.regularEpi (kernelPairCoforkIsColimit hf)⟩⟩⟩
  -- `f` and the congruence quotient are both coequalizers of the same parallel pair, so they
  -- differ by an isomorphism.
  let r := IsRegularEpi.getStruct f
  have h := (coequalizerCoforkIsColimit r.left r.right).comp_coconePointUniqueUpToIso_hom
    r.isColimit WalkingParallelPair.one
  have hs := (ConcreteCategory.bijective_of_isIso ((coequalizerCoforkIsColimit r.left
    r.right).coconePointUniqueUpToIso r.isColimit).hom).surjective.comp
    (coequalizerCofork_π_surjective r.left r.right)
  rw [Cofork.app_one_eq_π, Cofork.app_one_eq_π, Cofork.π_ofπ] at h
  rwa [← ConcreteCategory.coe_comp, h] at hs

end KernelPair

section Examples

/-- The map $`\mathbb{N}[x] \to \mathbb{N}[x, y] / (x + y \sim 0)` sending $`x` to the class of $`x`
is an epimorphism of commutative semirings: a semiring map out of the quotient sends $`y` to the
additive inverse of the image of $`x`, and additive inverses are unique. -/
theorem epi_ofHom_polynomial_to_quotient_X_add_X :
    Epi (ofHom ((ringConGen fun a b : MvPolynomial (Fin 2) ℕ ↦
        a = .X 0 + .X 1 ∧ b = 0).mk'.comp
      (Polynomial.eval₂RingHom (algebraMap ℕ _) (MvPolynomial.X 0)))) := by
  set c := ringConGen fun a b : MvPolynomial (Fin 2) ℕ ↦ a = .X 0 + .X 1 ∧ b = 0
  refine ⟨fun {T} g h e ↦ hom_ext <| (RingHom.cancel_right c.mk'_surjective).mp ?_⟩
  have hx : g (c.mk' (.X 0)) = h (c.mk' (.X 0)) := by
    simpa using ConcreteCategory.congr_hom e Polynomial.X
  have hsum (k : c.Quotient →+* T) : k (c.mk' (.X 1)) + k (c.mk' (.X 0)) = 0 := by
    have h0 : c.mk' (.X 0 + .X 1) = c.mk' 0 := c.eq.mpr (RingConGen.Rel.of _ _ ⟨rfl, rfl⟩)
    rw [← map_add, ← map_add, add_comm, h0, map_zero, map_zero]
  have hy : g (c.mk' (.X 1)) = h (c.mk' (.X 1)) :=
    left_neg_eq_right_neg (hsum g.hom) (by rw [hx, add_comm]; exact hsum h.hom)
  exact MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

end Examples

end CommSemiRingCat
