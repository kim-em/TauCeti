/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.CategoryTheory.Exact.Acyclic
public import TauCeti.CategoryTheory.Exact.Injective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps from acyclic complexes to complexes of injectives

Let $`E` be an exact structure. A map $`\varphi : A \longrightarrow I` from an $`E`-acyclic complex
to a bounded below complex of $`E`-injective objects is null-homotopic. This is the dual of Bühler's
Corollary 12.5 (no maps from right bounded complexes of projectives to acyclic complexes), and the
basic input for computing morphisms into complexes of injectives in the derived category of $`E`.

The null-homotopy $`h^n : A^{n+1} \longrightarrow I^n` is built upwards from the lower bound of
$`I`. Write the differentials of $`A` as $`A^n \twoheadrightarrow Z^{n+1} \rightarrowtail A^{n+1}`.
If $`\varphi^{n+1} - h^n \gg d` vanishes on $`Z^{n+1}`, it descends to
$`Z^{n+2} \longrightarrow I^{n+1}`, whose extension across $`Z^{n+2} \rightarrowtail A^{n+2}` into
the injective $`I^{n+1}` is $`h^{n+1}`; the next difference $`\varphi^{n+2} - h^{n+1} \gg d` again
vanishes on $`Z^{n+2}`, since $`A^{n+1} \twoheadrightarrow Z^{n+2}` is an epimorphism.

## Main definitions

* {forward}`TauCeti.ExactStructure.AcyclicData.homotopyStep`: one step of a null-homotopy from an
  acyclic complex into an injective term, with
  {forward (full := TauCeti.ExactStructure.AcyclicData.d_comp_homotopyStep)}`d_comp_homotopyStep`
  and
  {forward (full := TauCeti.ExactStructure.AcyclicData.i_comp_sub_homotopyStep_comp_d)}`i_comp_sub_homotopyStep_comp_d`.
  It is shared with the comparison theorem for complete resolutions.
* {forward}`TauCeti.ExactStructure.AcyclicData.homotopyZero`: the null-homotopy, for $`I` strictly
  bounded below at $`0`.

## Main results

* {forward}`TauCeti.ExactStructure.isInjective_mappingCone_X`: the mapping cone of a map between
  complexes of injectives is a complex of injectives.
* {forward}`TauCeti.ExactStructure.AcyclicData.quotient_map_eq_zero`: a map from an acyclic complex
  to a bounded below complex of injectives vanishes in the homotopy category.

## References

* Theo Bühler, _Exact categories_, Expositiones Mathematicae *28* (2010), 1--69,
  {url}`https://arxiv.org/abs/0811.1480`, Corollary 12.5, of which this is the dual.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

variable (E) in
/-- The terms of the mapping cone of a map between complexes of injectives are injective. -/
theorem isInjective_mappingCone_X {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hK : ∀ n, E.isInjective (K.X n)) (hL : ∀ n, E.isInjective (L.X n)) (n : ℤ) :
    E.isInjective ((CochainComplex.mappingCone f).X n) :=
  E.isInjective.prop_of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl).symm
    (isInjective_biprod (hK _) (hL _))

namespace AcyclicData

variable {A I : CochainComplex C ℤ} (hA : E.AcyclicData A)

variable (φ : A ⟶ I)

/-- The cancellation behind each step: if $`d \gg h' \gg d = \varphi \gg d` in degree {lean}`m`,
then $`\varphi^{m+1} - h' \gg d` vanishes on $`Z^{m+1}`, since $`A^m \twoheadrightarrow Z^{m+1}` is
an epimorphism. -/
private theorem i_comp_sub_eq_zero_of (m : ℤ) (h' : A.X (m + 1) ⟶ I.X m)
    (H : A.d m (m + 1) ≫ h' ≫ I.d m (m + 1) = φ.f m ≫ I.d m (m + 1)) :
    hA.i (m + 1) ≫ (φ.f (m + 1) - h' ≫ I.d m (m + 1)) = 0 := by
  rw [← cancel_epi (hA.p m), comp_zero, ← Category.assoc, hA.fac, Preadditive.comp_sub,
    ← φ.comm, H, sub_self]

section homotopyStep

variable {n : ℤ} (hI : E.isInjective (I.X (n + 1))) (h : A.X (n + 1) ⟶ I.X n)
  (hh : hA.i (n + 1) ≫ (φ.f (n + 1) - h ≫ I.d n (n + 1)) = 0)

/-- *One step of a null-homotopy into an injective object.* Let $`h : A^{n+1} \longrightarrow I^n`
be a component such that the correction $`\varphi^{n+1} - h \gg d` vanishes on the cycles
$`Z^{n+1} \rightarrowtail A^{n+1}`. The correction then descends along
$`A^{n+1} \twoheadrightarrow Z^{n+2}`, and its extension across $`Z^{n+2} \rightarrowtail A^{n+2}`
into the injective $`I^{n+1}` is the next component $`A^{n+2} \longrightarrow I^{n+1}`. Iterating
this step builds null-homotopies of maps from acyclic complexes into complexes of injectives. -/
noncomputable def homotopyStep : A.X (n + 1 + 1) ⟶ I.X (n + 1) :=
  hI.factorThru (E.isInflation_f (hA.conflation (n + 1 + 1))) (hA.descZ (n + 1) _ hh)

/-- The homotopy identity of a step: $`d \gg h^{n+1} + h^n \gg d = \varphi^{n+1}`. -/
@[reassoc]
theorem d_comp_homotopyStep :
    A.d (n + 1) (n + 1 + 1) ≫ hA.homotopyStep φ hI h hh = φ.f (n + 1) - h ≫ I.d n (n + 1) := by
  rw [← hA.fac, Category.assoc]
  simp [homotopyStep]

/-- The next correction $`\varphi^{n+2} - h^{n+1} \gg d` again vanishes on the cycles, so the step
can be repeated. -/
theorem i_comp_sub_homotopyStep_comp_d :
    hA.i (n + 1 + 1) ≫
      (φ.f (n + 1 + 1) - hA.homotopyStep φ hI h hh ≫ I.d (n + 1) (n + 1 + 1)) = 0 :=
  i_comp_sub_eq_zero_of hA φ (n + 1) _ (by
    rw [reassoc_of% (hA.d_comp_homotopyStep φ hI h hh), Preadditive.sub_comp, Category.assoc,
      HomologicalComplex.d_comp_d, comp_zero, sub_zero])

end homotopyStep

variable (hI : ∀ n, E.isInjective (I.X n))

variable [I.IsStrictlyGE 0]

/-- The start of the recursion: the correction $`\varphi^0 - 0 \gg d` vanishes on $`Z^0`, since
$`I^{-1} = 0`. -/
private theorem i_comp_sub_eq_zero_zero :
    hA.i (Int.negSucc 0 + 1) ≫ (φ.f (Int.negSucc 0 + 1) - 0 ≫ I.d (Int.negSucc 0) 0) = 0 :=
  i_comp_sub_eq_zero_of hA φ (Int.negSucc 0) 0 (by
    rw [(I.isZero_of_isStrictlyGE 0 (Int.negSucc 0) (by decide)).eq_of_tgt (φ.f _) 0]
    simp)

include hI in
/-- The components $`A^{k+1} \longrightarrow I^k` of the null-homotopy in nonnegative degrees, by
repeated {name}`homotopyStep`s from the zero component $`A^0 \longrightarrow I^{-1}`. -/
private noncomputable def homPos : ∀ k : ℕ,
    { h : A.X ((k : ℤ) + 1) ⟶ I.X k //
      hA.i ((k : ℤ) + 1) ≫ (φ.f ((k : ℤ) + 1) - h ≫ I.d k (k + 1)) = 0 }
  | 0 => ⟨hA.homotopyStep φ (hI _) 0 (i_comp_sub_eq_zero_zero hA φ),
      hA.i_comp_sub_homotopyStep_comp_d φ (hI _) 0 (i_comp_sub_eq_zero_zero hA φ)⟩
  | k + 1 => ⟨hA.homotopyStep φ (hI _) (homPos k).val (homPos k).property,
      hA.i_comp_sub_homotopyStep_comp_d φ (hI _) (homPos k).val (homPos k).property⟩

/-- The components $`A^{n+1} \longrightarrow I^n` of the null-homotopy: zero in negative degrees,
where {lean}`I` is zero. -/
private noncomputable def homotopyHom : ∀ n : ℤ, A.X (n + 1) ⟶ I.X n
  | Int.ofNat k => (homPos hA φ hI k).val
  | Int.negSucc _ => 0

private theorem comm_ofNat (k : ℕ) :
    φ.f (Int.ofNat k + 1) = A.d (Int.ofNat k + 1) (Int.ofNat k + 1 + 1) ≫
      homotopyHom hA φ hI (Int.ofNat k + 1) +
        homotopyHom hA φ hI (Int.ofNat k) ≫ I.d (Int.ofNat k) (Int.ofNat k + 1) := by
  rw [← sub_eq_iff_eq_add]
  exact (hA.d_comp_homotopyStep φ (hI _) _ (homPos hA φ hI k).property).symm

private theorem comm_negSucc_zero :
    φ.f (Int.negSucc 0 + 1) = A.d (Int.negSucc 0 + 1) (Int.negSucc 0 + 1 + 1) ≫
      homotopyHom hA φ hI (Int.negSucc 0 + 1) +
        homotopyHom hA φ hI (Int.negSucc 0) ≫ I.d (Int.negSucc 0) (Int.negSucc 0 + 1) := by
  rw [← sub_eq_iff_eq_add]
  exact (hA.d_comp_homotopyStep φ (hI _) _ (i_comp_sub_eq_zero_zero hA φ)).symm

private theorem comm_negSucc_succ (k : ℕ) :
    φ.f (Int.negSucc (k + 1) + 1) =
      A.d (Int.negSucc (k + 1) + 1) (Int.negSucc (k + 1) + 1 + 1) ≫
        homotopyHom hA φ hI (Int.negSucc (k + 1) + 1) +
          homotopyHom hA φ hI (Int.negSucc (k + 1)) ≫
            I.d (Int.negSucc (k + 1)) (Int.negSucc (k + 1) + 1) :=
  (I.isZero_of_isStrictlyGE 0 _ (by omega)).eq_of_tgt _ _

/-- *Maps from acyclic complexes to complexes of injectives are null-homotopic*: a map from an
{lean}`E`-acyclic complex to a complex of {lean}`E`-injective objects that vanishes in negative
degrees. -/
noncomputable def homotopyZero : Homotopy φ 0 :=
  Homotopy.mkCochainComplexInt φ (homotopyHom hA φ hI) fun n => by
    match n with
    | Int.ofNat k => exact comm_ofNat hA φ hI k
    | Int.negSucc 0 => exact comm_negSucc_zero hA φ hI
    | Int.negSucc (k + 1) => exact comm_negSucc_succ hA φ hI k

omit [I.IsStrictlyGE 0]

include hA hI in
/-- *Maps from acyclic complexes to bounded below complexes of injectives vanish in the homotopy
category*: the dual of Bühler's Corollary 12.5. The bound is moved to $`0` by shifting. -/
theorem quotient_map_eq_zero (n : ℤ) [I.IsStrictlyGE n] :
    (HomotopyCategory.quotient C (.up ℤ)).map φ = 0 := by
  have : (I⟦n⟧).IsStrictlyGE 0 := I.isStrictlyGE_shift n n 0 (by simp)
  have h := HomotopyCategory.eq_of_homotopy _ _
    ((hA.shift n).homotopyZero (φ⟦n⟧') fun k ↦ hI (k + n))
  rw [Functor.map_zero] at h
  apply (shiftFunctor (HomotopyCategory C (.up ℤ)) n).map_injective
  rw [Functor.map_zero, ← cancel_epi (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso n).hom.app
    A), ← Functor.commShiftIso_hom_naturality, h, zero_comp, comp_zero]

end AcyclicData

end TauCeti.ExactStructure
