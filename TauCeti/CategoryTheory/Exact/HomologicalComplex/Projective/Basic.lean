/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.CategoryTheory.Exact.Acyclic
public import TauCeti.CategoryTheory.Exact.Projective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps from complexes of projectives to acyclic complexes

Let $`E` be an exact structure. A map $`\varphi : P \longrightarrow A` from a bounded above complex
of $`E`-projective objects to an $`E`-acyclic complex is null-homotopic (Bühler, Corollary 12.5).
This is the dual of
{name (scope := "TauCeti.CategoryTheory.Exact.HomologicalComplex.Injective.Basic")}`TauCeti.ExactStructure.AcyclicData.homotopyZero`.
So bounded above complexes of projectives are left orthogonal to the acyclic complexes in the
homotopy category, which is how maps out of them are computed in the derived category. The terms of
the mapping cone of a map between complexes of projectives are again projective
({forward (full := TauCeti.ExactStructure.isProjective_mappingCone_X)}`isProjective_mappingCone_X`),
so these complexes are closed under cones. For the singularity category, these two facts show that
the bounded complexes of projectives form a triangulated subcategory of the derived category, the
one that is quotiented out.

The null-homotopy $`h^n : P^{n+1} \longrightarrow A^n` is built downwards from the upper bound of
$`P`. Write the differentials of $`A` as $`A^n \twoheadrightarrow Z^{n+1} \rightarrowtail A^{n+1}`.
If $`\varphi^{n+1} - d \gg h^{n+1}` vanishes after $`A^{n+1} \twoheadrightarrow Z^{n+2}`, it lands
in $`Z^{n+1} \rightarrowtail A^{n+1}`, and its lift along $`A^n \twoheadrightarrow Z^{n+1}`, out of
the projective $`P^{n+1}`, is $`h^n`; the next correction $`\varphi^n - d \gg h^n` again vanishes
after $`A^n \twoheadrightarrow Z^{n+1}`, since $`Z^{n+1} \rightarrowtail A^{n+1}` is a monomorphism.

## Main definitions

* {forward}`TauCeti.ExactStructure.AcyclicData.homotopyStepDown`: one step of a null-homotopy out of
  a projective term, with
  {forward (full := TauCeti.ExactStructure.AcyclicData.homotopyStepDown_comp_d)}`homotopyStepDown_comp_d`
  and
  {forward (full := TauCeti.ExactStructure.AcyclicData.sub_d_comp_homotopyStepDown_comp_p)}`sub_d_comp_homotopyStepDown_comp_p`.
* {forward}`TauCeti.ExactStructure.AcyclicData.homotopyZeroOfProjective`: the null-homotopy, for
  $`P` strictly bounded above at $`0`.

## Main results

* {forward}`TauCeti.ExactStructure.isProjective_mappingCone_X`: the degree $`n` term of a mapping
  cone is projective when the source in degree $`n + 1` and the target in degree $`n` are.
* {forward}`TauCeti.ExactStructure.AcyclicData.quotient_map_eq_zero_of_projective`: a map from a
  bounded above complex of projectives to an acyclic complex vanishes in the homotopy category.

## References

* Theo Bühler, _Exact categories_, Expositiones Mathematicae *28* (2010), 1--69,
  {url}`https://arxiv.org/abs/0811.1480`, Corollary 12.5.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-- The degree {lean}`n` term of the mapping cone of $`f : K \longrightarrow L` is projective when
$`K^{n+1}` and $`L^n` are. -/
theorem isProjective_mappingCone_X {K L : CochainComplex C ℤ} (f : K ⟶ L) {n : ℤ}
    (hK : E.isProjective (K.X (n + 1))) (hL : E.isProjective (L.X n)) :
    E.isProjective ((CochainComplex.mappingCone f).X n) :=
  E.isProjective.prop_of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl).symm
    (isProjective_biprod hK hL)

namespace AcyclicData

variable {P A : CochainComplex C ℤ} (hA : E.AcyclicData A) (φ : P ⟶ A)

section homotopyStepDown

variable {n : ℤ} (hP : E.isProjective (P.X (n + 1))) (h : P.X (n + 1 + 1) ⟶ A.X (n + 1))
  (hh : (φ.f (n + 1) - P.d (n + 1) (n + 1 + 1) ≫ h) ≫ hA.p (n + 1) = 0)

/-- *One step of a null-homotopy out of a projective object.* Let
$`h : P^{n+2} \longrightarrow A^{n+1}` be a component such that the correction
$`\varphi^{n+1} - d \gg h` vanishes after $`A^{n+1} \twoheadrightarrow Z^{n+2}`. The correction then
lands in the cycles $`Z^{n+1} \rightarrowtail A^{n+1}`, and its lift along
$`A^n \twoheadrightarrow Z^{n+1}`, out of the projective $`P^{n+1}`, is the next component
$`P^{n+1} \longrightarrow A^n`. -/
noncomputable def homotopyStepDown : P.X (n + 1) ⟶ A.X n :=
  hP.factorThru (E.isDeflation_g (hA.conflation n)) (hA.liftZ (n + 1) _ hh)

/-- The homotopy identity of a step: $`d \gg h^{n+1} + h^n \gg d = \varphi^{n+1}`. -/
@[reassoc]
theorem homotopyStepDown_comp_d :
    hA.homotopyStepDown φ hP h hh ≫ A.d n (n + 1) = φ.f (n + 1) - P.d (n + 1) (n + 1 + 1) ≫ h := by
  rw [← hA.fac, ← Category.assoc, homotopyStepDown, hP.factorThru_comp, liftZ_i]

/-- The next correction $`\varphi^n - d \gg h^n` again vanishes after
$`A^n \twoheadrightarrow Z^{n+1}`, so the step can be repeated. -/
theorem sub_d_comp_homotopyStepDown_comp_p :
    (φ.f n - P.d n (n + 1) ≫ hA.homotopyStepDown φ hP h hh) ≫ hA.p n = 0 := by
  rw [← cancel_mono (hA.i (n + 1)), Category.assoc, hA.fac]
  simp [φ.comm, homotopyStepDown_comp_d]

end homotopyStepDown

variable (hP : ∀ n, E.isProjective (P.X n))

variable [P.IsStrictlyLE 0]

/-- The start of the recursion: the correction $`\varphi^0 - d \gg 0` vanishes after
$`A^0 \twoheadrightarrow Z^1`, since $`P^1 = 0`. -/
private theorem sub_comp_p_eq_zero_zero :
    (φ.f (Int.negSucc 0 + 1) - P.d (Int.negSucc 0 + 1) (Int.negSucc 0 + 1 + 1) ≫ 0) ≫
      hA.p (Int.negSucc 0 + 1) = 0 := by
  have hd : P.d 0 1 = 0 := (P.isZero_of_isStrictlyLE 0 1 (by decide)).eq_of_tgt _ _
  rw [← cancel_mono (hA.i (Int.negSucc 0 + 1 + 1)), Category.assoc, hA.fac]
  simp [φ.comm, hd]

include hP in
/-- The components $`P^{n+1} \longrightarrow A^n` of the null-homotopy in negative degrees $`n`, by
repeated {name}`homotopyStepDown`s from the zero component $`P^1 \longrightarrow A^0`. -/
private noncomputable def homNeg : ∀ k : ℕ,
    { h : P.X (Int.negSucc k + 1) ⟶ A.X (Int.negSucc k) //
      (φ.f (Int.negSucc k) - P.d (Int.negSucc k) (Int.negSucc k + 1) ≫ h) ≫
        hA.p (Int.negSucc k) = 0 }
  | 0 => ⟨hA.homotopyStepDown (n := Int.negSucc 0) φ (hP _) 0 (sub_comp_p_eq_zero_zero hA φ),
      hA.sub_d_comp_homotopyStepDown_comp_p (n := Int.negSucc 0) φ (hP _) 0
        (sub_comp_p_eq_zero_zero hA φ)⟩
  | k + 1 => ⟨hA.homotopyStepDown (n := Int.negSucc (k + 1)) φ (hP _) (homNeg k).val
      (homNeg k).property,
      hA.sub_d_comp_homotopyStepDown_comp_p (n := Int.negSucc (k + 1)) φ (hP _) (homNeg k).val
        (homNeg k).property⟩

/-- The components $`P^{n+1} \longrightarrow A^n` of the null-homotopy: zero in nonnegative degrees,
where $`P^{n+1} = 0`. -/
private noncomputable def homotopyHom : ∀ n : ℤ, P.X (n + 1) ⟶ A.X n
  | Int.ofNat _ => 0
  | Int.negSucc k => (homNeg hA φ hP k).val

private theorem comm_ofNat (k : ℕ) :
    φ.f (Int.ofNat k + 1) = P.d (Int.ofNat k + 1) (Int.ofNat k + 1 + 1) ≫
      homotopyHom hA φ hP (Int.ofNat k + 1) +
        homotopyHom hA φ hP (Int.ofNat k) ≫ A.d (Int.ofNat k) (Int.ofNat k + 1) :=
  (P.isZero_of_isStrictlyLE 0 _ (by lia)).eq_of_src _ _

private theorem comm_negSucc_zero :
    φ.f (Int.negSucc 0 + 1) = P.d (Int.negSucc 0 + 1) (Int.negSucc 0 + 1 + 1) ≫
      homotopyHom hA φ hP (Int.negSucc 0 + 1) +
        homotopyHom hA φ hP (Int.negSucc 0) ≫ A.d (Int.negSucc 0) (Int.negSucc 0 + 1) := by
  rw [← sub_eq_iff_eq_add']
  exact (hA.homotopyStepDown_comp_d (n := Int.negSucc 0) φ (hP _) 0
    (sub_comp_p_eq_zero_zero hA φ)).symm

private theorem comm_negSucc_succ (k : ℕ) :
    φ.f (Int.negSucc (k + 1) + 1) =
      P.d (Int.negSucc (k + 1) + 1) (Int.negSucc (k + 1) + 1 + 1) ≫
        homotopyHom hA φ hP (Int.negSucc (k + 1) + 1) +
          homotopyHom hA φ hP (Int.negSucc (k + 1)) ≫
            A.d (Int.negSucc (k + 1)) (Int.negSucc (k + 1) + 1) := by
  rw [← sub_eq_iff_eq_add']
  exact (hA.homotopyStepDown_comp_d (n := Int.negSucc (k + 1)) φ (hP _) _
    (homNeg hA φ hP k).property).symm

/-- *Maps from complexes of projectives to acyclic complexes are null-homotopic*: a map from a
complex of {lean}`E`-projective objects vanishing in positive degrees to an {lean}`E`-acyclic
complex. -/
noncomputable def homotopyZeroOfProjective : Homotopy φ 0 :=
  Homotopy.mkCochainComplexInt φ (homotopyHom hA φ hP) fun n => by
    match n with
    | Int.ofNat k => exact comm_ofNat hA φ hP k
    | Int.negSucc 0 => exact comm_negSucc_zero hA φ hP
    | Int.negSucc (k + 1) => exact comm_negSucc_succ hA φ hP k

omit [P.IsStrictlyLE 0]

include hA hP in
/-- *Maps from bounded above complexes of projectives to acyclic complexes vanish in the
homotopy category* (Bühler, Corollary 12.5). -/
theorem quotient_map_eq_zero_of_projective (n : ℤ) [P.IsStrictlyLE n] :
    (HomotopyCategory.quotient C (.up ℤ)).map φ = 0 := by
  have : (P⟦n⟧).IsStrictlyLE 0 := P.isStrictlyLE_shift n n 0 (by simp)
  have h := HomotopyCategory.eq_of_homotopy _ _
    ((hA.shift n).homotopyZeroOfProjective (φ⟦n⟧') fun k ↦ hP (k + n))
  rw [Functor.map_zero] at h
  apply (shiftFunctor (HomotopyCategory C (.up ℤ)) n).map_injective
  rw [Functor.map_zero, ← cancel_epi (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso n).hom.app
    P), ← Functor.commShiftIso_hom_naturality, h, zero_comp, comp_zero]

end AcyclicData

end TauCeti.ExactStructure
