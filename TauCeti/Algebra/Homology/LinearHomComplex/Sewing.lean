/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.Algebra.Homology.LinearHomComplex.ExactPairing
public import TauCeti.Algebra.Homology.LinearHomComplex.Functional
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.CategoryTheory.Monoidal.Rigid.Sewing
import scripts.DocRoles

set_option doc.verso true

/-!
# Right evaluation, the identity functional and sewing of functionals

Let $`A` and $`B` be cochain complexes of modules over a commutative ring $`R`, with dual complexes
$`A\lor = \operatorname{Hom}(A, R[0])` and $`B\lor`. An operation from $`A` to $`B` is recorded as a
functional on the input-first external kernel $`A \otimes B\lor`, and a chain map
$`F : A \otimes B\lor \longrightarrow R[0]` is read as a chain map $`A \longrightarrow B`
({name}`TauCeti.linearHomComplexTensorDualHomEquiv`), with the sign
$`\varphi (T a) = (-1)^p F (a \otimes \varphi)` for $`a` in $`A^p`. This file identifies the
functionals of chain maps and the composition of operators in terms of the symmetric monoidal
structure of complexes.

*Right evaluation.* The evaluation $`A\lor \otimes A \longrightarrow R[0]`,
$`\varphi \otimes a \mapsto \varphi(a)` ({name}`TauCeti.linearHomComplexEvaluation`), has no sign.
The *right evaluation* $`A \otimes A\lor \longrightarrow R[0]`
({forward}`TauCeti.linearHomComplexRightEvaluation`) is the Koszul interchange of the two factors
followed by the evaluation. On $`a \otimes \varphi` with $`a` in $`A^p` it is $`(-1)^p \varphi(a)`
({forward}`TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply`): the Koszul sign of
interchanging degrees $`p` and $`-p` is $`(-1)^{p (-p)} = (-1)^p`. So on a line spanned by $`e` in
degree $`p`, with dual basis $`e^*`, the right evaluation has coefficient $`(-1)^p` on
$`e \otimes e^*`, while the evaluation has coefficient $`1` on $`e^* \otimes e`; the two differ
exactly in odd degree. The chain-compatible bidual map $`j : A \longrightarrow A\lor\lor`
({name}`CochainComplex.bidualHom`) carries the same sign $`(-1)^p` in degree $`p`, so the right
evaluation of $`A` is $`j` followed by the evaluation
$`A\lor\lor \otimes A\lor \longrightarrow R[0]` of the dual
({forward}`TauCeti.bidualHom_whiskerRight_comp_linearHomComplexEvaluation`).

*The functional of an operator.* The functional of a chain map $`T : A \longrightarrow B` is the
right evaluation of $`B` after $`T` on the first factor
({forward}`TauCeti.linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp`). In
particular the *identity functional*, the functional on $`A \otimes A\lor` whose operator is the
identity of $`A`, is the right evaluation
({forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexRightEvaluation`), with
coefficient $`(-1)^{|a|}` on $`a \otimes a^*`, and not the evaluation.

*Sewing.* When $`B` has a coevaluation $`R[0] \longrightarrow B \otimes B\lor`
({name}`TauCeti.linearHomComplexCoevaluation`), for instance when $`B` is a finite complex of
finitely generated projective modules, the right evaluation is the evaluation of the exact pairing
$`(B\lor, B)` obtained from $`(B, B\lor)` by the braiding
({name}`CategoryTheory.BraidedCategory.exactPairing_swap`,
{forward}`TauCeti.exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation`). Its
coevaluation $`R[0] \longrightarrow B\lor \otimes B` is the coevaluation of $`B` followed by the
interchange
({forward}`TauCeti.exactPairing_swap_coevaluation_eq_linearHomComplexCoevaluation_comp`), so on a
line spanned by $`e` in degree $`p` it is $`1 \mapsto (-1)^p e^* \otimes e`, with the dual factor
first ({forward}`TauCeti.linearHomComplexCoevaluation_comp_braiding_inv_f_zero_apply`). The *sewing*
of functionals $`F` on $`A \otimes B\lor` and $`G` on $`B \otimes C\lor`
({forward}`TauCeti.linearHomComplexSewing`) inserts this coevaluation between $`A` and $`C\lor`,

$`A \otimes C\lor \longrightarrow A \otimes (B\lor \otimes B) \otimes C\lor \cong (A \otimes B\lor) \otimes (B \otimes C\lor) \longrightarrow R[0]`.

This is the sewing {name}`TauCeti.ExactPairing.sewing` along the braided pairing $`(B\lor, B)`, so
it is associative with the right evaluations as units, by the snake identities and the interchange
law alone. Sewing the functional of a chain map $`T : A \longrightarrow B` with $`G` is $`T`
followed by $`G`
({forward}`TauCeti.linearHomComplexSewing_whiskerRight_comp_linearHomComplexRightEvaluation`), so
the operator of a sewing is the composite of the operators of $`F` and $`G`
({forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewing`). This is how counts
of moduli spaces are composed when broken configurations are glued along an intermediate end: the
functional of the composite operation is the sewing of the functionals of its pieces.

*Sewing into an input.* An operation with two inputs $`X` and $`W` and output $`B`, such as the
pair-of-pants product, is recorded as a functional $`F` on the external kernel
$`(X \otimes W) \otimes B\lor`, and read as a chain map $`X \otimes W \longrightarrow B` by the same
identification. Sewing at its output is the sewing above with $`A = X \otimes W`. Sewing a
functional $`G` on $`A \otimes X\lor` into its first input
({forward}`TauCeti.linearHomComplexSewingFst`) inserts the coevaluation
$`R[0] \longrightarrow X\lor \otimes X` between $`A` and $`W \otimes B\lor`; sewing into the second
input of a functional on $`(W \otimes X) \otimes B\lor`
({forward}`TauCeti.linearHomComplexSewingSnd`) inserts it after $`A`, in the place of the second
input. These are {name}`TauCeti.ExactPairing.sewingFst` and {name}`TauCeti.ExactPairing.sewingSnd`
along the braided pairing $`(X\lor, X)`. The operator of the sewing is the operator of $`G` on that
input followed by the operator of $`F`
({forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingFst`,
{forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingSnd`): gluing a Floer
cylinder or the output of a second product into an input of a pair of pants composes the operators.
The identity functional is a unit for both, and sewing at different ends commutes
({forward}`TauCeti.linearHomComplexSewingFst_linearHomComplexSewing`,
{forward}`TauCeti.linearHomComplexSewingSnd_linearHomComplexSewing`,
{forward}`TauCeti.linearHomComplexSewingFst_linearHomComplexSewingSnd`). Sewing a sewn functional
into an input is sewing its pieces into that input in turn
({forward}`TauCeti.linearHomComplexSewingFst_linearHomComplexSewing_left`,
{forward}`TauCeti.linearHomComplexSewingSnd_linearHomComplexSewing_left`).

## Main definitions

* {forward}`TauCeti.linearHomComplexRightEvaluation`: the right evaluation
  $`A \otimes A\lor \longrightarrow R[0]`.
* {forward}`TauCeti.linearHomComplexSewing`: the sewing of functionals on $`A \otimes B\lor` and
  $`B \otimes C\lor` into a functional on $`A \otimes C\lor`.
* {forward}`TauCeti.linearHomComplexSewingFst` and {forward}`TauCeti.linearHomComplexSewingSnd`: the
  sewing of a functional on $`A \otimes X\lor` into the first or second input of a functional on
  $`(X \otimes W) \otimes B\lor` or $`(W \otimes X) \otimes B\lor`.

## Main results

* {forward}`TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply`: the value
  $`(-1)^p \varphi(a)` of the right evaluation.
* {forward}`TauCeti.bidualHom_whiskerRight_comp_linearHomComplexEvaluation`: the bidual map followed
  by the evaluation of the dual is the right evaluation.
* {forward}`TauCeti.linearHomComplexCoevaluation_comp_braiding_inv_f_zero_apply`: the value
  $`\sum (-1)^p e^* \otimes e` of the coevaluation of the braided pairing $`(B\lor, B)` on bases.
* {forward}`TauCeti.linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp`: the
  functional of a chain map.
* {forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexRightEvaluation`: the
  identity functional is the right evaluation.
* {forward}`TauCeti.linearHomComplexSewing_whiskerRight_comp_linearHomComplexRightEvaluation`:
  sewing the functional of a chain map composes with it.
* {forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewing`: the operator of a
  sewing is the composite of the operators.
* {forward}`TauCeti.linearHomComplexSewing_assoc`,
  {forward}`TauCeti.linearHomComplexSewing_linearHomComplexRightEvaluation_left` and
  {forward}`TauCeti.linearHomComplexSewing_linearHomComplexRightEvaluation_right`: sewing is
  associative, with the right evaluations as units.
* {forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingFst` and
  {forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingSnd`: the operator of a
  sewing into an input is the operator of the sewn functional on that input followed by the operator
  of the functional sewn into.
* {forward}`TauCeti.linearHomComplexSewingFst_linearHomComplexSewing`,
  {forward}`TauCeti.linearHomComplexSewingSnd_linearHomComplexSewing` and
  {forward}`TauCeti.linearHomComplexSewingFst_linearHomComplexSewingSnd`: sewing at different ends
  commutes.
* {forward}`TauCeti.linearHomComplexSewingFst_linearHomComplexSewing_left` and
  {forward}`TauCeti.linearHomComplexSewingSnd_linearHomComplexSewing_left`: sewing a sewn functional
  into an input is sewing its pieces into that input in turn.

## References

* C. A. Weibel, _An introduction to homological algebra_, Section 2.7, on the Hom and tensor
  complexes and their sign conventions.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, _Tensor categories_, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, on exact pairings and the snake identities.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti

universe v

variable {R : Type v} [CommRing R]

section RightEvaluation

variable (R) in
/-- The *right evaluation* $`A \otimes A\lor \longrightarrow R[0]` of a cochain complex of
{lean}`R`-modules and its dual complex: the Koszul interchange of the two factors followed by the
evaluation $`A\lor \otimes A \longrightarrow R[0]`. It sends $`a \otimes \varphi` to
$`(-1)^p \varphi(a)` for $`a` in $`A^p`
({forward}`TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply`). -/
noncomputable def linearHomComplexRightEvaluation (A : CochainComplex (ModuleCat.{v} R) ℤ) :
    A ⊗ linearDual R A ⟶ 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ) :=
  (β_ A (linearDual R A)).hom ≫ linearHomComplexEvaluation R A

/-- The right evaluation is the interchange of the factors followed by the evaluation. -/
lemma linearHomComplexRightEvaluation_def (A : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplexRightEvaluation R A =
      (β_ A (linearDual R A)).hom ≫ linearHomComplexEvaluation R A :=
  (rfl)

/-- *The value of the right evaluation.* On $`a \otimes \varphi`, for {lean}`a` in $`A^p` and a form
{lean}`φ` on $`A^p`, of degree $`-p`, the right evaluation is $`(-1)^p \varphi(a)`: the evaluation
has no sign, and the Koszul sign of interchanging the factors is $`(-1)^{p (-p)} = (-1)^p`. -/
@[simp]
theorem singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply
    (A : CochainComplex (ModuleCat.{v} R) ℤ) {p : ℤ} (a : A.X p) (φ : (linearDual R A).X (-p)) :
    (dsimp% only [linearHomComplex_X]
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        (((linearHomComplexRightEvaluation R A).f 0).hom
          ((HomologicalComplex.ιTensorObj A (linearDual R A) p (-p) 0
            (add_neg_cancel p)).hom (a ⊗ₜ φ)))) =
      p.negOnePow • linearDualXEquiv A (add_neg_cancel p) φ a := by
  rw [linearHomComplexRightEvaluation_def, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, braiding_eq_tensorBraiding,
    HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul, Units.smul_def, map_zsmul, map_zsmul,
    singleObjXSelf_hom_linearHomComplexEvaluation_f_apply]
  -- The Koszul sign `σ p (-p) = (-1)^(p (-p))` simplifies to `(-1)^p`.
  simp [Units.smul_def]

/-- The value of the right evaluation on $`a \otimes \varphi`, for {lean}`a` of degree {lean}`p` and
{lean}`φ` of degree {lean}`q` with $`p + q = 0`: the form of
{name}`TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply` for an arbitrary
splitting of the degree $`0`. -/
lemma singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply_of_add_eq_zero
    (A : CochainComplex (ModuleCat.{v} R) ℤ) {p q : ℤ} (h : p + q = 0)
    (a : A.X p) (φ : (linearDual R A).X q) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        (((linearHomComplexRightEvaluation R A).f 0).hom
          ((HomologicalComplex.ιTensorObj A (linearDual R A) p q 0 h).hom (a ⊗ₜ φ))) =
      p.negOnePow • linearDualXEquiv A h φ a := by
  obtain rfl : q = -p := by omega
  exact singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply A a φ

/-- *The bidual map identifies the evaluation of the dual with the right evaluation.* The
chain-compatible bidual map $`j : K \longrightarrow K\lor\lor` followed by the evaluation
$`K\lor\lor \otimes K\lor \longrightarrow R[0]` is the right evaluation
$`K \otimes K\lor \longrightarrow R[0]`: on $`x \otimes \varphi` with $`x` of degree $`p`, both are
$`(-1)^p \varphi(x)`. -/
@[reassoc]
theorem bidualHom_whiskerRight_comp_linearHomComplexEvaluation
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    bidualHom K ▷ linearDual R K ≫ linearHomComplexEvaluation R (linearDual R K) =
      linearHomComplexRightEvaluation R K := by
  ext j : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => ?_
  replace hpq : p + q = j := hpq
  -- Both sides lie in the degree-`j` term of `R[0]`, which vanishes unless `j = 0`.
  by_cases hj : j = 0
  swap
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
  subst hj
  refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom).1 ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun x φ => ?_
  have hw := HomologicalComplex.whiskerRight_f_ιTensorObj_tmul (bidualHom K) (linearDual R K)
    p q 0 hpq x φ
  simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.comp_f]
  rw [← HomologicalComplex.ιTensorObj, hw,
    singleObjXSelf_hom_linearHomComplexEvaluation_f_apply_of_add_eq_zero,
    linearDualXEquiv_bidualHom_f_apply,
    singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply_of_add_eq_zero]

end RightEvaluation

section Functional

variable {A B : CochainComplex (ModuleCat.{v} R) ℤ} [∀ p, Module.IsReflexive R (B.X p)]

/-- *The functional of an operator.* The functional on $`A \otimes B\lor` of a chain map
$`T : A \longrightarrow B` is {lean}`T` on the first factor followed by the right evaluation of
{lean}`B`. -/
theorem linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp (T : A ⟶ B) :
    (linearHomComplexTensorDualHomEquiv R A B).symm T =
      T ▷ linearDual R B ≫ linearHomComplexRightEvaluation R B := by
  ext j : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  replace hpq : p + q = j := hpq
  -- Both sides lie in the degree-`j` term of `R[0]`, which vanishes unless `j = 0`.
  by_cases hj : j = 0
  swap
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
  subst hj
  obtain rfl : q = -p := by omega
  refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom).1 ?_
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a φ
  simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
  have h := singleObjXSelf_hom_linearHomComplexTensorDualHomEquiv_symm_f_apply T a φ
  have h' := singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply B ((T.f p).hom a) φ
  have hw := HomologicalComplex.whiskerRight_f_ιTensorObj_tmul T (linearDual R B) p (-p) 0
    (add_neg_cancel p) a φ
  refine h.trans ?_
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact h'.symm.trans (congrArg (fun x => (HomologicalComplex.singleObjXSelf (.up ℤ) 0
    (𝟙_ (ModuleCat.{v} R))).hom.hom (((linearHomComplexRightEvaluation R B).f 0).hom x)) hw.symm)

/-- The operator of the functional $`T \triangleright B\lor \gg \varepsilon'`, for the right
evaluation $`\varepsilon'` of {lean}`B`, is {lean}`T`. -/
theorem linearHomComplexTensorDualHomEquiv_whiskerRight_comp_linearHomComplexRightEvaluation
    (T : A ⟶ B) :
    linearHomComplexTensorDualHomEquiv R A B
        (T ▷ linearDual R B ≫ linearHomComplexRightEvaluation R B) = T := by
  rw [← linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    Equiv.apply_symm_apply]

/-- *Naturality in the source.* Precomposing a functional {lean}`F` on $`A \otimes B\lor` with
{lean}`f ▷ linearDual R B`, for a chain map $`f : A' \longrightarrow A`, precomposes its operator
with {lean}`f`. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_whiskerRight_comp
    {A' : CochainComplex (ModuleCat.{v} R) ℤ} (f : A' ⟶ A) (F : A ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexTensorDualHomEquiv R A' B (f ▷ linearDual R B ≫ F) =
      f ≫ linearHomComplexTensorDualHomEquiv R A B F := by
  obtain ⟨S, rfl⟩ := (linearHomComplexTensorDualHomEquiv R A B).symm.surjective F
  rw [Equiv.apply_symm_apply, linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    ← Category.assoc, ← comp_whiskerRight,
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp_linearHomComplexRightEvaluation]

/-- *The identity functional is the right evaluation.* The functional on $`A \otimes A\lor` whose
operator is the identity of {lean}`A` is the right evaluation
$`a \otimes \varphi \mapsto (-1)^p \varphi(a)`, not the evaluation. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_linearHomComplexRightEvaluation
    [∀ p, Module.IsReflexive R (A.X p)] :
    linearHomComplexTensorDualHomEquiv R A A (linearHomComplexRightEvaluation R A) = 𝟙 A := by
  simpa using
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp_linearHomComplexRightEvaluation (𝟙 A)

end Functional

section Sewing

variable {A B C : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R B B)]

/-- The *sewing* of a functional {lean}`F` on $`A \otimes B\lor` and a functional {lean}`G` on
$`B \otimes C\lor`: the functional on $`A \otimes C\lor` that inserts the coevaluation
$`R[0] \longrightarrow B\lor \otimes B` of the braided pairing $`(B\lor, B)`, the coevaluation of
{lean}`B` followed by the interchange, between {lean}`A` and $`C\lor`, and applies $`F \otimes G`:
$`A \otimes C\lor \longrightarrow A \otimes (B\lor \otimes B) \otimes C\lor \cong (A \otimes B\lor) \otimes (B \otimes C\lor) \longrightarrow R[0]`.
This is {name}`TauCeti.ExactPairing.sewing` along that pairing. Its operator is the composite of the
operators of {lean}`F` and {lean}`G`
({forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewing`). -/
noncomputable def linearHomComplexSewing (F : A ⊗ linearDual R B ⟶ 𝟙_ _)
    (G : B ⊗ linearDual R C ⟶ 𝟙_ _) : A ⊗ linearDual R C ⟶ 𝟙_ _ :=
  @ExactPairing.sewing _ _ _ A (linearDual R B) B (linearDual R C)
    (@exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)) F G

/-- The evaluation of the braided exact pairing $`(B\lor, B)`, obtained from $`(B, B\lor)` by
{name}`CategoryTheory.BraidedCategory.exactPairing_swap`, is the right evaluation of {lean}`B`. -/
lemma exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation :
    @ExactPairing.evaluation _ _ _ (linearDual R B) B
        (@exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)) =
      linearHomComplexRightEvaluation R B :=
  (rfl)

/-- The coevaluation of the braided exact pairing $`(B\lor, B)`, obtained from $`(B, B\lor)` by
{name}`CategoryTheory.BraidedCategory.exactPairing_swap`, is the coevaluation of {lean}`B` followed
by the interchange of the factors. -/
lemma exactPairing_swap_coevaluation_eq_linearHomComplexCoevaluation_comp :
    @ExactPairing.coevaluation _ _ _ (linearDual R B) B
        (@exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)) =
      linearHomComplexCoevaluation R B ≫ (β_ (linearDual R B) B).inv :=
  (rfl)

/-- *The coevaluation of the braided pairing on bases.* Let {lean}`B` have a finite basis $`b(p)` of
each term $`B^p`, and vanish outside the finite set of degrees {lean}`S`. Then the coevaluation
$`R[0] \longrightarrow B\lor \otimes B` of the braided pairing $`(B\lor, B)`, the coevaluation of
{lean}`B` followed by the interchange, sends $`1` to
$`\sum_p \sum_i (-1)^p (b(p, i))^* \otimes b(p, i)`, summed over $`p \in S`, where $`(b(p, i))^*` is
the dual basis vector {name}`Module.Basis.coord` of $`b(p)` at $`i`. The sign $`(-1)^p` is the
Koszul sign of interchanging degrees $`p` and $`-p`, the same as that of the right evaluation
({name}`TauCeti.singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply`). -/
theorem linearHomComplexCoevaluation_comp_braiding_inv_f_zero_apply {ι : ℤ → Type*}
    [∀ p, Fintype (ι p)] (b : ∀ p, Module.Basis (ι p) R (B.X p)) (S : Finset ℤ)
    (hS : ∀ p ∉ S, IsZero (B.X p)) :
    ((linearHomComplexCoevaluation R B ≫ (β_ (linearDual R B) B).inv).f 0).hom
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).inv (1 : R)) =
      ∑ p ∈ S, ∑ i, p.negOnePow • (HomologicalComplex.ιTensorObj (linearDual R B) B (-p) p 0
        (neg_add_cancel p)).hom
          ((linearDualXEquiv B (add_neg_cancel p)).symm ((b p).coord i) ⊗ₜ b p i) := by
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    linearHomComplexCoevaluation_f_zero_apply b S hS, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- The Koszul sign of interchanging degrees `p` and `-p` is `(-1)^(p (-p)) = (-1)^p`.
  rw [braiding_eq_tensorBraiding, HomologicalComplex.tensorBraiding_inv_f_ιTensorObj_tmul]
  simp

/-- The sewing of functionals on $`A \otimes B\lor` and $`B \otimes C\lor` is the sewing along the
braided exact pairing $`(B\lor, B)`. -/
lemma linearHomComplexSewing_def (F : A ⊗ linearDual R B ⟶ 𝟙_ _)
    (G : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewing F G =
      @ExactPairing.sewing _ _ _ A (linearDual R B) B (linearDual R C)
        (@exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)) F G :=
  (rfl)

/-- *Sewing with the functional of an operator on the left.* Sewing the functional
$`T \triangleright B\lor \gg \varepsilon'` of a chain map $`T : A \longrightarrow B`, for the right
evaluation $`\varepsilon'` of {lean}`B`, with a functional {lean}`G` on $`B \otimes C\lor` is
{lean}`T ▷ linearDual R C ≫ G`. -/
@[simp]
theorem linearHomComplexSewing_whiskerRight_comp_linearHomComplexRightEvaluation (T : A ⟶ B)
    (G : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewing (T ▷ linearDual R B ≫ linearHomComplexRightEvaluation R B) G =
      T ▷ linearDual R C ≫ G := by
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  rw [linearHomComplexSewing_def, ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewing_whiskerRight_comp_evaluation]

/-- *The operator of a sewing is the composite of the operators.* Sewing a functional on
$`A \otimes B\lor` with a functional on $`B \otimes C\lor` along the braided coevaluation of
{lean}`B` gives the functional on $`A \otimes C\lor` of the composite of their operators. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_linearHomComplexSewing
    [∀ p, Module.IsReflexive R (B.X p)] [∀ p, Module.IsReflexive R (C.X p)]
    (F : A ⊗ linearDual R B ⟶ 𝟙_ _) (G : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexTensorDualHomEquiv R A C (linearHomComplexSewing F G) =
      linearHomComplexTensorDualHomEquiv R A B F ≫ linearHomComplexTensorDualHomEquiv R B C G := by
  obtain ⟨T, rfl⟩ := (linearHomComplexTensorDualHomEquiv R A B).symm.surjective F
  rw [Equiv.apply_symm_apply, linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    linearHomComplexSewing_whiskerRight_comp_linearHomComplexRightEvaluation,
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp]

/-- *Sewing with the identity functional on the left.* Sewing the right evaluation of {lean}`B`, the
identity functional on $`B \otimes B\lor`, with a functional {lean}`G` on $`B \otimes C\lor` gives
{lean}`G`. -/
@[simp]
theorem linearHomComplexSewing_linearHomComplexRightEvaluation_left
    (G : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewing (linearHomComplexRightEvaluation R B) G = G := by
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  rw [linearHomComplexSewing_def, ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewing_evaluation_left]

/-- *Sewing with the identity functional on the right.* Sewing a functional {lean}`F` on
$`A \otimes B\lor` with the right evaluation of {lean}`B`, the identity functional on
$`B \otimes B\lor`, gives {lean}`F`. -/
@[simp]
theorem linearHomComplexSewing_linearHomComplexRightEvaluation_right
    (F : A ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewing F (linearHomComplexRightEvaluation R B) = F := by
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  rw [linearHomComplexSewing_def, ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewing_evaluation_right]

/-- *Sewing is associative.* For functionals on $`A \otimes B\lor`, $`B \otimes C\lor` and
$`C \otimes D\lor`, sewing along {lean}`B` and then along {lean}`C` gives the same functional on
$`A \otimes D\lor` as sewing along {lean}`C` and then along {lean}`B`. -/
theorem linearHomComplexSewing_assoc {D : CochainComplex (ModuleCat.{v} R) ℤ}
    [IsIso (linearHomComplexDualTensor R C C)]
    (F : A ⊗ linearDual R B ⟶ 𝟙_ _) (G : B ⊗ linearDual R C ⟶ 𝟙_ _)
    (H : C ⊗ linearDual R D ⟶ 𝟙_ _) :
    linearHomComplexSewing (linearHomComplexSewing F G) H =
      linearHomComplexSewing F (linearHomComplexSewing G H) :=
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  let := @exactPairing_swap _ _ _ _ C (linearDual R C) (exactPairingLinearHomComplex C)
  ExactPairing.sewing_assoc F G H

end Sewing

section InputSewing

variable {A W X B : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R X X)]

/-- *Sewing into the first input.* For a functional {lean}`F` on $`(X \otimes W) \otimes B\lor`, the
functional of an operation with inputs {lean}`X` and {lean}`W` and output {lean}`B`, and a
functional {lean}`G` on $`A \otimes X\lor`, the functional on $`(A \otimes W) \otimes B\lor` that
inserts the coevaluation $`R[0] \longrightarrow X\lor \otimes X` of the braided pairing
$`(X\lor, X)` between {lean}`A` and $`W \otimes B\lor` and applies $`G \otimes F`. This is
{name}`TauCeti.ExactPairing.sewingFst` along that pairing. Its operator is the operator of {lean}`G`
on the first factor followed by the operator of {lean}`F`
({forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingFst`). -/
noncomputable def linearHomComplexSewingFst (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) : (A ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _ :=
  @ExactPairing.sewingFst _ _ _ A (linearDual R X) X (linearDual R B)
    (@exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)) W G F

/-- Sewing into the first input of a functional on $`(X \otimes W) \otimes B\lor` is the sewing into
the first input along the braided exact pairing $`(X\lor, X)`. -/
lemma linearHomComplexSewingFst_def (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst G F =
      @ExactPairing.sewingFst _ _ _ A (linearDual R X) X (linearDual R B)
        (@exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)) W G F :=
  (rfl)

/-- *Sewing the functional of an operator into the first input.* Sewing the functional
$`T \triangleright X\lor \gg \varepsilon'` of a chain map $`T : A \longrightarrow X`, for the right
evaluation $`\varepsilon'` of {lean}`X`, into the first input of a functional {lean}`F` on
$`(X \otimes W) \otimes B\lor` is {lean}`(T ▷ W) ▷ linearDual R B ≫ F`. -/
@[simp]
theorem linearHomComplexSewingFst_whiskerRight_comp_linearHomComplexRightEvaluation (T : A ⟶ X)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst (T ▷ linearDual R X ≫ linearHomComplexRightEvaluation R X) F =
      (T ▷ W) ▷ linearDual R B ≫ F := by
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  rw [linearHomComplexSewingFst_def,
    ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewingFst_whiskerRight_comp_evaluation]

/-- *Sewing the identity functional into the first input.* Sewing the right evaluation of {lean}`X`,
the identity functional on $`X \otimes X\lor`, into the first input of a functional {lean}`F` gives
{lean}`F`. -/
@[simp]
theorem linearHomComplexSewingFst_linearHomComplexRightEvaluation
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst (linearHomComplexRightEvaluation R X) F = F := by
  simpa using linearHomComplexSewingFst_whiskerRight_comp_linearHomComplexRightEvaluation (𝟙 X) F

/-- *The operator of a sewing into the first input.* Sewing a functional {lean}`G` on
$`A \otimes X\lor` into the first input of a functional {lean}`F` on $`(X \otimes W) \otimes B\lor`
gives the functional on $`(A \otimes W) \otimes B\lor` of the operator of {lean}`G` on the first
factor followed by the operator of {lean}`F`. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_linearHomComplexSewingFst
    [∀ p, Module.IsReflexive R (X.X p)] [∀ p, Module.IsReflexive R (B.X p)]
    (G : A ⊗ linearDual R X ⟶ 𝟙_ _) (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexTensorDualHomEquiv R (A ⊗ W) B (linearHomComplexSewingFst G F) =
      linearHomComplexTensorDualHomEquiv R A X G ▷ W ≫
        linearHomComplexTensorDualHomEquiv R (X ⊗ W) B F := by
  obtain ⟨T, rfl⟩ := (linearHomComplexTensorDualHomEquiv R A X).symm.surjective G
  rw [Equiv.apply_symm_apply, linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    linearHomComplexSewingFst_whiskerRight_comp_linearHomComplexRightEvaluation,
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp]

/-- *Sewing into the second input.* For a functional {lean}`F` on $`(W \otimes X) \otimes B\lor`,
the functional of an operation with inputs {lean}`W` and {lean}`X` and output {lean}`B`, and a
functional {lean}`G` on $`A \otimes X\lor`, the functional on $`(W \otimes A) \otimes B\lor` that
inserts the coevaluation $`R[0] \longrightarrow X\lor \otimes X` of the braided pairing
$`(X\lor, X)` after {lean}`A`, in the place of the second input, applies {lean}`G` on
$`A \otimes X\lor` and then {lean}`F`. This is {name}`TauCeti.ExactPairing.sewingSnd` along that
pairing. Its operator is the operator of {lean}`G` on the second factor followed by the operator of
{lean}`F` ({forward}`TauCeti.linearHomComplexTensorDualHomEquiv_linearHomComplexSewingSnd`). -/
noncomputable def linearHomComplexSewingSnd (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) : (W ⊗ A) ⊗ linearDual R B ⟶ 𝟙_ _ :=
  @ExactPairing.sewingSnd _ _ _ A (linearDual R X) X (linearDual R B)
    (@exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)) W G F

/-- Sewing into the second input of a functional on $`(W \otimes X) \otimes B\lor` is the sewing
into the second input along the braided exact pairing $`(X\lor, X)`. -/
lemma linearHomComplexSewingSnd_def (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd G F =
      @ExactPairing.sewingSnd _ _ _ A (linearDual R X) X (linearDual R B)
        (@exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)) W G F :=
  (rfl)

/-- *Sewing the functional of an operator into the second input.* Sewing the functional
$`T \triangleright X\lor \gg \varepsilon'` of a chain map $`T : A \longrightarrow X`, for the right
evaluation $`\varepsilon'` of {lean}`X`, into the second input of a functional {lean}`F` on
$`(W \otimes X) \otimes B\lor` is {lean}`(W ◁ T) ▷ linearDual R B ≫ F`. -/
@[simp]
theorem linearHomComplexSewingSnd_whiskerRight_comp_linearHomComplexRightEvaluation (T : A ⟶ X)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd (T ▷ linearDual R X ≫ linearHomComplexRightEvaluation R X) F =
      (W ◁ T) ▷ linearDual R B ≫ F := by
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  rw [linearHomComplexSewingSnd_def,
    ← exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation,
    ExactPairing.sewingSnd_whiskerRight_comp_evaluation]

/-- *Sewing the identity functional into the second input.* Sewing the right evaluation of
{lean}`X`, the identity functional on $`X \otimes X\lor`, into the second input of a functional
{lean}`F` gives {lean}`F`. -/
@[simp]
theorem linearHomComplexSewingSnd_linearHomComplexRightEvaluation
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd (linearHomComplexRightEvaluation R X) F = F := by
  simpa using linearHomComplexSewingSnd_whiskerRight_comp_linearHomComplexRightEvaluation (𝟙 X) F

/-- *The operator of a sewing into the second input.* Sewing a functional {lean}`G` on
$`A \otimes X\lor` into the second input of a functional {lean}`F` on $`(W \otimes X) \otimes B\lor`
gives the functional on $`(W \otimes A) \otimes B\lor` of the operator of {lean}`G` on the second
factor followed by the operator of {lean}`F`. -/
@[simp]
theorem linearHomComplexTensorDualHomEquiv_linearHomComplexSewingSnd
    [∀ p, Module.IsReflexive R (X.X p)] [∀ p, Module.IsReflexive R (B.X p)]
    (G : A ⊗ linearDual R X ⟶ 𝟙_ _) (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexTensorDualHomEquiv R (W ⊗ A) B (linearHomComplexSewingSnd G F) =
      W ◁ linearHomComplexTensorDualHomEquiv R A X G ≫
        linearHomComplexTensorDualHomEquiv R (W ⊗ X) B F := by
  obtain ⟨T, rfl⟩ := (linearHomComplexTensorDualHomEquiv R A X).symm.surjective G
  rw [Equiv.apply_symm_apply, linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp,
    linearHomComplexSewingSnd_whiskerRight_comp_linearHomComplexRightEvaluation,
    linearHomComplexTensorDualHomEquiv_whiskerRight_comp]

/-- *Sewing into the first input commutes with sewing at the output.* For functionals {lean}`G` on
$`A \otimes X\lor`, {lean}`F` on $`(X \otimes W) \otimes B\lor` and {lean}`H` on $`B \otimes C\lor`,
sewing {lean}`G` into the first input of {lean}`F` and then {lean}`H` at its output gives the same
functional on $`(A \otimes W) \otimes C\lor` as sewing {lean}`H` at the output of {lean}`F` first.
-/
theorem linearHomComplexSewingFst_linearHomComplexSewing {C : CochainComplex (ModuleCat.{v} R) ℤ}
    [IsIso (linearHomComplexDualTensor R B B)] (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) (H : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewingFst G (linearHomComplexSewing F H) =
      linearHomComplexSewing (linearHomComplexSewingFst G F) H :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  ExactPairing.sewingFst_sewing G F H

/-- *Sewing into the second input commutes with sewing at the output.* For functionals {lean}`G` on
$`A \otimes X\lor`, {lean}`F` on $`(W \otimes X) \otimes B\lor` and {lean}`H` on $`B \otimes C\lor`,
sewing {lean}`G` into the second input of {lean}`F` and then {lean}`H` at its output gives the same
functional on $`(W \otimes A) \otimes C\lor` as sewing {lean}`H` at the output of {lean}`F` first.
-/
theorem linearHomComplexSewingSnd_linearHomComplexSewing {C : CochainComplex (ModuleCat.{v} R) ℤ}
    [IsIso (linearHomComplexDualTensor R B B)] (G : A ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) (H : B ⊗ linearDual R C ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd G (linearHomComplexSewing F H) =
      linearHomComplexSewing (linearHomComplexSewingSnd G F) H :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ B (linearDual R B) (exactPairingLinearHomComplex B)
  ExactPairing.sewingSnd_sewing G F H

/-- *Sewing a sewn functional into the first input.* For functionals {lean}`G'` on
$`A \otimes X'\lor`, {lean}`G` on $`X' \otimes X\lor` and {lean}`F` on
$`(X \otimes W) \otimes B\lor`, sewing the sewing of {lean}`G'` and {lean}`G` into the first input
of {lean}`F` gives the same functional on $`(A \otimes W) \otimes B\lor` as sewing {lean}`G` into
the first input of {lean}`F` and then {lean}`G'` into the first input of the result. -/
theorem linearHomComplexSewingFst_linearHomComplexSewing_left
    {X' : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R X' X')]
    (G' : A ⊗ linearDual R X' ⟶ 𝟙_ _) (G : X' ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (X ⊗ W) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst (linearHomComplexSewing G' G) F =
      linearHomComplexSewingFst G' (linearHomComplexSewingFst G F) :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ X' (linearDual R X') (exactPairingLinearHomComplex X')
  ExactPairing.sewingFst_sewing_left G' G F

/-- *Sewing a sewn functional into the second input.* For functionals {lean}`G'` on
$`A \otimes X'\lor`, {lean}`G` on $`X' \otimes X\lor` and {lean}`F` on
$`(W \otimes X) \otimes B\lor`, sewing the sewing of {lean}`G'` and {lean}`G` into the second input
of {lean}`F` gives the same functional on $`(W \otimes A) \otimes B\lor` as sewing {lean}`G` into
the second input of {lean}`F` and then {lean}`G'` into the second input of the result. -/
theorem linearHomComplexSewingSnd_linearHomComplexSewing_left
    {X' : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R X' X')]
    (G' : A ⊗ linearDual R X' ⟶ 𝟙_ _) (G : X' ⊗ linearDual R X ⟶ 𝟙_ _)
    (F : (W ⊗ X) ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingSnd (linearHomComplexSewing G' G) F =
      linearHomComplexSewingSnd G' (linearHomComplexSewingSnd G F) :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ X' (linearDual R X') (exactPairingLinearHomComplex X')
  ExactPairing.sewingSnd_sewing_left G' G F

/-- *Sewing into the two inputs commutes.* For functionals {lean}`F` on
$`(X \otimes X') \otimes B\lor`, {lean}`G` on $`A \otimes X\lor` and {lean}`G'` on
$`A' \otimes X'\lor`, sewing {lean}`G` into the first input and {lean}`G'` into the second input of
{lean}`F`, in either order, gives the same functional on $`(A \otimes A') \otimes B\lor`. -/
theorem linearHomComplexSewingFst_linearHomComplexSewingSnd
    {A' X' : CochainComplex (ModuleCat.{v} R) ℤ} [IsIso (linearHomComplexDualTensor R X' X')]
    (G : A ⊗ linearDual R X ⟶ 𝟙_ _) (G' : A' ⊗ linearDual R X' ⟶ 𝟙_ _)
    (F : (X ⊗ X') ⊗ linearDual R B ⟶ 𝟙_ _) :
    linearHomComplexSewingFst G (linearHomComplexSewingSnd G' F) =
      linearHomComplexSewingSnd G' (linearHomComplexSewingFst G F) :=
  let := @exactPairing_swap _ _ _ _ X (linearDual R X) (exactPairingLinearHomComplex X)
  let := @exactPairing_swap _ _ _ _ X' (linearDual R X') (exactPairingLinearHomComplex X')
  ExactPairing.sewingFst_sewingSnd G G' F

end InputSewing

end TauCeti
