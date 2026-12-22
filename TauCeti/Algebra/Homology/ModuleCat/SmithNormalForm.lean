/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Localization
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.FreeModule.SmithSubquotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology of complexes of finite free modules over a PID

Let $`R` be a principal ideal domain and let $`X_1 \longrightarrow X_2 \longrightarrow X_3` be a
short complex of $`R`-modules with maps $`f` and $`g`, with $`X_2` finite free and $`X_3`
torsion-free. Choose a Smith normal form of the boundaries $`B = \operatorname{im} f` inside $`X_2`:
a basis $`b` of $`X_2`, selected vectors $`b(e(j))` and nonzero coefficients $`a(j)` such that the
$`a(j) \cdot b(e(j))` span $`B`. Then the homology $`\ker g / im f` is

$`R^{\operatorname{rank} X_2 - \operatorname{rank} g - |\kappa|} \times \Pi j, R / (a j)`

({forward}`CategoryTheory.ShortComplex.moduleCatHomologyEquivOfRangeEqSpan`), and the class of a
cycle $`z` has torsion coordinates the classes of the coordinates of $`z` along the selected
vectors. Indeed, $`g(a(j) \cdot b(e(j))) = 0` and $`X_3` is torsion-free, so every selected vector
$`b(e(j))` is a cycle ({name}`CategoryTheory.ShortComplex.mem_ker_g_of_smul_mem_range_f`); the
cycles then split as the free module on the selected vectors times the cycles off them, and $`B`
sits in the first factor as the span of the $`a(j) \cdot b(e(j))`. The free rank
$`\operatorname{rank} X_2 - \operatorname{rank} g - |\kappa|` is
$`\operatorname{rank} Z - \operatorname{rank} B`, and $`|\kappa|` is the rank of $`f`.

Applied to a homological complex $`C` of modules over $`R` whose term $`C^i` is finite free and
whose next term is torsion-free, this computes

$`H^i(C) \cong R^{\operatorname{rank} C^i - \operatorname{rank} d^i - \operatorname{rank} d^{i-1}} \times \Pi j, R / (e_j)`,

where the $`e_j` are the diagonal coefficients of a Smith normal form of the boundaries in $`C^i`
({forward}`HomologicalComplex.homologyEquivOfSmithNormalForm`), or equivalently the nonzero entries
of a rectangular diagonal matrix $`L \cdot A \cdot Q` with $`L`, $`Q` of unit determinant, where
$`A` is the matrix of $`d^{i-1}`
({forward}`HomologicalComplex.nonempty_homologyEquiv_of_mul_toMatrix_mul_eq`). Such a presentation
always exists ({forward}`HomologicalComplex.exists_homologyEquiv`), by Mathlib's
{name}`Submodule.smithNormalForm`. Over $`\mathbb{Z}` the factors $`\mathbb{Z} / (e_j)` with
$`|e_j| = 1` vanish and the others are the cyclic groups $`\mathbb{Z} / (|e_j|)` making up the
torsion subgroup, so this computes the integral homology of a bounded complex of finite free abelian
groups from integer matrices, torsion included.

## Main definitions

* {forward}`CategoryTheory.ShortComplex.moduleCatHomologyEquivOfRangeEqSpan`: the homology of a
  short complex of modules, from a diagonal presentation of the boundaries.
* {forward}`CategoryTheory.ShortComplex.moduleCatHomologyEquivOfSmithNormalForm`: the same from a
  Smith normal form of the boundaries in Mathlib's sense.
* {forward}`HomologicalComplex.homologyEquivOfSmithNormalForm`: the homology of a complex in a
  degree whose term is finite free and whose next term is torsion-free.

## Main results

* {forward}`HomologicalComplex.nonempty_homologyEquiv_of_mul_toMatrix_mul_eq`: the homology from a
  diagonalization of the matrix of the incoming differential by unimodular transformations.
* {forward}`HomologicalComplex.exists_homologyEquiv`: such a homology group is
  $`R^{\operatorname{rank} C^i - \operatorname{rank} d^i - \operatorname{rank} d^{i-1}} \times \Pi j, R / (e_j)`
  for some nonzero $`e_j`, as many as the rank of $`d^{i-1}`.

## References

* J. R. Munkres, _Elements of Algebraic Topology_, Addison-Wesley, 1984, §11.
-/

public section

noncomputable section

open Module Submodule

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [CommRing R] [IsDomain R] (S : ShortComplex (ModuleCat.{v} R))
  {ι κ : Type*} (b : Basis ι R S.X₂) (e : κ ↪ ι) (a : κ → R)

variable [IsPrincipalIdealRing R] [Finite ι] [Fintype κ] [Module.IsTorsionFree R S.X₃]

omit [IsPrincipalIdealRing R] [Finite ι] [Fintype κ] in
variable {S b e a} in
/-- Every selected basis vector is a cycle when the rescaled vectors {lean}`a j • b (e j)`, with
{lean}`a j ≠ 0`, span the boundaries. -/
private theorem mem_ker_g_of_range_f_eq_span (ha : ∀ j, a j ≠ 0)
    (hf : LinearMap.range S.f.hom = span R (Set.range fun j ↦ a j • b (e j))) (j : κ) :
    b (e j) ∈ LinearMap.ker S.g.hom :=
  mem_ker_g_of_smul_mem_range_f (.of_ne_zero (ha j)) (hf ▸ subset_span ⟨j, rfl⟩)

variable {S b e} in
/-- The cycles off the selected basis vectors form a free module whose rank is the rank of
{name}`X₂`, minus the rank of {name}`g`, minus the number of selected vectors. -/
private def kerInfSpanEquivFin (hZ : ∀ j, b (e j) ∈ LinearMap.ker S.g.hom) :
    ↥(LinearMap.ker S.g.hom ⊓ span R (b '' (Set.range e)ᶜ)) ≃ₗ[R]
      (Fin (finrank R S.X₂ - finrank R (LinearMap.range S.g.hom) - Fintype.card κ) → R) :=
  haveI : Module.Free R S.X₂ := .of_basis b
  haveI : Module.Finite R S.X₂ := .of_basis b
  haveI := Submodule.free_of_isPrincipalIdealRing
    (LinearMap.ker S.g.hom ⊓ span R (b '' (Set.range e)ᶜ))
  (Module.finBasisOfFinrankEq R _ (by
    have hker := (LinearMap.ker S.g.hom).finrank_quotient_add_finrank
    rw [S.g.hom.quotKerEquivRange.finrank_eq, b.finrank_eq_card_add_finrank_inf e hZ] at hker
    omega)).equivFun

/-- *The homology of a short complex with free middle term over a PID.* If the middle term of a
short complex of modules over a principal ideal domain has a finite basis {lean}`b`, the next term
is torsion-free, and the boundaries are spanned by the rescaled selected basis vectors
$`a(j) \cdot b(e(j))` with $`a j \ne 0`, then the homology is the product of the free module of rank
$`\operatorname{rank} X_2 - \operatorname{rank} g - |\kappa|` and of the cyclic modules
$`R / (a j)`. -/
def moduleCatHomologyEquivOfRangeEqSpan (ha : ∀ j, a j ≠ 0)
    (hf : LinearMap.range S.f.hom = span R (Set.range fun j ↦ a j • b (e j))) :
    S.homology ≃ₗ[R]
      (Fin (finrank R S.X₂ - finrank R (LinearMap.range S.g.hom) - Fintype.card κ) → R) ×
        ∀ j, R ⧸ Ideal.span ({a j} : Set R) :=
  (S.moduleCatHomologyIso.toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.range_codRestrict, hf]))).trans <|
    (b.quotientSpanSMulEquivOfMem e (mem_ker_g_of_range_f_eq_span ha hf) a).trans <|
      (LinearEquiv.prodComm R _ _).trans <|
        LinearEquiv.prodCongr (kerInfSpanEquivFin (mem_ker_g_of_range_f_eq_span ha hf))
          (LinearEquiv.refl R _)

/-- The torsion coordinates of the class of a cycle {lean}`z` are the classes modulo the {lean}`a j`
of its coordinates along the selected basis vectors. -/
theorem moduleCatHomologyEquivOfRangeEqSpan_homologyπ_snd (ha : ∀ j, a j ≠ 0)
    (hf : LinearMap.range S.f.hom = span R (Set.range fun j ↦ a j • b (e j)))
    (z : LinearMap.ker S.g.hom) (j : κ) :
    (S.moduleCatHomologyEquivOfRangeEqSpan b e a ha hf
      (S.homologyπ (S.moduleCatCyclesIso.inv z))).2 j =
      Ideal.Quotient.mk _ (b.repr z (e j)) := by
  simp only [moduleCatHomologyEquivOfRangeEqSpan, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, moduleCatCyclesIso_inv_π_assoc,
    Iso.inv_hom_id, Category.comp_id]
  simp

/-- *The homology of a short complex from a Smith normal form of its boundaries.* Over a principal
ideal domain, if the middle term is finite free and the next term torsion-free, a Smith normal form
of the boundaries with diagonal coefficients $`a(j)` exhibits the homology as the product of the
free module of rank $`\operatorname{rank} X_2 - \operatorname{rank} g - \operatorname{rank} f` and
of the cyclic modules $`R / (a j)`. -/
def moduleCatHomologyEquivOfSmithNormalForm {n : ℕ}
    (snf : Basis.SmithNormalForm (LinearMap.range S.f.hom) ι n) :
    S.homology ≃ₗ[R]
      (Fin (finrank R S.X₂ - finrank R (LinearMap.range S.g.hom) -
          finrank R (LinearMap.range S.f.hom)) → R) ×
        ∀ j, R ⧸ Ideal.span ({snf.a j} : Set R) :=
  (S.moduleCatHomologyEquivOfRangeEqSpan snf.bM snf.f snf.a snf.a_ne_zero
      snf.eq_span_range_smul).trans
    (LinearEquiv.prodCongr
      (LinearEquiv.funCongrLeft R R (finCongr (by
        rw [finrank_eq_card_basis snf.bN, Fintype.card_fin]))) (LinearEquiv.refl R _))

/-- The torsion coordinates of the class of a cycle {lean}`z` are the classes modulo the diagonal
coefficients $`a(j)` of its coordinates along the selected Smith basis vectors. -/
theorem moduleCatHomologyEquivOfSmithNormalForm_homologyπ_snd {n : ℕ}
    (snf : Basis.SmithNormalForm (LinearMap.range S.f.hom) ι n) (z : LinearMap.ker S.g.hom)
    (j : Fin n) :
    (S.moduleCatHomologyEquivOfSmithNormalForm snf
      (S.homologyπ (S.moduleCatCyclesIso.inv z))).2 j =
      Ideal.Quotient.mk _ (snf.bM.repr z (snf.f j)) :=
  S.moduleCatHomologyEquivOfRangeEqSpan_homologyπ_snd snf.bM snf.f snf.a snf.a_ne_zero
    snf.eq_span_range_smul z j

end CategoryTheory.ShortComplex

namespace HomologicalComplex

open CategoryTheory

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {ι : Type*}
  {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat.{v} R) c) (i : ι)
  [Module.IsTorsionFree R (C.X (c.next i))]

/-- The term {lean}`(C.sc i).X₃` is {lean}`C.X (c.next i)` by definition, so it inherits
torsion-freeness. -/
private local instance isTorsionFree_sc_X₃ : Module.IsTorsionFree R (C.sc i).X₃ :=
  ‹Module.IsTorsionFree R (C.X (c.next i))›

/-- *The homology of a complex of free modules over a PID.* If the term $`C^i` of a complex of
modules over a principal ideal domain is finite free and the next term is torsion-free, a Smith
normal form of the boundaries $`im d^{i-1}` in $`C^i`, with diagonal coefficients $`e_j`, exhibits
$`H^i(C)` as
$`R^{\operatorname{rank} C^i - \operatorname{rank} d^i - \operatorname{rank} d^{i-1}} \times \Pi j, R / (e_j)`.
-/
def homologyEquivOfSmithNormalForm {κ : Type*} [Finite κ] {n : ℕ}
    (snf : Basis.SmithNormalForm (LinearMap.range (C.d (c.prev i) i).hom) κ n) :
    C.homology i ≃ₗ[R]
      (Fin (finrank R (C.X i) - finrank R (LinearMap.range (C.d i (c.next i)).hom) -
          finrank R (LinearMap.range (C.d (c.prev i) i).hom)) → R) ×
        ∀ j, R ⧸ Ideal.span ({snf.a j} : Set R) :=
  (C.sc i).moduleCatHomologyEquivOfSmithNormalForm snf

/-- The torsion coordinates of the homology class of a cycle {lean}`z` of $`C^i` are the classes
modulo the diagonal coefficients $`e_j` of its coordinates along the selected Smith basis vectors.
-/
theorem homologyEquivOfSmithNormalForm_homologyπ_snd {κ : Type*} [Finite κ] {n : ℕ}
    (snf : Basis.SmithNormalForm (LinearMap.range (C.d (c.prev i) i).hom) κ n)
    (z : LinearMap.ker (C.d i (c.next i)).hom) (j : Fin n) :
    (C.homologyEquivOfSmithNormalForm i snf
      (C.homologyπ i ((C.sc i).moduleCatCyclesIso.inv z))).2 j =
      Ideal.Quotient.mk _ (snf.bM.repr z (snf.f j)) :=
  (C.sc i).moduleCatHomologyEquivOfSmithNormalForm_homologyπ_snd snf z j

/-- *The homology of a complex of free modules from the matrix of its differential.* Let the term
$`C^i` of a complex of modules over a principal ideal domain have a finite basis {lean}`b₁`, let the
next term be torsion-free, and let $`A` be the matrix of $`d^{i-1}` in a finite basis {lean}`b₀` of
$`C^{i-1}` and {lean}`b₁`. If $`L \cdot A \cdot Q`, for {lean}`L` and {lean}`Q` of unit determinant,
is the rectangular diagonal matrix with the nonzero entry $`a(j)` in row $`e(j)` and column $`e'(j)`
for each $`j`, then
$`H^i(C) \cong R^{\operatorname{rank} C^i - \operatorname{rank} d^i - |\kappa|} \times \Pi j, R / (a j)`.
-/
theorem nonempty_homologyEquiv_of_mul_toMatrix_mul_eq {ι₀ ι₁ κ : Type*} [Fintype ι₀]
    [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] [Fintype κ] (b₀ : Basis ι₀ R (C.X (c.prev i)))
    (b₁ : Basis ι₁ R (C.X i)) {L : Matrix ι₁ ι₁ R} {Q : Matrix ι₀ ι₀ R} (hL : IsUnit L.det)
    (hQ : IsUnit Q.det) {e : κ ↪ ι₁} {e' : κ ↪ ι₀} {a : κ → R} (ha : ∀ j, a j ≠ 0)
    (h : L * LinearMap.toMatrix b₀ b₁ (C.d (c.prev i) i).hom * Q =
      ∑ j, Matrix.single (e j) (e' j) (a j)) :
    Nonempty (C.homology i ≃ₗ[R]
      (Fin (finrank R (C.X i) - finrank R (LinearMap.range (C.d i (c.next i)).hom) -
          Fintype.card κ) → R) ×
        ∀ j, R ⧸ Ideal.span ({a j} : Set R)) := by
  obtain ⟨b, -, hb⟩ :=
    (C.d (c.prev i) i).hom.exists_basis_range_eq_span_range_smul_of_mul_toMatrix_mul_eq b₀ b₁ hL
      hQ h
  exact ⟨(C.sc i).moduleCatHomologyEquivOfRangeEqSpan b e a ha hb⟩

/-- *Homology of a complex of finite free modules over a PID.* If the term $`C^i` of a complex of
modules over a principal ideal domain is finite free and the next term is torsion-free, then
$`H^i(C) \cong R^{\operatorname{rank} C^i - \operatorname{rank} d^i - \operatorname{rank} d^{i-1}} \times \Pi j, R / (e_j)`
for some nonzero $`e_j`, as many as the rank of $`d^{i-1}`. -/
theorem exists_homologyEquiv [Module.Free R (C.X i)] [Module.Finite R (C.X i)] :
    ∃ (n : ℕ) (e : Fin n → R), n = finrank R (LinearMap.range (C.d (c.prev i) i).hom) ∧
      (∀ j, e j ≠ 0) ∧
      Nonempty (C.homology i ≃ₗ[R]
        (Fin (finrank R (C.X i) - finrank R (LinearMap.range (C.d i (c.next i)).hom) -
            finrank R (LinearMap.range (C.d (c.prev i) i).hom)) → R) ×
          ∀ j, R ⧸ Ideal.span ({e j} : Set R)) := by
  obtain ⟨n, snf⟩ := (LinearMap.range (C.d (c.prev i) i).hom).smithNormalForm
    (Module.Free.chooseBasis R (C.X i))
  refine ⟨n, snf.a, ?_, snf.a_ne_zero, ⟨C.homologyEquivOfSmithNormalForm i snf⟩⟩
  rw [finrank_eq_card_basis snf.bN, Fintype.card_fin]

end HomologicalComplex
