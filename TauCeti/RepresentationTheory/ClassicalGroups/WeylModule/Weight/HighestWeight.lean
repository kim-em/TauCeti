/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.HighestWeight
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import scripts.DocRoles

set_option doc.verso true

/-!
# The highest weight determines a Weyl module

Over a field $`k` that is a $`\mathbb{Q}`-algebra, the rational Weyl module
$`V_{\lambda} = \det^{\lambda_n} \otimes \mathbb{S}^{\mu}(k^n)` of a dominant weight $`\lambda` of
$`\operatorname{GL}(n, k)` has $`\lambda` as its *highest weight* in the dominance order: $`\lambda`
is a weight of $`V_{\lambda}`, and every weight $`a` of $`V_{\lambda}` satisfies

$`\sum_{j < m} a(j) \le \sum_{j < m} \lambda(j)` for every bound $`m`.

The weights of a representation are an isomorphism invariant
({name}`Representation.Equiv.weightSpace_eq_bot_iff`), and the dominance order is antisymmetric, so
a representation has at most one weight that occurs and dominates all of its weights. Hence
*distinct dominant weights give non-isomorphic rational Weyl modules*:
$`V_{\lambda} \cong V_{\lambda'}` exactly when $`\lambda = \lambda'`. In the same way, when $`\mu`
has at most $`n` rows, the Weyl module $`\mathbb{S}^{\nu}(k^n)` of a Young diagram $`\nu` is
isomorphic to $`\mathbb{S}^{\mu}(k^n)` exactly when $`\nu = \mu`; the row bound is needed, since
every diagram with more than $`n` rows has the zero Weyl module.

Together with the irreducibility of $`V_{\lambda}` ({name}`TauCeti.isIrreducible_rationalWeylRep`),
this says that $`\lambda \mapsto V_{\lambda}` is an injective map from the dominant weights of
$`\operatorname{GL} n` to the isomorphism classes of irreducible representations,
{name}`TauCeti.SimpleFDRepClasses` of $`k` and $`\operatorname{GL}(n, k)`
({forward}`TauCeti.rationalWeylFDRepClass_injective`): half of the theorem of the highest weight for
$`\operatorname{GL} n`. The other half, that every irreducible rational representation is some
$`V_{\lambda}`, is
{name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification")}`TauCeti.IsRationalRep.exists_nonempty_equiv_rationalWeylRep`
in {module -checked}`TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification`.

## Main results

* {name}`TauCeti.eq_of_forall_sum_filter_lt_le`: the dominance order on integer vectors is
  antisymmetric.
* {name}`Representation.Equiv.eq_of_forall_sum_filter_lt_le`: a weight that occurs in a
  representation and dominates all of its weights is an isomorphism invariant.
* {forward}`TauCeti.weightSpace_rationalWeylRep_self_ne_bot` and
  {forward}`TauCeti.sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot`: *$`\lambda` is the highest
  weight of the rational Weyl module of $`\lambda`.*
* {forward}`TauCeti.rationalWeylRep_apply_transvectionUnit_eq_self`: over $`\mathbb{C}`, the vectors
  of weight $`\lambda` in $`V_{\lambda}` are fixed by every transvection $`x_{ij}(c)` with $`i < j`,
  so they are highest weight vectors;
  {forward}`TauCeti.weylRepOfShape_apply_transvectionUnit_eq_self` is the same for the vectors of
  weight $`\mu` in the Weyl module $`\mathbb{S}^{\mu}(\mathbb{C}^n)` of a Young diagram $`\mu`.
* {forward}`TauCeti.nonempty_equiv_rationalWeylRep_iff` and
  {forward}`TauCeti.nonempty_iso_rationalWeylFDRep_iff`: *rational Weyl modules of distinct dominant
  weights are not isomorphic.*
* {forward}`TauCeti.rationalWeylFDRepClass` and {forward}`TauCeti.rationalWeylFDRepClass_injective`:
  the isomorphism class of $`V_{\lambda}` as a simple object, and *$`\lambda \mapsto V_{\lambda}` is
  injective on the isomorphism classes of irreducible representations.*
* {forward}`TauCeti.finrank_hom_rationalWeylFDRep`: over an algebraically closed field of
  characteristic zero, $`\operatorname{Hom}(V_{\gamma}, V_{\sigma})` has dimension $`1` when
  $`\gamma = \sigma` and $`0` otherwise.
* {forward}`TauCeti.nonempty_equiv_weylRepOfShape_iff` and
  {forward}`TauCeti.nonempty_iso_weylFDRepOfShape_iff`: a Young diagram with at most $`n` rows is
  recovered from its Weyl module.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15, where the
  Weyl modules are identified as the irreducible representations of $`\operatorname{GL} n` with
  given highest weight, and their determinant twists as the rational ones.
-/

public section

open Matrix CategoryTheory

universe u

namespace TauCeti

variable {n : ℕ}

/-! ## The highest weight of a rational Weyl module -/

/-- *A dominant weight is a weight of its own rational Weyl module*: the twist by
$`\det^{\lambda_n}` moves the highest weight of the Weyl module of the polynomial part of $`\lambda`
back to $`\lambda`. -/
theorem weightSpace_rationalWeylRep_self_ne_bot (k : Type u) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] (l : DominantWeight n) :
    weightSpace (W := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
      (rationalWeylRep k n l) l.val ≠ ⊥ := by
  have h : l.val - (fun _ ↦ l.detShift) = (weightOfShape n l.detShiftShape).val := by
    funext i
    rw [Pi.sub_apply, weightOfShape_apply, ← l.natCast_rowLen_detShiftShape_add_detShift i,
      add_sub_cancel_right]
  rw [weightSpace_rationalWeylRep, h]
  exact weightSpace_weylRepOfShape_weightOfShape_ne_bot l.colLen_zero_detShiftShape_le

/-- *Every weight of the rational Weyl module of $`\lambda` is dominated by $`\lambda`*: the weights
are those of the Weyl module of the polynomial part of $`\lambda`, which are dominated by its shape,
translated by the constant $`\lambda_n`. -/
theorem sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot {k : Type u} [Field k] [Algebra ℚ k]
    {l : DominantWeight n} {a : Fin n → ℤ}
    (ha : weightSpace (W := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
      (rationalWeylRep k n l) a ≠ ⊥) (m : ℕ) :
    ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, a j ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, l.val j := by
  rw [weightSpace_rationalWeylRep] at ha
  have h := sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ha m
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, weightOfShape_apply] at h
  have hl (j : Fin n) : (l.detShiftShape.rowLen j : ℤ) = l.val j - l.detShift := by
    rw [← l.natCast_rowLen_detShiftShape_add_detShift j, add_sub_cancel_right]
  simp only [hl, Finset.sum_sub_distrib] at h
  linarith

/-- *The vectors of weight $`\lambda` in the rational Weyl module $`V_{\lambda}` are highest weight
vectors*: every transvection $`x_{ij}(c)` with $`i < j` fixes each vector of weight $`\lambda`. -/
theorem rationalWeylRep_apply_transvectionUnit_eq_self (l : DominantWeight n)
    {i j : Fin n} (hij : i < j) {v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule}
    (hv : v ∈ weightSpace (rationalWeylRep ℂ n l) l.val) (c : ℂ) :
    rationalWeylRep ℂ n l (transvectionUnit hij.ne c) v = v :=
  (isRationalRep_rationalWeylRep n l).apply_transvectionUnit_eq_self_of_forall_sum_le
    (fun _ ha ↦ sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot ha) hij hv c

/-- *The vectors of weight {lean}`μ` in the Weyl module $`\mathbb{S}^{\mu}(\mathbb{C}^n)` are
highest weight vectors*: every transvection $`x_{ij}(c)` with $`i < j` fixes each vector of the
weight of the shape {lean}`μ`. -/
theorem weylRepOfShape_apply_transvectionUnit_eq_self (μ : YoungDiagram)
    {i j : Fin n} (hij : i < j) {v : (weylModuleOfShape ℂ n μ).toSubmodule}
    (hv : v ∈ weightSpace (weylRepOfShape ℂ n μ) (weightOfShape n μ).val) (c : ℂ) :
    weylRepOfShape ℂ n μ (transvectionUnit hij.ne c) v = v :=
  (isPolynomialRep_weylRepOfShape n μ).isRationalRep.apply_transvectionUnit_eq_self_of_forall_sum_le
    (fun _ ha ↦ sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ha) hij hv c

section Field

variable (k : Type u) [Field k] [Algebra ℚ k]

/-! ## Distinct highest weights give non-isomorphic Weyl modules -/

/-- *Rational Weyl modules of distinct dominant weights are not isomorphic*: the dominant weight
is recovered from the representation as its highest weight. -/
theorem nonempty_equiv_rationalWeylRep_iff {l l' : DominantWeight n} :
    Nonempty ((rationalWeylRep k n l).Equiv (rationalWeylRep k n l')) ↔ l = l' := by
  refine ⟨fun ⟨e⟩ => Subtype.ext ?_, fun h => h ▸ ⟨.refl _⟩⟩
  exact e.eq_of_forall_sum_filter_lt_le (weightSpace_rationalWeylRep_self_ne_bot k l)
    (fun _ ha => sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot ha)
    (weightSpace_rationalWeylRep_self_ne_bot k l')
    (fun _ ha => sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot ha)

/-- *The rational Weyl modules of distinct dominant weights are non-isomorphic objects of
{name}`FDRep`.* -/
theorem nonempty_iso_rationalWeylFDRep_iff {l l' : DominantWeight n} :
    Nonempty (rationalWeylFDRep k n l ≅ rationalWeylFDRep k n l') ↔ l = l' := by
  refine ⟨fun ⟨i⟩ => (nonempty_equiv_rationalWeylRep_iff k).mp ⟨FDRep.isoToEquiv i⟩,
    fun h => h ▸ ⟨Iso.refl _⟩⟩

/-- *A Young diagram with at most {lean}`n` rows is recovered from its Weyl module*: a Weyl module
isomorphic to that of {lean}`μ` is the Weyl module of {lean}`μ` itself. The Weyl module of {lean}`μ`
is nonzero, so the other diagram has at most {lean}`n` rows as well, and the shape is then read off
as the highest weight. Without the row bound the statement fails, since all diagrams with more than
{lean}`n` rows have the zero Weyl module. -/
theorem nonempty_equiv_weylRepOfShape_iff {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    Nonempty ((weylRepOfShape k n μ).Equiv (weylRepOfShape k n ν)) ↔ μ = ν := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨.refl _⟩⟩
  have hν : ν.colLen 0 ≤ n := by
    have := nontrivial_weylModuleOfShape k n μ hμ
    have : Nontrivial (weylModuleOfShape k n ν).toSubmodule :=
      e.toLinearEquiv.symm.toEquiv.nontrivial
    refine not_lt.mp fun hn => Submodule.nontrivial_iff_ne_bot.mp this ?_
    rw [(weylModuleOfShape_eq_bot_iff k n ν).mpr hn, Subrepresentation.toSubmodule_bot]
  have h := e.eq_of_forall_sum_filter_lt_le
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot hμ)
    (fun _ ha => sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ha)
    (weightSpace_weylRepOfShape_weightOfShape_ne_bot hν)
    (fun _ ha => sum_le_sum_weightOfShape_of_weightSpace_weylRepOfShape_ne_bot ha)
  rw [← shape_weightOfShape hμ, ← shape_weightOfShape hν, Subtype.ext h]

/-- *A Young diagram with at most {lean}`n` rows is recovered from its Weyl module as an object of
{name}`FDRep`.* -/
theorem nonempty_iso_weylFDRepOfShape_iff {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    Nonempty (weylFDRepOfShape k n μ ≅ weylFDRepOfShape k n ν) ↔ μ = ν := by
  refine ⟨fun ⟨i⟩ => (nonempty_equiv_weylRepOfShape_iff k hμ).mp ⟨FDRep.isoToEquiv i⟩,
    fun h => h ▸ ⟨Iso.refl _⟩⟩

end Field

/-! ## The isomorphism class of a rational Weyl module -/

section Classes

variable (k : Type u) [Field k] [CharZero k]

/-- *The isomorphism class of the rational Weyl module $`V_{\lambda}` as a simple object of
{lean}`FDRep k (GL (Fin n) k)`*, in parallel with
{name (scope := "TauCeti.RepresentationTheory.Symmetric.Specht.Completeness")}`TauCeti.spechtModuleFDRepClass`.
Naming the class needs $`V_{\lambda}` to be simple, so the hypotheses are those of
{name}`TauCeti.isIrreducible_rationalWeylRep`: characteristic zero rather than a bare
$`\mathbb{Q}`-algebra structure. -/
noncomputable def rationalWeylFDRepClass (l : DominantWeight n) :
    SimpleFDRepClasses k (GL (Fin n) k) :=
  SimpleFDRepClasses.mk (rationalWeylFDRep k n l)

@[simp]
theorem rationalWeylFDRepClass_def (l : DominantWeight n) :
    rationalWeylFDRepClass k l = SimpleFDRepClasses.mk (rationalWeylFDRep k n l) :=
  (rfl)

/-- *$`\lambda \mapsto V_{\lambda}` is injective on isomorphism classes*: distinct dominant weights
of $`\operatorname{GL} n` name distinct isomorphism classes of irreducible rational representations.
This is the injectivity half of the highest-weight classification; that every irreducible rational
representation is some $`V_{\lambda}` is
{name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification")}`TauCeti.IsRationalRep.exists_nonempty_equiv_rationalWeylRep`.
-/
theorem rationalWeylFDRepClass_injective :
    Function.Injective (rationalWeylFDRepClass k (n := n)) := fun _ _ hl => by
  rw [rationalWeylFDRepClass_def, rationalWeylFDRepClass_def,
    SimpleFDRepClasses.mk_eq_mk_iff] at hl
  exact (nonempty_iso_rationalWeylFDRep_iff k).mp hl

/-- *Schur's lemma on rational Weyl modules*: over an algebraically closed characteristic-zero
field, $`\operatorname{Hom}(V_{\gamma}, V_{\sigma})` in {lean}`FDRep k (GL (Fin n) k)` has dimension
$`1` if $`\gamma = \sigma` and $`0` otherwise. -/
theorem finrank_hom_rationalWeylFDRep [IsAlgClosed k] (γ σ : DominantWeight n) :
    Module.finrank k (rationalWeylFDRep k n γ ⟶ rationalWeylFDRep k n σ) =
      if γ = σ then 1 else 0 := by
  classical
  rw [FDRep.finrank_hom_simple_simple, if_congr (nonempty_iso_rationalWeylFDRep_iff k) rfl rfl]

end Classes

end TauCeti
