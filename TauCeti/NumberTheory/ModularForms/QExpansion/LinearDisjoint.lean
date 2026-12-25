/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of linear relations to the coefficient field

Let $`X` be the compactified quotient of a discrete subgroup of
$`\operatorname{PSL}(2, \mathbb{R})`, let $`D` be a cusp datum and let $`K` be a subfield of
$`\mathbb{C}`. The meromorphic functions on $`X` whose Laurent $`q`-expansion at $`D` has all its
coefficients in $`K` form the subfield $`\operatorname{coeffSubfield}(D, K)` of the
function field $`M(X)`. This file proves the rationality comparison between this subfield and the
complex constants: *$`\operatorname{coeffSubfield}(D, K)` and $`\mathbb{C}` are linearly disjoint
over $`K`* inside $`M(X)`. Equivalently, functions with coefficients in $`K` that are linearly
independent over $`K` stay linearly independent over $`\mathbb{C}`, so that
$`\mathbb{C} \otimes_{K} \operatorname{coeffSubfield}(D, K) \to M(X)` is injective.

The proof descends linear relations coefficientwise. If $`\sum_i c_i F_i = 0` with
$`c_i \in \mathbb{C}` and every $`F_i` has its coefficients in $`K`, then applying a $`K`-linear
functional $`\varphi : \mathbb{C} \to K` to every coefficient of the expansion of $`\sum_i c_i F_i`
gives the expansion of $`\sum_i \varphi(c_i) F_i`, since $`\varphi(c_i a_i) = a_i \varphi(c_i)` for
$`a_i \in K`. By the $`q`-expansion principle $`\sum_i \varphi(c_i) F_i = 0`, and since the
functionals $`\varphi` separate the points of $`\mathbb{C}`, a relation over $`\mathbb{C}` among
functions linearly independent over $`K` is trivial.

For the principal congruence subgroup $`\Gamma(N)`, its cusp $`\infty` and
$`K = \mathbb{Q}(\zeta_N)`, this compares the field $`F_N` of modular functions of level $`N` with
coefficients in $`\mathbb{Q}(\zeta_N)` with the full function field of $`X(N)`. Together with
{name}`IntermediateField.LinearDisjoint.lift_rank_le_lift_rank_adjoin_algebraMap`, applied to the
field $`C = \mathbb{Q}(\zeta_N)(j)`, it bounds the degree of $`F_N` over $`\mathbb{Q}(\zeta_N)(j)`
by the degree of the function field of $`X(N)` over $`\mathbb{C}(j)`. This is the degree comparison
by which $`F_N` is identified with the field generated over $`\mathbb{Q}(\zeta_N)(j)` by explicit
modular functions.

## Main declarations

* {forward}`Subgroup.CompactifiedQuotient.coeffIntermediateField`: the subfield
  $`\operatorname{coeffSubfield}(D, K)` as an intermediate field of $`M(X) / K`.
* {forward}`Subgroup.CompactifiedQuotient.sum_apply_smul_eq_zero_of_mem_coeffSubfield`: a linear
  relation over $`\mathbb{C}` among functions with coefficients in $`K` descends along every
  $`K`-linear functional $`\mathbb{C} \to K`.
* {forward}`Subgroup.CompactifiedQuotient.linearDisjoint_coeffIntermediateField`:
  $`\operatorname{coeffSubfield}(D, K)` and $`\mathbb{C}` are linearly disjoint over $`K`.
* {forward}`Subgroup.CompactifiedQuotient.linearDisjoint_fieldRange_coeffIntermediateField`: the
  same, in the form taken by the lemmas on linearly disjoint extensions of constants.
* {forward}`Subgroup.CompactifiedQuotient.linearIndependent_of_mem_coeffSubfield`: functions with
  coefficients in $`K` that are linearly independent over $`K` are linearly independent over
  $`\mathbb{C}`.

## References

* Goro Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton
  University Press, 1971, §6.1 (the linear disjointness of the field of modular functions with
  coefficients in a subfield of $`\mathbb{C}` from $`\mathbb{C}`).
-/

public noncomputable section

open TauCeti.RiemannSurface
open scoped MatrixGroups

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] (D : Γ.CuspDatum) (K : Subfield ℂ)

/-- The meromorphic functions on the compactified quotient whose Laurent $`q`-expansion at {lean}`D`
has all its coefficients in the subfield {lean}`K` of $`\mathbb{C}`, as an intermediate field of the
function field over {lean}`K`. Its underlying subfield is
{lean}`Subgroup.CompactifiedQuotient.coeffSubfield D K`. -/
def coeffIntermediateField : IntermediateField K (MeromorphicFunction Γ.CompactifiedQuotient) :=
  (coeffSubfield D K).toIntermediateField fun c ↦ (algebraMap_mem_coeffSubfield D).mpr c.property

variable {D K}

/-- A meromorphic function lies in {lean}`coeffIntermediateField D K` exactly when it lies in
{lean}`coeffSubfield D K`. -/
@[simp]
theorem mem_coeffIntermediateField {F : MeromorphicFunction Γ.CompactifiedQuotient} :
    F ∈ coeffIntermediateField D K ↔ F ∈ coeffSubfield D K :=
  Iff.rfl

variable (D K) in
/-- The underlying subfield of {lean}`coeffIntermediateField D K` is {lean}`coeffSubfield D K`. -/
@[simp]
theorem toSubfield_coeffIntermediateField :
    (coeffIntermediateField D K).toSubfield = coeffSubfield D K :=
  Subfield.ext fun _ ↦ mem_coeffIntermediateField

/-- *Descent of linear relations along functionals.* Let {lean}`F` be a family of meromorphic
functions whose Laurent $`q`-expansions at {lean}`D` have their coefficients in {lean}`K`. If
$`\sum_i c_i F_i = 0` with complex coefficients $`c_i`, then $`\sum_i \varphi(c_i) F_i = 0` for
every {lean}`K`-linear map $`\varphi : \mathbb{C} \to K`. -/
theorem sum_apply_smul_eq_zero_of_mem_coeffSubfield {ι : Type*} (s : Finset ι)
    {F : ι → MeromorphicFunction Γ.CompactifiedQuotient} (hF : ∀ i, F i ∈ coeffSubfield D K)
    {c : ι → ℂ} (hc : ∑ i ∈ s, c i • F i = 0) (φ : ℂ →ₗ[K] K) :
    ∑ i ∈ s, φ (c i) • F i = 0 := by
  -- the coefficients of the expansions of the `Fᵢ`, as elements of `K`
  let a (i : ι) (n : ℤ) : K :=
    ⟨(laurentQExpansion D (F i)).coeff n, (mem_coeffSubfield D).mp (hF i) n⟩
  have hexp (x : ι → ℂ) (n : ℤ) :
      (laurentQExpansion D (∑ i ∈ s, x i • F i)).coeff n = ∑ i ∈ s, x i * a i n := by
    simp only [map_sum, HahnSeries.coeff_sum, a, Algebra.smul_def, map_mul, AlgHom.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      Algebra.algebraMap_self, RingHom.id_apply]
  -- `φ (cᵢ) aᵢ = φ (cᵢ aᵢ)`, since `φ` is `K`-linear
  have hφ (n : ℤ) : ∑ i ∈ s, φ (c i) * a i n = φ (∑ i ∈ s, c i * a i n) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (c i), ← smul_eq_mul (a i n : ℂ), ← Subfield.smul_def, φ.map_smul, smul_eq_mul,
      mul_comm]
  refine laurentQExpansion_injective D ?_
  ext n
  have h := congrArg (fun G ↦ (laurentQExpansion D G).coeff n) hc
  simp only [hexp, map_zero, HahnSeries.coeff_zero] at h
  rw [Finset.sum_congr rfl fun i _ ↦ Subfield.smul_def (φ (c i)) (F i), hexp, map_zero,
    HahnSeries.coeff_zero]
  exact_mod_cast (hφ n).trans (by rw [h, map_zero])

/-- *Linear disjointness from the constants.* The meromorphic functions whose Laurent
$`q`-expansions at {lean}`D` have their coefficients in {lean}`K` and the complex constants are
linearly disjoint over {lean}`K` inside the function field of the compactified quotient. -/
theorem linearDisjoint_coeffIntermediateField : (coeffIntermediateField D K).LinearDisjoint ℂ := by
  let a := Module.Basis.ofVectorSpace K (coeffIntermediateField D K)
  refine .of_basis_left a (linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_)
  refine (Module.forall_dual_apply_eq_zero_iff K (c i)).mp fun φ ↦ ?_
  have h := sum_apply_smul_eq_zero_of_mem_coeffSubfield s (fun j ↦ (a j).property) hc φ
  exact linearIndependent_iff'.mp a.linearIndependent s (φ ∘ c)
    (Subtype.ext (by simpa using h)) i hi

/-- *Linear disjointness from the constants*, in the form taken by the lemmas on linearly disjoint
extensions of constants: the image of $`\mathbb{C}` in the function field and the functions whose
Laurent $`q`-expansions at {lean}`D` have their coefficients in {lean}`K` are linearly disjoint over
{lean}`K`. With {name}`IntermediateField.LinearDisjoint.lift_rank_le_lift_rank_adjoin_algebraMap`
this bounds the degree of these functions over a field $`C` between {lean}`K` and them by the degree
of the function field over the field generated by $`\mathbb{C}` and $`C`. -/
theorem linearDisjoint_fieldRange_coeffIntermediateField :
    IntermediateField.LinearDisjoint
      (IsScalarTower.toAlgHom K ℂ (MeromorphicFunction Γ.CompactifiedQuotient)).fieldRange
      (coeffIntermediateField D K) := by
  refine .symm' ?_
  have h : (IsScalarTower.toAlgHom K (coeffIntermediateField D K) _).fieldRange =
      coeffIntermediateField D K := by
    ext F
    simp
  rw [h]
  exact linearDisjoint_coeffIntermediateField

/-- *Linear independence over $`\mathbb{C}`.* Meromorphic functions whose Laurent $`q`-expansions at
{lean}`D` have their coefficients in {lean}`K` and that are linearly independent over {lean}`K` are
linearly independent over $`\mathbb{C}`. -/
theorem linearIndependent_of_mem_coeffSubfield {ι : Type*}
    {F : ι → MeromorphicFunction Γ.CompactifiedQuotient} (hF : ∀ i, F i ∈ coeffSubfield D K)
    (hli : LinearIndependent K F) : LinearIndependent ℂ F :=
  linearDisjoint_coeffIntermediateField.linearIndependent_left
    (a := fun i ↦ (⟨F i, hF i⟩ : coeffIntermediateField D K))
    (.of_comp (coeffIntermediateField D K).val.toLinearMap hli)

end Subgroup.CompactifiedQuotient
