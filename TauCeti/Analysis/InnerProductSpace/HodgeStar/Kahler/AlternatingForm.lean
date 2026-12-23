/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Primitive
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Algebra.DirectSum.Internal
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lefschetz operators on alternating forms

Let $`V` be a finite-dimensional real inner product space with an orthogonal almost complex
structure $`J` of complex dimension $`n`, and let $`\omega(u, w) = \langle J(u), w \rangle` be its
Kähler form, the alternating two-form of the Kähler two-vector
{name}`TauCeti.AlmostComplexStructure.kahlerForm`. At a point of a Hermitian manifold, $`V` is the
tangent space and the continuous alternating forms on $`V` with real values and $`k` arguments are
the fibres of the bundle of $`k`-forms. This file carries the pointwise Lefschetz algebra of
$`\bigwedge V` to these fibres along the musical identification
{name}`TauCeti.alternatingFormEquiv`, which turns the inner product of $`\bigwedge^k V` into the
pointwise inner product of forms {name}`TauCeti.alternatingFormInner` and the exterior product into
the wedge product of forms.

* The *Lefschetz operator* on forms ({forward}`TauCeti.AlmostComplexStructure.formLefschetz`) is
  $`L \alpha = \alpha \land \omega`, and its powers
  ({forward}`TauCeti.AlmostComplexStructure.formLefschetzPow`) are
  $`L^j \alpha = \alpha \land \omega^j`, with $`\omega^j` the wedge power
  {name}`ContinuousAlternatingMap.wedgePow`.
* The *dual Lefschetz operator* $`\Lambda`
  ({forward}`TauCeti.AlmostComplexStructure.formDualLefschetz`) is the adjoint of $`L` for the inner
  product of forms, and is the contraction with $`\omega`:
  $`\Lambda \alpha = \frac{1}{2} \sum_i \iota_{J b_i} \iota_{b_i} \alpha` for every orthonormal
  basis $`b`. On two-forms, $`\Lambda \beta = \langle\omega, \beta\rangle`.
* They satisfy $`[\Lambda, L] = (n - k) \operatorname{Id}` on $`k`-forms, and *pointwise hard
  Lefschetz* holds: $`L^j` is injective on $`k`-forms when $`k + j \le n`, and $`L^{n-k}` is a
  linear isomorphism from $`k`-forms onto $`(2n - k)`-forms.
* The *primitive forms* ({forward}`TauCeti.AlmostComplexStructure.formPrimitive`) are the kernel of
  $`L^{n+1-k}`, equivalently, in degrees at least two, the kernel of $`\Lambda`. The *Lefschetz
  decomposition* writes every $`k`-form uniquely as $`\sum_i \omega^i \land p_i` with $`p_i`
  primitive ({forward}`TauCeti.AlmostComplexStructure.isInternal_formLefschetzSummand`), the
  summands being pairwise orthogonal.

These are the operators $`L = \omega \land \cdot` and $`\Lambda` acting on differential forms of a
Hermitian manifold: the commutator $`[\Lambda, L]` and the primitive decomposition hold pointwise,
using no closedness of $`\omega`, while on a compact Kähler manifold, where $`L` and $`\Lambda`
commute with the Laplacian, the pointwise isomorphism $`L^{n-k}` is what passes to harmonic forms in
the hard Lefschetz theorem.

## Implementation notes

The operators are defined by conjugating the operators on exterior powers
({name}`TauCeti.AlmostComplexStructure.lefschetz`,
{name}`TauCeti.AlmostComplexStructure.dualLefschetz`,
{name}`TauCeti.AlmostComplexStructure.lefschetzPow`) with {name}`TauCeti.alternatingFormEquiv`,
through {name}`LinearEquiv.arrowCongr`. The formulas $`L \alpha = \alpha \land \omega` and
$`L^j \alpha = \alpha \land \omega^j` then follow from {name}`TauCeti.alternatingFormEquiv_wedge`
and the expressions of $`L` and $`L^j` on $`\bigwedge V` as wedges with $`\omega` and $`\omega^j` on
the right ({name}`TauCeti.AlmostComplexStructure.lefschetz_eq_wedge`,
{name}`TauCeti.AlmostComplexStructure.lefschetzPow_eq_wedge`), which hold because $`\omega` is
central; the wedge with $`\omega` on the right lands in degree $`k + 2` without a reindexing of the
arguments.

## References

* D. Huybrechts, _Complex Geometry: An Introduction_, Springer (2005), §1.2 and §3.1.
* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley (1978), Chapter 0, §7.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.AlmostComplexStructure

variable (J : AlmostComplexStructure V)

/-! ### The Lefschetz operator and its powers -/

/-- The *Lefschetz operator on alternating forms*, $`L \alpha = \alpha \land \omega` with $`\omega`
the Kähler form of {lean}`J` ({forward}`TauCeti.AlmostComplexStructure.formLefschetz_apply`): the
Lefschetz operator {name}`TauCeti.AlmostComplexStructure.lefschetz` of $`\bigwedge V`, transported
to forms along {name}`TauCeti.alternatingFormEquiv`. -/
def formLefschetz (k : ℕ) : (V [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin (k + 2)]→L[ℝ] ℝ :=
  (alternatingFormEquiv V k).arrowCongr (alternatingFormEquiv V (k + 2)) (J.lefschetz k)

/-- The Lefschetz operator on forms is the Lefschetz operator of $`\bigwedge V` on the form of a
{lean}`k`-vector. -/
@[simp]
theorem formLefschetz_alternatingFormEquiv (k : ℕ) (x : ⋀[ℝ]^k V) :
    J.formLefschetz k (alternatingFormEquiv V k x) =
      alternatingFormEquiv V (k + 2) (J.lefschetz k x) := by
  simp [formLefschetz]

/-- The Lefschetz operator on forms is the Lefschetz operator of $`\bigwedge V` conjugated by the
musical identification. -/
private theorem coe_formLefschetz (k : ℕ) :
    ⇑(J.formLefschetz k) =
      alternatingFormEquiv V (k + 2) ∘ J.lefschetz k ∘ (alternatingFormEquiv V k).symm :=
  funext fun _ ↦ LinearEquiv.arrowCongr_apply _ _ _ _

/-- *The Lefschetz operator is the wedge with the Kähler form*: $`L \alpha = \alpha \land \omega`,
where $`\omega(u, w) = \langle J(u), w \rangle` for orthogonal {lean}`J`. -/
theorem formLefschetz_apply (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formLefschetz k α = α.wedge (alternatingFormEquiv V 2 J.kahlerForm) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetz_alternatingFormEquiv, lefschetz_eq_wedge, alternatingFormEquiv_wedge]

/-- The *powers of the Lefschetz operator on alternating forms*,
$`L^j \alpha = \alpha \land \omega^j`
({forward}`TauCeti.AlmostComplexStructure.formLefschetzPow_apply`): the powers
{name}`TauCeti.AlmostComplexStructure.lefschetzPow` of the Lefschetz operator of $`\bigwedge V`,
transported to forms. -/
def formLefschetzPow (j k : ℕ) : (V [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin (k + 2 * j)]→L[ℝ] ℝ :=
  (alternatingFormEquiv V k).arrowCongr (alternatingFormEquiv V (k + 2 * j)) (J.lefschetzPow j k)

/-- The powers of the Lefschetz operator on forms are those of $`\bigwedge V` on the form of a
{lean}`k`-vector. -/
@[simp]
theorem formLefschetzPow_alternatingFormEquiv (j k : ℕ) (x : ⋀[ℝ]^k V) :
    J.formLefschetzPow j k (alternatingFormEquiv V k x) =
      alternatingFormEquiv V (k + 2 * j) (J.lefschetzPow j k x) := by
  simp [formLefschetzPow]

/-- The powers of the Lefschetz operator on forms are those of $`\bigwedge V` conjugated by the
musical identification. -/
private theorem coe_formLefschetzPow (j k : ℕ) :
    ⇑(J.formLefschetzPow j k) =
      alternatingFormEquiv V (k + 2 * j) ∘ J.lefschetzPow j k ∘ (alternatingFormEquiv V k).symm :=
  funext fun _ ↦ LinearEquiv.arrowCongr_apply _ _ _ _

/-- The form of the power $`\omega^j \in \bigwedge^{2j} V` of the Kähler two-vector
({name}`TauCeti.AlmostComplexStructure.kahlerFormPow`) is the wedge power $`\omega^j` of the Kähler
two-form, the power from which the normalized Kähler power
{name (scope := "TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Power")}`TauCeti.AlmostComplexStructure.kahlerPowerForm`
is built. -/
theorem alternatingFormEquiv_kahlerFormPow (j : ℕ) :
    alternatingFormEquiv V (2 * j) (J.kahlerFormPow j) =
      (alternatingFormEquiv V 2 J.kahlerForm).wedgePow j := by
  induction j with
  | zero =>
    ext v
    -- `ω⁰ = 1` is the empty wedge, whose Gram determinant with itself is `1`.
    have h : J.kahlerFormPow 0 = ιMulti ℝ (2 * 0) v := Subtype.ext (by simp)
    rw [alternatingFormEquiv_apply, h, inner_ιMulti_ιMulti]
    simp
  | succ j ih =>
    -- `⋀²⁽ʲ⁺¹⁾ V` and `⋀²ʲ⁺² V` agree because `2 * (j + 1)` reduces definitionally to
    -- `2 * j + 2`, the same reduction `ContinuousAlternatingMap.wedgePow_succ` uses.
    have h : J.kahlerFormPow (j + 1) =
        exteriorPower.wedge ℝ V (2 * j) 2 (J.kahlerFormPow j) J.kahlerForm :=
      Subtype.ext (by rw [coe_kahlerFormPow, coe_wedge, coe_kahlerFormPow, pow_succ])
    rw [h]
    refine (alternatingFormEquiv_wedge (J.kahlerFormPow j) J.kahlerForm).trans ?_
    rw [ih, ContinuousAlternatingMap.wedgePow_succ, ContinuousAlternatingMap.wedge_def]

/-- *The powers of the Lefschetz operator are wedges with the powers of the Kähler form*:
$`L^j \alpha = \alpha \land \omega^j`, with $`\omega^j` the wedge power
{name}`ContinuousAlternatingMap.wedgePow`. -/
theorem formLefschetzPow_apply (j k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formLefschetzPow j k α =
      α.wedge ((alternatingFormEquiv V 2 J.kahlerForm).wedgePow j) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetzPow_alternatingFormEquiv, lefschetzPow_eq_wedge, alternatingFormEquiv_wedge,
    alternatingFormEquiv_kahlerFormPow]

/-- $`L^0` is the identity on forms. -/
theorem formLefschetzPow_zero_apply (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formLefschetzPow 0 k α = α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetzPow_alternatingFormEquiv]
  exact congrArg (alternatingFormEquiv V k) (Subtype.ext (J.coe_lefschetzPow_zero_apply k x))

/-- $`L^{j+1} = L \circ L^j` on forms. -/
theorem formLefschetzPow_succ_apply (j k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formLefschetzPow (j + 1) k α = J.formLefschetz (k + 2 * j) (J.formLefschetzPow j k α) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetzPow_alternatingFormEquiv, formLefschetzPow_alternatingFormEquiv,
    formLefschetz_alternatingFormEquiv]
  exact congrArg (alternatingFormEquiv V _) (Subtype.ext (J.coe_lefschetzPow_succ_apply j k x))

/-! ### The dual Lefschetz operator -/

/-- The *dual Lefschetz operator on alternating forms* $`\Lambda`, the adjoint of the Lefschetz
operator $`L = \cdot \land \omega` for the inner product of forms
({forward}`TauCeti.AlmostComplexStructure.alternatingFormInner_formLefschetz_left`): the dual
Lefschetz operator {name}`TauCeti.AlmostComplexStructure.dualLefschetz` of $`\bigwedge V`,
transported to forms. -/
def formDualLefschetz (k : ℕ) : (V [⋀^Fin (k + 2)]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin k]→L[ℝ] ℝ :=
  (alternatingFormEquiv V (k + 2)).arrowCongr (alternatingFormEquiv V k) (J.dualLefschetz k)

/-- The dual Lefschetz operator on forms is the dual Lefschetz operator of $`\bigwedge V` on the
form of a $`(k + 2)`-vector. -/
@[simp]
theorem formDualLefschetz_alternatingFormEquiv (k : ℕ) (x : ⋀[ℝ]^(k + 2) V) :
    J.formDualLefschetz k (alternatingFormEquiv V (k + 2) x) =
      alternatingFormEquiv V k (J.dualLefschetz k x) := by
  simp [formDualLefschetz]

/-- *$`\Lambda` is the adjoint of $`L`* for the inner product of forms:
$`\langle L \alpha, \beta\rangle = \langle\alpha, \Lambda \beta\rangle`. -/
theorem alternatingFormInner_formLefschetz_left (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ)
    (β : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    alternatingFormInner V (k + 2) (J.formLefschetz k α) β =
      alternatingFormInner V k α (J.formDualLefschetz k β) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective β
  simp [alternatingFormInner_alternatingFormEquiv, inner_lefschetz_left]

/-- $`\langle\Lambda \beta, \alpha\rangle = \langle\beta, L \alpha\rangle`. -/
theorem alternatingFormInner_formDualLefschetz_left (k : ℕ) (β : V [⋀^Fin (k + 2)]→L[ℝ] ℝ)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (J.formDualLefschetz k β) α =
      alternatingFormInner V (k + 2) β (J.formLefschetz k α) := by
  rw [alternatingFormInner_comm, ← alternatingFormInner_formLefschetz_left,
    alternatingFormInner_comm]

/-- *$`\Lambda` is the contraction with the Kähler form*: in every orthonormal basis {lean}`b`,
$`\Lambda \alpha = \frac{1}{2} \sum_i \iota_{J b_i} \iota_{b_i} \alpha`, where $`\iota_u` is the
interior product by $`u`. -/
theorem formDualLefschetz_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (k : ℕ)
    (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    J.formDualLefschetz k α = (2⁻¹ : ℝ) • ∑ i, ((α.curryLeft (b i)).curryLeft (J (b i))) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective α
  simp [dualLefschetz_eq_sum J b, alternatingFormEquiv_koszulDifferential]

/-- *On two-forms, $`\Lambda` is the inner product with the Kähler form*:
$`\Lambda \beta = \langle\omega, \beta\rangle`, read as a constant function. -/
theorem formDualLefschetz_zero_apply (β : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 0 → V) :
    J.formDualLefschetz 0 β v =
      alternatingFormInner V 2 (alternatingFormEquiv V 2 J.kahlerForm) β := by
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V 2).surjective β
  simp [alternatingFormEquiv_apply, inner_dualLefschetz_left, lefschetz_zero_ιMulti,
    alternatingFormInner_alternatingFormEquiv, real_inner_comm]

/-! ### The commutator $`[\Lambda, L]` and pointwise hard Lefschetz -/

variable {J} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-- *$`[\Lambda, L] = (n - k) \operatorname{Id}` on {lean}`k`-forms* for $`k \ge 2`, where
$`\dim V = 2n`: for a $`(k + 2)`-form {lean}`α`,
$`\Lambda(L(\alpha)) - L(\Lambda(\alpha)) = (n - (k + 2)) \alpha`. -/
theorem formDualLefschetz_formLefschetz_sub_formLefschetz_formDualLefschetz (k : ℕ)
    (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    J.formDualLefschetz (k + 2) (J.formLefschetz (k + 2) α) -
        J.formLefschetz k (J.formDualLefschetz k α) =
      ((finrank ℝ V : ℝ) / 2 - (k + 2)) • α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective α
  simp only [formLefschetz_alternatingFormEquiv, formDualLefschetz_alternatingFormEquiv]
  rw [← map_sub, dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz hJ, map_smul]

/-- *$`\Lambda L = (n - k) \operatorname{Id}` on {lean}`k`-forms* for $`k < 2`, where
$`\dim V = 2n`: in these degrees $`\Lambda` vanishes, so the commutator $`[\Lambda, L]` is
$`\Lambda L`. -/
theorem formDualLefschetz_formLefschetz_of_lt_two {k : ℕ} (hk : k < 2)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formDualLefschetz k (J.formLefschetz k α) = ((finrank ℝ V : ℝ) / 2 - k) • α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetz_alternatingFormEquiv, formDualLefschetz_alternatingFormEquiv,
    dualLefschetz_lefschetz_of_lt_two hJ hk, map_smul]

/-- *$`L^j` is injective on {lean}`k`-forms for $`k + j \le n`*, the complex dimension. -/
theorem formLefschetzPow_injective {j k : ℕ} (h : k + j ≤ J.complexFinrank) :
    Function.Injective (J.formLefschetzPow j k) := by
  rw [coe_formLefschetzPow]
  exact (alternatingFormEquiv V (k + 2 * j)).injective.comp
    ((lefschetzPow_injective hJ h).comp (alternatingFormEquiv V k).symm.injective)

/-- *$`L` is injective on {lean}`k`-forms for $`k < n`*, the complex dimension. -/
theorem formLefschetz_injective {k : ℕ} (h : k + 1 ≤ J.complexFinrank) :
    Function.Injective (J.formLefschetz k) := by
  rw [coe_formLefschetz]
  exact (alternatingFormEquiv V (k + 2)).injective.comp
    ((lefschetz_injective hJ h).comp (alternatingFormEquiv V k).symm.injective)

/-- *Pointwise hard Lefschetz on forms.* For $`k + j = n`, the complex dimension, the power
$`L^j = \cdot \land \omega^j` is a linear isomorphism from {lean}`k`-forms onto $`(k + 2j)`-forms,
that is onto $`(2n - k)`-forms. -/
theorem formLefschetzPow_bijective {j k : ℕ} (h : k + j = J.complexFinrank) :
    Function.Bijective (J.formLefschetzPow j k) := by
  rw [coe_formLefschetzPow]
  exact (alternatingFormEquiv V (k + 2 * j)).bijective.comp
    ((lefschetzPow_bijective hJ h).comp (alternatingFormEquiv V k).symm.bijective)

omit hJ

/-! ### Primitive forms and the Lefschetz decomposition -/

variable (J) in
/-- The *primitive {lean}`k`-forms*: the forms of the primitive {lean}`k`-vectors
{name}`TauCeti.AlmostComplexStructure.primitive`, that is the kernel of $`L^{n+1-k}` on
{lean}`k`-forms ({forward}`TauCeti.AlmostComplexStructure.mem_formPrimitive_iff`), with $`n` the
complex dimension and truncated subtraction. In degrees $`k \ge 2` they are the forms killed by
$`\Lambda` ({forward}`TauCeti.AlmostComplexStructure.mem_formPrimitive_add_two_iff`). -/
def formPrimitive (k : ℕ) : Submodule ℝ (V [⋀^Fin k]→L[ℝ] ℝ) :=
  (J.primitive k).map (alternatingFormEquiv V k).toLinearMap

/-- The form of a {lean}`k`-vector is primitive exactly when the {lean}`k`-vector is. -/
@[simp]
theorem alternatingFormEquiv_mem_formPrimitive_iff {k : ℕ} {x : ⋀[ℝ]^k V} :
    alternatingFormEquiv V k x ∈ J.formPrimitive k ↔ x ∈ J.primitive k :=
  by simp [formPrimitive, Submodule.mem_map_equiv]

/-- *A {lean}`k`-form is primitive exactly when $`L^{n+1-k}` kills it*:
$`\alpha \land \omega^{n+1-k} = 0`. -/
theorem mem_formPrimitive_iff {k : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℝ} :
    α ∈ J.formPrimitive k ↔ J.formLefschetzPow (J.complexFinrank + 1 - k) k α = 0 := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [alternatingFormEquiv_mem_formPrimitive_iff, mem_primitive_iff,
    formLefschetzPow_alternatingFormEquiv, LinearEquiv.map_eq_zero_iff]

/-- *There are no nonzero primitive {lean}`k`-forms in degrees $`k > n`*, the complex dimension. -/
theorem formPrimitive_eq_bot {k : ℕ} (hk : J.complexFinrank < k) : J.formPrimitive k = ⊥ := by
  simp [formPrimitive, primitive_eq_bot hk]

/-- *Every {lean}`k`-form of degree $`k < 2` is primitive.* -/
theorem formPrimitive_eq_top_of_lt_two {k : ℕ} (hk : k < 2) : J.formPrimitive k = ⊤ := by
  simp [formPrimitive, primitive_eq_top_of_lt_two hk, Submodule.map_top]

include hJ in
/-- *A $`(k + 2)`-form is primitive exactly when $`\Lambda` kills it.* -/
theorem mem_formPrimitive_add_two_iff {k : ℕ} {α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ} :
    α ∈ J.formPrimitive (k + 2) ↔ J.formDualLefschetz k α = 0 := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective α
  simp [mem_primitive_add_two_iff hJ]

variable (J) in
/-- The *Lefschetz summand* $`L^i P^{k-2i}` of the {lean}`k`-forms: the forms $`p \land \omega^i`
with $`p` a primitive $`(k - 2i)`-form, transported from
{name}`TauCeti.AlmostComplexStructure.lefschetzSummand`. -/
def formLefschetzSummand (k i : ℕ) : Submodule ℝ (V [⋀^Fin k]→L[ℝ] ℝ) :=
  (J.lefschetzSummand k i).map (alternatingFormEquiv V k).toLinearMap

/-- A $`(j + 2i)`-form lies in the Lefschetz summand $`L^i P^j` exactly when it is
$`L^i p = p \land \omega^i` for a primitive {lean}`j`-form $`p`. -/
theorem mem_formLefschetzSummand_add_iff {i j : ℕ} {α : V [⋀^Fin (j + 2 * i)]→L[ℝ] ℝ} :
    α ∈ J.formLefschetzSummand (j + 2 * i) i ↔
      ∃ p ∈ J.formPrimitive j, J.formLefschetzPow i j p = α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (j + 2 * i)).surjective α
  simp only [formLefschetzSummand, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    mem_lefschetzSummand_add_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨alternatingFormEquiv V j p, by simpa using hp, by simp⟩
  · rintro ⟨q, hq, hqx⟩
    obtain ⟨p, rfl⟩ := (alternatingFormEquiv V j).surjective q
    exact ⟨p, by simpa using hq,
      (alternatingFormEquiv V (j + 2 * i)).injective (by simpa using hqx)⟩

/-- $`L^i` maps a primitive {lean}`j`-form into the Lefschetz summand $`L^i P^j` of the
$`(j + 2i)`-forms. -/
theorem formLefschetzPow_mem_formLefschetzSummand {i j : ℕ} {p : V [⋀^Fin j]→L[ℝ] ℝ}
    (hp : p ∈ J.formPrimitive j) :
    J.formLefschetzPow i j p ∈ J.formLefschetzSummand (j + 2 * i) i :=
  mem_formLefschetzSummand_add_iff.mpr ⟨p, hp, rfl⟩

/-- The summand $`L^i P^{k-2i}` of the {lean}`k`-forms is zero when $`2i > k`. -/
theorem formLefschetzSummand_eq_bot {k i : ℕ} (h : k < 2 * i) : J.formLefschetzSummand k i = ⊥ := by
  simp [formLefschetzSummand, lefschetzSummand_eq_bot h]

/-- The summand $`L^0 P^k` is the space of primitive {lean}`k`-forms. -/
@[simp]
theorem formLefschetzSummand_zero (k : ℕ) : J.formLefschetzSummand k 0 = J.formPrimitive k := by
  simp [formLefschetzSummand, formPrimitive]

include hJ in
/-- *The Lefschetz summands of the {lean}`k`-forms are pairwise orthogonal* for the inner product of
forms. -/
theorem alternatingFormInner_eq_zero_of_mem_formLefschetzSummand {k i i' : ℕ} (h : i ≠ i')
    {α β : V [⋀^Fin k]→L[ℝ] ℝ} (hα : α ∈ J.formLefschetzSummand k i)
    (hβ : β ∈ J.formLefschetzSummand k i') : alternatingFormInner V k α β = 0 := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hα
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hβ
  rw [LinearEquiv.coe_toLinearMap, alternatingFormInner_alternatingFormEquiv]
  exact (isOrtho_lefschetzSummand hJ h).inner_eq hx hy

include hJ in
/-- *The Lefschetz decomposition of alternating forms* $`\Lambda^k = \bigoplus_i L^i P^{k-2i}`:
every {lean}`k`-form is uniquely a sum $`\sum_i p_i \land \omega^i` of forms of the Lefschetz
summands, which are moreover pairwise orthogonal
({name}`TauCeti.AlmostComplexStructure.alternatingFormInner_eq_zero_of_mem_formLefschetzSummand`).
-/
theorem isInternal_formLefschetzSummand (k : ℕ) :
    DirectSum.IsInternal (J.formLefschetzSummand k) :=
  (isInternal_lefschetzSummand hJ k).map_linearEquiv (alternatingFormEquiv V k)

end TauCeti.AlmostComplexStructure
