/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Quadratic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Change
public import TauCeti.NumberTheory.BinaryQuadraticForm.Root
public import TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex submodules and lattices attached to binary quadratic forms

For an integral binary quadratic form $`f = (a, b, c)` of nonpositive discriminant $`D \le 0`,
{name}`QuadraticAlgebra.complexEmbedding` maps $`(-b + \omega) / 2` to
$`(-b + \sqrt{-D} \cdot i) / 2` and sends the order module
{name}`TauCeti.BinaryQuadraticForm.orderIdeal` of $`f` and $`D` to the $`\mathbb{Z}`-submodule
$`\operatorname{complexOrderIdeal}(f, D) = a \mathbb{Z} + ((-b + \sqrt{-D} \cdot i) / 2) \mathbb{Z} \subseteq \mathbb{C}`
({forward (full := TauCeti.BinaryQuadraticForm.equivComplexOrderIdeal)}`equivComplexOrderIdeal` for
$`D < 0`), on which $`\operatorname{complexOrder}(D)` acts by multiplication
({forward (full := TauCeti.BinaryQuadraticForm.complexOrder_le_leftOrder_complexOrderIdeal)}`complexOrder_le_leftOrder_complexOrderIdeal`).

When $`f \in \operatorname{posDef}(n)` ($`n > 0`, $`D = -n`), the embedded generator equals
$`a \cdot \operatorname{root}(f)`
({forward (full := TauCeti.BinaryQuadraticForm.complexEmbedding_idealGenerator_posDef)}`complexEmbedding_idealGenerator_posDef`),
so $`\operatorname{complexOrderIdeal}(f, -n)` is the lattice of
$`a \bullet \operatorname{periodPair}(\operatorname{root}(f))`
({forward (full := TauCeti.BinaryQuadraticForm.complexOrderIdeal_eq_lattice_smul_periodPair_root)}`complexOrderIdeal_eq_lattice_smul_periodPair_root`),
and $`\operatorname{leftOrder}(\mathbb{Z} \cdot \operatorname{root}(f) + \mathbb{Z})` equals
$`\operatorname{complexOrder}(\operatorname{discrim}(\operatorname{primPart}(f)))`
({forward (full := TauCeti.BinaryQuadraticForm.leftOrder_lattice_periodPair_root_eq_complexOrder_discrim_primPart)}`leftOrder_lattice_periodPair_root_eq_complexOrder_discrim_primPart`),
giving primitivity and CM upper-half-plane characterizations
({forward (full := TauCeti.BinaryQuadraticForm.leftOrder_lattice_periodPair_eq_complexOrder_iff)}`leftOrder_lattice_periodPair_eq_complexOrder_iff`)
as well as
$`\operatorname{leftOrder}(\operatorname{complexOrderIdeal}(f, D)) = \operatorname{complexOrder}(\operatorname{discrim}(\operatorname{primPart}(f)))`
and
$`\operatorname{leftOrder}(\operatorname{complexOrderIdeal}(f, D)) = \operatorname{complexOrder}(D) \iff \operatorname{IsPrimitive}(f)`
for any integral form $`f` of negative discriminant $`D < 0`
({forward (full := TauCeti.BinaryQuadraticForm.leftOrder_complexOrderIdeal_eq_complexOrder_discrim_primPart)}`leftOrder_complexOrderIdeal_eq_complexOrder_discrim_primPart`,
{forward (full := TauCeti.BinaryQuadraticForm.leftOrder_complexOrderIdeal_eq_complexOrder_iff_isPrimitive)}`leftOrder_complexOrderIdeal_eq_complexOrder_iff_isPrimitive`).
Under $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`,
$`\operatorname{idealChangeFactor}(f, -n, \gamma)` embeds to
$`\operatorname{conj}(\operatorname{denom}(\gamma, \operatorname{root}(f)))`
({forward (full := TauCeti.BinaryQuadraticForm.complexEmbedding_idealChangeFactor_posDef)}`complexEmbedding_idealChangeFactor_posDef`),
giving $`\operatorname{SL}(2, \mathbb{Z})`-equivariance
({forward (full := TauCeti.BinaryQuadraticForm.complexOrderIdeal_smul)}`complexOrderIdeal_smul`,
{forward (full := TauCeti.BinaryQuadraticForm.complexOrderIdeal_smul_posDef)}`complexOrderIdeal_smul_posDef`).

## Main definitions

* {forward}`TauCeti.BinaryQuadraticForm.complexOrderIdeal`: the $`\mathbb{Z}`-submodule
  $`a \mathbb{Z} + ((-b + \sqrt{-D} \cdot i) / 2) \mathbb{Z} \subseteq \mathbb{C}` attached to a
  form $`f` of discriminant $`D \le 0`.
* {forward}`TauCeti.BinaryQuadraticForm.equivComplexOrderIdeal`: a $`\mathbb{Z}`-linear equivalence
  between $`\operatorname{orderIdeal}(f, D)` and $`\operatorname{complexOrderIdeal}(f, D)` for
  $`D < 0`.

## Main results

* {forward}`TauCeti.BinaryQuadraticForm.complexOrder_le_leftOrder_complexOrderIdeal`:
  $`\operatorname{complexOrder}(D)` is contained in
  $`\operatorname{leftOrder}(\operatorname{complexOrderIdeal}(f, D))`.
* {forward}`TauCeti.BinaryQuadraticForm.complexOrderIdeal_smul`,
  {forward}`TauCeti.BinaryQuadraticForm.complexOrderIdeal_smul_posDef`:
  $`\operatorname{SL}(2, \mathbb{Z})`-equivariance of
  {forward (full := TauCeti.BinaryQuadraticForm.complexOrderIdeal)}`complexOrderIdeal`.
* {forward}`TauCeti.BinaryQuadraticForm.complexOrderIdeal_eq_lattice_smul_periodPair_root`: for
  $`f : \operatorname{posDef}(n)`, $`\operatorname{complexOrderIdeal}(f, -n)` equals
  $`\operatorname{lattice}(a \bullet \operatorname{periodPair}(\operatorname{root}(f)))`.
* {forward}`TauCeti.BinaryQuadraticForm.leftOrder_lattice_periodPair_root_eq_complexOrder_discrim_primPart`,
  {forward}`TauCeti.BinaryQuadraticForm.leftOrder_complexOrderIdeal_eq_complexOrder_discrim_primPart`,
  {forward}`TauCeti.BinaryQuadraticForm.leftOrder_lattice_periodPair_root_eq_complexOrder_iff_isPrimitive`,
  {forward}`TauCeti.BinaryQuadraticForm.leftOrder_lattice_periodPair_eq_complexOrder_iff`,
  {forward}`TauCeti.BinaryQuadraticForm.leftOrder_complexOrderIdeal_eq_complexOrder_iff_isPrimitive`:
  exact multiplier orders of form roots, CM upper-half-plane points, and
  {forward (full := TauCeti.BinaryQuadraticForm.complexOrderIdeal)}`complexOrderIdeal`.
* {forward}`TauCeti.BinaryQuadraticForm.exists_root_eq_of_leftOrder_lattice_periodPair_ne_bot`: a
  point $`\tau` whose lattice $`\mathbb{Z} \tau + \mathbb{Z}` has a nontrivial multiplier order is
  the root of a primitive positive definite form, whose discriminant gives the multiplier order.
* {forward}`TauCeti.BinaryQuadraticForm.complexEmbedding_idealChangeFactor_posDef`: for
  $`f : \operatorname{posDef}(n)` and $`\gamma : \operatorname{SL}(2, \mathbb{Z})`,
  $`\operatorname{idealChangeFactor}(f, -n, \gamma)` embeds to
  $`\operatorname{conj}(\operatorname{denom}(\gamma, \operatorname{root}(f)))`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §7, Theorem 7.7, and §10–11.
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, Chapter II, §1.
-/

public noncomputable section

open Complex ComplexConjugate QuadraticAlgebra
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

section NonposDiscrim

/-- Under {name}`QuadraticAlgebra.complexEmbedding`,
$`\operatorname{idealGenerator}(f, D) = (-b + \omega) / 2` maps to $`(-b + \sqrt{-D} \cdot i) / 2`.
-/
@[simp] theorem complexEmbedding_idealGenerator (f : BinaryQuadraticForm ℤ) {D : ℤ}
    (ha : (D : ℚ) ≤ 0) :
    complexEmbedding ha (f.idealGenerator D) = (-(f.b : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2 := by
  rw [complexEmbedding_apply, idealGenerator_re, idealGenerator_im]; push_cast; ring

/-- *The complex $`\mathbb{Z}`-submodule attached to a binary quadratic form* of discriminant
$`D \le 0`: the image of the form module {lean}`f.orderIdeal D` in $`\mathbb{C}` under
{name}`QuadraticAlgebra.complexEmbedding` (a lattice in $`\mathbb{C}` when {lean}`f` is positive
definite, $`D < 0`). -/
def complexOrderIdeal (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0)
    (hf : f.discrim = D) : Submodule ℤ ℂ :=
  ((f.orderIdeal D hf).restrictScalars ℤ).map
    ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ).toLinearMap

/-- Definitional expansion of {name}`complexOrderIdeal`. -/
theorem complexOrderIdeal_def (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0)
    (hf : f.discrim = D) :
    f.complexOrderIdeal D hD0 hf =
      ((f.orderIdeal D hf).restrictScalars ℤ).map
        ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ).toLinearMap :=
  (rfl)

/-- {lean}`f.complexOrderIdeal D` is the $`\mathbb{Z}`-span of {lean}`f.a` and
$`(-b + \sqrt{-D} \cdot i) / 2`. -/
theorem complexOrderIdeal_eq_span (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0)
    (hf : f.discrim = D) :
    f.complexOrderIdeal D hD0 hf =
      Submodule.span ℤ ({(f.a : ℂ), (-(f.b : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2} : Set ℂ) := by
  rw [complexOrderIdeal_def, orderIdeal_restrictScalars, Submodule.map_span]
  congr 1; simp [Set.image_insert_eq]

/-- Membership in {lean}`f.complexOrderIdeal D` is an integral combination of {lean}`f.a` and
$`(-b + \sqrt{-D} \cdot i) / 2`. -/
theorem mem_complexOrderIdeal_iff (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0)
    (hf : f.discrim = D) {z : ℂ} :
    z ∈ f.complexOrderIdeal D hD0 hf ↔
      ∃ m k : ℤ, (m : ℂ) * f.a + k * ((-(f.b : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2) = z := by
  rw [complexOrderIdeal_eq_span, Submodule.mem_span_pair]; simp only [zsmul_eq_mul]

/-- The leading coefficient {lean}`f.a` belongs to {lean}`f.complexOrderIdeal D`. -/
@[simp] theorem a_mem_complexOrderIdeal (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0)
    (hf : f.discrim = D) : (f.a : ℂ) ∈ f.complexOrderIdeal D hD0 hf :=
  (mem_complexOrderIdeal_iff f D hD0 hf).mpr ⟨1, 0, by simp⟩

/-- The embedded second generator $`(-b + \sqrt{-D} \cdot i) / 2` belongs to
{lean}`f.complexOrderIdeal D`.
-/
@[simp] theorem neg_b_add_sqrt_neg_mul_I_div_two_mem_complexOrderIdeal
    (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0) (hf : f.discrim = D) :
    (-(f.b : ℂ) + (√(-(D : ℝ)) : ℂ) * I) / 2 ∈ f.complexOrderIdeal D hD0 hf :=
  (mem_complexOrderIdeal_iff f D hD0 hf).mpr ⟨0, 1, by simp⟩

/-- For $`D < 0`, an element of $`\mathbb{Q}(\sqrt{D})` maps into {lean}`f.complexOrderIdeal D`
under {name}`QuadraticAlgebra.complexEmbedding` if and only if it belongs to {lean}`f.orderIdeal D`.
-/
@[simp] theorem complexEmbedding_mem_complexOrderIdeal_iff (f : BinaryQuadraticForm ℤ)
    {D : ℤ} {ha : (D : ℚ) ≤ 0} {hD_le : D ≤ 0} (hD0 : D < 0) (hf : f.discrim = D)
    {z : QuadraticAlgebra ℚ (D : ℚ) 0} :
    complexEmbedding ha z ∈ f.complexOrderIdeal D hD_le hf ↔ z ∈ f.orderIdeal D hf := by
  rw [complexOrderIdeal_def, Submodule.mem_map]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ complexEmbedding_injective (by exact_mod_cast hD0) hwz ▸ hw,
    fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- For $`D < 0`, the distinguished complex embedding restricts to a $`\mathbb{Z}`-linear
equivalence {lean}`f.orderIdeal D hf ≃ₗ[ℤ] f.complexOrderIdeal D hD0.le hf`. -/
def equivComplexOrderIdeal (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D < 0)
    (hf : f.discrim = D) : f.orderIdeal D hf ≃ₗ[ℤ] f.complexOrderIdeal D hD0.le hf :=
  (((f.orderIdeal D hf).restrictScalarsEquiv ℤ).restrictScalars ℤ).symm.trans
    (((f.orderIdeal D hf).restrictScalars ℤ).equivMapOfInjective
      (((complexEmbedding (Int.cast_nonpos.mpr hD0.le)).restrictScalars ℤ).toLinearMap)
      (complexEmbedding_injective (by exact_mod_cast hD0)))

/-- Evaluation of {name}`equivComplexOrderIdeal` agrees with
{name}`QuadraticAlgebra.complexEmbedding`. -/
@[simp] theorem coe_equivComplexOrderIdeal_apply (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D < 0)
    (hf : f.discrim = D) (z : f.orderIdeal D hf) :
    (equivComplexOrderIdeal f D hD0 hf z : ℂ) =
      complexEmbedding (Int.cast_nonpos.mpr hD0.le) (z : QuadraticAlgebra ℚ (D : ℚ) 0) :=
  (rfl)

/-- Applying {name}`QuadraticAlgebra.complexEmbedding` after
{lean}`(equivComplexOrderIdeal f D hD0 hf).symm` recovers the complex element. -/
@[simp] theorem complexEmbedding_equivComplexOrderIdeal_symm (f : BinaryQuadraticForm ℤ) (D : ℤ)
    (hD0 : D < 0) (hf : f.discrim = D) (z : f.complexOrderIdeal D hD0.le hf) :
    complexEmbedding (Int.cast_nonpos.mpr hD0.le)
        ((equivComplexOrderIdeal f D hD0 hf).symm z : QuadraticAlgebra ℚ (D : ℚ) 0) = z := by
  rw [← coe_equivComplexOrderIdeal_apply f D hD0 hf, LinearEquiv.apply_symm_apply]

/-- Every element of {lean}`f.complexOrderIdeal D` lies in {lean}`QuadraticOrder.complexOrder D`. -/
theorem complexOrderIdeal_le_complexOrder (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0)
    (hf : f.discrim = D) :
    f.complexOrderIdeal D hD0 hf ≤ Subalgebra.toSubmodule
      (QuadraticOrder.complexOrder D hD0 (hf ▸ f.discrim_emod_four_eq_zero_or_one)) := by
  rintro z ⟨w, hw, rfl⟩
  rw [Subalgebra.mem_toSubmodule, QuadraticOrder.complexOrder_def, Subalgebra.mem_map]
  exact ⟨w, orderIdeal_le_order f D hf hw, rfl⟩

/-- The embedded quadratic order $`\operatorname{complexOrder}(D)` is contained in the multiplier
order of {lean}`f.complexOrderIdeal D`. -/
theorem complexOrder_le_leftOrder_complexOrderIdeal (f : BinaryQuadraticForm ℤ) (D : ℤ)
    (hD0 : D ≤ 0) (hf : f.discrim = D) :
    QuadraticOrder.complexOrder D hD0 (hf ▸ f.discrim_emod_four_eq_zero_or_one) ≤
      (f.complexOrderIdeal D hD0 hf).leftOrder := by
  intro x hx
  rw [QuadraticOrder.complexOrder_def, Subalgebra.mem_map] at hx
  rcases hx with ⟨r, hr, rfl⟩
  rw [Submodule.mem_leftOrder_iff]
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨r * w, ?_, map_mul ((complexEmbedding (Int.cast_nonpos.mpr hD0)).restrictScalars ℤ) r w⟩
  rw [SetLike.mem_coe, Submodule.restrictScalars_mem] at hw ⊢
  simpa only [Algebra.smul_def, Subalgebra.algebraMap_apply] using
    (f.orderIdeal D hf).smul_mem ⟨r, hr⟩ hw

/-- *Naturality of {name}`complexOrderIdeal` under proper
$`\operatorname{SL}(2, \mathbb{Z})`-action*: when {lean}`f.a ≠ 0`,
{lean}`(γ • f).complexOrderIdeal D` is obtained from {lean}`f.complexOrderIdeal D` by multiplying by
the embedded {name}`idealChangeFactor`. -/
theorem complexOrderIdeal_smul (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0)
    (hf : f.discrim = D) (hfa : f.a ≠ 0) (γ : SL(2, ℤ)) :
    (γ • f).complexOrderIdeal D hD0 ((discrim_smul γ f).trans hf) =
      (f.complexOrderIdeal D hD0 hf).map
        (LinearMap.mulLeft ℤ (complexEmbedding (Int.cast_nonpos.mpr hD0)
          (f.idealChangeFactor D γ))) := by
  have h : ((γ • f).orderIdeal D ((discrim_smul γ f).trans hf)).restrictScalars ℤ =
      ((f.orderIdeal D hf).restrictScalars ℤ).map
        (LinearMap.mulLeft ℤ (f.idealChangeFactor D γ)) := by
    ext z
    simp only [Submodule.restrictScalars_mem, orderIdeal_smul f D hf hfa γ, Submodule.mem_map,
      LinearMap.mulLeft_apply]
  rw [complexOrderIdeal_def, complexOrderIdeal_def, h, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext x; exact map_mul (complexEmbedding (Int.cast_nonpos.mpr hD0)) _ x

end NonposDiscrim

section PosDef

variable {n : ℕ} [NeZero n]

/-- For a positive definite form $`f \in \operatorname{posDef}(n)`, the second ideal generator
embeds to {lean}`(f.1.a : ℂ) * (root f : ℂ)`. -/
theorem complexEmbedding_idealGenerator_posDef (f : posDef n) (ha : ((-(n : ℤ) : ℤ) : ℚ) ≤ 0) :
    complexEmbedding ha (f.val.idealGenerator (-n)) = (f.val.a : ℂ) * (root f : ℂ) := by
  have hfa : (f.val.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mem_posDef.mp f.property).2.ne'
  rw [complexEmbedding_idealGenerator, coe_root]
  simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
  field_simp

/-- For $`f \in \operatorname{posDef}(n)`, {lean}`(f.1.a : ℂ) * (root f : ℂ)` belongs to
{lean}`f.1.complexOrderIdeal (-n)`. -/
@[simp] theorem a_mul_root_mem_complexOrderIdeal (f : posDef n) :
    (f.val.a : ℂ) * (root f : ℂ) ∈ f.val.complexOrderIdeal (-n)
      (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) (mem_posDef.mp f.property).1 := by
  have hgen := complexEmbedding_idealGenerator_posDef f
    (Int.cast_nonpos.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)))
  rw [complexEmbedding_idealGenerator] at hgen
  exact hgen ▸ neg_b_add_sqrt_neg_mul_I_div_two_mem_complexOrderIdeal _ _ _ _

/-- *Complex lattice of $`f \in \operatorname{posDef}(n)` as a rescaled period lattice*:
{lean}`f.1.complexOrderIdeal (-n)` equals
$`\operatorname{lattice}(a \bullet \operatorname{periodPair}(\operatorname{root}(f))) = \mathbb{Z} \cdot (a \cdot \operatorname{root}(f)) + \mathbb{Z} \cdot a`,
hence is homothetic to $`\mathbb{Z} \cdot \operatorname{root}(f) + \mathbb{Z}`. -/
theorem complexOrderIdeal_eq_lattice_smul_periodPair_root (f : posDef n) :
    f.val.complexOrderIdeal (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        (mem_posDef.mp f.property).1 =
      (Units.mk0 (f.val.a : ℂ) (Int.cast_ne_zero.mpr (mem_posDef.mp f.property).2.ne') •
        (root f).periodPair).lattice := by
  have hgen := complexEmbedding_idealGenerator_posDef f
    (Int.cast_nonpos.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)))
  rw [complexEmbedding_idealGenerator] at hgen
  ext z
  rw [mem_complexOrderIdeal_iff, PeriodPair.mem_lattice]
  simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, periodPair_ω₁, periodPair_ω₂,
    mul_one, hgen]
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨k, m, by linear_combination h⟩,
    fun ⟨k, m, h⟩ ↦ ⟨m, k, by linear_combination h⟩⟩

/-- For $`f \in \operatorname{posDef}(n)`, the multiplier order of
{lean}`f.1.complexOrderIdeal (-n)` equals the multiplier order of
$`\operatorname{lattice}(\operatorname{periodPair}(\operatorname{root}(f))) = \mathbb{Z} \cdot \operatorname{root}(f) + \mathbb{Z}`.
-/
theorem leftOrder_complexOrderIdeal_posDef (f : posDef n) :
    (f.val.complexOrderIdeal (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        (mem_posDef.mp f.property).1).leftOrder = (root f).periodPair.lattice.leftOrder := by
  rw [complexOrderIdeal_eq_lattice_smul_periodPair_root, PeriodPair.leftOrder_lattice_smul]

/-- For $`f \in \operatorname{posDef}(n)`, {lean}`QuadraticOrder.complexOrder (-n)` is contained in
the multiplier order of $`\mathbb{Z} \cdot \operatorname{root}(f) + \mathbb{Z}`. -/
theorem complexOrder_le_leftOrder_lattice_periodPair_root (f : posDef n) :
    QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        ((mem_posDef.mp f.property).1 ▸ f.val.discrim_emod_four_eq_zero_or_one) ≤
      (root f).periodPair.lattice.leftOrder := by
  rw [← leftOrder_complexOrderIdeal_posDef]
  exact complexOrder_le_leftOrder_complexOrderIdeal f.val (-n)
    (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) (mem_posDef.mp f.property).1

/-- *Exact multiplier order for a primitive positive definite form*: if
$`f \in \operatorname{posDef}(n)` is primitive, the left order of
$`\mathbb{Z} \cdot \operatorname{root}(f) + \mathbb{Z}` is {lean}`QuadraticOrder.complexOrder (-n)`.
-/
theorem leftOrder_lattice_periodPair_root_eq_complexOrder_of_isPrimitive (f : posDef n)
    (hfprim : f.val.IsPrimitive) :
    (root f).periodPair.lattice.leftOrder =
      QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        ((mem_posDef.mp f.property).1 ▸ f.val.discrim_emod_four_eq_zero_or_one) := by
  refine le_antisymm (fun x hx ↦ ?_) (complexOrder_le_leftOrder_lattice_periodPair_root f)
  obtain ⟨m, k, rfl⟩ :=
    (UpperHalfPlane.mem_leftOrder_lattice_periodPair_iff_of_quadratic_of_linearCombination_eq_one
      ((eq_root_iff f (root f)).mp rfl) hfprim.exists_linearCombination_eq_one).mp hx
  set O := QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
    ((mem_posDef.mp f.property).1 ▸ f.val.discrim_emod_four_eq_zero_or_one)
  exact add_mem (O.intCast_mem m) (mul_mem (O.intCast_mem k)
    (complexOrderIdeal_le_complexOrder f.val (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
      (mem_posDef.mp f.property).1 (a_mul_root_mem_complexOrderIdeal f)))

/-- The primitive part of $`f \in \operatorname{posDef}(n)` is a primitive positive definite form,
of some discriminant $`-m`, with the same root as {lean}`f`. -/
private theorem exists_posDef_eq_primPart (f : posDef n) :
    ∃ (m : ℕ) (_ : NeZero m) (g : posDef m), g.val = f.val.primPart ∧ g.val.IsPrimitive ∧
      root g = root f := by
  obtain ⟨_, hfa⟩ := mem_posDef.mp f.property
  have hdneg := discrim_primPart_neg_of_posDef f
  have : NeZero (-f.val.primPart.discrim).toNat := ⟨by omega⟩
  let g : posDef (-f.val.primPart.discrim).toNat :=
    ⟨f.val.primPart, mem_posDef.mpr ⟨by omega, (a_primPart_pos_iff f.val).mpr hfa⟩⟩
  exact ⟨_, inferInstance, g, rfl, f.val.isPrimitive_primPart fun h ↦ by simp [h] at hfa,
    root_eq_root_of_eq_primPart rfl⟩

/-- *Exact multiplier order of any positive definite form*: for $`f \in \operatorname{posDef}(n)`
(not necessarily primitive), {lean}`(root f).periodPair.lattice.leftOrder` is
{name}`QuadraticOrder.complexOrder` of $`\operatorname{discrim}(\operatorname{primPart}(f))`. -/
theorem leftOrder_lattice_periodPair_root_eq_complexOrder_discrim_primPart (f : posDef n) :
    (root f).periodPair.lattice.leftOrder =
      QuadraticOrder.complexOrder f.val.primPart.discrim (discrim_primPart_neg_of_posDef f).le
        f.val.primPart.discrim_emod_four_eq_zero_or_one := by
  obtain ⟨m, _, g, hg, hprim, hroot⟩ := exists_posDef_eq_primPart f
  rw [← hroot, leftOrder_lattice_periodPair_root_eq_complexOrder_of_isPrimitive g hprim]
  exact QuadraticOrder.complexOrder_eq_iff.mpr (hg ▸ (mem_posDef.mp g.property).1).symm

end PosDef

section NegDiscrim

/-- Negating and reflecting an integral form preserves {name}`complexOrderIdeal` on the nose. -/
private theorem complexOrderIdeal_reflected_neg (f : BinaryQuadraticForm ℤ) (D : ℤ) (hD0 : D ≤ 0)
    (hf : f.discrim = D) (hfg : (-f).reflected.discrim = D) :
    (-f).reflected.complexOrderIdeal D hD0 hfg = f.complexOrderIdeal D hD0 hf := by
  ext z
  simp only [mem_complexOrderIdeal_iff, reflected_a, neg_a, reflected_b, neg_b, neg_neg,
    Int.cast_neg]
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨-m, k, by push_cast; linear_combination h⟩,
    fun ⟨m, k, h⟩ ↦ ⟨-m, k, by push_cast; linear_combination h⟩⟩

/-- *Exact multiplier order of any negative-discriminant form*: for any integral form {lean}`f` of
negative discriminant $`D < 0` (regardless of the sign of {lean}`f.a` or primitivity),
$`\operatorname{leftOrder}(\operatorname{complexOrderIdeal}(f, D))` equals
{name}`QuadraticOrder.complexOrder` of $`\operatorname{discrim}(\operatorname{primPart}(f))`. -/
theorem leftOrder_complexOrderIdeal_eq_complexOrder_discrim_primPart (f : BinaryQuadraticForm ℤ)
    (D : ℤ) (hD0 : D < 0) (hf : f.discrim = D) :
    (f.complexOrderIdeal D hD0.le hf).leftOrder =
      QuadraticOrder.complexOrder f.primPart.discrim
        ((discrim_primPart_lt_zero_iff f).mpr (hf ▸ hD0)).le
        f.primPart.discrim_emod_four_eq_zero_or_one := by
  obtain ⟨n, hn0, rfl⟩ : ∃ n : ℕ, 0 < n ∧ D = -(n : ℤ) := ⟨(-D).toNat, by omega, by omega⟩
  have : NeZero n := ⟨hn0.ne'⟩
  have hpos_case {g : BinaryQuadraticForm ℤ} (hg : g.discrim = -n) (hga : 0 < g.a) :
      (g.complexOrderIdeal (-n) hD0.le hg).leftOrder =
        QuadraticOrder.complexOrder g.primPart.discrim
          ((discrim_primPart_lt_zero_iff g).mpr (hg ▸ hD0)).le
          g.primPart.discrim_emod_four_eq_zero_or_one :=
    let gp : posDef n := ⟨g, mem_posDef.mpr ⟨hg, hga⟩⟩
    (leftOrder_complexOrderIdeal_posDef gp).trans
      (leftOrder_lattice_periodPair_root_eq_complexOrder_discrim_primPart gp)
  rcases lt_trichotomy f.a 0 with hneg | ha0 | hpos
  · have hfg : (-f).reflected.discrim = -n := by
      rw [discrim_reflected, ← neg_one_smul ℤ f, discrim_smul']; simpa using hf
    rw [← complexOrderIdeal_reflected_neg f (-n) hD0.le hf hfg,
      hpos_case hfg (by simpa using neg_pos.mpr hneg)]
    refine QuadraticOrder.complexOrder_eq_iff.mpr ?_
    simp only [primPart_reflected, primPart_neg, discrim_reflected]
    rw [← neg_one_smul ℤ f.primPart, discrim_smul']; simp
  · exfalso; rw [discrim_def, discrim, ha0] at hf; nlinarith [sq_nonneg f.b]
  · exact hpos_case hf hpos

/-- For any integral form {lean}`f` of negative discriminant $`D < 0` (regardless of the sign of
{lean}`f.a`), the left order of {lean}`f.complexOrderIdeal D` equals
$`\operatorname{complexOrder}(D)` iff {lean}`f` is primitive. -/
theorem leftOrder_complexOrderIdeal_eq_complexOrder_iff_isPrimitive (f : BinaryQuadraticForm ℤ)
    (D : ℤ) (hD0 : D < 0) (hf : f.discrim = D) :
    (f.complexOrderIdeal D hD0.le hf).leftOrder =
        QuadraticOrder.complexOrder D hD0.le (hf ▸ f.discrim_emod_four_eq_zero_or_one) ↔
      f.IsPrimitive := by
  rw [leftOrder_complexOrderIdeal_eq_complexOrder_discrim_primPart f D hD0 hf,
    QuadraticOrder.complexOrder_eq_iff]
  refine ⟨fun hd ↦ ?_, fun hp ↦ by rw [hp.primPart_eq, hf]⟩
  have hsq := f.discrim_eq_content_sq_mul
  rw [hf, hd] at hsq
  have hmul : (f.content : ℤ) ^ 2 * D = 1 * D := by linear_combination -hsq
  have hc2z : (f.content : ℤ) ^ 2 = 1 := mul_right_cancel₀ hD0.ne hmul
  have : f.content ^ 2 = 1 := by exact_mod_cast hc2z
  exact f.isPrimitive_iff.mpr (by nlinarith)

/-- If an integral form {lean}`f` of negative discriminant $`D < 0` is primitive, the left order of
{lean}`f.complexOrderIdeal D` is {lean}`QuadraticOrder.complexOrder D`. -/
theorem leftOrder_complexOrderIdeal_of_isPrimitive (f : BinaryQuadraticForm ℤ) (D : ℤ)
    (hD0 : D < 0) (hf : f.discrim = D) (hfprim : f.IsPrimitive) :
    (f.complexOrderIdeal D hD0.le hf).leftOrder =
      QuadraticOrder.complexOrder D hD0.le (hf ▸ f.discrim_emod_four_eq_zero_or_one) :=
  (leftOrder_complexOrderIdeal_eq_complexOrder_iff_isPrimitive f D hD0 hf).mpr hfprim

end NegDiscrim

section PosDef

variable {n : ℕ} [NeZero n]

/-- *Primitivity criterion via the multiplier order*: for $`f \in \operatorname{posDef}(n)`, the
left order of $`\mathbb{Z} \cdot \operatorname{root}(f) + \mathbb{Z}` equals
$`\operatorname{complexOrder}(-n)` if and only if {lean}`f` is primitive. -/
theorem leftOrder_lattice_periodPair_root_eq_complexOrder_iff_isPrimitive (f : posDef n) :
    (root f).periodPair.lattice.leftOrder =
        QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
          ((mem_posDef.mp f.property).1 ▸ f.val.discrim_emod_four_eq_zero_or_one) ↔
      f.val.IsPrimitive := by
  rw [← leftOrder_complexOrderIdeal_posDef]
  exact leftOrder_complexOrderIdeal_eq_complexOrder_iff_isPrimitive f.val (-n)
    (Int.neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos n))) (mem_posDef.mp f.property).1

/-- *A point with a nontrivial multiplier order is a form root.* If the multiplier order of
$`\mathbb{Z} \tau + \mathbb{Z}` is nontrivial, then {lean}`τ` is the root of a primitive positive
definite form $`f` of some discriminant $`-m`, and the multiplier order is
$`\operatorname{complexOrder}(-m)`. -/
theorem exists_root_eq_of_leftOrder_lattice_periodPair_ne_bot {τ : ℍ}
    (hne : τ.periodPair.lattice.leftOrder ≠ ⊥) :
    ∃ (m : ℕ) (_ : NeZero m) (f : posDef m), f.val.IsPrimitive ∧ root f = τ ∧
      τ.periodPair.lattice.leftOrder =
        QuadraticOrder.complexOrder (-m) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg m))
          ((mem_posDef.mp f.property).1 ▸ f.val.discrim_emod_four_eq_zero_or_one) := by
  obtain ⟨a, b, c, ha, hrel⟩ := UpperHalfPlane.leftOrder_lattice_periodPair_ne_bot_iff.mp hne
  let f₀ : BinaryQuadraticForm ℤ := ⟨a, b, c⟩
  have hd₀ : f₀.discrim < 0 := discrim_neg_of_quadratic_upperHalfPlane ha.ne' hrel
  have : NeZero (-f₀.discrim).toNat := ⟨by omega⟩
  let fp : posDef (-f₀.discrim).toNat := ⟨f₀, mem_posDef.mpr ⟨by omega, ha⟩⟩
  -- Dividing `f₀` by its content gives a primitive form with the same root.
  obtain ⟨m, _, g, -, hg, hroot⟩ := exists_posDef_eq_primPart fp
  replace hroot : root g = τ := hroot.trans ((eq_root_iff fp τ).mpr hrel).symm
  refine ⟨m, inferInstance, g, hg, hroot, ?_⟩
  rw [← hroot]
  exact leftOrder_lattice_periodPair_root_eq_complexOrder_of_isPrimitive g hg

/-- *Analytic-algebraic characterization of CM upper-half-plane points*: for $`n > 0` with
$`-n \equiv 0, 1 \pmod 4`, the multiplier order of $`\mathbb{Z} \tau + \mathbb{Z}` is
$`\operatorname{complexOrder}(-n)` if and only if $`\tau = \operatorname{root}(f)` for a primitive
positive definite form $`f` of discriminant $`-n`. -/
theorem leftOrder_lattice_periodPair_eq_complexOrder_iff
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) {τ : ℍ} :
    τ.periodPair.lattice.leftOrder =
        QuadraticOrder.complexOrder (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) hn ↔
      ∃ f : ↥(posDef n ⊓ primitiveForms (-n)),
        root ⟨f, inf_le_left (b := primitiveForms (-n)) f.property⟩ = τ := by
  constructor
  · intro hleft
    -- Since `complexOrder (-n) ≠ ⊥`, `τ` is the root of a positive definite form `fp`.
    have hne : τ.periodPair.lattice.leftOrder ≠ ⊥ := hleft ▸ QuadraticOrder.complexOrder_ne_bot
      (Int.neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos n))) hn
    obtain ⟨m, _, fp, hprim, hroot, hord⟩ :=
      exists_root_eq_of_leftOrder_lattice_periodPair_ne_bot hne
    -- The discriminant `-m` of `fp` is `-n`.
    rw [hleft, QuadraticOrder.complexOrder_eq_iff] at hord
    obtain rfl : m = n := by omega
    exact ⟨⟨fp.val, (mem_posDef_inf_primitiveForms m).mpr
      ⟨(mem_posDef.mp fp.property).1, (mem_posDef.mp fp.property).2, hprim⟩⟩, hroot⟩
  · rintro ⟨f, rfl⟩
    exact leftOrder_lattice_periodPair_root_eq_complexOrder_of_isPrimitive
      ⟨f, inf_le_left (b := primitiveForms (-n)) f.property⟩
      ((mem_posDef_inf_primitiveForms n).mp f.property).2.2

/-- *Embedded proper-change factor as conjugate automorphy factor*: for
$`f \in \operatorname{posDef}(n)` and $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`,
{lean}`f.1.idealChangeFactor (-n) γ` maps under {name}`QuadraticAlgebra.complexEmbedding` to
{lean}`conj (denom γ (root f))`. -/
theorem complexEmbedding_idealChangeFactor_posDef (f : posDef n) (γ : SL(2, ℤ))
    (ha : ((-(n : ℤ) : ℤ) : ℚ) ≤ 0) :
    complexEmbedding ha (f.val.idealChangeFactor (-n) γ) = conj (denom γ (root f)) := by
  have hfa : (f.val.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mem_posDef.mp f.property).2.ne'
  simp only [idealChangeFactor_def, Rat.smul_def, Rat.cast_inv, Rat.cast_intCast,
    complexEmbedding_star, map_inv₀, map_add, map_intCast,
    complexEmbedding_idealGenerator_posDef, map_mul, zsmul_eq_mul, ModularGroup.denom_apply]
  field_simp; ring

/-- *Proper $`\operatorname{SL}(2, \mathbb{Z})`-equivariance of {name}`complexOrderIdeal` on
{lean}`posDef n`*: acting by $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` scales
{lean}`f.1.complexOrderIdeal (-n)` by {lean}`conj (denom γ (root f))`. -/
theorem complexOrderIdeal_smul_posDef (f : posDef n) (γ : SL(2, ℤ)) :
    (γ • f).val.complexOrderIdeal (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        (mem_posDef.mp (γ • f).property).1 =
      (f.val.complexOrderIdeal (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
        (mem_posDef.mp f.property).1).map (LinearMap.mulLeft ℤ (conj (denom γ (root f)))) := by
  have h := complexOrderIdeal_smul f.val (-n) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n))
    (mem_posDef.mp f.property).1 (mem_posDef.mp f.property).2.ne' γ
  rwa [complexEmbedding_idealChangeFactor_posDef] at h

end PosDef

end TauCeti.BinaryQuadraticForm
