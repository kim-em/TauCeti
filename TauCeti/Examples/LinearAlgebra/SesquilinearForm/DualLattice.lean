/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import Mathlib.Algebra.Field.ZMod

set_option doc.verso true

/-!
# Checks for duals of lattices under projection and intersection

Three checks on the hypotheses of the duality statements for lattices of a sesquilinear form
({name}`LinearMap.dualSubmodule`,
{name}`LinearMap.dualSubmodule_map_projectionOnto_orthogonalBilin`,
{name (scope := "TauCeti.LinearAlgebra.SesquilinearForm.Dual.Lattice")}`LinearMap.dualSubmodule_comap_subtype`).

* *Skew-symmetric is not alternating in characteristic two.* Over $`R = \mathbb{F}_2[[t]]` with
  fraction field $`K = \mathbb{F}_2((t))`, the form $`H(x, y) = x y` on $`V = K` satisfies
  $`H(y, x) = -H(x, y)` and is nondegenerate, but $`H(1, 1) = 1`, so it is not alternating. The
  duality statements, stated for every $`\varepsilon`-hermitian form, apply to it; for instance the
  dual of the lattice $`R \subset K` is $`R`.
* *The projection needs a nondegenerate subspace.* For the form
  $`H(x, y) = \sigma(x_0) y_0 - \sigma(x_1) y_1` on $`K^2` and the isotropic line $`Z = K(1, 1)`,
  $`Z \subseteq Z^\perp`, so $`Z` and $`Z^\perp` are not complementary and there is no projection
  onto $`Z` along $`Z^\perp`.
* *The ring must be stable under the conjugation.* Let
  $`R = \mathbb{Z}[i]_{\mathfrak{p}} \subset \mathbb{C}` be the localization of $`\mathbb{Z}[i]` at
  the prime $`\mathfrak{p} = (2 + i)`, the kernel of $`\mathbb{Z}[i] \to \mathbb{F}_5`,
  $`i \mapsto 3`, and $`c` the complex conjugation, which maps $`R` onto
  $`\mathbb{Z}[i]_{(2 - i)} \ne R`. For $`H(x, y) = c(x) y` and $`L = R`, the set
  $`L^\vee = \{x \mid H(x, L) \subseteq R\}` is $`c(R)`: it contains $`1` but not
  $`(2 - i)^{-1} \cdot 1`, although $`(2 - i)^{-1} \in R`, so it is not an $`R`-submodule.
-/

public section

open LaurentSeries PowerSeries

namespace TauCeti.DualLatticeExamples

/-! ## A skew-symmetric form in characteristic two that is not alternating -/

section CharTwo

local notation "R" => PowerSeries (ZMod 2)
local notation "K" => LaurentSeries (ZMod 2)

/-- The form $`H(x, y) = x y` on $`\mathbb{F}_2((t))`. -/
noncomputable abbrev mulForm : K →ₗ[K] K →ₗ[K] K := LinearMap.mul K K

/-- $`\mathbb{F}_2((t))` has characteristic two, since the constants
$`\mathbb{F}_2 \to \mathbb{F}_2((t))` are injective. -/
local instance : CharP K 2 :=
  charP_of_injective_ringHom (f := (HahnSeries.C : ZMod 2 →+* K)) HahnSeries.C_injective 2

/-- $`H(x, y) = x y` is skew-symmetric, $`H(y, x) = -H(x, y)`, in the form of the duality
statements with $`\varepsilon = -1` and $`\sigma = id`. -/
theorem mulForm_skew (v w : K) : mulForm w v = ((-1 : ℤˣ) • RingHom.id K (mulForm v w)) := by
  simp only [mulForm, LinearMap.mul_apply', RingHom.id_apply, Units.neg_smul, one_smul]
  rw [CharTwo.neg_eq, mul_comm]

/-- $`H(x, y) = x y` is nondegenerate. -/
theorem separatingLeft_mulForm : (mulForm : K →ₗ[K] K →ₗ[K] K).SeparatingLeft := fun x hx ↦ by
  simpa using hx 1

/-- $`H(1, 1) = 1`, so $`H` is not alternating. -/
theorem not_isAlt_mulForm : ¬ (mulForm : K →ₗ[K] K →ₗ[K] K).IsAlt := fun h ↦ by
  simpa using h 1

/-- The dual of the lattice $`\mathbb{F}_2[[t]] \subset \mathbb{F}_2((t))` for $`H(x, y) = x y` is
$`\mathbb{F}_2[[t]]`. -/
theorem dualSubmodule_one :
    LinearMap.dualSubmodule (mulForm : K →ₗ[K] K →ₗ[K] K)
      (fun r : R ↦ Submodule.mem_one.2 ⟨r, rfl⟩) (1 : Submodule R K) = 1 := by
  ext x
  rw [LinearMap.mem_dualSubmodule]
  refine ⟨fun hx ↦ by simpa using hx 1 (Submodule.one_le.mp le_rfl), fun hx y hy ↦ ?_⟩
  rw [mulForm, LinearMap.mul_apply']
  simpa using Submodule.mul_mem_mul hx hy

end CharTwo

/-! ### An isotropic line has no orthogonal projection -/

section Isotropic

variable {K : Type*} [Field K] (σ : K →+* K)

/-- The form $`H(x, y) = \sigma(x_0) y_0 - \sigma(x_1) y_1` on $`K^2`, {lean}`σ`-semilinear in $`x`.
-/
noncomputable def diagForm : (Fin 2 → K) →ₛₗ[σ] (Fin 2 → K) →ₗ[K] K :=
  Matrix.toLinearMapₛₗ₂' K σ (RingHom.id K) (Matrix.diagonal ![1, -1])

/-- Evaluation of {name}`diagForm`. -/
@[simp]
theorem diagForm_apply (x y : Fin 2 → K) :
    diagForm σ x y = σ (x 0) * y 0 - σ (x 1) * y 1 := by
  simp [diagForm, Matrix.toLinearMapₛₗ₂'_apply, Fin.sum_univ_two, Matrix.diagonal, sub_eq_add_neg]

/-- The isotropic line $`Z = K(1, 1)` lies in its own orthogonal. -/
theorem span_le_orthogonalBilin :
    (K ∙ ![1, 1]) ≤ (K ∙ (![1, 1] : Fin 2 → K)).orthogonalBilin (diagForm σ) := by
  intro y hy x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp

/-- The isotropic line $`Z = K(1, 1)` and its orthogonal are not complementary, so there is no
projection onto $`Z` along $`Z^\perp`. -/
theorem not_isCompl_orthogonalBilin :
    ¬ IsCompl (K ∙ (![1, 1] : Fin 2 → K))
      ((K ∙ (![1, 1] : Fin 2 → K)).orthogonalBilin (diagForm σ)) := fun h ↦ by
  have h0 := h.disjoint.eq_bot_of_le (span_le_orthogonalBilin σ)
  have : (![1, 1] : Fin 2 → K) ∈ (⊥ : Submodule K (Fin 2 → K)) :=
    h0 ▸ Submodule.mem_span_singleton_self _
  simpa using congrFun ((Submodule.mem_bot K).mp this) 0

end Isotropic

/-! ### The ring must be stable under the conjugation -/

section Conjugation

open Complex ComplexConjugate GaussianInt

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The ring homomorphism $`\mathbb{Z}[i] \to \mathbb{F}_5`, $`i \mapsto 3`. Its kernel is the prime
$`(2 + i)`. -/
noncomputable def residue : GaussianInt →+* ZMod 5 :=
  Zsqrtd.lift ⟨3, by decide⟩

theorem residue_apply (x : GaussianInt) : residue x = x.re + x.im * 3 := by
  rw [residue, Zsqrtd.lift_apply_apply]

/-- $`2 + i` lies in the kernel of $`\mathbb{Z}[i] \to \mathbb{F}_5`. -/
theorem residue_two_add_i_eq_zero : residue ⟨2, 1⟩ = 0 := by
  rw [residue_apply]
  decide

/-- $`2 - i` does not lie in the kernel of $`\mathbb{Z}[i] \to \mathbb{F}_5`. -/
theorem residue_two_sub_i_ne_zero : residue ⟨2, -1⟩ ≠ 0 := by
  rw [residue_apply]
  decide

/-- The localization $`R = \{a / b \mid a, b \in \mathbb{Z}[i], b \notin (2 + i)\}` of
$`\mathbb{Z}[i]`, as a subring of $`\mathbb{C}`. -/
def locRing : Subring ℂ where
  carrier := {z | ∃ a b : GaussianInt, residue b ≠ 0 ∧ z * b = a}
  mul_mem' := by
    rintro z w ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; decide, by simp⟩
  add_mem' := by
    rintro z w ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; decide, by simp⟩
  neg_mem' := by
    rintro z ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by rw [map_neg, ← h, neg_mul]⟩

/-- $`z \in R` if and only if $`z \cdot b = a` for Gaussian integers $`a`, $`b` with
$`b \notin (2 + i)`. -/
theorem mem_locRing_iff {z : ℂ} :
    z ∈ locRing ↔ ∃ a b : GaussianInt, residue b ≠ 0 ∧ z * b = a :=
  Iff.rfl

private theorem two_sub_I_ne_zero : (2 - I : ℂ) ≠ 0 := fun h ↦ by
  simpa using congrArg Complex.im h

private theorem two_add_I_ne_zero : (2 + I : ℂ) ≠ 0 := fun h ↦ by
  simpa using congrArg Complex.im h

/-- $`(2 - i)^{-1} \in R`. -/
theorem inv_two_sub_I_mem_locRing : (2 - I : ℂ)⁻¹ ∈ locRing :=
  mem_locRing_iff.mpr ⟨1, ⟨2, -1⟩, residue_two_sub_i_ne_zero, by
    rw [map_one, show toComplex ⟨2, -1⟩ = 2 - I by simp [toComplex_def', sub_eq_add_neg],
      inv_mul_cancel₀ two_sub_I_ne_zero]⟩

/-- $`(2 + i)^{-1} \notin R`, so $`R` is not stable under the conjugation. -/
theorem inv_two_add_I_notMem_locRing : (2 + I : ℂ)⁻¹ ∉ locRing := by
  rw [mem_locRing_iff]
  rintro ⟨a, b, hb, h⟩
  -- `b = (2 + i) a` would lie in the kernel `(2 + i)` of `residue`.
  have hab : b = ⟨2, 1⟩ * a := toComplex_injective <| by
    rw [map_mul, ← h, ← mul_assoc, show toComplex ⟨2, 1⟩ = 2 + I by simp [toComplex_def'],
      mul_inv_cancel₀ two_add_I_ne_zero, one_mul]
  exact hb (by rw [hab, map_mul, residue_two_add_i_eq_zero, zero_mul])

/-- The conjugation does not map $`R` into itself: $`c((2 - i)^{-1}) = (2 + i)^{-1}`. -/
theorem conj_inv_two_sub_I : conj (2 - I : ℂ)⁻¹ = (2 + I)⁻¹ := by
  rw [map_inv₀, map_sub, map_ofNat, conj_I, sub_neg_eq_add]

/-- The dual $`L^\vee = \{x \mid H(x, y) \in R \text{ for all } y \in L\}` of the lattice
$`L = R \subset \mathbb{C}` for the form $`H(x, y) = c(x) y`. -/
def locDual : Set ℂ :=
  {x | ∀ y ∈ locRing, conj x * y ∈ locRing}

/-- $`L^\vee = c(R)`. -/
theorem mem_locDual_iff {x : ℂ} : x ∈ locDual ↔ conj x ∈ locRing :=
  ⟨fun h ↦ by simpa using h 1 locRing.one_mem, fun h _ hy ↦ locRing.mul_mem h hy⟩

/-- $`1 \in L^\vee`. -/
theorem one_mem_locDual : (1 : ℂ) ∈ locDual := by
  rw [mem_locDual_iff, map_one]
  exact locRing.one_mem

/-- *Check: $`L^\vee` is not an $`R`-submodule.* $`(2 - i)^{-1} \in R` and $`1 \in L^\vee`, but
$`(2 - i)^{-1} \cdot 1 \notin L^\vee`. -/
theorem inv_two_sub_I_mul_one_notMem_locDual : (2 - I : ℂ)⁻¹ * 1 ∉ locDual := by
  rw [mul_one, mem_locDual_iff, conj_inv_two_sub_I]
  exact inv_two_add_I_notMem_locRing

end Conjugation

end TauCeti.DualLatticeExamples
