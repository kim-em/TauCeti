/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Homothety
public import TauCeti.Algebra.QuadraticAlgebra.PeriodMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Multipliers of a principal quadratic period lattice

If $`\tau \in \mathbb{H}` satisfies $`\tau^2 + B\tau + C = 0` with integral coefficients, the
lattice $`\mathbb{Z} \tau + \mathbb{Z}` is a subalgebra of $`\mathbb{C}`. It is exactly the ring of
complex scalars preserving that lattice, and evaluation at $`\tau` identifies it with
{forward_lean}`QuadraticAlgebra ℤ (-C) (-B)`. More generally, for any $`\tau \in \mathbb{H}` the
left order of $`\mathbb{Z} \tau + \mathbb{Z}` is strictly larger than $`\mathbb{Z}` ($`\bot`) if and
only if $`\tau` satisfies an integral quadratic equation $`a \tau^2 + b \tau + c = 0` with $`a > 0`
({forward}`UpperHalfPlane.leftOrder_lattice_periodPair_ne_bot_iff`); when $`(a, b, c)` generate the
unit ideal of $`\mathbb{Z}`, the left order is
$`\mathbb{Z} + \mathbb{Z}(a \tau) = \mathbb{Z}[a \tau]`. These are scalar endomorphisms of the
lattice; no algebraic elliptic-curve comparison is asserted.

The multiplication matrix uses row coordinates in the ordered periods $`(\tau, 1)`, as for division
points of a complex torus. Thus multiplication by $`t + s\tau` sends a row $`r` to
{forward_lean}`r * !![t - B*s, -C*s; s, t]`. The construction reuses the native regular
representation of {name}`QuadraticAlgebra`, reversing its basis $`(1, \omega)` and transposing to
the row convention.

The same matrices describe the stabilizer of $`\tau` in $`\operatorname{SL}(2, \mathbb{Z})`: an
element of $`\operatorname{SL}(2, \mathbb{Z})` fixes $`\tau` under Möbius transformations exactly
when it is the multiplication matrix of an element of $`\mathbb{Z}[\tau]`
({forward}`UpperHalfPlane.smul_eq_self_iff_exists_coe_eq_periodMulMatrix`), since $`\tau` is the
eigenvalue of that matrix on the column vector $`(\tau, 1)`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, Chapter 11, for the lattice description of complex
  multiplication.
* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, Theorem VI.6.1.
* D. H. Shin, _Generation of class fields by Siegel-Ramachandra invariants_, §2, for the
  multiplication matrices in the row-coordinate convention.
-/

public section

noncomputable section

open Complex Matrix

namespace UpperHalfPlane

variable (τ : ℍ) {B C : ℤ}

/-- The lattice of a monic integral quadratic point is closed under multiplication. -/
theorem mul_mem_lattice_periodPair_of_quadratic
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) {x y : ℂ}
    (hx : x ∈ τ.periodPair.lattice) (hy : y ∈ τ.periodPair.lattice) :
    x * y ∈ τ.periodPair.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  obtain ⟨p, q, rfl⟩ := PeriodPair.mem_lattice.mp hy
  refine PeriodPair.mem_lattice.mpr ⟨m * q + n * p - B * m * p, n * q - C * m * p, ?_⟩
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
  push_cast
  linear_combination -(m : ℂ) * p * hτ

/-- The integral quadratic order carried by the principal lattice $`\mathbb{Z} \tau + \mathbb{Z}`.
-/
def quadraticOrder (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) : Subalgebra ℤ ℂ :=
  τ.periodPair.lattice.toSubalgebra (by simpa using τ.periodPair.ω₂_mem_lattice)
    (fun _ _ hx hy ↦ τ.mul_mem_lattice_periodPair_of_quadratic hτ hx hy)

/-- Membership in the quadratic order is membership in the original period lattice. -/
@[simp]
theorem mem_quadraticOrder (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (x : ℂ) :
    x ∈ τ.quadraticOrder hτ ↔ x ∈ τ.periodPair.lattice := Iff.rfl

/-- The quadratic order is precisely the complex scalars preserving the period lattice. -/
theorem mem_quadraticOrder_iff_mul_mem (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (x : ℂ) :
    x ∈ τ.quadraticOrder hτ ↔ ∀ y ∈ τ.periodPair.lattice, x * y ∈ τ.periodPair.lattice := by
  constructor
  · intro hx y hy
    exact τ.mul_mem_lattice_periodPair_of_quadratic hτ hx hy
  · intro hx
    simpa using hx 1 (by simpa using τ.periodPair.ω₂_mem_lattice)

/-- Evaluation at {lean}`τ` identifies its quadratic algebra with its integral period order. -/
def quadraticOrderEquiv (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) :
    QuadraticAlgebra ℤ (-C) (-B) ≃ₐ[ℤ] τ.quadraticOrder hτ := by
  let u : τ.quadraticOrder hτ := ⟨τ, by simpa using τ.periodPair.ω₁_mem_lattice⟩
  let f : QuadraticAlgebra ℤ (-C) (-B) →ₐ[ℤ] τ.quadraticOrder hτ :=
    QuadraticAlgebra.lift ⟨u, by
      apply Subtype.ext
      simp [u, zsmul_eq_mul]
      linear_combination hτ⟩
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · apply (QuadraticAlgebra.lift_injective_iff _).mpr
    apply LinearIndependent.of_comp (τ.quadraticOrder hτ).val.toLinearMap
    have hi := (LinearIndependent.pair_symm_iff).mpr (τ.periodPair.indep.restrict_scalars' ℤ)
    convert hi using 1
    ext i
    fin_cases i <;> simp [u]
  · intro x
    obtain ⟨s, t, hst⟩ := PeriodPair.mem_lattice.mp x.property
    refine ⟨⟨t, s⟩, Subtype.ext ?_⟩
    simpa [f, u, QuadraticAlgebra.lift_apply_apply, add_comm] using hst

/-- Evaluation is $`t + s\tau` in the native coordinates $`(t,s)` of the quadratic algebra. -/
@[simp↓]
theorem coe_quadraticOrderEquiv (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    (z : QuadraticAlgebra ℤ (-C) (-B)) :
    (τ.quadraticOrderEquiv hτ z : ℂ) = z.re + z.im * τ := by
  dsimp only [quadraticOrderEquiv, AlgEquiv.ofBijective, RingEquiv.ofBijective]
  simp [QuadraticAlgebra.lift_apply_apply]

/-- The inverse coordinates recover the unique expression $`t + s\tau`. -/
theorem quadraticOrderEquiv_symm_apply_eq_iff (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    (x : τ.quadraticOrder hτ) (z : QuadraticAlgebra ℤ (-C) (-B)) :
    (τ.quadraticOrderEquiv hτ).symm x = z ↔ (x : ℂ) = z.re + z.im * τ := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext_iff.trans (by rw [coe_quadraticOrderEquiv])

/-- Multiplication acts on row coordinates of division points on the right by the period matrix.
The identity is valid for every complex denominator, including its totalized zero value. -/
theorem quadraticOrderEquiv_mul_divisionPoint
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (z : QuadraticAlgebra ℤ (-C) (-B))
    (r : Fin 2 → ℤ) (N : ℂ) :
    (τ.quadraticOrderEquiv hτ z : ℂ) * (((r 0 : ℂ) * τ + r 1) / N) =
      ((((r ᵥ* z.periodMulMatrix) 0 : ℂ) * τ + (r ᵥ* z.periodMulMatrix) 1) / N) := by
  rw [coe_quadraticOrderEquiv, QuadraticAlgebra.periodMulMatrix_eq, ← mul_div_assoc]
  congr 1
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (z.im : ℂ) * r 0 * hτ

section Stabilizer

open scoped MatrixGroups

/-- *The stabilizer of a monic quadratic point, entrywise.* If $`\tau^2 + B \tau + C = 0`, then
$`\gamma \in \operatorname{SL}(2, \mathbb{Z})` fixes {lean}`τ` exactly when its entries satisfy
$`\gamma_{00} = \gamma_{11} - B \gamma_{10}` and $`\gamma_{01} = -C \gamma_{10}`, that is, when it
has the shape $`\begin{pmatrix} t - B s & -C s \\ s & t \end{pmatrix}`. -/
theorem smul_eq_self_iff_of_quadratic (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (γ : SL(2, ℤ)) :
    γ • τ = τ ↔ γ 0 0 = γ 1 1 - B * γ 1 0 ∧ γ 0 1 = -C * γ 1 0 := by
  have hden : (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
    intro h
    obtain ⟨h₁, h₂⟩ := intCast_mul_add_intCast_eq_zero_iff.mp h
    have hdet := γ.det_coe
    rw [det_fin_two, h₁, h₂] at hdet
    simp at hdet
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast]
  rw [div_eq_iff hden]
  -- Reduce `γ₁₀ τ² + (γ₁₁ - γ₀₀) τ - γ₀₁ = 0` modulo `τ² + B τ + C` and compare coefficients.
  have key : (γ 0 0 : ℂ) * τ + γ 0 1 = τ * ((γ 1 0 : ℂ) * τ + γ 1 1) ↔
      ((γ 1 1 - B * γ 1 0 - γ 0 0 : ℤ) : ℂ) * τ + ((-C * γ 1 0 - γ 0 1 : ℤ) : ℂ) = 0 := by
    push_cast
    constructor <;> intro h <;> linear_combination -h - (γ 1 0 : ℂ) * hτ
  rw [key, intCast_mul_add_intCast_eq_zero_iff]
  omega

/-- *The stabilizer of a monic quadratic point is the group of its multiplication matrices.* If
$`\tau^2 + B \tau + C = 0`, then $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` fixes {lean}`τ`
exactly when it is the multiplication matrix of some $`z` in {lean}`QuadraticAlgebra ℤ (-C) (-B)`,
that is, of the element $`\operatorname{re}(z) + \operatorname{im}(z)\,\tau` of $`\mathbb{Z}[\tau]`.
-/
theorem smul_eq_self_iff_exists_coe_eq_periodMulMatrix (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    (γ : SL(2, ℤ)) :
    γ • τ = τ ↔ ∃ z : QuadraticAlgebra ℤ (-C) (-B),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = z.periodMulMatrix := by
  rw [smul_eq_self_iff_of_quadratic τ hτ]
  constructor
  · rintro ⟨h₀₀, h₀₁⟩
    refine ⟨⟨γ 1 1, γ 1 0⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QuadraticAlgebra.periodMulMatrix_eq, h₀₀, h₀₁, sub_eq_add_neg]
  · rintro ⟨z, hz⟩
    rw [hz, QuadraticAlgebra.periodMulMatrix_eq]
    simp [sub_eq_add_neg]

end Stabilizer

section LeftOrder

/-- If $`(a : \mathbb{C}) \cdot \tau^2 + b \cdot \tau + c = 0` for integers $`a, b, c`, then
$`(a : \mathbb{C}) \cdot \tau` preserves the lattice $`\mathbb{Z} \tau + \mathbb{Z}`. -/
theorem intCast_mul_mem_leftOrder_lattice_periodPair_of_quadratic {τ : ℍ} {a b c : ℤ}
    (hrel : (a : ℂ) * (τ : ℂ) ^ 2 + b * (τ : ℂ) + c = 0) :
    (a : ℂ) * (τ : ℂ) ∈ τ.periodPair.lattice.leftOrder := by
  rw [mem_leftOrder_lattice_periodPair_iff]
  refine ⟨by simpa using intCast_mul_add_intCast_mem_lattice_periodPair τ a 0, ?_⟩
  have hmul : (a : ℂ) * (τ : ℂ) * (τ : ℂ) = ((-b : ℤ) : ℂ) * (τ : ℂ) + (-c : ℤ) := by
    push_cast; linear_combination hrel
  exact hmul ▸ intCast_mul_add_intCast_mem_lattice_periodPair τ (-b) (-c)

/-- *Complex multiplication dichotomy for $`\mathbb{Z} \tau + \mathbb{Z}`* (Silverman, _AEC_,
Theorem VI.6.1): the multiplier order of $`\mathbb{Z} \tau + \mathbb{Z}` is strictly larger than
$`\mathbb{Z}` if and only if {lean}`τ` satisfies an integral quadratic equation
$`a \tau^2 + b \tau + c = 0` with $`a > 0`. -/
theorem leftOrder_lattice_periodPair_ne_bot_iff {τ : ℍ} :
    τ.periodPair.lattice.leftOrder ≠ ⊥ ↔
      ∃ a b c : ℤ, 0 < a ∧ (a : ℂ) * (τ : ℂ) ^ 2 + b * (τ : ℂ) + c = 0 := by
  constructor
  · intro hne
    obtain ⟨x, hx, hxbot⟩ := not_le_iff_exists_mem_notMem.mp fun hle ↦
      hne (le_antisymm hle bot_le)
    obtain ⟨hx₁, hxτ⟩ := mem_leftOrder_lattice_periodPair_iff.mp hx
    obtain ⟨s, t, rfl⟩ := PeriodPair.mem_lattice.mp hx₁
    obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hxτ
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hpq hxbot ⊢
    have hs : s ≠ 0 := fun hs0 ↦ hxbot (Algebra.mem_bot.mpr ⟨t, by simp [hs0]⟩)
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · exact ⟨-s, p - t, q, neg_pos.mpr hneg, by push_cast; linear_combination hpq⟩
    · exact ⟨s, t - p, -q, hpos, by push_cast; linear_combination -hpq⟩
  · rintro ⟨a, b, c, ha, hrel⟩ hbot
    obtain ⟨m, hm⟩ := Algebra.mem_bot.mp
      (hbot ▸ intCast_mul_mem_leftOrder_lattice_periodPair_of_quadratic hrel)
    have him := congrArg Complex.im hm
    simp only [Algebra.algebraMap_eq_smul_one, zsmul_one, intCast_im, mul_im, intCast_re,
      zero_mul, add_zero, coe_im] at him
    exact (mul_pos (Int.cast_pos.mpr ha) τ.im_pos).ne him

/-- The multiplier order of $`\mathbb{Z} \tau + \mathbb{Z}` is $`\mathbb{Z}` ($`\bot`) if and only
if {lean}`τ` satisfies no nontrivial integral quadratic equation. -/
theorem leftOrder_lattice_periodPair_eq_bot_iff {τ : ℍ} :
    τ.periodPair.lattice.leftOrder = ⊥ ↔
      ∀ a b c : ℤ, 0 < a → (a : ℂ) * (τ : ℂ) ^ 2 + b * (τ : ℂ) + c ≠ 0 := by
  rw [← not_iff_not, ← ne_eq, leftOrder_lattice_periodPair_ne_bot_iff]; push Not; rfl

/-- *Exact multiplier order of an imaginary quadratic lattice*: if $`\tau \in \mathbb{H}` satisfies
an integral quadratic relation $`a \tau^2 + b \tau + c = 0` whose coefficients $`(a, b, c)` generate
the unit ideal of $`\mathbb{Z}`, then the multipliers of $`\mathbb{Z} \tau + \mathbb{Z}` are
precisely the integral combinations $`m + k(a \tau)`. -/
theorem mem_leftOrder_lattice_periodPair_iff_of_quadratic_of_linearCombination_eq_one
    {τ : ℍ} {a b c : ℤ} (hrel : (a : ℂ) * (τ : ℂ) ^ 2 + b * (τ : ℂ) + c = 0)
    (hprim : ∃ u v w : ℤ, u * a + v * b + w * c = 1) {x : ℂ} :
    x ∈ τ.periodPair.lattice.leftOrder ↔ ∃ m k : ℤ, x = m + k * ((a : ℂ) * (τ : ℂ)) := by
  constructor
  · intro hx
    obtain ⟨u, v, w, huvw⟩ := hprim
    obtain ⟨hx₁, hxτ⟩ := mem_leftOrder_lattice_periodPair_iff.mp hx
    obtain ⟨s, t, rfl⟩ := PeriodPair.mem_lattice.mp hx₁
    obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hxτ
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hpq ⊢
    -- Comparing coefficients of `τ` and `1` in `a (x τ - (s τ + t) τ) + s (a τ² + b τ + c) = 0`.
    have hlin : ((a * p - a * t + s * b : ℤ) : ℂ) * (τ : ℂ) + ((a * q + s * c : ℤ) : ℂ) = 0 := by
      push_cast; linear_combination (a : ℂ) * hpq + s * hrel
    obtain ⟨h₁, h₂⟩ := intCast_mul_add_intCast_eq_zero_iff.mp hlin
    set k : ℤ := u * s + v * (t - p) - w * q
    have hs : (s : ℂ) = (k : ℂ) * a := by
      have hsz : s = k * a := by linear_combination -s * huvw + v * h₁ + w * h₂
      exact_mod_cast hsz
    exact ⟨t, k, by rw [hs]; ring⟩
  · rintro ⟨m, k, rfl⟩
    have hθ := intCast_mul_mem_leftOrder_lattice_periodPair_of_quadratic hrel
    simpa [zsmul_eq_mul] using add_mem (τ.periodPair.lattice.leftOrder.algebraMap_mem m)
      (τ.periodPair.lattice.leftOrder.smul_mem hθ k)

/-- If $`\tau \in \mathbb{H}` satisfies a primitive integral quadratic relation
$`a \tau^2 + b \tau + c = 0`, then the left order of $`\mathbb{Z} \tau + \mathbb{Z}` is
$`\mathbb{Z}[a \tau]`. -/
theorem leftOrder_lattice_periodPair_eq_adjoin_of_quadratic_of_linearCombination_eq_one
    {τ : ℍ} {a b c : ℤ} (hrel : (a : ℂ) * (τ : ℂ) ^ 2 + b * (τ : ℂ) + c = 0)
    (hprim : ∃ u v w : ℤ, u * a + v * b + w * c = 1) :
    τ.periodPair.lattice.leftOrder = Algebra.adjoin ℤ {(a : ℂ) * (τ : ℂ)} := by
  refine le_antisymm (fun x hx ↦ ?_) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (intCast_mul_mem_leftOrder_lattice_periodPair_of_quadratic hrel)))
  obtain ⟨m, k, rfl⟩ :=
    (mem_leftOrder_lattice_periodPair_iff_of_quadratic_of_linearCombination_eq_one
      hrel hprim).mp hx
  set S := Algebra.adjoin ℤ {(a : ℂ) * (τ : ℂ)}
  simpa [zsmul_eq_mul] using add_mem (S.algebraMap_mem m)
    (S.smul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) k)

/-- For a monic quadratic point $`\tau^2 + B \tau + C = 0`, the left order of
$`\mathbb{Z} \tau + \mathbb{Z}` agrees with {name}`UpperHalfPlane.quadraticOrder`. -/
theorem leftOrder_lattice_periodPair_eq_quadraticOrder {τ : ℍ} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) : τ.periodPair.lattice.leftOrder = τ.quadraticOrder hτ :=
  Subalgebra.ext fun x ↦ Submodule.mem_leftOrder_iff.trans
    (τ.mem_quadraticOrder_iff_mul_mem hτ x).symm

end LeftOrder

end UpperHalfPlane
