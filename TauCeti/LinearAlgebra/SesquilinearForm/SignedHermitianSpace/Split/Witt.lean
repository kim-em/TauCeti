/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Decomposition
import TauCeti.Algebra.Ring.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Witt decomposition over the split quadratic algebra $`F \times F`

Let $`F` be a field and $`E = F \times F` with the involution $`\sigma (a, b) = (b, a)`. A finite
free $`\varepsilon`-hermitian space $`(V, h)` over $`E` is isometric to $`E^n` with the form
$`h(a, b) = \sum_i \sigma(a_i) \cdot (\varepsilon, 1) \cdot b_i`
({name}`TauCeti.SignedHermitianSpace.exists_linearEquiv_form_eq_sum_split`). Writing
$`a = (a_1, a_2)` with $`a_1, a_2 \in F^n`, this form is
$`(\varepsilon a_2 \cdot b_1, a_1 \cdot b_2)`: the two halves $`F^n \times 0` and $`0 \times F^n`
are totally isotropic and put in duality by the dot product. This file proves the *Witt
decomposition over $`F \times F`*: the Witt index of a space of rank $`n` is
$`\lfloor n / 2\rfloor`, the space is $`H^{\lfloor n/2\rfloor} \perp A` for every space $`A` of rank
{forward_lean}`n % 2`, and a space is anisotropic exactly when its rank is at most one. The
anisotropic part is thus $`0` or the line $`\langle(\varepsilon, 1)\rangle`, which for
$`\varepsilon = 1` is the standard line $`\langle1\rangle`.

## Main statements

* {forward}`TauCeti.SignedHermitianSpace.wittIndex_split`: the Witt index is
  $`\lfloor n / 2\rfloor`.
* {forward}`TauCeti.SignedHermitianSpace.equivalent_hyperbolic_prod_split`: the Witt decomposition.
* {forward}`TauCeti.SignedHermitianSpace.anisotropic_split_iff`: anisotropic spaces have rank at
  most one.

## References

* W. Scharlau, _Quadratic and Hermitian Forms_, Grundlehren der mathematischen Wissenschaften
  270, Springer (1985), Chapter 7.
-/

public section

open Module

namespace TauCeti

namespace SignedHermitianSpace

variable {F : Type*} [Field F] {σ : F × F →+* F × F} {ε : ℤˣ}

/-! ### The model space $`(F \times F)^n` -/

section Model

variable {n : ℕ}

/-- The first components $`a_1` of $`a : (F \times F)^n`. -/
private def fst₁ : (Fin n → F × F) →ₗ[F] Fin n → F :=
  LinearMap.pi fun i ↦ LinearMap.fst F F F ∘ₗ LinearMap.proj i

/-- The second components $`a_2` of $`a : (F \times F)^n`. -/
private def snd₁ : (Fin n → F × F) →ₗ[F] Fin n → F :=
  LinearMap.pi fun i ↦ LinearMap.snd F F F ∘ₗ LinearMap.proj i

/-- The vector $`(u, 0)` of $`(F \times F)^n`. -/
private def inl₁ : (Fin n → F) →ₗ[F] Fin n → F × F :=
  LinearMap.pi fun i ↦ LinearMap.inl F F F ∘ₗ LinearMap.proj i

/-- The vector $`(0, u)` of $`(F \times F)^n`. -/
private def inr₁ : (Fin n → F) →ₗ[F] Fin n → F × F :=
  LinearMap.pi fun i ↦ LinearMap.inr F F F ∘ₗ LinearMap.proj i

private theorem inl₁_apply (u : Fin n → F) (i : Fin n) : inl₁ u i = (u i, 0) := rfl
private theorem inr₁_apply (u : Fin n → F) (i : Fin n) : inr₁ u i = (0, u i) := rfl
private theorem fst₁_apply (a : Fin n → F × F) (i : Fin n) : fst₁ a i = (a i).1 := rfl
private theorem snd₁_apply (a : Fin n → F × F) (i : Fin n) : snd₁ a i = (a i).2 := rfl

private theorem smul_eq_inl₁ (a : Fin n → F × F) : ((1, 0) : F × F) • a = inl₁ (fst₁ a) :=
  funext fun i ↦ Prod.ext (by simp [inl₁_apply, fst₁_apply]) (by simp [inl₁_apply])

private theorem smul_eq_inr₁ (a : Fin n → F × F) : ((0, 1) : F × F) • a = inr₁ (snd₁ a) :=
  funext fun i ↦ Prod.ext (by simp [inr₁_apply]) (by simp [inr₁_apply, snd₁_apply])

/-- The form of the model:
$`\sum_i \sigma(a_i) \cdot (\varepsilon, 1) \cdot b_i = (\varepsilon a_2 \cdot b_1, a_1 \cdot b_2)`.
-/
private theorem sum_split_eq (hσ : ∀ x, σ x = x.swap) (a b : Fin n → F × F) :
    ∑ i, σ (a i) * (((ε : ℤ) : F), 1) * b i =
      (((ε : ℤ) : F) * (snd₁ a ⬝ᵥ fst₁ b), fst₁ a ⬝ᵥ snd₁ b) := by
  ext <;> simp only [hσ, Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, Prod.fst_swap,
    Prod.snd_swap, dotProduct, fst₁_apply, snd₁_apply, Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Model

/-! ### Witt decomposition -/

variable {V : Type*} [AddCommGroup V] [Module (F × F) V] [Module.Free (F × F) V]
  [Module.Finite (F × F) V] (H : SignedHermitianSpace (F × F) V σ ε)

/-- The Gram-diagonal line $`\langle(\varepsilon, 1)\rangle` has
$`\sigma (\varepsilon, 1) = \varepsilon \cdot (\varepsilon, 1)` for the swap {lean}`σ`. -/
private theorem apply_split_unit (hσ : ∀ x, σ x = x.swap) :
    σ (((ε : ℤ) : F), 1) = ε • (((ε : ℤ) : F), (1 : F)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> ext <;> simp [hσ]

/-- A space over $`F \times F` of rank at most one is anisotropic. -/
private theorem anisotropic_of_finrank_le_one (hσ : ∀ x, σ x = x.swap)
    (h : finrank (F × F) V ≤ 1) : H.Anisotropic := by
  obtain ⟨T, hT⟩ := H.exists_linearEquiv_form_eq_sum_split hσ rfl
  rw [anisotropic_iff]
  intro x hiso
  obtain ⟨hxx, hx⟩ := isIsotropic_def.1 hiso
  obtain ⟨a, rfl⟩ := T.surjective x
  have hsub : Subsingleton (Fin (finrank (F × F) V)) := Fin.subsingleton_iff_le_one.2 h
  rw [hT, sum_split_eq hσ] at hxx
  have h₂ : fst₁ a ⬝ᵥ snd₁ a = 0 := congrArg Prod.snd hxx
  -- Either every first component vanishes, or the (single) second component does.
  by_cases h₁ : ∀ i, (a i).1 = 0
  · refine one_ne_zero (congrArg Prod.fst (hx ((1, 0) : F × F) ?_))
    rw [← map_smul, smul_eq_inl₁]
    simp [show fst₁ a = 0 from funext h₁]
  · push Not at h₁
    obtain ⟨i₀, hi₀⟩ := h₁
    have hb : snd₁ a = 0 := funext fun i ↦ by
      obtain rfl := Subsingleton.elim i i₀
      have : (a i).1 * (a i).2 = 0 := by
        simpa [dotProduct, Fintype.sum_subsingleton _ i, fst₁_apply, snd₁_apply] using h₂
      simpa [snd₁_apply, hi₀] using this
    refine one_ne_zero (congrArg Prod.snd (hx ((0, 1) : F × F) ?_))
    rw [← map_smul, smul_eq_inr₁, hb]
    simp

/-- *Witt decomposition over $`F \times F`.* Let {lean}`σ` be the involution
$`(a, b) \mapsto (b, a)` of $`F \times F`. A finite free {lean}`ε`-hermitian space {lean}`V` of rank
$`n` over $`F \times F` is isometric to $`H^{\lfloor n/2\rfloor} \perp A` for every space $`A` of
rank {forward_lean}`n % 2`. -/
theorem equivalent_hyperbolic_prod_split [RingHomInvPair σ σ] (hσ : ∀ x, σ x = x.swap)
    {V' : Type*} [AddCommGroup V'] [Module (F × F) V'] [Module.Free (F × F) V']
    [Module.Finite (F × F) V'] (H' : SignedHermitianSpace (F × F) V' σ ε)
    (h : finrank (F × F) V' = finrank (F × F) V % 2) :
    Equivalent H ((hyperbolic (F × F) σ ε (Fin (finrank (F × F) V / 2))).prod H') :=
  H.equivalent_of_finrank_eq_split hσ _ (by simp [finrank_prod, h]; lia)

/-- *The Witt index over $`F \times F`.* Let {lean}`σ` be the involution $`(a, b) \mapsto (b, a)` of
$`F \times F`. A finite free {lean}`ε`-hermitian space of rank $`n` over $`F \times F` has Witt
index $`\lfloor n / 2\rfloor`. -/
theorem wittIndex_split (hσ : ∀ x, σ x = x.swap) :
    H.wittIndex = finrank (F × F) V / 2 := by
  have := RingHomInvPair.of_forall_eq_swap hσ
  refine le_antisymm (by have := H.two_mul_wittIndex_le_finrank; lia) ?_
  -- Compare with `H^⌊n/2⌋ ⊥ ⟨(ε, 1)⟩^(n % 2)`.
  let A := diagonal σ ε (fun _ : Fin (finrank (F × F) V % 2) ↦ (((ε : ℤ) : F), (1 : F)))
    (fun _ ↦ apply_split_unit hσ) fun _ ↦ IsUnit.mem_nonZeroDivisors
      (Prod.isUnit_iff.2 ⟨ε.isUnit.map (Int.castRingHom F), isUnit_one⟩)
  rw [(H.equivalent_hyperbolic_prod_split hσ A (by simp)).wittIndex_eq]
  simpa using card_le_wittIndex_hyperbolic_prod (K := F × F) (σ := σ) (ε := ε)
    (Fin (finrank (F × F) V / 2)) A

/-- *Anisotropic spaces over $`F \times F`.* Let {lean}`σ` be the involution
$`(a, b) \mapsto (b, a)` of $`F \times F`. A finite free {lean}`ε`-hermitian space over
$`F \times F` is anisotropic exactly when its rank is at most one. -/
theorem anisotropic_split_iff (hσ : ∀ x, σ x = x.swap) :
    H.Anisotropic ↔ finrank (F × F) V ≤ 1 := by
  have := RingHomInvPair.of_forall_eq_swap hσ
  refine ⟨fun h ↦ ?_, H.anisotropic_of_finrank_le_one hσ⟩
  by_contra hV
  obtain ⟨x, y, hxy⟩ := H.exists_isHyperbolicFrame_wittIndex
  have := H.wittIndex_split hσ
  exact (anisotropic_iff.1 h) _ (hxy.isIsotropic_left ⟨0, by lia⟩)

end SignedHermitianSpace

end TauCeti
