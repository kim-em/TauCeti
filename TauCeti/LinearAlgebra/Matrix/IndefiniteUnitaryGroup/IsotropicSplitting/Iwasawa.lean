/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Witt-to-Iwasawa factorization for isotropic splittings

Given an isotropic splitting $`D`, an {name}`TauCeti.IsotropicSplitting` for $`A`, $`A_0` and $`p`,
of a hermitian Gram matrix {forward_lean (ns := TauCeti)}`(A : Matrix n n R)`, this file proves an
abstract Witt-to-Iwasawa factorization for {name}`Matrix.unitaryGroupOf` of $`A`: if every
left-invertible $`n \times p` frame can be right-multiplied by an element of a subgroup
$`B \le \operatorname{GL} p R` into a distinguished class $`P`, and any two isotropic frames in $`P`
differ on the left by an element of $`C \subseteq \operatorname{unitaryGroupOf}(A)`, then every
$`u \in \operatorname{unitaryGroupOf}(A)` factors as $`u \kappa` lying in the parabolic subgroup
{name}`TauCeti.IsotropicSplitting.parabolic` of $`D` with $`\kappa \in C` and action on
{name}`TauCeti.IsotropicSplitting.k` of $`D` in $`B`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`: produces $`\kappa \in C`
  and $`b \in B` with $`(u \kappa) k = k b`, where $`k` is {name}`TauCeti.IsotropicSplitting.k` of
  $`D`.
* {forward}`TauCeti.IsotropicSplitting.exists_mul_mem_parabolic_of_witt`: specializes to
  $`B = \top`, giving $`\kappa \in C` with $`u \kappa` lying in the parabolic subgroup
  {name}`TauCeti.IsotropicSplitting.parabolic` of $`D`.

## Provenance

Adapted from the source's Witt-to-Iwasawa lemma in
src/Lib/Adelic/Witt/IwasawaDecomposition.lean of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* J. Tits, _Reductive groups over local fields_, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p]
  [DecidableEq n] [DecidableEq n₀] [DecidableEq p]
  {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)

/-- *Abstract Witt-to-Iwasawa factorization*: let {lean}`P` be a class of frames such that every
left-invertible frame can be right-multiplied into {lean}`P` by an element of a subgroup
$`B \le \operatorname{GL} p R`, and any two isotropic frames in {lean}`P` differ on the left by an
element of $`C \subseteq \operatorname{unitaryGroupOf}(A)`. Then for every
$`u \in \operatorname{unitaryGroupOf}(A)`, there exist $`\kappa \in C` and $`b \in B` such that
$`(u \kappa) k = k b`, where $`k` is {name}`TauCeti.IsotropicSplitting.k` of $`D`. -/
theorem exists_mul_mul_k_eq_k_mul_of_witt {P : Matrix n p R → Prop} {C : Set (unitaryGroupOf A)}
    {B : Subgroup (GL p R)} (u : unitaryGroupOf A)
    (hB : ∀ {X : Matrix n p R}, (∃ L : Matrix p n R, L * X = 1) →
      ∃ b ∈ B, P (X * (b : Matrix p p R)))
    (hWitt : ∀ {X Y : Matrix n p R}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, ((κ : GL n R) : Matrix n n R) * X = Y) :
    ∃ κ ∈ C, ∃ b ∈ B,
      (((u * κ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k = D.k * (b : Matrix p p R) := by
  have hleft (g : unitaryGroupOf A) :
      ∃ L : Matrix p n R, L * ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k) = 1 :=
    ⟨D.kCoord * ((g : GL n R) : Matrix n n R), by simp [Matrix.mul_assoc]⟩
  obtain ⟨b₁, hb₁, hP₁⟩ := hB (hleft 1)
  obtain ⟨b₂, hb₂, hP₂⟩ := hB (hleft u)
  have hiso (g : unitaryGroupOf A) (b : GL p R) :
      ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R))ᴴ * A *
        ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R)) = 0 := by
    calc ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R))ᴴ * A *
          ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b : Matrix p p R))
        = (D.k * (b : Matrix p p R))ᴴ * A * (D.k * (b : Matrix p p R)) := by
          rw [Matrix.mul_assoc ((((g⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R)),
            conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := R)
              (mem_unitaryGroupOf_iff.mp (g⁻¹).property)]
      _ = (b : Matrix p p R)ᴴ * (D.kᴴ * A * D.k) * (b : Matrix p p R) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [D.gram_kk, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨κ, hκ, hκeq⟩ := hWitt hP₁ hP₂ (hiso 1 b₁) (hiso u b₂)
  refine ⟨κ, hκ, b₂ * b₁⁻¹, mul_mem hb₂ (inv_mem hb₁), ?_⟩
  have hκeq' : ((κ : GL n R) : Matrix n n R) * D.k * (b₁ : Matrix p p R) =
      (((u⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k * (b₂ : Matrix p p R) := by
    simpa [Matrix.mul_assoc] using hκeq
  calc (((u * κ : unitaryGroupOf A) : GL n R) : Matrix n n R) * D.k
      = ((u : GL n R) : Matrix n n R) * (((κ : GL n R) : Matrix n n R) * D.k *
          (b₁ : Matrix p p R)) * ((b₁⁻¹ : GL p R) : Matrix p p R) := by
        simp [Matrix.mul_assoc]
    _ = ((u : GL n R) : Matrix n n R) * ((((u⁻¹ : unitaryGroupOf A) : GL n R) : Matrix n n R) *
          D.k * (b₂ : Matrix p p R)) * ((b₁⁻¹ : GL p R) : Matrix p p R) := by
        rw [hκeq']
    _ = D.k * ((b₂ * b₁⁻¹ : GL p R) : Matrix p p R) := by
        simp [Matrix.mul_assoc]

/-- Under the hypotheses of {name}`exists_mul_mul_k_eq_k_mul_of_witt` with $`B = \top`, every
element $`u \in \operatorname{unitaryGroupOf}(A)` can be right-multiplied by some $`\kappa \in C`
into the parabolic subgroup {lean}`D.parabolic`. -/
theorem exists_mul_mem_parabolic_of_witt {P : Matrix n p R → Prop} {C : Set (unitaryGroupOf A)}
    (u : unitaryGroupOf A)
    (hB : ∀ {X : Matrix n p R}, (∃ L : Matrix p n R, L * X = 1) →
      ∃ b : GL p R, P (X * (b : Matrix p p R)))
    (hWitt : ∀ {X Y : Matrix n p R}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, ((κ : GL n R) : Matrix n n R) * X = Y) :
    ∃ κ ∈ C, u * κ ∈ D.parabolic := by
  obtain ⟨κ, hκ, b, -, hb⟩ := D.exists_mul_mul_k_eq_k_mul_of_witt (B := ⊤) u
    (fun hX ↦ let ⟨b, hb⟩ := hB hX; ⟨b, Subgroup.mem_top b, hb⟩) hWitt
  exact ⟨κ, hκ, D.mem_parabolic_iff.mpr ⟨b, hb⟩⟩

end TauCeti.IsotropicSplitting
