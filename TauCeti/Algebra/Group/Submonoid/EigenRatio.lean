/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Group.Units.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Ratios of monoid-endomorphism eigenvectors and submonoid divisibility

Let $`B` be a commutative monoid, let $`\varphi : G` be a monoid endomorphism of $`B`
({name}`FunLike` and {name}`MonoidHomClass` instances for G from B to B), and let $`t_1 : B` and
$`t_2 : B^x` satisfy
$`\varphi(t_1) = c \cdot t_1` and $`\varphi(t_2) = c \cdot t_2` for a common multiplier $`c : B`
(for example, Fontaine's period $`\log[\varepsilon]` and Colmez's period $`t` in $`B_{\max}`, both
multiplied by $`p` under Frobenius). Because $`\varphi (t_2 : B)` is automatically a unit of $`B`,
cancelling $`\varphi t_2` shows that the ratio $`t_1 \cdot t_2^{-1}` is fixed by $`\varphi`
({forward}`TauCeti.map_mul_inv_eq_of_map_eq_mul`), with no invertibility or regularity hypothesis on
$`c`.

When a monoid homomorphism $`j : H` ({name}`FunLike` and {name}`MonoidHomClass` instances for H from
B to D) maps $`t_1` and $`t_2` to elements $`d_1, d_2` of a submonoid-like subobject $`D_0 : S`
({name}`SetLike` and {name}`SubmonoidClass` instances for S over D, such as the subring
$`B_{dR}^+ \subseteq B_{dR}`) with $`d_2 \mid d_1` in $`D_0`, $`j(t_1 \cdot t_2^{-1})` lies in
$`D_0` ({forward}`TauCeti.map_mul_inv_mem_of_dvd`). Combining these with an identification of
$`\varphi`-fixed elements landing in $`D_0` with the image of a base map $`f : F \to B` (such as
$`B_{\max}^{\varphi=1} \cap B_{dR}^+ \subseteq \mathbb{Q}_p`) expresses $`t_1` as $`f(a) \cdot t_2`
({forward}`TauCeti.exists_eq_mul_of_map_eq_mul`), with {name}`IsUnit` $`a` when $`B` is a
commutative monoid with zero, $`F` is a group with zero, $`f` preserves zero ({name}`ZeroHomClass`),
and $`t_1 \ne 0` ({forward}`TauCeti.exists_isUnit_eq_mul_of_map_eq_mul`).

## Main results

* {forward}`TauCeti.map_mul_inv_eq_of_map_eq_mul`: the ratio $`t_1 \cdot t_2^{-1}` of two
  $`c`-eigenvectors of $`\varphi` is fixed by $`\varphi`.
* {forward}`TauCeti.map_mul_inv_mem_of_dvd`: if $`j t_1` and $`j t_2` lift to $`d_1, d_2 : D_0` with
  $`d_2 \mid d_1` in $`D_0`, then $`j(t_1 \cdot t_2^{-1}) \in D_0`.
* {forward}`TauCeti.exists_eq_mul_of_map_eq_mul`,
  {forward}`TauCeti.exists_isUnit_eq_mul_of_map_eq_mul`: if every $`\varphi`-fixed element of $`B`
  landing in $`D_0` lies in {forward_lean}`Set.range f`, then $`t_1 = f(a) \cdot t_2` for some
  $`a : F` (with {name}`IsUnit` $`a` when {forward_lean}`[CommMonoidWithZero B]`,
  {forward_lean}`[GroupWithZero F]`, $`f` preserves zero, and $`t_1 \ne 0`).

## References

* J.-M. Fontaine, _Le corps des périodes $`p`-adiques_, Astérisque 223 (1994).
* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  148 (1998), §III.
* X. Caruso, _An introduction to $`p`-adic period rings_, arXiv:1908.08424 (2019).
-/

public section

namespace TauCeti

section CommMonoid

variable {B D G H S : Type*} [CommMonoid B]

/-- If a monoid endomorphism {lean}`φ` of {lean}`B` scales both $`t_1 : B` and $`t_2 : B^x` by the
same factor $`c : B`, then {lean}`φ` fixes the ratio {lean}`t₁ * ↑t₂⁻¹`. -/
theorem map_mul_inv_eq_of_map_eq_mul [FunLike G B B] [MonoidHomClass G B B] (φ : G) {t₁ c : B}
    {t₂ : Bˣ} (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂) :
    φ (t₁ * ↑t₂⁻¹) = t₁ * ↑t₂⁻¹ := by
  refine (t₂.isUnit.map φ).mul_right_cancel ?_
  rw [← map_mul, Units.inv_mul_cancel_right, h₁, h₂]
  simp [mul_left_comm, mul_comm]

/-- If a monoid homomorphism {lean}`j` from {lean}`B` to {lean}`D` maps $`t_1 : B` and $`t_2 : B^x`
to elements $`d_1, d_2` of a submonoid-like subobject $`D_0 : S` with $`d_2 \mid d_1` in {lean}`D₀`,
then {lean}`j (t₁ * ↑t₂⁻¹)` lies in {lean}`D₀`. -/
theorem map_mul_inv_mem_of_dvd [CommMonoid D] [FunLike H B D] [MonoidHomClass H B D]
    [SetLike S D] [SubmonoidClass S D] (j : H) (D₀ : S) {t₁ : B} {t₂ : Bˣ} {d₁ d₂ : D₀}
    (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁) :
    j (t₁ * ↑t₂⁻¹) ∈ D₀ := by
  obtain ⟨u, hu⟩ := hdvd
  have hD : j t₁ = j t₂ * (u : D) := by rw [← hd₁, ← hd₂, hu, MulMemClass.coe_mul]
  have hq : j (t₁ * ↑t₂⁻¹) = (u : D) := by rw [map_mul, hD, mul_right_comm, ← map_mul]; simp
  exact hq ▸ u.property

/-- If a monoid endomorphism {lean}`φ` scales $`t_1 : B` and $`t_2 : B^x` by a common factor
{lean}`c`, a monoid homomorphism {lean}`j` maps them to $`d_1, d_2 : D_0` with $`d_2 \mid d_1`, and
every {lean}`φ`-fixed element of {lean}`B` landing in {lean}`D₀` lies in {lean}`Set.range f`, then
$`t_1 = f(a) \cdot t_2` for some $`a : F`. -/
theorem exists_eq_mul_of_map_eq_mul [CommMonoid D] [FunLike G B B] [MonoidHomClass G B B]
    [FunLike H B D] [MonoidHomClass H B D] [SetLike S D] [SubmonoidClass S D]
    (φ : G) (j : H) (D₀ : S) {F : Type*} (f : F → B) {t₁ c : B} {t₂ : Bˣ}
    (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂)
    {d₁ d₂ : D₀} (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁)
    (hfix : ∀ q, φ q = q → j q ∈ D₀ → q ∈ Set.range f) :
    ∃ a : F, t₁ = f a * t₂ := by
  obtain ⟨a, ha⟩ := hfix _ (map_mul_inv_eq_of_map_eq_mul φ h₁ h₂)
    (map_mul_inv_mem_of_dvd j D₀ hd₁ hd₂ hdvd)
  exact ⟨a, by simp [ha]⟩

end CommMonoid

section CommMonoidWithZero

variable {B D G H S F K : Type*} [CommMonoidWithZero B] [CommMonoid D] [GroupWithZero F]

/-- Normalization comparison for nonzero eigenperiods: under the hypotheses of
{name}`TauCeti.exists_eq_mul_of_map_eq_mul` with {lean}`[CommMonoidWithZero B]`,
{lean}`[GroupWithZero F]`, a zero-preserving map $`f : K` ({lean}`[FunLike K F B]`
{lean}`[ZeroHomClass K F B]`), and $`t_1 \ne 0`, there is a unit $`a : F` with
$`t_1 = f(a) \cdot t_2`. -/
theorem exists_isUnit_eq_mul_of_map_eq_mul [FunLike G B B] [MonoidHomClass G B B]
    [FunLike H B D] [MonoidHomClass H B D] [SetLike S D] [SubmonoidClass S D]
    [FunLike K F B] [ZeroHomClass K F B] (φ : G) (j : H) (D₀ : S) (f : K)
    {t₁ c : B} {t₂ : Bˣ} (ht₁ : t₁ ≠ 0) (h₁ : φ t₁ = c * t₁) (h₂ : φ t₂ = c * t₂)
    {d₁ d₂ : D₀} (hd₁ : (d₁ : D) = j t₁) (hd₂ : (d₂ : D) = j t₂) (hdvd : d₂ ∣ d₁)
    (hfix : ∀ q, φ q = q → j q ∈ D₀ → q ∈ Set.range f) :
    ∃ a : F, IsUnit a ∧ t₁ = f a * t₂ := by
  obtain ⟨a, ha⟩ := exists_eq_mul_of_map_eq_mul φ j D₀ f h₁ h₂ hd₁ hd₂ hdvd hfix
  refine ⟨a, isUnit_iff_ne_zero.mpr fun ha0 ↦ ht₁ ?_, ha⟩
  simp [ha, ha0]

end CommMonoidWithZero

end TauCeti
