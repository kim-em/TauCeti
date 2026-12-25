/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.IntegralLattice.Binary.Character
public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The ordered Euler product of a binary lattice at $`s = 1`

Let $`L` be a nondegenerate integral lattice of rank two whose primitive discriminant $`\Delta` is
not a square, as for every definite and every anisotropic indefinite binary lattice. Its quadratic
character $`\chi_L` ({name}`TauCeti.IntegralLattice.binaryChar`) is then nontrivial, and at every
prime $`p \nmid 2 \det L` the normalized local density $`\alpha_p(L) / 2` is the inverse Euler
factor $`1 - \chi_L(p) / p` of $`L(s, \chi_L)` at $`s = 1`
({name}`TauCeti.IntegralLattice.inv_half_localDensity_gramMatrix_eq_inv_one_sub_binaryChar`).

At $`s = 1` the Euler product of $`\chi_L` converges only conditionally, so the product of the local
densities over all primes has a value only as a limit of ordered partial products. This file
computes that limit. For a finite set $`S` of primes, the products of $`(1 - \chi_L(p) / p)^{-1}`
over the primes $`p < N` outside $`S` converge, as $`N \to \infty`, to

```
L(1, χ_L) · ∏_{p ∈ S} (1 - χ_L(p) / p),
```

a positive real number. The convergence is the ordered Euler product of a nontrivial Dirichlet
character at $`s = 1`
({name}`DirichletCharacter.tendsto_prod_primesLE_filter_notMem_inv_LFunction_one`); the positivity
holds because $`L(1, \chi_L) > 0` for a nontrivial quadratic character and every deleted factor is a
positive real number ({name}`DirichletCharacter.LFunction_one_mul_prod_one_sub_pos`). Consequently,
for a ℤ-basis $`b` of $`L` with Gram matrix $`B` and any finite set $`S` of primes containing those
dividing $`2 \det B`, the ordered partial products of the normalized local densities converge:

```
∏_{p < N} (α_p(B) / 2)⁻¹  ⟶  ∏_{p ∈ S} (α_p(B) / 2)⁻¹ (1 - χ_L(p) / p) · L(1, χ_L).
```

This is the analytic side of the mass of a positive definite binary genus: Conway and Sloane's mass
formula in rank two reads
$`\operatorname{mass}(L) = (2 / \pi) (\det B)^{3/2} \prod_p (\alpha_p(B) / 2)^{-1}`, with the
product taken in increasing order of the primes. The product does not converge unconditionally, and
nothing here asserts an unordered product.

## Main results

* {forward}`TauCeti.IntegralLattice.tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar`:
  the ordered Euler products of $`\chi_L` with the factors at a finite set $`S` deleted converge to
  $`L(1, \chi_L) \prod_{p \in S} (1 - \chi_L(p) / p)`.
* {forward}`TauCeti.IntegralLattice.LFunction_binaryChar_one_mul_prod_one_sub_pos`: that limit is a
  positive real number.
* {forward}`TauCeti.IntegralLattice.tendsto_prod_inv_half_localDensity_gramMatrix`: the ordered
  partial products of the normalized local densities of $`L` converge to
  $`\prod_{p \in S} (\alpha_p / 2)^{-1} (1 - \chi_L(p) / p) \cdot L(1, \chi_L)`.

## References

* J. H. Conway and N. J. A. Sloane, _Low-dimensional lattices. IV. The mass formula_,
  Proc. Roy. Soc. London A 419 (1988), equation (2) and section 12.
-/

public section

open Filter Finset Module
open scoped Topology ComplexOrder

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

/-- For a nonsquare primitive discriminant, the complex character of the lattice is nontrivial. -/
private theorem binaryChar_ne_one {hV : finrank ℚ V = 2} [L.IsNondegenerate]
    (hΔ : ¬ IsSquare (L.binaryDiscriminant hV)) : L.binaryChar ℂ hV ≠ 1 := by
  rwa [Ne, binaryChar_eq_one_iff]

/-- *The ordered Euler product of a binary lattice at $`s = 1`.* Let {lean}`L` be a nondegenerate
binary lattice whose primitive discriminant $`\Delta` is not a square, and {lean}`S` a finite set of
primes. The products of $`(1 - \chi_L(p) / p)^{-1}` over the primes $`p < N` outside {lean}`S`
converge to $`L(1, \chi_L) \prod_{p \in S} (1 - \chi_L(p) / p)` as $`N \to \infty`.

This is a limit of ordered cutoffs: the Euler product of $`\chi_L` at $`s = 1` does not converge
unconditionally. -/
theorem tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar (hV : finrank ℚ V = 2)
    [L.IsNondegenerate] (hΔ : ¬ IsSquare (L.binaryDiscriminant hV)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N with p ∉ S, (1 - L.binaryChar ℂ hV p / p)⁻¹)
      atTop (𝓝 (DirichletCharacter.LFunction (L.binaryChar ℂ hV) 1 *
        ∏ p ∈ S, (1 - L.binaryChar ℂ hV p / p))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Nat.primesLE] using
    (L.binaryChar ℂ hV).tendsto_prod_primesLE_filter_notMem_inv_LFunction_one
      (L.binaryChar_ne_one hΔ) hS

/-- *The limit of the ordered Euler product is positive.* For a nondegenerate binary lattice
whose primitive discriminant is not a square and a finite set {lean}`S` of primes,
$`L(1, \chi_L) \prod_{p \in S} (1 - \chi_L(p) / p)` is a positive real number. -/
theorem LFunction_binaryChar_one_mul_prod_one_sub_pos (hV : finrank ℚ V = 2) [L.IsNondegenerate]
    (hΔ : ¬ IsSquare (L.binaryDiscriminant hV)) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < DirichletCharacter.LFunction (L.binaryChar ℂ hV) 1 *
      ∏ p ∈ S, (1 - L.binaryChar ℂ hV p / p) :=
  DirichletCharacter.LFunction_one_mul_prod_one_sub_pos (L.binaryChar_isQuadratic ℂ hV)
    (L.binaryChar_ne_one hΔ) fun p hp ↦ (hS p hp).one_lt

/-- The ordered Euler products of the real character, with the factors at the primes of a finite set
{lean}`S` deleted, converge to
$`\operatorname{Re} L(1, \chi_L) \prod_{p \in S \text{ prime}} (1 - \chi_L(p) / p)`. -/
private theorem tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar_real
    (hV : finrank ℚ V = 2) [L.IsNondegenerate] (hΔ : ¬ IsSquare (L.binaryDiscriminant hV))
    (S : Finset ℕ) :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N with p ∉ S, (1 - L.binaryChar ℝ hV p / p)⁻¹)
      atTop (𝓝 ((DirichletCharacter.LFunction (L.binaryChar ℂ hV) 1).re *
        ∏ p ∈ S.subtype Nat.Prime, (1 - L.binaryChar ℝ hV (p : ℕ) / (p : ℕ)))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (L.tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar hV hΔ
      (S := S.filter Nat.Prime) fun _ hp ↦ (mem_filter.mp hp).2)
  -- deleting the factors at `S` or at its primes gives the same products
  have hfilter (N : ℕ) : {p ∈ Nat.primesBelow N | p ∉ S.filter Nat.Prime} =
      {p ∈ Nat.primesBelow N | p ∉ S} := by
    ext p
    simp +contextual [Nat.mem_primesBelow]
  -- the complex character is the real one followed by `ℝ → ℂ`
  have hreal (n : ℕ) : L.binaryChar ℂ hV n = (L.binaryChar ℝ hV n : ℂ) := by
    rw [← L.binaryChar_ringHomComp hV Complex.ofRealHom, MulChar.ringHomComp_apply,
      Complex.ofRealHom_eq_coe]
  simp only [Function.comp_def, hfilter, hreal] at h
  rw [prod_subtype_eq_prod_filter (f := fun p : ℕ ↦ 1 - L.binaryChar ℝ hV p / p)]
  convert h using 2 with N
  · norm_cast
  · norm_cast
    rw [Complex.re_mul_ofReal]

/-- *The ordered product of the normalized local densities of a binary lattice.* Let {lean}`L` be a
nondegenerate binary lattice whose primitive discriminant $`\Delta` is not a square, {lean}`b` a
ℤ-basis of {lean}`L`, $`\alpha_p` the local density of its Gram matrix at $`p`, and {lean}`S` a
finite set containing every prime dividing $`2 \det L`. The products of $`(\alpha_p / 2)^{-1}` over
the primes $`p < N` converge to
$`\prod_{p \in S \text{ prime}} (\alpha_p / 2)^{-1} (1 - \chi_L(p) / p) \cdot L(1, \chi_L)` as
$`N \to \infty`.

This is a limit of ordered cutoffs, as in the rank-two mass formula; at the primes outside {lean}`S`
the factors are the Euler factors of $`L(s, \chi_L)` at $`s = 1`, whose product converges only
conditionally. For a positive definite lattice the hypothesis on $`\Delta` holds because
$`\Delta < 0` ({name}`TauCeti.IntegralLattice.binaryDiscriminant_neg_of_isPosDef`). -/
theorem tendsto_prod_inv_half_localDensity_gramMatrix (hV : finrank ℚ V = 2)
    [L.IsNondegenerate] (hΔ : ¬ IsSquare (L.binaryDiscriminant hV)) (b : Basis (Fin 2) ℤ L)
    (S : Finset ℕ) (hS : ∀ p : ℕ, p.Prime → p ∣ (2 * L.determinant).natAbs → p ∈ S) :
    Tendsto (fun N : ℕ ↦ ((range N).subtype Nat.Prime).prod fun p : Nat.Primes ↦
        ((((L.gramMatrix b).map (Int.castRingHom ℤ_[p])).localDensity : ℝ) / 2)⁻¹) atTop
      (𝓝 (((S.subtype Nat.Prime).prod fun p : Nat.Primes ↦
          ((((L.gramMatrix b).map (Int.castRingHom ℤ_[p])).localDensity : ℝ) / 2)⁻¹ *
            (1 - L.binaryChar ℝ hV (p : ℕ) / (p : ℕ))) *
        (DirichletCharacter.LFunction (L.binaryChar ℂ hV) 1).re)) := by
  set α : Nat.Primes → ℝ := fun p ↦
    ((L.gramMatrix b).map (Int.castRingHom ℤ_[p])).localDensity
  -- beyond the largest element of `S`, the product splits into the factors at the primes of `S`
  -- and the Euler product of `χ_L` with those factors deleted
  have hsplit : ∀ᶠ N in atTop, (∏ p ∈ S.subtype Nat.Prime, (α p / 2)⁻¹) *
      ∏ p ∈ Nat.primesBelow N with p ∉ S, (1 - L.binaryChar ℝ hV p / p)⁻¹ =
        ∏ p ∈ (range N).subtype Nat.Prime, (α p / 2)⁻¹ := by
    filter_upwards [eventually_gt_atTop (S.sup id)] with N hN
    rw [← prod_filter_mul_prod_filter_not ((range N).subtype Nat.Prime) (fun p ↦ (p : ℕ) ∈ S)]
    congr 1
    · congr 1
      ext p
      simpa using fun hp ↦ (le_sup (f := id) hp).trans_lt hN
    -- at the primes below `N` outside `S`, the factors are the Euler factors of `χ_L`
    have hmap : (((range N).subtype Nat.Prime).filter fun p : {p : ℕ // p.Prime} ↦ ↑p ∉ S).map
        (Function.Embedding.subtype _) = {p ∈ Nat.primesBelow N | p ∉ S} := by
      ext q
      simp only [Nat.mem_primesBelow, Finset.mem_map, mem_filter, mem_subtype, mem_range,
        Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
      tauto
    rw [← hmap, prod_map]
    refine prod_congr rfl fun p hp ↦ ?_
    rw [Function.Embedding.subtype_apply, div_eq_mul_inv]
    -- `p` is an element of the subtype `{p : ℕ // p.Prime}`, not of `Nat.Primes`
    have : Fact (p : ℕ).Prime := ⟨p.property⟩
    exact (L.inv_half_localDensity_gramMatrix_eq_inv_one_sub_binaryChar hV b p
      fun h ↦ (mem_filter.mp hp).2 (hS p p.property h)).symm
  convert ((L.tendsto_prod_primesBelow_filter_notMem_inv_one_sub_binaryChar_real hV hΔ
    S).const_mul (∏ p ∈ S.subtype Nat.Prime, (α p / 2)⁻¹)).congr' hsplit using 2
  -- the statement indexes its products by `Nat.Primes` and the proof by `{p : ℕ // p.Prime}`,
  -- which is the definition of `Nat.Primes`; the two sides agree once `α` is unfolded
  · rfl
  rw [mul_comm (DirichletCharacter.LFunction _ 1).re, ← mul_assoc, ← prod_mul_distrib]
  rfl

end TauCeti.IntegralLattice
