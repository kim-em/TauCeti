/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Connes
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The scaled HKR projection is a map of mixed complexes

Let $`A` be a commutative $`R`-algebra, where $`R` is a $`\mathbb{Q}`-algebra. The scaled HKR
projection

$`\mu_n = \pi_n / n! : C_n(A/R) \to \Omega^n_{A/R}`,
$`a_0 \otimes a_1 \otimes \cdots \otimes a_n \mapsto (1 / n!) a_0 da_1 \land \cdots \land da_n`,

on normalized Hochschild chains is a map of mixed complexes
$`(C(A/R), b, B) \to (\Omega^\bullet_{A/R}, 0, d)`: it kills Hochschild boundaries,
$`\mu_n \circ b = 0`, and it intertwines Connes' operator with the de Rham differential,
$`\mu_{n+1} \circ B = d \circ \mu_n`. The second identity is
$`\pi_{n+1} \circ B = (n + 1) d \circ \pi_n`
({name}`TauCeti.normalizedHochschildChains.hkrProjection_B`) divided by $`(n + 1)!`.

On Hochschild homology the induced map is a retraction of the antisymmetrization map
$`\varepsilon_n`, $`\mu_n \circ \varepsilon_n = id`, since $`\pi_n \circ \varepsilon_n = n!`; it
also intertwines Connes' operator on homology with the de Rham differential. The antisymmetrization
map itself is not a map of mixed complexes on chains; on homology it satisfies
$`B \circ \varepsilon_n = \varepsilon_{n+1} \circ d`
({name}`TauCeti.normalizedHochschildChains.homologyB_hkrAntisymmetrization`).

## Main definitions

* {forward}`TauCeti.normalizedHochschildChains.hkrScaledProjection`: $`\mu_n = \pi_n / n!` on
  chains.
* {forward}`TauCeti.normalizedHochschildChains.hkrHomologyScaledProjection`: the induced map on
  homology.

## Main results

* {forward}`TauCeti.normalizedHochschildChains.hkrScaledProjection_comp_b`: $`\mu_n \circ b = 0`.
* {forward}`TauCeti.normalizedHochschildChains.hkrScaledProjection_B`:
  $`\mu_{n+1} \circ B = d \circ \mu_n`.
* {forward}`TauCeti.normalizedHochschildChains.hkrHomologyScaledProjection_hkrAntisymmetrization`:
  $`\mu_n \circ \varepsilon_n = id` on homology.
* {forward}`TauCeti.normalizedHochschildChains.hkrHomologyScaledProjection_homologyB`:
  $`\mu_{n+1} \circ B = d \circ \mu_n` on homology.

## References

* J.-L. Loday and D. Quillen, _Cyclic homology and the Lie algebra homology of matrices_,
  Comment. Math. Helv. 59 (1984) 565–591, Proposition 2.2 and its proof, pp. 572–573.
-/

public section

open Function
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ R]

/-- *The scaled HKR projection* $`\mu_n = \pi_n / n!` on normalized Hochschild chains, sending
$`a_0 \otimes a_1 \otimes \cdots \otimes a_n` to $`(1 / n!) a_0 da_1 \land \cdots \land da_n`. -/
def hkrScaledProjection (n : ℕ) :
    normalizedHochschildChains R A n →ₗ[R] ⋀[A]^n (Ω[A⁄R]) :=
  algebraMap ℚ R (n.factorial : ℚ)⁻¹ • hkrProjection R A n

/-- $`\mu_n x` is $`1 / n!` times the HKR projection $`\pi_n x`. -/
theorem hkrScaledProjection_apply (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrScaledProjection R A n x = algebraMap ℚ R (n.factorial : ℚ)⁻¹ • hkrProjection R A n x := by
  rw [hkrScaledProjection, LinearMap.smul_apply]

/-- $`n! \cdot \mu_n = \pi_n`. -/
theorem factorial_smul_hkrScaledProjection (n : ℕ) (x : normalizedHochschildChains R A n) :
    n.factorial • hkrScaledProjection R A n x = hkrProjection R A n x := by
  rw [hkrScaledProjection_apply,
    TauCeti.nsmul_algebraMap_inv_natCast_smul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- $`\mu_0` is the HKR projection $`\pi_0`, the identification of zero-chains with {lean}`A`. -/
@[simp]
theorem hkrScaledProjection_zero (x : normalizedHochschildChains R A 0) :
    hkrScaledProjection R A 0 x = hkrProjection R A 0 x := by
  rw [← factorial_smul_hkrScaledProjection, Nat.factorial_zero, one_smul]

/-- $`\mu_1` is the HKR projection $`\pi_1`. -/
@[simp]
theorem hkrScaledProjection_one (x : normalizedHochschildChains R A 1) :
    hkrScaledProjection R A 1 x = hkrProjection R A 1 x := by
  rw [← factorial_smul_hkrScaledProjection, Nat.factorial_one, one_smul]

/-- $`\mu_n` sends $`a_0 \otimes a_1 \otimes \cdots \otimes a_n` to
$`(1 / n!) a_0 da_1 \land \cdots \land da_n`. -/
@[simp]
theorem hkrScaledProjection_tensor (n : ℕ) (a : Fin (n + 1) → A) :
    hkrScaledProjection R A n (tensor R A n a) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ •
        a 0 • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i.succ)) := by
  rw [hkrScaledProjection_apply, hkrProjection_tensor]

/-- $`\mu_n` of an antisymmetrized chain is the corresponding form:
$`\mu_n (\sum_{\sigma} \operatorname{sgn} \sigma \cdot a_0 \otimes a_{\sigma}(1) \otimes \cdots \otimes a_{\sigma}(n)) = a_0 da_1 \land \cdots \land da_n`.
-/
@[simp]
theorem hkrScaledProjection_antisymmetrizedChain (n : ℕ) (a₀ : A) (a : Fin n → A) :
    hkrScaledProjection R A n (antisymmetrizedChain R A n a₀ a) =
      a₀ • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i)) := by
  rw [hkrScaledProjection_apply, hkrProjection_antisymmetrizedChain,
    TauCeti.algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- *$`\mu_n` kills Hochschild boundaries*: $`\mu_n \circ b = 0`. -/
@[simp]
theorem hkrScaledProjection_comp_b (n : ℕ) : hkrScaledProjection R A n ∘ₗ b R A n = 0 := by
  rw [hkrScaledProjection, LinearMap.smul_comp, hkrProjection_comp_b, smul_zero]

/-- *$`\mu` intertwines Connes' operator with the de Rham differential*:
$`\mu_{n+1} \circ B = d \circ \mu_n` on normalized chains. -/
@[simp]
theorem hkrScaledProjection_B (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrScaledProjection R A (n + 1) (B R A n x) =
      TauCeti.DeRham.d R A n (hkrScaledProjection R A n x) := by
  -- `1 / (n + 1)! = (1 / n!) (1 / (n + 1))`, and `1 / (n + 1)` cancels the factor `n + 1`.
  have h : ((n + 1).factorial : ℚ)⁻¹ = (n.factorial : ℚ)⁻¹ * ((n + 1 : ℕ) : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  rw [hkrScaledProjection_apply, hkrProjection_B, h, map_mul, mul_smul,
    TauCeti.algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 n.succ_ne_zero),
    hkrScaledProjection_apply, LinearMap.map_smul_of_tower]

/-- $`\mu_{n+1} \circ B = d \circ \mu_n`, as an equality of linear maps. -/
theorem hkrScaledProjection_comp_B (n : ℕ) :
    hkrScaledProjection R A (n + 1) ∘ₗ B R A n =
      (TauCeti.DeRham.d R A n).restrictScalars R ∘ₗ hkrScaledProjection R A n :=
  LinearMap.ext (hkrScaledProjection_B R A n)

section Homology

/-- The scaled HKR projection $`\mu_n = \pi_n / n!` on normalized Hochschild homology. -/
def hkrHomologyScaledProjection (n : ℕ) :
    (chainComplex R A).homology n →ₗ[R] ⋀[A]^n (Ω[A⁄R]) :=
  algebraMap ℚ R (n.factorial : ℚ)⁻¹ • hkrHomologyProjection R A n

/-- On homology, $`\mu_n x` is $`1 / n!` times the HKR projection $`\pi_n x`. -/
theorem hkrHomologyScaledProjection_apply (n : ℕ) (x : (chainComplex R A).homology n) :
    hkrHomologyScaledProjection R A n x =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ • hkrHomologyProjection R A n x := by
  rw [hkrHomologyScaledProjection, LinearMap.smul_apply]

/-- $`n! \cdot \mu_n = \pi_n` on homology. -/
theorem factorial_smul_hkrHomologyScaledProjection (n : ℕ)
    (x : (chainComplex R A).homology n) :
    n.factorial • hkrHomologyScaledProjection R A n x = hkrHomologyProjection R A n x := by
  rw [hkrHomologyScaledProjection_apply,
    TauCeti.nsmul_algebraMap_inv_natCast_smul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- $`\mu_n` on the class of a cycle is $`\mu_n` of the cycle. -/
@[simp]
theorem hkrHomologyScaledProjection_homologyπ (n : ℕ) (z : (chainComplex R A).cycles n) :
    hkrHomologyScaledProjection R A n ((chainComplex R A).homologyπ n z) =
      hkrScaledProjection R A n
        ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  rw [hkrHomologyScaledProjection_apply, hkrHomologyProjection_homologyπ,
    hkrScaledProjection_apply]

/-- $`\mu_n` of an antisymmetrized class is the corresponding form:
$`\mu_n [\sum_{\sigma} \operatorname{sgn} \sigma \cdot a_0 \otimes a_{\sigma}(1) \otimes \cdots \otimes a_{\sigma}(n)] = a_0 da_1 \land \cdots \land da_n`.
-/
@[simp]
theorem hkrHomologyScaledProjection_antisymmetrizedClass (n : ℕ) (a₀ : A) (a : Fin n → A) :
    hkrHomologyScaledProjection R A n (antisymmetrizedClass R A n a₀ a) =
      a₀ • exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D R A (a i)) := by
  rw [hkrHomologyScaledProjection_apply, hkrHomologyProjection_antisymmetrizedClass,
    TauCeti.algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- *$`\mu_n` is a retraction of the antisymmetrization map*: $`\mu_n \circ \varepsilon_n = id`. -/
@[simp]
theorem hkrHomologyScaledProjection_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    hkrHomologyScaledProjection R A n (hkrAntisymmetrization R A n ω) = ω := by
  rw [hkrHomologyScaledProjection_apply, hkrHomologyProjection_hkrAntisymmetrization,
    TauCeti.algebraMap_inv_natCast_smul_nsmul (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- $`\mu_n` is a left inverse of the antisymmetrization map $`\varepsilon_n`. -/
theorem leftInverse_hkrHomologyScaledProjection (n : ℕ) :
    LeftInverse (hkrHomologyScaledProjection R A n) (hkrAntisymmetrization R A n) :=
  hkrHomologyScaledProjection_hkrAntisymmetrization R A n

/-- $`\mu_n` is surjective on Hochschild homology. -/
theorem hkrHomologyScaledProjection_surjective (n : ℕ) :
    Surjective (hkrHomologyScaledProjection R A n) :=
  (leftInverse_hkrHomologyScaledProjection R A n).surjective

/-- *$`\mu` intertwines Connes' operator with the de Rham differential on homology*:
$`\mu_{n+1} \circ B = d \circ \mu_n` on normalized Hochschild homology. -/
@[simp]
theorem hkrHomologyScaledProjection_homologyB (n : ℕ) (x : (chainComplex R A).homology n) :
    hkrHomologyScaledProjection R A (n + 1) (homologyB R A n x) =
      TauCeti.DeRham.d R A n (hkrHomologyScaledProjection R A n x) := by
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective n x
  rw [homologyB_homologyπ, hkrHomologyScaledProjection_homologyπ,
    hkrHomologyScaledProjection_homologyπ, iCycles_cyclesB, hkrScaledProjection_B]

end Homology

end TauCeti.normalizedHochschildChains
