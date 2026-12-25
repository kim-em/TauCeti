/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.MuNRep
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic

set_option doc.verso true

/-!
# Degree-one local Galois cohomology with trivial coefficients

For a nonarchimedean local field $`K` and a prime $`p` invertible in $`K`, the continuous cohomology
$`H^1(G_K, \mathbb{F}_p)` is finite and hence finite-dimensional. If $`K` contains a primitive
$`p`th root of unity, Kummer theory shows that it is nontrivial, and of dimension two when $`p` is
moreover invertible in the valuation ring $`\mathcal{O}[K]`. If $`K` is a finite compatible
extension of $`\mathbb{Q}_p` containing a primitive $`p`th root of unity, its dimension is
$`[K : \mathbb{Q}_p] + 2`: Kummer theory identifies it with $`K^x/(K^x)^p`, which for every finite
compatible extension of $`\mathbb{Q}_p` has $`p \cdot \#\mu_p(K) \cdot p^{[K : \mathbb{Q}_p]}`
elements.

These degree-one counts are the arithmetic input to generator ranks of maximal pro-$`p`
Galois quotients.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., VII §3.
* J.-P. Serre, _Galois Cohomology_, II §5.2.
-/

public section

namespace TauCeti

open ContCohomology ClassFieldTheory _root_.ValuativeRel

universe u

variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [Fact p.Prime] in
/-- Degree-one absolute Galois cohomology with trivial $`\mathbb{Z}/p` coefficients is finite when
{lean}`p` is nonzero in the local field, even when {lean}`p` is not prime. At prime {lean}`p`, this
also supplies its finite-dimensionality over $`\mathbb{F}_p`. -/
instance finite_cohomFp_one_absoluteGaloisGroup [NeZero (p : K)] :
    Finite (cohomFp p (Field.absoluteGaloisGroup K) 1) := by
  have : NeZero p := ⟨fun h ↦ NeZero.ne (p : K) (by simp [h])⟩
  exact finite_continuousCohomology_of_le_one (NeZero.ne (p : K))
    (trivialFp p (Field.absoluteGaloisGroup K))
    (isSmoothDiscrete_trivialFp p (Field.absoluteGaloisGroup K)) (by omega)

omit [Fact p.Prime] in
/-- If the local field contains a primitive {lean}`p`th root of unity with $`1 < p`, then
$`H^1(G_K, \mathbb{Z}/p)` with trivial coefficients is nontrivial: by Kummer theory it has as many
elements as $`K^x/(K^x)^p`, a nonzero multiple of {lean}`p`. -/
theorem nontrivial_cohomFp_one_absoluteGaloisGroup_of_isPrimitiveRoot [Fact (1 < p)] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) : Nontrivial (cohomFp p (Field.absoluteGaloisGroup K) 1) := by
  have hp : 1 < p := Fact.out
  have : NeZero p := ⟨by omega⟩
  have : NeZero (p : K) := hζ.neZero'
  have hcard := natCard_cohomFp_one_absoluteGaloisGroup_of_isPrimitiveRoot p K hζ
  rw [powerClassQuotient, powerSubgroup_eq_range_powMonoidHom,
    card_powerClasses (NeZero.ne (p : K)), mul_assoc] at hcard
  rw [← Finite.one_lt_card_iff_nontrivial]
  exact hp.trans_le (Nat.le_of_dvd Nat.card_pos (Dvd.intro _ hcard.symm))

/-- For a finite compatible extension {lean}`K` of $`\mathbb{Q}_p`, the group $`K^x/(K^x)^p` of
{lean}`p`th power classes has $`p \cdot \#\mu_p(K) \cdot p^{[K : \mathbb{Q}_p]}` elements: the
residue-field factor of the local count is $`p^{f \cdot e}`, with $`f \cdot e = [K : \mathbb{Q}_p]`.
-/
theorem natCard_powerClassQuotient_eq_mul_pow_finrank
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] :
    Nat.card (powerClassQuotient Kˣ p) =
      p * Nat.card (rootsOfUnity p K) * p ^ Module.finrank ℚ_[p] K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  have hvaluation : natCastValuation K p (NeZero.ne (p : K)) =
      ramificationIndex ℚ_[p] K := by
    rw [natCastValuation_eq_ramificationIndex_mul (K := ℚ_[p]) p
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
      Padic.natCastValuation_self, mul_one]
  rw [powerClassQuotient, powerSubgroup_eq_range_powMonoidHom,
    card_powerClasses (NeZero.ne (p : K)), hvaluation, natCard_residueField ℚ_[p] K,
    Padic.natCard_residueField, ← ramificationIndex_mul_inertiaDegree ℚ_[p] K]
  ring

/-- *Away from the residue characteristic, $`H^1(G_K, \mathbb{F}_p)` has dimension two when
$`\mu_p \subseteq K`.* This follows from Kummer theory: $`H^1(G_K, \mathbb{F}_p)` has as many
elements as $`K^x/(K^x)^p`, whose order is $`p \cdot \#\mu_p(K) = p^2`. -/
theorem finrank_cohomFp_one_absoluteGaloisGroup_of_isUnit_of_exists_isPrimitiveRoot
    (hpK : IsUnit ((p : ℕ) : 𝒪[K])) (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    Module.finrank (ZMod p) (cohomFp p (Field.absoluteGaloisGroup K) 1) = 2 := by
  have : NeZero (p : K) := ⟨natCast_ne_zero_of_isUnit hpK⟩
  obtain ⟨ζ, hζ⟩ := hmu
  have hcard := natCard_cohomFp_one_absoluteGaloisGroup_of_isPrimitiveRoot p K hζ
  rw [powerClassQuotient, powerSubgroup_eq_range_powMonoidHom,
    card_powerClasses_of_isUnit hpK, hζ.card_rootsOfUnity] at hcard
  have hfin := Module.natCard_eq_pow_finrank (K := ZMod p)
    (V := cohomFp p (Field.absoluteGaloisGroup K) 1)
  rw [Nat.card_zmod, hcard] at hfin
  refine Nat.pow_right_injective (Fact.out : p.Prime).two_le ?_
  simpa [pow_two] using hfin.symm

/-- If a finite compatible extension of $`\mathbb{Q}_p` contains $`\mu_p`, then
$`\dim H^1(G_K, \mathbb{F}_p) = [K : \mathbb{Q}_p] + 2`. -/
theorem finrank_cohomFp_one_absoluteGaloisGroup_of_exists_isPrimitiveRoot
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    Module.finrank (ZMod p) (cohomFp p (Field.absoluteGaloisGroup K) 1) =
      Module.finrank ℚ_[p] K + 2 := by
  obtain ⟨ζ, hζ⟩ := hmu
  have : NeZero (p : K) := ⟨hζ.neZero'.out⟩
  have hcard := natCard_cohomFp_one_absoluteGaloisGroup_of_isPrimitiveRoot p K hζ
  rw [natCard_powerClassQuotient_eq_mul_pow_finrank, hζ.card_rootsOfUnity] at hcard
  have hfin := Module.natCard_eq_pow_finrank (K := ZMod p)
    (V := cohomFp p (Field.absoluteGaloisGroup K) 1)
  rw [Nat.card_zmod, hcard] at hfin
  refine Nat.pow_right_injective (Fact.out : p.Prime).two_le ?_
  dsimp only
  rw [← hfin]
  ring

end TauCeti
