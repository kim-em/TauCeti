/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.RingTheory.Norm.Equiv
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm relations for relative norms of $`1 - \zeta`

Let $`K \subseteq M = F(\mu_n) \subseteq N = F(\mu_{n\mathcal{l}})` be fields over a base field $`F`
over which $`\Phi_{n\mathcal{l}}` is irreducible (for instance $`F = \mathbb{Q}`), let
$`\zeta \in N` be a primitive $`n\mathcal{l}`-th root of unity and $`\eta \in M` with
$`\eta = \zeta^{\mathcal{l}}`. Let $`L` be any intermediate field of $`N / K`. This file computes
the norm to $`K` of $`N_{N/L}(1 - \zeta)` in terms of $`N_{M/K}(1 - \eta)`:

* if $`\mathcal{l} \mid n`, then $`N_{L/K}(N_{N/L}(1 - \zeta)) = N_{M/K}(1 - \eta)`;
* if $`\mathcal{l}` is a prime not dividing $`n` and $`K = F(\mu_m)` with $`m \mid n`, then
  $`N_{L/K}(N_{N/L}(1 - \zeta)) \cdot \sigma_{\mathcal{l}}^{-1}(N_{M/K}(1 - \eta)) = N_{M/K}(1 - \eta)`,
  where $`\sigma_{\mathcal{l}} \in \operatorname{Gal}(K/F)` is the arithmetic Frobenius
  $`\zeta_m \mapsto \zeta_m^{\mathcal{l}}`. Multiplicatively, for $`n > 1`,
  $`N_{L/K}(N_{N/L}(1 - \zeta)) = N_{M/K}(1 - \eta)^{1 - \sigma_{\mathcal{l}}^{-1}}`.

For a prime $`p`, take $`n = m \cdot p`, so that $`M = F(\mu_{mp})` and
$`N = F(\mu_{m\mathcal{l}p})`, and let $`L = F(\mu_{m\mathcal{l}})`. Then
$`c_m = N_{F(\mu_{mp})/F(\mu_m)}(1 - \zeta_{mp})` and
$`c_{m\mathcal{l}} = N_{F(\mu_{m\mathcal{l}p})/F(\mu_{m\mathcal{l}})}(1 - \zeta_{m\mathcal{l}p})`
are Rubin's $`p`-extended cyclotomic numbers, and the two relations read
$`N_{L/K}(c_{m\mathcal{l}}) = c_m` for $`\mathcal{l} \mid mp` and
$`N_{L/K}(c_{m\mathcal{l}}) = c_m^{1 - \sigma_{\mathcal{l}}^{-1}}` for a prime
$`\mathcal{l} \nmid mp`. These are the norm relations of the Euler system of cyclotomic units, with
Euler polynomial $`1 - X` at every prime $`\mathcal{l} \ne p`; for $`\mathcal{l} = p` the first
relation is the norm compatibility $`N_{F(\mu_{mp})/F(\mu_m)}(c_{mp}) = c_m` in the $`p`-direction.
Unlike the relations for $`1 - \zeta_n` itself, they have no exception at conductor $`1`.

## Main results

* {forward}`IsPrimitiveRoot.sub_one_norm_eq_one_of_not_isPrimePow`: the norm of $`\zeta - 1` at
  non-prime-power orders, for an irreducible cyclotomic polynomial.
* {forward}`IsPrimitiveRoot.norm_norm_one_sub_of_dvd`: the relation when $`\mathcal{l} \mid n`.
* {forward}`IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply`: the relation for a
  prime $`\mathcal{l} \nmid n`, with the inverse arithmetic Frobenius given by
  {name}`IsCyclotomicExtension.autEquivPow`.
* {forward}`IsPrimitiveRoot.norm_norm_one_sub_eq_div_autEquivPow_symm_inv_apply`: the same relation
  as a quotient, for $`n > 1`.
* {forward}`IsPrimitiveRoot.norm_one_sub_mul_restrictNormalHom_inv_apply`: for a prime
  $`\mathcal{l} \nmid n` and a normal subfield $`K \subseteq M`,
  $`N_{N/K}(1 - \zeta) \cdot (\sigma|_K)^{-1}(N_{M/K}(1 - \eta)) = N_{M/K}(1 - \eta)`, where
  $`\sigma : \eta \mapsto \eta^{\mathcal{l}}` is any arithmetic Frobenius of $`M/F`.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Chapter III, §2.1 and Remark 2.1.
* The norm-one result follows the target theorem stating that $`\zeta - 1` has norm one in
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean),
  [New/Derivatives/Field/WeilData.lean](https://github.com/lsernau/grh-lean/blob/72fead1/New/Derivatives/Field/WeilData.lean)
  at [72fead1](https://github.com/lsernau/grh-lean/commit/72fead1), and uses Mathlib's
  {name}`IsPrimitiveRoot.sub_one_norm_eq_eval_cyclotomic`.
-/

public section

open Polynomial

namespace IsPrimitiveRoot

/-- If $`\Phi_n` is irreducible over the base and $`n > 1` is not a prime power, the difference
between a primitive {lean}`n`-th root and $`1` has relative norm $`1`. -/
theorem sub_one_norm_eq_one_of_not_isPrimePow {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (hirr : Irreducible (cyclotomic n K)) (hn : 1 < n) (hpow : ¬ IsPrimePow n) :
    Algebra.norm K (ζ - 1) = 1 := by
  have hgt : 2 < n := by
    by_contra! hn'
    have he : n = 2 := by omega
    exact hpow (he ▸ Nat.prime_two.isPrimePow)
  have : NeZero n := NeZero.of_gt hn
  have hΦ : (cyclotomic n ℤ).eval 1 = 1 := by
    exact Polynomial.eval_one_cyclotomic_of_not_isPrimePow (by omega) hpow
  let L := IntermediateField.adjoin K {ζ}
  let z : L := IntermediateField.AdjoinSimple.gen K ζ
  have hzMap : algebraMap L E z = ζ := IntermediateField.AdjoinSimple.coe_gen K ζ
  have hz : IsPrimitiveRoot z n := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap L E) _ (algebraMap L E).injective
    rwa [hzMap]
  have : IsCyclotomicExtension {n} K L := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have hnorm : Algebra.norm K (z - 1) = 1 := by
    rw [hz.sub_one_norm_eq_eval_cyclotomic hgt hirr, hΦ, Int.cast_one]
  have hsub : algebraMap L E (z - 1) = ζ - 1 := by rw [map_sub, hzMap, map_one]
  rw [← hsub, ← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow, hnorm, one_pow]

variable {F M N : Type*} [Field F] [Field M] [CommRing N] [IsDomain N] [Algebra F M] [Algebra F N]
  [Algebra M N] [IsScalarTower F M N] {n ℓ : ℕ} [NeZero n] [IsCyclotomicExtension {n} F M]
  [IsCyclotomicExtension {n * ℓ} F N]
  {K L : Type*} [Field K] [Field L] [Algebra K M] [Algebra K N] [Algebra K L] [Algebra L N]
  [IsScalarTower K M N] [IsScalarTower K L N] {ζ : N} {η : M}

/-- *The norm relation when $`\mathcal{l} \mid n`.* For
$`K \subseteq M = F(\mu_n) \subseteq N = F(\mu_{n\mathcal{l}})`, an intermediate field {lean}`L` of
$`N / K`, a primitive $`n\mathcal{l}`-th root of unity $`\zeta \in N` and
$`\eta = \zeta^{\mathcal{l}}`: $`N_{L/K}(N_{N/L}(1 - \zeta)) = N_{M/K}(1 - \eta)`. -/
theorem norm_norm_one_sub_of_dvd (hirr : Irreducible (cyclotomic (n * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (n * ℓ)) (hη : algebraMap M N η = ζ ^ ℓ) (hdvd : ℓ ∣ n) :
    Algebra.norm K (Algebra.norm L (1 - ζ)) = Algebra.norm K (1 - η) := by
  rw [Algebra.norm_norm, ← Algebra.norm_norm (S := M), hζ.norm_one_sub_of_dvd hirr hη hdvd]

section Prime

variable [hℓ : Fact ℓ.Prime] {m : ℕ} [NeZero m]

variable [Algebra F K] [IsScalarTower F K M] [IsCyclotomicExtension {m} F K]

/-- *The norm relation for a prime $`\mathcal{l} \nmid n`, with the arithmetic Frobenius.* For
$`K = F(\mu_m) \subseteq M = F(\mu_n) \subseteq N = F(\mu_{n\mathcal{l}})` with $`m \mid n`, an
intermediate field {lean}`L` of $`N / K`, a primitive $`n\mathcal{l}`-th root of unity
$`\zeta \in N` and $`\eta = \zeta^{\mathcal{l}}`:
$`N_{L/K}(N_{N/L}(1 - \zeta)) \cdot \sigma_{\mathcal{l}}^{-1}(N_{M/K}(1 - \eta)) = N_{M/K}(1 - \eta)`,
where $`\sigma_{\mathcal{l}} \in \operatorname{Gal}(K/F)` is the arithmetic Frobenius
$`\zeta_m \mapsto \zeta_m^{\mathcal{l}}`, whose inverse is the image of
$`\mathcal{l}^{-1} \in \operatorname{ZMod}(m)^\times` under
{lean}`(IsCyclotomicExtension.autEquivPow K h).symm`. Multiplicatively, for $`n > 1`,
$`N_{L/K}(N_{N/L}(1 - \zeta)) = N_{M/K}(1 - \eta)^{1 - \sigma_{\mathcal{l}}^{-1}}`; see
{forward}`IsPrimitiveRoot.norm_norm_one_sub_eq_div_autEquivPow_symm_inv_apply`. -/
theorem norm_norm_one_sub_mul_autEquivPow_symm_inv_apply
    (hirr : Irreducible (cyclotomic (n * ℓ) F)) (hζ : IsPrimitiveRoot ζ (n * ℓ))
    (hη : algebraMap M N η = ζ ^ ℓ) (h : Irreducible (cyclotomic m F)) (hmn : m ∣ n)
    (hcop : ℓ.Coprime n) :
    Algebra.norm K (Algebra.norm L (1 - ζ)) *
        (IsCyclotomicExtension.autEquivPow K h).symm
          (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right hmn))⁻¹ (Algebra.norm K (1 - η)) =
      Algebra.norm K (1 - η) := by
  have := IsCyclotomicExtension.neZero' (n * ℓ) F N
  have hM : Irreducible (cyclotomic n F) :=
    TauCeti.irreducible_cyclotomic_of_dvd hirr (dvd_mul_right n ℓ)
  -- The inverse Frobenius `σ` of `M` restricts to that of `K`, and the norm `N_{M/K}` commutes
  -- with this pair.
  set σ := (IsCyclotomicExtension.autEquivPow M hM).symm (ZMod.unitOfCoprime ℓ hcop)⁻¹
  set τ := (IsCyclotomicExtension.autEquivPow K h).symm
    (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right hmn))⁻¹
  have he :
      (algebraMap K M).comp τ.toRingEquiv = (σ.toRingEquiv : M →+* M).comp (algebraMap K M) :=
    RingHom.ext fun x ↦ by
      have := IsCyclotomicExtension.algebraMap_autEquivPow_symm_unitsMap_apply (L := M) h hM hmn
        (ZMod.unitOfCoprime ℓ hcop)⁻¹ x
      rw [map_inv, ZMod.unitsMap_unitOfCoprime] at this
      simpa [τ, σ] using this
  have hσ : τ (Algebra.norm K (1 - η)) = Algebra.norm K (σ (1 - η)) := by
    conv_lhs => rw [Algebra.norm_eq_of_equiv_equiv τ.toRingEquiv σ.toRingEquiv he]
    simp
  rw [Algebra.norm_norm (R := K) (S := L), ← Algebra.norm_norm (R := K) (S := M) (a := 1 - ζ), hσ,
    ← map_mul, hζ.norm_one_sub_mul_autEquivPow_symm_inv_apply hirr hη hM hcop]

/-- *The norm relation for a prime $`\mathcal{l} \nmid n`, as a quotient.* For $`n > 1`, in the
setting of {name}`IsPrimitiveRoot.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply`,
$`N_{L/K}(N_{N/L}(1 - \zeta)) = N_{M/K}(1 - \eta) / \sigma_{\mathcal{l}}^{-1}(N_{M/K}(1 - \eta))`.
-/
theorem norm_norm_one_sub_eq_div_autEquivPow_symm_inv_apply
    (hirr : Irreducible (cyclotomic (n * ℓ) F)) (hζ : IsPrimitiveRoot ζ (n * ℓ))
    (hη : algebraMap M N η = ζ ^ ℓ) (h : Irreducible (cyclotomic m F)) (hmn : m ∣ n)
    (hcop : ℓ.Coprime n) (hn : 1 < n) :
    Algebra.norm K (Algebra.norm L (1 - ζ)) =
      Algebra.norm K (1 - η) /
        (IsCyclotomicExtension.autEquivPow K h).symm
          (ZMod.unitOfCoprime ℓ (hcop.coprime_dvd_right hmn))⁻¹ (Algebra.norm K (1 - η)) := by
  have := IsCyclotomicExtension.finiteDimensional {n} F M
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite F K M
  have hne : Algebra.norm K (1 - η) ≠ 0 := Algebra.norm_ne_zero_iff.2
    (sub_ne_zero.2 ((IsPrimitiveRoot.of_algebraMap_eq_pow hζ hη).ne_one hn).symm)
  exact eq_div_of_mul_eq (by simpa using hne)
    (hζ.norm_norm_one_sub_mul_autEquivPow_symm_inv_apply hirr hη h hmn hcop)

end Prime

section Normal

variable [Fact ℓ.Prime] [Algebra F K] [IsScalarTower F K M] [Normal F K]

/-- *The distribution relation for a prime $`\mathcal{l} \nmid n`, pushed down to a normal
subfield.* For $`K \subseteq M = F(\mu_n) \subseteq N = F(\mu_{n\mathcal{l}})` with $`K/F` normal, a
primitive $`n\mathcal{l}`-th root of unity $`\zeta \in N` with $`\eta = \zeta^{\mathcal{l}} \in M`,
and the arithmetic Frobenius $`\sigma : \eta \mapsto \eta^{\mathcal{l}}` of $`M/F`:
$`N_{N/K}(1 - \zeta) \cdot (\sigma|_K)^{-1}(N_{M/K}(1 - \eta)) = N_{M/K}(1 - \eta)`.
Multiplicatively, for $`n > 1`, $`N_{N/K}(1 - \zeta) = N_{M/K}(1 - \eta)^{1 - (\sigma|_K)^{-1}}`. -/
theorem norm_one_sub_mul_restrictNormalHom_inv_apply
    (hirr : Irreducible (cyclotomic (n * ℓ) F)) (hζ : IsPrimitiveRoot ζ (n * ℓ))
    (hη : algebraMap M N η = ζ ^ ℓ) (hdvd : ¬ℓ ∣ n) {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ ℓ) :
    Algebra.norm K (1 - ζ) * (AlgEquiv.restrictNormalHom K σ)⁻¹ (Algebra.norm K (1 - η)) =
      Algebra.norm K (1 - η) := by
  have hcop : ℓ.Coprime n := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hdvd
  have hℓ' := ZMod.mul_val_inv_modEq_one hcop
  set ℓ' := ((ℓ : ZMod n)⁻¹).val
  -- `σ⁻¹` sends `η` to `η ^ ℓ'`, where `ℓ ℓ' ≡ 1 [MOD n]`.
  have hσ' : σ⁻¹ (1 - η) = 1 - η ^ ℓ' := by
    rw [AlgEquiv.aut_inv, map_sub, map_one, sub_right_inj]
    refine σ.injective ?_
    rw [σ.apply_symm_apply, map_pow, hσ, ← pow_mul,
      pow_eq_pow_of_modEq hℓ' (IsPrimitiveRoot.of_algebraMap_eq_pow hζ hη).pow_eq_one, pow_one]
  have hrel : Algebra.norm M (1 - ζ) * σ⁻¹ (1 - η) = 1 - η := by
    rw [hσ']
    exact hζ.norm_one_sub_mul_one_sub_pow_of_not_dvd hirr hη hdvd hℓ'
  -- `restrictNormalHom` is `restrictNormal` bundled as a group homomorphism
  rw [← map_inv]
  simp only [AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply, AlgEquiv.restrictNormal_norm]
  rw [← Algebra.norm_norm (S := M) (a := 1 - ζ), ← map_mul, hrel]

end Normal

end IsPrimitiveRoot
