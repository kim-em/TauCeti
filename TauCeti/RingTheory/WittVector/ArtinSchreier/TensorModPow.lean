/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Ideal.TensorModPow
public import TauCeti.RingTheory.WittVector.MapEquiv

import TauCeti.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic
import TauCeti.RingTheory.WittVector.ArtinSchreier.WittIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor-module Artin–Schreier sequence modulo a Witt ideal

For a commutative ring $`K`, a subring $`O \subseteq K`, an ideal $`\mathfrak{m}` of $`O`, and a
commutative ring $`R` with an algebra map (a ring homomorphism from $`R` to $`W(K)`), we study the
Artin–Schreier–Witt sequence on $`M = W(K) \otimes_{R} (R / p^m R)` modulo the additive subgroup
$`S_m = W(\mathfrak{m}) \cdot (1 \otimes 1)`
($`\operatorname{tensorIdealModPow}(p, R, \mathfrak{m}, m)`).

## Main results

* {forward}`TauCeti.WittVector.surjective_rTensor_frobenius_sub_id`: $`\varphi - 1` is surjective on
  $`M` when $`K` is perfect of characteristic $`p` and absolutely integrally closed, and Frobenius
  fixes the image of $`R`.
* {forward}`TauCeti.WittVector.exists_sub_one_tmul_intCast_mem_tensorIdealModPow`,
  {forward}`TauCeti.WittVector.intCast_eq_zero_of_one_tmul_mem_tensorIdealModPow`: when $`K` is
  perfect of characteristic $`p`, $`\mathfrak{m}` is prime, $`O` is closed under roots of
  $`z^p - z = a` ($`a \in O`), and Frobenius fixes the image of $`R`, the kernel of $`\varphi - 1`
  modulo $`S_m` consists of integer constants $`1 \otimes c`; for a proper ideal $`\mathfrak{m}`
  ($`\mathfrak{m} \ne \top`), $`1 \otimes c \in S_m` forces $`c = 0` in $`R / p^m R`.
* {forward}`TauCeti.WittVector.eventually_apply_tensorProductMap_sub_mem_tensorIdealModPow`: for a
  family $`(\sigma g, \rho g)` with $`W(\sigma g)` fixing the image of $`R`,
  $`(W(\sigma g)(a) - a) \cdot d \in W(\mathfrak{m}) + p^m W(K)` and $`\rho g y - y \in p^m T` along
  a filter $`F`, and any $`W(K)`-linear $`L`, $`L ((W(\sigma g) \otimes \rho g) v - v) \in S_m`
  along $`F`.

## References

* L. Herr, _Sur la cohomologie galoisienne des corps p-adiques_, Bull. Soc. Math. France *126*
  (1998), 563–600.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/ArtinSchreierSequence.lean][ArtinSchreierSequence]
(the source's surjectivity lemma for $`\varphi - 1`,
the source's lemma describing the kernel of $`\varphi - 1` modulo the small part,
the source's vanishing lemma for constants in the small part,
the source's lemma on eventual membership in the small part).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ArtinSchreierSequence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/ArtinSchreierSequence.lean
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] {O : Subring K} {𝔪 : Ideal O}
variable {R : Type*} [CommRing R] [Algebra R (_root_.WittVector p K)]

local notation "𝕎" => _root_.WittVector p

/-- When {lean}`K` is perfect, absolutely integrally closed of characteristic {lean}`p`, and
Frobenius fixes the image of {lean}`R`, $`\varphi - 1` is surjective on
$`W(K) \otimes_{R} (R / p^m R)`. -/
theorem surjective_rTensor_frobenius_sub_id [CharP K p] [PerfectRing K p]
    [IsAbsolutelyIntegrallyClosed K]
    (hφ : ∀ r : R, frobenius (algebraMap R (𝕎 K) r) = algebraMap R (𝕎 K) r) (m : ℕ) :
    Function.Surjective fun d : 𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m}) ↦
      LinearMap.rTensor (R ⧸ Ideal.span {(p : R) ^ m})
        (frobeniusAlgHom hφ).toLinearMap d - d := by
  intro d
  obtain ⟨x, rfl⟩ := (Ideal.span {(p : R) ^ m}).exists_tmul_one_eq d
  obtain ⟨y, hy⟩ := _root_.WittVector.surjective_frobenius_sub_mul (p := p) (k := K) 1 x
  simp only [one_mul] at hy
  exact ⟨y ⊗ₜ[R] 1, by simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    frobeniusAlgHom_apply, ← TensorProduct.sub_tmul, hy]⟩

/-- If $`\varphi(d) - d \in W(\mathfrak{m}) \cdot (1 \otimes 1)`, where {lean}`𝔪` is prime and
{lean}`O` is closed under roots of $`z^p - z = a` ($`a \in O`), then
$`d - 1 \otimes c \in W(\mathfrak{m}) \cdot (1 \otimes 1)` for some $`c : \mathbb{Z}`. -/
theorem exists_sub_one_tmul_intCast_mem_tensorIdealModPow [CharP K p] [PerfectRing K p]
    [𝔪.IsPrime] (hO : ∀ z : K, z ^ p - z ∈ O → z ∈ O)
    (hφ : ∀ r : R, frobenius (algebraMap R (𝕎 K) r) = algebraMap R (𝕎 K) r) {m : ℕ}
    {d : 𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m})}
    (hd : LinearMap.rTensor (R ⧸ Ideal.span {(p : R) ^ m})
        (frobeniusAlgHom hφ).toLinearMap d - d ∈
      tensorIdealModPow p R 𝔪 m) :
    ∃ c : ℤ, d - (1 : 𝕎 K) ⊗ₜ[R] (c : R ⧸ Ideal.span {(p : R) ^ m}) ∈
      tensorIdealModPow p R 𝔪 m := by
  obtain ⟨x, rfl⟩ := (Ideal.span {(p : R) ^ m}).exists_tmul_one_eq d
  simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, frobeniusAlgHom_apply,
    ← TensorProduct.sub_tmul, tmul_one_mem_tensorIdealModPow_iff] at hd
  obtain ⟨c, hc⟩ := exists_sub_intCast_mem_idealModPow hO hd
  refine ⟨c, ?_⟩
  rw [← Algebra.TensorProduct.intCast_def', Algebra.TensorProduct.intCast_def,
    ← TensorProduct.sub_tmul, tmul_one_mem_tensorIdealModPow_iff]
  exact hc

/-- For a proper ideal {lean}`𝔪`, $`1 \otimes c \in W(\mathfrak{m}) \cdot (1 \otimes 1)` in
$`W(K) \otimes_{R} (R / p^m R)` forces $`c = 0` in $`R / p^m R`. -/
theorem intCast_eq_zero_of_one_tmul_mem_tensorIdealModPow [CharP K p] [PerfectRing K p]
    (h𝔪 : 𝔪 ≠ ⊤) {m : ℕ} {c : ℤ}
    (hc : (1 : 𝕎 K) ⊗ₜ[R] (c : R ⧸ Ideal.span {(p : R) ^ m}) ∈
      tensorIdealModPow p R 𝔪 m) :
    (c : R ⧸ Ideal.span {(p : R) ^ m}) = 0 := by
  rw [← Algebra.TensorProduct.intCast_def', Algebra.TensorProduct.intCast_def,
    tmul_one_mem_tensorIdealModPow_iff, intCast_mem_idealModPow_iff h𝔪] at hc
  obtain ⟨d, hd⟩ := hc
  have hmem : (c : R) ∈ Ideal.span {(p : R) ^ m} := by
    rw [hd, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem

/-- If $`\sigma g`, a ring endomorphism of $`K`, fixes the image of {lean}`R` in $`W(K)` with
$`(W(\sigma g)(a) - a) \cdot d \in W(\mathfrak{m}) + p^m W(K)` along a filter {lean}`F`, and
$`\rho g`, an $`R`-linear endomorphism of $`T`, satisfies $`\rho g y - y \in p^m T` along {lean}`F`,
then for every $`W(K)`-linear $`L : W(K) \otimes_{R} T \to W(K) \otimes_{R} (R / p^m R)` and
{lean}`v`, $`L ((W(\sigma g) \otimes \rho g) v - v)` lies in $`W(\mathfrak{m}) \cdot (1 \otimes 1)`
along {lean}`F`. -/
theorem eventually_apply_tensorProductMap_sub_mem_tensorIdealModPow {G T : Type*}
    [AddCommGroup T] [Module R T] (σ : G → K →+* K)
    (hR : ∀ (g : G) (r : R), _root_.WittVector.map (σ g) (algebraMap R (𝕎 K) r) =
      algebraMap R (𝕎 K) r)
    (ρ : G → T →ₗ[R] T) {F : Filter G} {m : ℕ}
    (hW : ∀ a d : 𝕎 K, ∀ᶠ g : G in F, (_root_.WittVector.map (σ g) a - a) * d ∈ idealModPow p 𝔪 m)
    (hT : ∀ y : T, ∀ᶠ g : G in F, ∃ w : T, ρ g y - y = p ^ m • w)
    (L : (𝕎 K ⊗[R] T) →ₗ[𝕎 K] (𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m}))) (v : 𝕎 K ⊗[R] T) :
    ∀ᶠ g : G in F,
      L (TensorProduct.map
          ((σ g).wittVectorMapAlgHom (hR g)).toLinearMap (ρ g) v - v) ∈
        tensorIdealModPow p R 𝔪 m := by
  have hpm (d : 𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m})) : p ^ m • d = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
    exact d.smul_eq_zero_of_mem_of_quotient (Ideal.subset_span rfl)
  induction v using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨d, hd⟩ := (Ideal.span {(p : R) ^ m}).exists_tmul_one_eq (L ((1 : 𝕎 K) ⊗ₜ[R] y))
    have hL (b : 𝕎 K) : L (b ⊗ₜ[R] y) = (b * d) ⊗ₜ[R] 1 := by
      have hb : b ⊗ₜ[R] y = b • ((1 : 𝕎 K) ⊗ₜ[R] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hb, map_smul, ← hd, TensorProduct.smul_tmul', smul_eq_mul]
    filter_upwards [hW a d, hT y] with g hg ⟨w, hw⟩
    have hsub :
        L (TensorProduct.map
            ((σ g).wittVectorMapAlgHom (hR g)).toLinearMap (ρ g) (a ⊗ₜ[R] y) - a ⊗ₜ[R] y) =
          ((_root_.WittVector.map (σ g) a - a) * d) ⊗ₜ[R] 1 := by
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        RingHom.wittVectorMapAlgHom_apply,
        eq_add_of_sub_eq hw, TensorProduct.tmul_add, TensorProduct.tmul_smul, map_sub, map_add,
        map_nsmul, hpm, zero_add, hL, ← TensorProduct.sub_tmul, sub_mul]
    rwa [hsub, tmul_one_mem_tensorIdealModPow_iff]
  | add _ _ hv₁ hv₂ =>
    filter_upwards [hv₁, hv₂] with g h₁ h₂
    simpa only [add_sub_add_comm, map_add] using add_mem h₁ h₂

end TauCeti.WittVector
