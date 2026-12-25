/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedNorm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.BaseChange
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.RingTheory.Valuation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pro-$`p` Iwahori double-coset descent under twisted norms

Valuation-theoretic descent lemmas for pro-$`p` Iwahori subgroups
$`I_1 \subseteq \operatorname{GL}_m(K)` and $`I_1' \subseteq \operatorname{GL}_m(K')` and their
double cosets along a valuation-preserving endomorphism $`\sigma` (a ring homomorphism from $`K` to
itself) and a valuation-compatible homomorphism $`\iota \colon K' \to_{+*} K`:

* {forward}`TauCeti.mem_doubleCoset_iwahoriOne_of_conj_map_eq_twistedNorm`: descent of a conjugated
  twisted norm into $`I_1' \cdot \operatorname{diag}(s) \cdot I_1'`.
* {forward}`TauCeti.inv_mul_mem_map_iwahoriOne_of_twisted_conj`: coset membership
  $`a^{-1} \cdot \delta \in I_1`.

Adapted from the source's lemma New.mem\_iwahoriDoubleCoset\_of\_conj\_map\_eq\_twistedNorm and the
source's lemma New.inv\_mul\_mem\_proIwahori\_of\_twisted\_conj in the source file
Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean of [grh-lean](https://github.com/lsernau/grh-lean)
(commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary finite linearly ordered index types and valued fields.
-/

public section

namespace TauCeti

open Matrix Finset DoubleCoset

/-- Let $`I_1 \subseteq \operatorname{GL}_m(K)` and $`I_1' \subseteq \operatorname{GL}_m(K')` denote
the pro-{lean}`p` Iwahori subgroups. Suppose {lean}`σ : K →+* K` preserves the valuation,
{lean}`ι : K' →+* K` is valuation-compatible and every {lean}`σ`-fixed element of {lean}`K` lies in
{lean}`ι.range`, and $`\iota(\operatorname{diag}(s)) = N_{\sigma}(\operatorname{diag}(t))`. If
$`k, \operatorname{diag}(d) \in I_1`,
$`k^{-1} \cdot a \cdot \sigma(k) = \operatorname{diag}(t \cdot d)`,
$`a = k \cdot \operatorname{diag}(t \cdot d_0) \cdot k^{-1}`, and {lean}`x : GL m K'` satisfies
$`k^{-1} \cdot \iota(x) \cdot k = N_{\sigma}(\operatorname{diag}(t \cdot d))`, then
$`x \in I_1' \cdot \operatorname{diag}(s) \cdot I_1'`. -/
theorem mem_doubleCoset_iwahoriOne_of_conj_map_eq_twistedNorm
    {K K' Γ₀ Γ₀' m : Type*} [Field K] [Field K']
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [LinearOrderedCommGroupWithZero Γ₀'] [Valued K' Γ₀'] [Fintype m] [LinearOrder m]
    {σ : K →+* K} {p : ℕ} (hv : ∀ x : K, Valued.v (σ x) = Valued.v x)
    {ι : K' →+* K} (h_range : ∀ x : K, σ x = x → x ∈ ι.range)
    (h_val : (Valued.v.comap ι).IsEquiv Valued.v) {t : m → Kˣ} {s : m → K'ˣ}
    (hs_norm : GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal s) =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal t))
    {k a : GL m K} (hk : k ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    {d₀ d : m → Kˣ} (hd : GeneralLinearGroup.diagonal d ∈ (iwahoriOne m (Valued.v
        (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (h_twist : k⁻¹ * a * GeneralLinearGroup.map σ k = GeneralLinearGroup.diagonal (t * d))
    (ha : k * GeneralLinearGroup.diagonal (t * d₀) * k⁻¹ = a) {x : GL m K'}
    (hx : k⁻¹ * GeneralLinearGroup.map ι x * k =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal (t * d))) :
    x ∈ doubleCoset (GeneralLinearGroup.diagonal s)
      ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K')))
      ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K'))) := by
  have hk_map : GeneralLinearGroup.map σ k = k * ((GeneralLinearGroup.diagonal (t * d₀))⁻¹ *
      GeneralLinearGroup.diagonal (t * d)) := by
    rw [← h_twist, ← ha]; group
  obtain ⟨-, -, hk_diag_one⟩ := mem_map_iwahoriOne_iff_valued.mp hk
  let e (i : m) : Kˣ := Units.mk0 (k i i) fun h0 ↦ by have := hk_diag_one i; simp [h0] at this
  have he_mem : GeneralLinearGroup.diagonal e ∈ (iwahoriOne m (Valued.v
      (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) := (diagGL_mem_map_iwahoriOne_iff _).mpr fun i ↦
    (Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one.mp
      (by simpa [e] using hk_diag_one i)
  have hσii (i : m) : σ (k i i) = k i i * (((t * d₀) i : K)⁻¹ * (t * d) i) := by
    simpa [← map_inv, mul_assoc] using congrArg (fun g : GL m K ↦ (g : Matrix m m K) i i) hk_map
  have h_fixed : GeneralLinearGroup.map σ (k * GeneralLinearGroup.diagonal e⁻¹) = k *
      GeneralLinearGroup.diagonal e⁻¹ := by
    rw [map_mul, hk_map, mul_assoc]; congr 1
    simp only [map_diagGL, ← map_inv, ← map_mul]
    congr 1; ext i
    simp [e, hσii i]
    field_simp
  obtain ⟨g, hg⟩ := GeneralLinearGroup.mem_range_map_iff.mpr fun i j ↦
    h_range _ (congrArg (fun u : GL m K ↦ (u : Matrix m m K) i j) h_fixed)
  have h_diag_eq : GeneralLinearGroup.diagonal e * MonoidHom.twistedNorm
      (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal (t * d)) =
      GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal s) *
        (GeneralLinearGroup.diagonal e * MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p
            (GeneralLinearGroup.diagonal d)) := by
    apply Units.ext
    simp [-map_mul, hs_norm, diagonal_mul_diagonal, prod_mul_distrib, mul_left_comm]
  have hr : GeneralLinearGroup.map ι ((g * GeneralLinearGroup.diagonal s)⁻¹ * x) =
      GeneralLinearGroup.diagonal e * MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p
          (GeneralLinearGroup.diagonal d) * k⁻¹ := by
    have h1 : GeneralLinearGroup.map ι ((g * GeneralLinearGroup.diagonal s)⁻¹ * x) =
        (GeneralLinearGroup.map ι
        (GeneralLinearGroup.diagonal s))⁻¹ * (GeneralLinearGroup.diagonal e * (k⁻¹ *
            GeneralLinearGroup.map ι x * k)) * k⁻¹ := by
      simp only [map_mul, map_inv, hg]; group
    rw [h1, hx, h_diag_eq, inv_mul_cancel_left]
  have h_val_sub :=
    ((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).symm.comap ι).trans
      (h_val.trans (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K'))))
  exact mem_doubleCoset.mpr ⟨g, h_val_sub.map_mem_map_iwahoriOne_iff.mp
    (by rw [hg, map_inv]; exact mul_mem hk (inv_mem he_mem)), _,
    h_val_sub.map_mem_map_iwahoriOne_iff.mp (by
      rw [hr]
      exact mul_mem (mul_mem he_mem (MonoidHom.twistedNorm_mem _
        (fun _ ↦ map_mem_map_iwahoriOne_of_forall_valuation_eq hv) hd p)) (inv_mem hk)),
    (mul_inv_cancel_left _ x).symm⟩

/-- For {lean}`σ : K →+* K` preserving the valuation, if
$`k, \operatorname{diag}(d_0), \operatorname{diag}(d) \in I_1` with
$`k^{-1} \cdot \delta \cdot \sigma(k) = \operatorname{diag}(t \cdot d)` and
$`a = k \cdot \operatorname{diag}(t \cdot d_0) \cdot k^{-1}`, then $`a^{-1} \cdot \delta \in I_1`.
-/
theorem inv_mul_mem_map_iwahoriOne_of_twisted_conj
    {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [Fintype m] [LinearOrder m] {σ : K →+* K} (hv : ∀ x : K, Valued.v (σ x) = Valued.v x)
    {t d₀ d : m → Kˣ} {k a δ : GL m K}
    (hk : k ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (hd₀ : GeneralLinearGroup.diagonal d₀ ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (hd : GeneralLinearGroup.diagonal d ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (h_twist : k⁻¹ * δ * GeneralLinearGroup.map σ k = GeneralLinearGroup.diagonal (t * d))
    (ha : k * GeneralLinearGroup.diagonal (t * d₀) * k⁻¹ = a) :
    a⁻¹ * δ ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) := by
  have hq : a⁻¹ * δ = k * ((GeneralLinearGroup.diagonal d₀)⁻¹ * GeneralLinearGroup.diagonal d) *
      (GeneralLinearGroup.map σ k)⁻¹ := by
    rw [← ha, ← inv_mul_cancel_left (GeneralLinearGroup.diagonal t) (GeneralLinearGroup.diagonal
        d), ← map_mul, ← h_twist, map_mul]; group
  exact hq ▸ mul_mem (mul_mem hk (mul_mem (inv_mem hd₀) hd))
    (inv_mem (map_mem_map_iwahoriOne_of_forall_valuation_eq hv hk))

/-- If $`\iota(\operatorname{diag}(s)) = N_{\sigma}(\operatorname{diag}(t))` where {lean}`σ`
preserves {name}`Valued.v`, $`p > 0`, {lean}`ι` is valuation-compatible, and {lean}`t` has strictly
increasing valuations, then so does {lean}`s`. -/
theorem strictMono_valuation_of_map_diagGL_eq_twistedNorm {K K' Γ₀ Γ₀' m : Type*} [Field K]
    [Field K'] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [LinearOrderedCommGroupWithZero Γ₀'] [Valued K' Γ₀'] [Fintype m] [LinearOrder m]
    {σ : K →+* K} {p : ℕ} (hv : ∀ x : K, Valued.v (σ x) = Valued.v x) (hp : 0 < p)
    {ι : K' →+* K} (h_val : (Valued.v.comap ι).IsEquiv Valued.v) {t : m → Kˣ} {s : m → K'ˣ}
    (ht_mono : StrictMono fun i : m ↦ Valued.v (t i : K))
    (hs_norm : GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal s) =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal t)) :
    StrictMono fun i : m ↦ Valued.v (s i : K') := fun i j hij ↦ h_val.lt_iff_lt.mp <| by
  have hv_s (a : m) : Valued.v (ι (s a : K')) = Valued.v (t a : K) ^ p := by
    have heq := congrArg (fun g : GL m K ↦ (g : Matrix m m K) a a) hs_norm
    simp only [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.coe_diagonal_apply,
        Matrix.diagonal_map (map_zero ι),
      GeneralLinearGroup.twistedNorm_diagGL_val, diagonal_apply_eq] at heq
    rw [heq, Valued.v.map_prod_range_pow_apply hv]
  simpa only [Valuation.comap_apply, hv_s] using pow_lt_pow_left₀ (ht_mono hij) zero_le hp.ne'

end TauCeti
