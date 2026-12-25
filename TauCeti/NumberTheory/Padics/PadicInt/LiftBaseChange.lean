/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.NumberTheory.Padics.PadicInt.TensorProduct
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.QuotSMulTop
import scripts.DocRoles

set_option doc.verso true

/-!
# $`p`-adic extensions of maps that detect divisibility by $`p`

Let $`\varphi : M \to T` be a $`\mathbb{Z}`-linear map from an abelian group to a
$`\mathbb{Z}_p`-module, and let $`\varphi`'s {name}`LinearMap.liftBaseChange` to $`\mathbb{Z}_p`, a
map from $`\mathbb{Z}_p \otimes_{\mathbb{Z}} M` to $`T`, be its $`\mathbb{Z}_p`-linear extension.
Say that $`\varphi` _detects divisibility by $`p^m`_ when $`\varphi x \in p^m \cdot T` forces
$`x \in p^m \cdot M`.

* If $`M` is a free $`\mathbb{Z}`-module and $`\varphi` detects divisibility by every power of $`p`,
  the extension is injective ({forward}`LinearMap.injective_liftBaseChange_padicInt`).
* If $`\varphi` detects divisibility by $`p` and the $`p`-torsion of $`T` lies in the image of the
  extension (for instance, $`T` has no $`p`-torsion), the image of the extension is saturated: the
  cokernel is a torsion-free $`\mathbb{Z}_p`-module
  ({forward}`LinearMap.isTorsionFree_quotient_range_liftBaseChange_padicInt`).
* If $`M` has no $`p`-torsion and the extension is injective with torsion-free cokernel, then $`T`
  has no $`p`-torsion and $`\varphi` detects divisibility by $`p`
  ({forward}`LinearMap.isSMulRegular_and_exists_eq_smul_of_injective_liftBaseChange_padicInt`). For
  free $`M` the converse holds as well
  ({forward}`LinearMap.injective_liftBaseChange_padicInt_and_isTorsionFree_quotient_range_iff`).

The proofs rest on the density of $`M` in $`\mathbb{Z}_p \otimes_{\mathbb{Z}} M`
({name}`PadicInt.exists_eq_one_tmul_add_pow_smul`) and on the separation of
$`\mathbb{Z}_p \otimes_{\mathbb{Z}} M` for the $`p`-adic topology when $`M` is free
({name}`IsHausdorff.of_free`).

For abelian varieties $`A` and $`B` over a field and a prime $`\mathcal{l}` invertible in it, the
Tate realization
$`\operatorname{Hom}(A, B) \to \operatorname{Hom}_{\mathbb{Z}_{\mathcal{l}}}(T_{\mathcal{l}} A, T_{\mathcal{l}} B)`
detects divisibility by every power of $`\mathcal{l}` (Milne, Lemma 10.16). Once
$`\operatorname{Hom}(A, B)` is known to be free, these results therefore give the embedding of
$`\mathbb{Z}_{\mathcal{l}} \otimes \operatorname{Hom}(A, B)` into
$`\operatorname{Hom}_{\mathbb{Z}_{\mathcal{l}}}(T_{\mathcal{l}} A, T_{\mathcal{l}} B)` with
torsion-free cokernel (Milne, Theorem 10.15).

## References

* J. S. Milne, _Abelian Varieties_ (2008), Lemma 10.16 and Theorem 10.15 with its proof.
-/

public section

open TensorProduct Pointwise

namespace LinearMap

variable {p : ℕ} [Fact p.Prime] {M T : Type*} [AddCommGroup M] [AddCommGroup T] [Module ℤ_[p] T]
  (φ : M →ₗ[ℤ] T)

/-- *Injectivity of the {lean}`p`-adic extension.* For a free $`\mathbb{Z}`-module {lean}`M`, if
{lean}`φ` detects divisibility by every power of {lean}`p`, its $`\mathbb{Z}_p`-linear extension to
$`\mathbb{Z}_p \otimes_{\mathbb{Z}} M` is injective. -/
theorem injective_liftBaseChange_padicInt [Module.Free ℤ M]
    (h : ∀ (m : ℕ) (x : M) (t : T), φ x = (p : ℤ_[p]) ^ m • t → ∃ y, x = (p : ℤ) ^ m • y) :
    Function.Injective (φ.liftBaseChange ℤ_[p]) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hsep := IsHausdorff.of_free (Ideal.span {(p : ℤ_[p])}) (ℤ_[p] ⊗[ℤ] M)
  rw [← Submodule.mem_bot ℤ_[p], ← hsep.iInf_pow_smul_top_eq_bot_of_span_singleton,
    Submodule.mem_iInf]
  refine fun m ↦ Submodule.mem_smul_top_iff_exists.2 ?_
  obtain ⟨w, t, rfl⟩ := PadicInt.exists_eq_one_tmul_add_pow_smul x m
  rw [map_add, map_smul, liftBaseChange_one_tmul, add_eq_zero_iff_eq_neg, ← smul_neg] at hx
  obtain ⟨y, rfl⟩ := h m w _ hx
  exact ⟨1 ⊗ₜ y + t, by simp [smul_add, tmul_smul, ← Int.cast_smul_eq_zsmul ℤ_[p]]⟩

/-- *Saturation of the image of the {lean}`p`-adic extension.* If {lean}`φ` detects divisibility by
{lean}`p` and every element of {lean}`T` killed by {lean}`p` lies in the image of the
$`\mathbb{Z}_p`-linear extension of {lean}`φ` (for instance, {lean}`T` has no {lean}`p`-torsion),
then an element of {lean}`T` lies in that image as soon as some nonzero multiple of it does. -/
theorem mem_range_liftBaseChange_padicInt_of_smul_mem
    (hT : ∀ t : T, (p : ℤ_[p]) • t = 0 → t ∈ range (φ.liftBaseChange ℤ_[p]))
    (h : ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y) {r : ℤ_[p]}
    (hr : r ≠ 0) {t : T} (ht : r • t ∈ range (φ.liftBaseChange ℤ_[p])) :
    t ∈ range (φ.liftBaseChange ℤ_[p]) := by
  rw [PadicInt.unitCoeff_spec hr, mul_smul, Submodule.smul_mem_iff_of_isUnit _ (Units.isUnit _)]
    at ht
  refine (Submodule.forall_pow_smul_mem_iff_forall_smul_mem _ (p : ℤ_[p])).2 (fun t ht ↦ ?_) _ t ht
  -- write a preimage of `p • t` as `1 ⊗ₜ w + p • s`; then `φ w` is divisible by `p`
  obtain ⟨x, hx⟩ := ht
  obtain ⟨w, s, rfl⟩ := PadicInt.exists_eq_one_tmul_add_pow_smul x 1
  rw [pow_one, map_add, map_smul, liftBaseChange_one_tmul] at hx
  obtain ⟨y, rfl⟩ := h w (t - φ.liftBaseChange ℤ_[p] s) (by rw [smul_sub, ← hx]; abel)
  -- `t` differs from the image of `1 ⊗ₜ y + s` by an element killed by `p`
  have hx' : (p : ℤ_[p]) • (φ y + φ.liftBaseChange ℤ_[p] s) = (p : ℤ_[p]) • t := by
    simpa [smul_add, ← Nat.cast_smul_eq_nsmul ℤ_[p]] using hx
  have hu := hT (t - φ.liftBaseChange ℤ_[p] (1 ⊗ₜ y + s)) (by
    rw [map_add, liftBaseChange_one_tmul, smul_sub, hx', sub_self])
  exact (Submodule.sub_mem_iff_left _ (mem_range_self _ _)).1 hu

/-- *Torsion-freeness of the cokernel of the {lean}`p`-adic extension.* If {lean}`φ` detects
divisibility by {lean}`p` and every element of {lean}`T` killed by {lean}`p` lies in the image of
the $`\mathbb{Z}_p`-linear extension of {lean}`φ` (for instance, {lean}`T` has no
{lean}`p`-torsion), the cokernel of the extension is a torsion-free $`\mathbb{Z}_p`-module. -/
theorem isTorsionFree_quotient_range_liftBaseChange_padicInt
    (hT : ∀ t : T, (p : ℤ_[p]) • t = 0 → t ∈ range (φ.liftBaseChange ℤ_[p]))
    (h : ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y) :
    Module.IsTorsionFree ℤ_[p] (T ⧸ range (φ.liftBaseChange ℤ_[p])) :=
  Submodule.isTorsionFree_quotient_iff.2 fun _ _ hr ht ↦
    φ.mem_range_liftBaseChange_padicInt_of_smul_mem hT h hr.ne_zero ht

/-- *Necessary conditions for a saturated embedding.* If {lean}`M` has no {lean}`p`-torsion and the
$`\mathbb{Z}_p`-linear extension of {lean}`φ` is injective with torsion-free cokernel, then
{lean}`T` has no {lean}`p`-torsion and {lean}`φ` detects divisibility by {lean}`p`. -/
theorem isSMulRegular_and_exists_eq_smul_of_injective_liftBaseChange_padicInt
    (hM : IsSMulRegular M (p : ℤ)) (hinj : Function.Injective (φ.liftBaseChange ℤ_[p]))
    (htf : Module.IsTorsionFree ℤ_[p] (T ⧸ range (φ.liftBaseChange ℤ_[p]))) :
    IsSMulRegular T (p : ℤ_[p]) ∧
      ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y := by
  have hp : IsRegular (p : ℤ_[p]) :=
    .of_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  -- torsion-freeness of the cokernel says that the image is `p`-saturated
  have hsat (t : T) (ht : (p : ℤ_[p]) • t ∈ range (φ.liftBaseChange ℤ_[p])) :
      t ∈ range (φ.liftBaseChange ℤ_[p]) :=
    Submodule.isTorsionFree_quotient_iff.1 htf _ t hp ht
  refine ⟨isSMulRegular_iff_right_eq_zero_of_smul.2 fun t ht ↦ ?_, fun x t hx ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hsat t (ht ▸ zero_mem _)
    rw [← map_smul, ← map_zero (φ.liftBaseChange ℤ_[p])] at ht
    -- `ℤ_[p]` is flat over `ℤ`, so `ℤ_[p] ⊗[ℤ] M` has no `p`-torsion either
    have hz : (p : ℤ) • z = (p : ℤ) • 0 := by
      simpa [← Nat.cast_smul_eq_nsmul ℤ_[p]] using hinj ht
    rw [hM.lTensor ℤ_[p] hz, map_zero]
  · obtain ⟨z, rfl⟩ := hsat t ⟨1 ⊗ₜ x, by rw [liftBaseChange_one_tmul, hx]⟩
    rw [← liftBaseChange_one_tmul ℤ_[p], ← map_smul] at hx
    exact PadicInt.exists_eq_smul_of_one_tmul_eq_smul (hinj hx)

/-- *Characterization of the {lean}`p`-adic extension.* For a free $`\mathbb{Z}`-module {lean}`M`,
the $`\mathbb{Z}_p`-linear extension of {lean}`φ` is injective with torsion-free cokernel exactly
when {lean}`T` has no {lean}`p`-torsion and {lean}`φ` detects divisibility by {lean}`p`. -/
theorem injective_liftBaseChange_padicInt_and_isTorsionFree_quotient_range_iff
    [Module.Free ℤ M] :
    Function.Injective (φ.liftBaseChange ℤ_[p]) ∧
        Module.IsTorsionFree ℤ_[p] (T ⧸ range (φ.liftBaseChange ℤ_[p])) ↔
      IsSMulRegular T (p : ℤ_[p]) ∧
        ∀ (x : M) (t : T), φ x = (p : ℤ_[p]) • t → ∃ y, x = (p : ℤ) • y := by
  refine ⟨fun ⟨hinj, htf⟩ ↦ φ.isSMulRegular_and_exists_eq_smul_of_injective_liftBaseChange_padicInt
    (Module.IsTorsionFree.isSMulRegular (.of_ne_zero (mod_cast (Fact.out : p.Prime).ne_zero)))
    hinj htf, ?_⟩
  rintro ⟨hT, h⟩
  refine ⟨φ.injective_liftBaseChange_padicInt fun m x t hx ↦ ?_,
    φ.isTorsionFree_quotient_range_liftBaseChange_padicInt
      (fun t ht ↦ hT (ht.trans (smul_zero _).symm) ▸ zero_mem _) h⟩
  -- over `ℤ`, detecting divisibility by `p` on a `p`-regular target extends to powers of `p`
  have hTℤ : IsSMulRegular T (p : ℤ) := fun a b hab ↦
    hT (by simpa [← Nat.cast_smul_eq_nsmul ℤ_[p]] using hab)
  have hφ : ((p : ℤ) • ⊤ : Submodule ℤ T).comap φ ≤ (p : ℤ) • ⊤ := fun x hx ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_smul_top_iff_exists.1 (Submodule.mem_comap.1 hx)
    obtain ⟨y, rfl⟩ := h x t (by simpa [← Nat.cast_smul_eq_nsmul ℤ_[p]] using ht.symm)
    exact Submodule.mem_smul_top_iff_exists.2 ⟨y, rfl⟩
  have hxm : x ∈ ((p : ℤ) ^ m • ⊤ : Submodule ℤ T).comap φ :=
    Submodule.mem_smul_top_iff_exists.2 ⟨t, by simp [hx, ← Int.cast_smul_eq_zsmul ℤ_[p]]⟩
  obtain ⟨y, hy⟩ := Submodule.mem_smul_top_iff_exists.1 (hTℤ.comap_pow_smul_top_le hφ m hxm)
  exact ⟨y, hy.symm⟩

end LinearMap
