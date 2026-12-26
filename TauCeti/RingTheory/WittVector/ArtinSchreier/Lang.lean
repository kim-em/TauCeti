/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.PadicConstants
public import TauCeti.RingTheory.WittVector.TensorMap

import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Jacobson.Finite
import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Lang's equation and unramified periods over Witt vectors

Let $`k` be a perfect, absolutely integrally closed ring of characteristic $`p`, and let $`T` be a
finite projective $`\mathbb{Z}_p`-algebra. Equipping $`W(k)` with its unique $`\mathbb{Z}_p`-algebra
structure (given by $`\operatorname{padicConstants}(p, k)`), we solve the rank-one multiplicative
Lang equation $`(1 \otimes a) \cdot \varphi(y) = y` in $`(W(k) \otimes_{\mathbb{Z}_p} T)^\times`
whenever $`1 - a` is nilpotent modulo $`p`, and deduce stability of the $`T`-line of $`y` under
$`\varphi^n \circ W(f)` for ring endomorphisms $`f` of $`k` (for $`k` a domain), together with the
Weil-pair action.

## Main results

The base-changed maps {name}`TauCeti.WittVector.frobeniusTensor` and
{name}`TauCeti.WittVector.mapTensor` are defined in
{module}`TauCeti.RingTheory.WittVector.TensorMap`.

* {forward}`TauCeti.WittVector.exists_one_tmul_eq_of_frobeniusTensor_eq`: over a domain $`k` and
  flat $`T`, every Frobenius-fixed element of $`W(k) \otimes_{\mathbb{Z}_p} T` lies in
  $`1 \otimes T`.
* {forward}`TauCeti.WittVector.mapTensor_frobeniusTensor_pow_mapTensor_eq`: a Weil pair $`(f, n)`
  acts trivially on $`W(k) \otimes_{\mathbb{Z}_p} T` after reduction to
  $`W(k_0) \otimes_{\mathbb{Z}_p} T`.
* {forward}`TauCeti.WittVector.one_tmul_pow_mul_frobeniusTensor_pow_mapTensor_eq_of_mul_frobeniusTensor_eq`:
  any solution of $`(1 \otimes a) \cdot \varphi(y) = y` satisfies
  $`(1 \otimes a)^n \cdot \varphi^n(W(f)(y)) = W(f)(y)`.
* {forward}`TauCeti.WittVector.exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq`: any unit solution
  of $`(1 \otimes a) \cdot \varphi(y) = y` over a domain $`k` and flat $`T` has its $`T`-line
  preserved by $`\varphi^n \circ W(f)`.
* {forward}`TauCeti.WittVector.one_sub_one_tmul_mem_jacobson`: $`1 - 1 \otimes a` lies in the
  Jacobson radical of $`W(k) \otimes_{\mathbb{Z}_p} T` when $`T` is a finite $`\mathbb{Z}_p`-algebra
  and $`1 - a` is nilpotent modulo $`p`.
* {forward}`TauCeti.WittVector.surjective_frobeniusTensor_sub_id`: $`\varphi \otimes id - id` is
  surjective on $`W(k) \otimes_{\mathbb{Z}_p} T` when $`k` is perfect and absolutely integrally
  closed.
* {forward}`TauCeti.WittVector.surjective_mul_frobeniusTensor_sub_id`:
  $`(1 \otimes a) \cdot (\varphi \otimes id) - id` is surjective on $`W(k) \otimes_{\mathbb{Z}_p} T`
  when $`1 - a` is nilpotent modulo $`p`.
* {forward}`TauCeti.WittVector.exists_isUnit_mul_frobeniusTensor_eq`: Lang's equation
  $`(1 \otimes a) \cdot \varphi(y) = y` has a unit solution in $`W(k) \otimes_{\mathbb{Z}_p} T` when
  $`1 - a` is nilpotent modulo $`p`.
* {forward}`TauCeti.WittVector.exists_unramified_period`: existence of an unramified period unit in
  $`W(k) \otimes_{\mathbb{Z}_p} T` with line stability and Weil-pair action.

## References

* B. Conrad, _Lifting global representations with local properties_, 2011, Appendix B.
* J.-P. Serre, _Abelian $`\mathcal{l}`-adic Representations and Elliptic Curves_, Benjamin, 1968,
  Chapter III, Appendix.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Characters.lean][Characters] (the source's surjectivity lemma for
Frobenius minus the identity, the source's lemma on Frobenius-fixed elements, the source's Weil-pair
residue lemma, the source's lemma giving a unit solution of Lang's equation, the source's existence
theorem for unramified periods).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Characters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Characters.lean
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]

local notation "𝕎" => _root_.WittVector p

/-- The base-changed linear map $`(\varphi - id) \otimes id` acts on
$`W(k) \otimes_{\mathbb{Z}_p} T` as {name}`frobeniusTensor` $`- \operatorname{id}`. -/
theorem rTensor_frobeniusSubId_apply [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] (z : 𝕎 k ⊗[ℤ_[p]] T) :
    (frobeniusSubId p k).rTensor T z =
      frobeniusTensor p k T z - z := by
  induction z using TensorProduct.inductionOn with
  | tmul w t => simp [TensorProduct.sub_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

/-- Over a domain {lean}`k` of characteristic {lean}`p` and a flat $`\mathbb{Z}_p`-algebra
{lean}`T`, every element of $`W(k) \otimes_{\mathbb{Z}_p} T` fixed by $`\varphi \otimes id` has the
form $`1 \otimes o` for some $`o : T`. -/
theorem exists_one_tmul_eq_of_frobeniusTensor_eq [IsDomain k] [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Flat ℤ_[p] T]
    {z : 𝕎 k ⊗[ℤ_[p]] T} (hz : frobeniusTensor p k T z = z) :
    ∃ o : T, (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o = z := by
  have hexact : Function.Exact (Algebra.linearMap ℤ_[p] (𝕎 k))
      (frobeniusSubId p k) := fun c ↦ by
    refine ⟨fun hc ↦ ?_, fun ⟨r, hr⟩ ↦ by subst hr; simp⟩
    rw [frobeniusSubId_apply, sub_eq_zero] at hc
    obtain ⟨r, hr⟩ := (frobenius_eq_self_iff (p := p) (k := k)).mp hc
    exact ⟨r, by rw [Algebra.linearMap_apply, algebraMap_eq_padicConstants, hr]⟩
  obtain ⟨u, hu⟩ := (Module.Flat.rTensor_exact T hexact z).mp
    (by rw [rTensor_frobeniusSubId_apply, hz, sub_self])
  obtain ⟨o, rfl⟩ := (TensorProduct.lid ℤ_[p] T).symm.surjective u
  exact ⟨o, by simpa using hu⟩

/-- A Weil pair $`(f, n)` (meaning $`(\pi (f x))^{p^n} = \pi x` for all $`x \in k`) acts trivially
on $`W(k) \otimes_{\mathbb{Z}_p} T` after base-changing $`W(\pi) : W(k) \to W(k_0)`. -/
theorem mapTensor_frobeniusTensor_pow_mapTensor_eq [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    {k₀ : Type*} [CommRing k₀] [CharP k₀ p] [Algebra ℤ_[p] (𝕎 k₀)] (π : k →+* k₀)
    {f : k →+* k} {n : ℕ} (hweil : ∀ x : k, (π (f x)) ^ (p ^ n) = π x) (z : 𝕎 k ⊗[ℤ_[p]] T) :
    mapTensor p T π
        ((frobeniusTensor p k T ^ n) (mapTensor p T f z)) =
      mapTensor p T π z := by
  suffices h : (mapTensor p T π).comp
      ((frobeniusTensor p k T ^ n).comp (mapTensor p T f)) =
      mapTensor p T π from AlgHom.congr_fun h z
  apply Algebra.TensorProduct.ext'
  intro w t
  simp only [AlgHom.comp_apply, mapTensor_tmul, frobeniusTensor_pow_tmul]
  congr 1
  ext i
  simp [iterate_frobenius_coeff, hweil]

/-- Any solution {lean}`y` of $`(1 \otimes a) \cdot \varphi(y) = y` satisfies
$`(1 \otimes a)^n \cdot \varphi^n(W(f)(y)) = W(f)(y)`. -/
theorem one_tmul_pow_mul_frobeniusTensor_pow_mapTensor_eq_of_mul_frobeniusTensor_eq
    [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] {a : T} {y : 𝕎 k ⊗[ℤ_[p]] T}
    (hy_eq : ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor p k T y = y)
    (f : k →+* k) (n : ℕ) :
    ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) ^ n *
        (frobeniusTensor p k T ^ n) (mapTensor p T f y) =
      mapTensor p T f y := by
  let φ := frobeniusTensor p k T
  let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  let y' := mapTensor p T f y
  have hφα : φ α = α := by simp [φ, α]
  have hcomm : Function.Commute (α * ·) φ := fun x ↦ by simp [map_mul, hφα]
  have hfix : Function.IsFixedPt ((α * ·) ∘ φ) y' := by
    rw [Function.IsFixedPt, Function.comp_apply]
    simpa [φ, α, y', map_mul] using congrArg (mapTensor p T f) hy_eq
  simpa only [Function.IsFixedPt, hcomm.comp_iterate n, Function.comp_apply, mul_left_iterate,
    ← AlgHom.coe_pow] using hfix.iterate n

/-- Any unit solution {lean}`y` of $`(1 \otimes a) \cdot \varphi(y) = y` over a domain {lean}`k` and
flat $`\mathbb{Z}_p`-algebra {lean}`T` has its {lean}`T`-line preserved by $`\varphi^n \circ W(f)`:
$`\varphi^n(W(f) y) \in (1 \otimes T) \cdot y`. -/
theorem exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq [IsDomain k] [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Flat ℤ_[p] T]
    {a : T} {y : 𝕎 k ⊗[ℤ_[p]] T} (hy : IsUnit y)
    (hy_eq : ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor p k T y = y)
    (f : k →+* k) (n : ℕ) :
    ∃ o : T, (frobeniusTensor p k T ^ n) (mapTensor p T f y) =
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o) * y := by
  let φ := frobeniusTensor p k T; let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  obtain ⟨z, hz⟩ : y ∣ (φ ^ n) (mapTensor p T f y) := hy.dvd
  have hz_fix : φ z = z := by
    have hstep1 : α * φ (mapTensor p T f y) = mapTensor p T f y := by
      simpa [φ, α] using
        one_tmul_pow_mul_frobeniusTensor_pow_mapTensor_eq_of_mul_frobeniusTensor_eq hy_eq f 1
    have hcomm_pow (x : 𝕎 k ⊗[ℤ_[p]] T) : (φ ^ n) (φ x) = φ ((φ ^ n) x) := by
      rw [AlgHom.coe_pow]
      exact (Function.Commute.iterate_right (Function.Commute.refl φ) n x).symm
    have hiter : α * φ ((φ ^ n) (mapTensor p T f y)) =
        (φ ^ n) (mapTensor p T f y) := by
      have h := congrArg (φ ^ n) hstep1
      rw [map_mul, hcomm_pow] at h
      simpa [φ, α] using h
    exact hy.mul_left_cancel <| by
      calc y * φ z = (α * φ y) * φ z := by rw [hy_eq]
        _ = α * φ (y * z) := by rw [map_mul, mul_assoc]
        _ = y * z := by rw [← hz, hiter]
  obtain ⟨o, ho⟩ := exists_one_tmul_eq_of_frobeniusTensor_eq hz_fix
  exact ⟨o, by rw [hz, ho, mul_comm]⟩

/-- If {lean}`T` is a finite $`\mathbb{Z}_p`-algebra and $`1 - a` is nilpotent modulo {lean}`p`,
then $`1 - 1 \otimes a` lies in the Jacobson radical of $`W(k) \otimes_{\mathbb{Z}_p} T`. -/
theorem one_sub_one_tmul_mem_jacobson [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Finite ℤ_[p] T] (a : T)
    (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e) :
    1 - (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a ∈ Ideal.jacobson (⊥ : Ideal (𝕎 k ⊗[ℤ_[p]] T)) := by
  obtain ⟨e, he⟩ := h_nilp
  have hdvd : (p : 𝕎 k ⊗[ℤ_[p]] T) ∣ (1 - (1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) ^ e := by
    simpa only [map_natCast, map_pow, map_sub, map_one,
      Algebra.TensorProduct.includeRight_apply] using
      map_dvd (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := 𝕎 k) (B := T)) he
  have hpW : (p : 𝕎 k) ∈ Ring.jacobson (𝕎 k) := _root_.WittVector.p_mem_jacobson
  have hp_jac : (p : 𝕎 k ⊗[ℤ_[p]] T) ∈ Ring.jacobson (𝕎 k ⊗[ℤ_[p]] T) := by
    simpa only [map_natCast] using
      TauCeti.Ring.algebraMap_mem_jacobson (R := 𝕎 k) (A := 𝕎 k ⊗[ℤ_[p]] T) hpW
  obtain ⟨c, hc⟩ := hdvd
  refine Ideal.isRadical_jacobson _ ⟨e, ?_⟩
  rw [Ideal.jacobson_bot, hc]
  exact Ideal.mul_mem_right c _ hp_jac

section Perfect

variable [PerfectRing k p]

/-- The map $`\varphi \otimes id - id` is surjective on $`W(k) \otimes_{\mathbb{Z}_p} T` whenever
{lean}`k` is perfect and absolutely integrally closed. -/
theorem surjective_frobeniusTensor_sub_id [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)] (T : Type*) [CommRing T] [Algebra ℤ_[p] T] :
    Function.Surjective fun z : 𝕎 k ⊗[ℤ_[p]] T ↦
      frobeniusTensor p k T z - z := by
  have hd : Function.Surjective (frobeniusSubId p k) := fun c ↦ by
    simpa only [frobeniusSubId_apply, one_mul] using
      _root_.WittVector.surjective_frobenius_sub_mul (1 : 𝕎 k) c
  intro v; obtain ⟨x, hx⟩ := (frobeniusSubId p k).rTensor_surjective T hd v
  exact ⟨x, by simpa only [← rTensor_frobeniusSubId_apply] using hx⟩

/-- If {lean}`k` is perfect and absolutely integrally closed, {lean}`T` is a finite projective
$`\mathbb{Z}_p`-algebra, and $`1 - a` is nilpotent modulo {lean}`p`, then
$`x \mapsto (1 \otimes a) \cdot \varphi(x) - x` is surjective on $`W(k) \otimes_{\mathbb{Z}_p} T`.
-/
theorem surjective_mul_frobeniusTensor_sub_id [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e) :
    Function.Surjective fun x : 𝕎 k ⊗[ℤ_[p]] T ↦
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor p k T x - x := by
  let _ : Algebra T (𝕎 k ⊗[ℤ_[p]] T) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨e, he⟩ := h_nilp
  let φ := frobeniusTensor p k T
  let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  have hφ_smul (t : T) (x : 𝕎 k ⊗[ℤ_[p]] T) : φ (t • x) = t • φ x := by
    simp [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply, φ, map_mul]
  let P : (𝕎 k ⊗[ℤ_[p]] T) →ₗ[T] (𝕎 k ⊗[ℤ_[p]] T) :=
    { toFun := fun x ↦ α * φ x - x
      map_add' := fun x y ↦ by simp only [map_add]; ring
      map_smul' := fun t x ↦ by
        simp only [RingHom.id_apply, hφ_smul, smul_sub, mul_smul_comm] }
  have hPz (x : 𝕎 k ⊗[ℤ_[p]] T) : P x = α * φ x - x := rfl
  have hsup1 :
      LinearMap.range P ⊔ Ideal.span {1 - a} • (⊤ : Submodule T (𝕎 k ⊗[ℤ_[p]] T)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, hx⟩ := surjective_frobeniusTensor_sub_id (p := p) (k := k) T v
    have hv : v = P x + (1 - a) • φ x := by
      rw [hPz, Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply, ← hx]
      simp only [φ, α, TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]
      ring
    rw [hv]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self P x)
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  have hsupe :
      LinearMap.range P ⊔ Ideal.span {(p : T)} • (⊤ : Submodule T (𝕎 k ⊗[ℤ_[p]] T)) = ⊤ := by
    have hpow := Submodule.sup_pow_smul_top_eq_top hsup1 e
    rw [Ideal.span_singleton_pow] at hpow
    have hle : Ideal.span {(1 - a) ^ e} • (⊤ : Submodule T (𝕎 k ⊗[ℤ_[p]] T)) ≤
        Ideal.span {(p : T)} • (⊤ : Submodule T (𝕎 k ⊗[ℤ_[p]] T)) := by
      simpa only [Submodule.ideal_span_singleton_smul] using
        Submodule.smul_top_le_smul_top_of_dvd (M := 𝕎 k ⊗[ℤ_[p]] T) he
    exact eq_top_iff.mpr (le_trans hpow.symm.le (sup_le_sup_left hle _))
  let I : Ideal T := Ideal.span {(p : T)}
  have : IsAdicComplete I (𝕎 k ⊗[ℤ_[p]] T) :=
    IsAdicComplete.tensorProduct_right_of_finite_projective (A := ℤ_[p])
      (Ideal.span {(p : 𝕎 k)}) (Ideal.span {(p : T)}) (by simp [Ideal.map_span])
  have hP_surj : Function.Surjective P := by
    apply surjective_of_mkQ_comp_surjective (I := I) (f := P)
    intro y
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (I • ⊤) y
    have hv : v ∈ LinearMap.range P ⊔ I • ⊤ := by rw [hsupe]; exact Submodule.mem_top
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨x, (Submodule.Quotient.eq _).mpr (by simpa [sub_add_cancel_left] using neg_mem hw)⟩
  exact fun v ↦ let ⟨x, hx⟩ := hP_surj v; ⟨x, by simpa only [φ, α, ← hPz] using hx⟩

/-- *Lang's equation in $`W(k) \otimes_{\mathbb{Z}_p} T`.* If {lean}`k` is perfect and absolutely
integrally closed, {lean}`T` is a finite projective $`\mathbb{Z}_p`-algebra, and $`1 - a` is
nilpotent modulo {lean}`p`, then there exists a unit $`y \in (W(k) \otimes_{\mathbb{Z}_p} T)^\times`
such that $`(1 \otimes a) \cdot \varphi(y) = y`. -/
theorem exists_isUnit_mul_frobeniusTensor_eq [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e) :
    ∃ y : 𝕎 k ⊗[ℤ_[p]] T, IsUnit y ∧
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor p k T y = y := by
  let α : 𝕎 k ⊗[ℤ_[p]] T := 1 ⊗ₜ[ℤ_[p]] a
  obtain ⟨x, hx⟩ := surjective_mul_frobeniusTensor_sub_id (p := p) (k := k) a h_nilp 1
  refine ⟨(1 - α) * x + 1, ?_, ?_⟩
  · exact Ring.mem_jacobson_iff.mp
      (Ideal.jacobson_bot.le (one_sub_one_tmul_mem_jacobson a h_nilp)) x
  · simp only [map_add, map_mul, map_sub, map_one, α, frobeniusTensor_tmul]
    linear_combination (1 - α) * hx

end Perfect

/-- *Existence of unramified periods (Lang's equation with group and Weil-pair actions).* Under the
hypotheses of {name}`exists_isUnit_mul_frobeniusTensor_eq` with {lean}`k` a domain, given a
ring-endomorphism action of a monoid {lean}`G` on {lean}`k` and a residual map {lean}`π : k →+* k₀`
to a ring of characteristic {lean}`p`, there is a unit
$`y \in (W(k) \otimes_{\mathbb{Z}_p} T)^\times` such that $`(1 \otimes a) \cdot \varphi(y) = y`,
every $`(n, g) \in \mathbb{N} \times G` preserves the {lean}`T`-line $`(1 \otimes T) \cdot y`, and
every Weil pair $`(g, n)` satisfies $`\varphi^n (g \cdot y) = y` and
$`g \cdot y = (1 \otimes a^n) \cdot y`. -/
theorem exists_unramified_period [IsDomain k] [IsAbsolutelyIntegrallyClosed k]
    [Algebra ℤ_[p] (𝕎 k)]
    {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Projective ℤ_[p] T]
    [Module.Finite ℤ_[p] T] (a : T) (h_nilp : ∃ e : ℕ, (p : T) ∣ (1 - a) ^ e)
    {G : Type*} [Monoid G] [MulSemiringAction G k]
    {k₀ : Type*} [CommRing k₀] [CharP k₀ p] (π : k →+* k₀) :
    ∃ y : 𝕎 k ⊗[ℤ_[p]] T,
      IsUnit y ∧
      ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] a) * frobeniusTensor p k T y = y ∧
      (∀ (n : ℕ) (g : G), ∃ o : T,
        (frobeniusTensor p k T ^ n)
          (mapTensor p T (MulSemiringAction.toRingHom G k g) y) =
          ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o) * y) ∧
      (∀ (g : G) (n : ℕ), (∀ x : k, (π (g • x)) ^ (p ^ n) = π x) →
        (frobeniusTensor p k T ^ n)
          (mapTensor p T (MulSemiringAction.toRingHom G k g) y) = y ∧
        mapTensor p T (MulSemiringAction.toRingHom G k g) y =
          ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] (a ^ n)) * y) := by
  have : PerfectRing k p := PerfectRing.of_isAbsolutelyIntegrallyClosed k p
  obtain ⟨y, hy, hy_eq⟩ := exists_isUnit_mul_frobeniusTensor_eq (p := p) (k := k) a h_nilp
  refine ⟨y, hy, hy_eq, fun n g ↦
    exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq hy hy_eq _ n, fun g n hweil ↦ ?_⟩
  let f := MulSemiringAction.toRingHom G k g
  have hstep := one_tmul_pow_mul_frobeniusTensor_pow_mapTensor_eq_of_mul_frobeniusTensor_eq
    hy_eq f n
  obtain ⟨o, ho⟩ := exists_one_tmul_mul_eq_of_mul_frobeniusTensor_eq hy hy_eq f n
  let _ : Algebra ℤ_[p] (𝕎 k₀) := (padicConstants p k₀).toAlgebra
  have := CharP.nontrivial_of_char_ne_one (R := k₀) (Fact.out : p.Prime).ne_one
  let red := mapTensor p T π
  have hweil_fix : (frobeniusTensor p k T ^ n) (mapTensor p T f y) = y := by
    have hred_y := mapTensor_frobeniusTensor_pow_mapTensor_eq π (f := f) hweil y
    rw [ho, map_mul] at hred_y
    have h1 : red ((1 : 𝕎 k) ⊗ₜ[ℤ_[p]] o) = 1 :=
      (hy.map red).mul_right_cancel (by simpa [red, mul_one] using hred_y)
    have h2 : Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := 𝕎 k₀) o =
        Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := 𝕎 k₀) (1 : T) := by
      simpa [red, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.one_def] using h1
    have hinj : Function.Injective (algebraMap ℤ_[p] (𝕎 k₀)) := by
      rw [algebraMap_eq_padicConstants]
      exact padicConstants_injective (p := p) (k := k₀)
    rw [ho, Algebra.TensorProduct.includeRight_injective hinj h2,
      ← Algebra.TensorProduct.one_def, one_mul]
  exact ⟨hweil_fix, by rw [← hstep, hweil_fix, Algebra.TensorProduct.tmul_pow, one_pow]⟩

end TauCeti.WittVector
