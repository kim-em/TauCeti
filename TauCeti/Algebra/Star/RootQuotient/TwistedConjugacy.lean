/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.RootQuotient
import TauCeti.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted-conjugacy factorization from root quotients

Let $`B` be a star algebra over a commutative semiring $`S`, equipped with a star-preserving ring
endomorphism $`\tau` of $`B` acting on scalars through $`\sigma`, a ring endomorphism of $`S`. If
$`\nu, \delta \in \operatorname{unitary}(B)` satisfy $`\nu \cdot \delta = \delta \cdot \tau(\nu)`
and $`x = z_0 \cdot (\operatorname{map}(\sigma, b) \cdot z)` evaluates to a unit at $`\nu`, then any
unitary root quotients $`a`, $`B_{\mathrm{val}}`, $`r` of $`z_0`, $`x`, $`z` at $`\nu` such that
$`B_{\mathrm{val}}` is also a root quotient of $`b` at $`\nu` satisfy
$`r^{-1} \cdot \delta = B_{\mathrm{val}}^{-1} \cdot (a \cdot \delta) \cdot \tau(B_{\mathrm{val}})`.

Across a star-preserving homomorphism $`e` from $`A` to $`B` covering $`\varphi`, a ring
homomorphism from $`R` to $`S`, and a conjugacy- invariant index map
$`q : \operatorname{unitary}(A) \to \iota`, for every $`\nu` with $`C(q(\nu))` the unique unitary
root quotients of $`z_0(q(\nu))` at $`\nu` and of
$`\operatorname{map}(\varphi, z_0(q(\nu))) \cdot (\operatorname{map}(\sigma, b(q(\nu))) \cdot z(q(\nu)))`
at $`e \nu` form maps $`A_{\mathrm{map}} : \operatorname{unitary}(A) \to \operatorname{unitary}(A)`
and $`B_{\mathrm{map}} : \operatorname{unitary}(A) \to \operatorname{unitary}(B)` that are
conjugation-equivariant on the locus $`C(q(\nu))` and realize this twisted-conjugacy factorization
for every $`\nu` with $`C(q(\nu))` and every $`\delta` with
$`\operatorname{SemiconjBy}(\delta, \omega(\nu), \nu)`.

## Main results

* {forward}`Polynomial.IsRootQuotient.mul_twisted_conj_eq`: for
  $`\nu \cdot \delta = \delta \cdot \tau(\nu)`, a root quotient $`B_{\mathrm{val}}` of both $`b` and
  $`z_0 \cdot (\operatorname{map}(\sigma, b) \cdot z)` at $`\nu` equals
  $`a \cdot (\delta \cdot \tau(B_{\mathrm{val}}) \cdot \delta^{-1} \cdot r)`.
* {forward}`Polynomial.IsRootQuotient.inv_mul_eq_twisted_conj`: equivalent twisted-conjugacy form
  $`r^{-1} \cdot \delta = B_{\mathrm{val}}^{-1} \cdot (a \cdot \delta) \cdot \tau(B_{\mathrm{val}})`.
* {forward}`TauCeti.exists_conj_equivariant_twisted_conj`: constructs unitary root-quotient maps
  $`A_{\mathrm{map}}` and $`B_{\mathrm{map}}` that are conjugation-equivariant on $`C(q(\nu))` and
  realize the factorization across $`e` from $`A` to $`B` for every $`\nu` with $`C(q(\nu))` and
  $`\operatorname{SemiconjBy}(\delta, \omega(\nu), \nu)`.

## Provenance

Adapted and generalized from the source's lemma on the existence of root quotients of norm roots in
src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) ({url}`https://github.com/lsernau/grh-lean`,
commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from rational and finite-adelic unitary matrices over a CM field to arbitrary star
algebras.
-/

public section

open Polynomial

private theorem coe_unitaryMap {A B : Type*} [Semiring A] [StarRing A] [Semiring B] [StarRing B]
    (f : A →+* B) (hf : ∀ y, f (star y) = star (f y)) (u : unitary A) :
    (Unitary.map (⟨f, hf⟩ : A →⋆* B) u : B) = f u := by
  simp only [Unitary.coe_map, StarMonoidHom.coe_mk, MonoidHom.coe_ofClass]

private theorem mul_eq_mul_map_of_semiconjBy
    {A B : Type*} [Semiring A] [StarRing A] [Semiring B] [StarRing B]
    {e : A →+* B} (he_star : ∀ y, e (star y) = star (e y))
    {τ : B →+* B} (hτ_star : ∀ y, τ (star y) = star (τ y))
    {ω : unitary A → unitary A}
    (he_ω : ∀ ν : unitary A,
      Unitary.map (⟨e, he_star⟩ : A →⋆* B) (ω ν) =
        Unitary.map ⟨τ, hτ_star⟩ (Unitary.map (⟨e, he_star⟩ : A →⋆* B) ν))
    {ν δ : unitary A} (hδ : SemiconjBy δ (ω ν) ν) :
    (Unitary.map (⟨e, he_star⟩ : A →⋆* B) ν : B) * Unitary.map (⟨e, he_star⟩ : A →⋆* B) δ =
      Unitary.map (⟨e, he_star⟩ : A →⋆* B) δ * τ (Unitary.map (⟨e, he_star⟩ : A →⋆* B) ν) := by
  have h1 : (e ν : B) * e δ = e δ * e (ω ν) := by
    simpa only [Submonoid.coe_mul, map_mul] using congrArg (fun u : unitary A ↦ e u) hδ.eq.symm
  have h2 : e (ω ν : A) = τ (e ν) := by
    simpa only [coe_unitaryMap] using congrArg Subtype.val (he_ω ν)
  simpa only [coe_unitaryMap, h2] using h1

namespace Polynomial.IsRootQuotient

section SingleAlgebra

variable {S B : Type*} [CommSemiring S] [Semiring B] [Algebra S B] [StarRing B]
  {σ : S →+* S} {τ : B →+* B}

/-- If $`\nu, \delta \in \operatorname{unitary}(B)` satisfy {lean}`ν * δ = δ * τ ν`, {lean}`a`,
{lean}`B_val`, $`r \in \operatorname{unitary}(B)` are root quotients of {lean}`z₀`,
{lean}`z₀ * (b.map σ * z)`, and {lean}`z` at {lean}`ν`, {lean}`B_val` is also a root quotient of
{lean}`b` at {lean}`ν`, and {lean}`aeval (ν : B) (z₀ * (b.map σ * z))` is a unit, then
{lean}`a * (δ * τ B_val * δ⁻¹ * r) = B_val`. -/
theorem mul_twisted_conj_eq (hτ : (algebraMap S B).comp σ = τ.comp (algebraMap S B))
    (hτ_star : ∀ y, τ (star y) = star (τ y)) {z₀ b z : S[X]} {ν δ a B_val r : unitary B}
    (hcomm : (ν : B) * δ = δ * τ ν) (ha : IsRootQuotient z₀ (ν : B) a)
    (hB : IsRootQuotient (z₀ * (b.map σ * z)) (ν : B) B_val)
    (hBb : IsRootQuotient b (ν : B) B_val) (hr : IsRootQuotient z (ν : B) r)
    (hunit : IsUnit (aeval (ν : B) (z₀ * (b.map σ * z)))) :
    a * (δ * Unitary.map ⟨τ, hτ_star⟩ B_val * δ⁻¹ * r) = B_val := by
  have hσb : IsRootQuotient (b.map σ) (ν : B) (δ * τ B_val * star (δ : B)) :=
    (hBb.map hτ hτ_star).conj hcomm
  have hprod : IsRootQuotient (z₀ * (b.map σ * z)) (ν : B)
      (a * (δ * τ B_val * star (δ : B) * r)) :=
    ha.mul (hσb.mul hr)
  refine Subtype.ext (eq_of_isUnit hunit ?_ hB)
  simpa only [Submonoid.coe_mul, coe_unitaryMap, ← Unitary.star_eq_inv, Unitary.coe_star]
    using hprod

/-- Twisted-conjugacy form of {name}`Polynomial.IsRootQuotient.mul_twisted_conj_eq`: under the same
hypotheses, {lean}`r⁻¹ * δ = B_val⁻¹ * (a * δ) * τ B_val`. -/
theorem inv_mul_eq_twisted_conj (hτ : (algebraMap S B).comp σ = τ.comp (algebraMap S B))
    (hτ_star : ∀ y, τ (star y) = star (τ y)) {z₀ b z : S[X]} {ν δ a B_val r : unitary B}
    (hcomm : (ν : B) * δ = δ * τ ν) (ha : IsRootQuotient z₀ (ν : B) a)
    (hB : IsRootQuotient (z₀ * (b.map σ * z)) (ν : B) B_val)
    (hBb : IsRootQuotient b (ν : B) B_val) (hr : IsRootQuotient z (ν : B) r)
    (hunit : IsUnit (aeval (ν : B) (z₀ * (b.map σ * z)))) :
    r⁻¹ * δ = B_val⁻¹ * (a * δ) * Unitary.map ⟨τ, hτ_star⟩ B_val := by
  have hprod := mul_twisted_conj_eq hτ hτ_star hcomm ha hB hBb hr hunit
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  calc B_val * (r⁻¹ * δ)
      = a * (δ * Unitary.map ⟨τ, hτ_star⟩ B_val * δ⁻¹ * r) * (r⁻¹ * δ) :=
        congrArg (· * (r⁻¹ * δ)) hprod.symm
    _ = a * δ * Unitary.map ⟨τ, hτ_star⟩ B_val := by group

end SingleAlgebra

end Polynomial.IsRootQuotient

namespace TauCeti

section EquivariantFamily

variable {R A S B ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
  [CommSemiring S] [Semiring B] [Algebra S B] [StarRing B]
  {φ : R →+* S} {e : A →+* B} {σ : S →+* S} {τ : B →+* B}

/-- Given a star-preserving {lean}`e : A →+* B` covering {lean}`φ : R →+* S`, a star-preserving
{lean}`τ : B →+* B` covering {lean}`σ : S →+* S` compatible with {lean}`ω : unitary A → unitary A`,
and polynomial families {lean}`z₀`, {lean}`b`, {lean}`z` indexed by a conjugacy-invariant
{lean}`q : unitary A → ι` such that on $`C(q(\nu))` both $`\operatorname{aeval}(\nu, z_0(q(\nu)))`
and
$`\operatorname{aeval}(e(\nu), \operatorname{map}(\varphi, z_0(q(\nu))) \cdot (\operatorname{map}(\sigma, b(q(\nu))) \cdot z(q(\nu))))`
are units and every root quotient of the product at $`e \nu` is a root quotient of $`b(q(\nu))`,
there exist maps $`A_{\mathrm{map}} : \operatorname{unitary}(A) \to \operatorname{unitary}(A)` and
$`B_{\mathrm{map}} : \operatorname{unitary}(A) \to \operatorname{unitary}(B)` sending each $`\nu`
with $`C(q(\nu))` to the unitary root quotients of $`z_0(q(\nu))` at $`\nu` and of
$`\operatorname{map}(\varphi, z_0(q(\nu))) \cdot (\operatorname{map}(\sigma, b(q(\nu))) \cdot z(q(\nu)))`
at $`e \nu`, respectively, equivariant under conjugation of $`\nu` with $`C(q(\nu))`. Moreover, for
every $`\nu` with $`C(q(\nu))` and every $`\delta` with
$`\operatorname{SemiconjBy}(\delta, \omega(\nu), \nu)`, $`\operatorname{aeval}(e(\nu), z(q(\nu)))`
is a unit and there is a unitary root quotient $`r` of $`z(q(\nu))` at $`e \nu` with
$`r^{-1} \cdot e(\delta) = B_{\mathrm{map}}(\nu)^{-1} \cdot e(A_{\mathrm{map}}(\nu) \cdot \delta) \cdot \tau(B_{\mathrm{map}}(\nu))`.
-/
theorem exists_conj_equivariant_twisted_conj
    (he : (algebraMap S B).comp φ = e.comp (algebraMap R A))
    (he_star : ∀ y, e (star y) = star (e y))
    (hτ : (algebraMap S B).comp σ = τ.comp (algebraMap S B))
    (hτ_star : ∀ y, τ (star y) = star (τ y)) (ω : unitary A → unitary A)
    (he_ω : ∀ ν : unitary A,
      Unitary.map (⟨e, he_star⟩ : A →⋆* B) (ω ν) =
        Unitary.map ⟨τ, hτ_star⟩ (Unitary.map (⟨e, he_star⟩ : A →⋆* B) ν))
    (q : unitary A → ι) (hq : ∀ {g ν ν' : unitary A}, SemiconjBy g ν ν' → q ν = q ν')
    (C : ι → Prop) (z₀ : ι → R[X]) (b z : ι → S[X])
    (hz₀_unit : ∀ ν : unitary A, C (q ν) → IsUnit (aeval (ν : A) (z₀ (q ν))))
    (hx_unit : ∀ ν : unitary A, C (q ν) →
      IsUnit (aeval (e ν : B) ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν)))))
    (hx_le : ∀ ν : unitary A, C (q ν) → ∀ a : B,
      IsRootQuotient ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν))) (e ν) a →
        IsRootQuotient (b (q ν)) (e ν) a) :
    ∃ (A_map : unitary A → unitary A) (B_map : unitary A → unitary B),
      (∀ ν : unitary A, C (q ν) →
        IsRootQuotient (z₀ (q ν)) (ν : A) (A_map ν) ∧
        IsRootQuotient ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν))) (e ν) (B_map ν)) ∧
      (∀ {ν ν' : unitary A} (g : unitary A), C (q ν) → SemiconjBy g ν ν' →
        C (q ν') ∧ A_map ν' = g * A_map ν * g⁻¹ ∧
        B_map ν' = Unitary.map (⟨e, he_star⟩ : A →⋆* B) g * B_map ν *
          (Unitary.map (⟨e, he_star⟩ : A →⋆* B) g)⁻¹) ∧
      ∀ {ν δ : unitary A}, C (q ν) → SemiconjBy δ (ω ν) ν →
        ∃ r : unitary B,
          IsUnit (aeval (e ν : B) (z (q ν))) ∧ IsRootQuotient (z (q ν)) (e ν) r ∧
          r⁻¹ * Unitary.map (⟨e, he_star⟩ : A →⋆* B) δ =
            (B_map ν)⁻¹ * Unitary.map (⟨e, he_star⟩ : A →⋆* B) (A_map ν * δ) *
              Unitary.map ⟨τ, hτ_star⟩ (B_map ν) := by
  classical
  have (ν : unitary A) : IsStarNormal (e ν : B) := by
    rw [← coe_unitaryMap e he_star ν]
    infer_instance
  choose! A_map hA hA_uniq using fun ν (hν : C (q ν)) ↦
    existsUnique_isRootQuotient (hz₀_unit ν hν)
  choose! B_map hB hB_uniq using fun ν (hν : C (q ν)) ↦
    existsUnique_isRootQuotient (hx_unit ν hν)
  refine ⟨A_map, B_map, fun ν hν ↦ ⟨hA ν hν, hB ν hν⟩,
    fun {ν ν'} g hν hg ↦ ?_, fun {ν δ} hν hδ ↦ ?_⟩
  · have hq_eq : q ν = q ν' := hq hg
    have hν' : C (q ν') := by rwa [← hq_eq]
    have hA_conj : IsRootQuotient (z₀ (q ν')) (ν' : A) ((g * A_map ν * g⁻¹ : unitary A) : A) := by
      rw [← hq_eq]
      exact (hA ν hν).conj_unitary hg
    have hB_ν : IsRootQuotient ((z₀ (q ν)).map φ * ((b (q ν)).map σ * z (q ν)))
        (Unitary.map (⟨e, he_star⟩ : A →⋆* B) ν : B) (B_map ν) := by
      rw [coe_unitaryMap]
      exact hB ν hν
    have hB_conj : IsRootQuotient ((z₀ (q ν')).map φ * ((b (q ν')).map σ * z (q ν')))
        (e ν' : B) ((Unitary.map (⟨e, he_star⟩ : A →⋆* B) g * B_map ν *
          (Unitary.map (⟨e, he_star⟩ : A →⋆* B) g)⁻¹ : unitary B) : B) := by
      rw [← hq_eq, ← coe_unitaryMap e he_star ν']
      exact hB_ν.conj_unitary (hg.map (Unitary.map (⟨e, he_star⟩ : A →⋆* B)).toMonoidHom)
    exact ⟨hν', (hA_uniq ν' hν' _ hA_conj).symm, (hB_uniq ν' hν' _ hB_conj).symm⟩
  · have hz_unit : IsUnit (aeval (e ν : B) (z (q ν))) :=
      (isUnit_aeval_mul_iff.mp (isUnit_aeval_mul_iff.mp (hx_unit ν hν)).2).2
    obtain ⟨r, hr, -⟩ := existsUnique_isRootQuotient hz_unit
    refine ⟨r, hz_unit, hr, ?_⟩
    have hcomm := mul_eq_mul_map_of_semiconjBy he_star hτ_star he_ω hδ
    have hA_map := (hA ν hν).map he he_star
    have hB_ν := hB ν hν
    have hBb_ν := hx_le ν hν _ hB_ν
    have hx_ν := hx_unit ν hν
    simp only [← coe_unitaryMap e he_star] at hA_map hB_ν hBb_ν hr hx_ν
    have hfac := IsRootQuotient.inv_mul_eq_twisted_conj
      (a := Unitary.map (⟨e, he_star⟩ : A →⋆* B) (A_map ν)) hτ hτ_star hcomm
      hA_map hB_ν hBb_ν hr hx_ν
    simpa only [map_mul] using hfac

end EquivariantFamily

end TauCeti
