/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Induction commutes with coset descent along twisted roots

Let a group $`Q` act on a finite group $`N` through $`\varphi`, a monoid homomorphism from $`Q` to
$`\operatorname{MulAut}(N)`, let $`\sigma : Q`, and let $`\rho : N^{\sigma} \to N` be a twisted root
function ({name}`MonoidHom.IsTwistedRoot` applied to φ, σ and ρ), where $`N^{\sigma}` is the
subgroup of points fixed by $`\varphi \sigma`. Let $`H \le N` be a subgroup such that
$`S := \{g \mid \operatorname{left}(g) \in H\}` is a finite-index subgroup of
$`N \rtimes[\varphi] Q` and $`\rho` maps $`H \cap N^{\sigma}` into $`H`, and let
$`H_0 := H \cap N^{\sigma}`, viewed via {name}`Subgroup.subgroupOf` as a subgroup of $`N^{\sigma}`.

This file proves that induction of class functions from $`S` to $`N \rtimes[\varphi] Q` commutes
with descent on the coset of $`\sigma`: if a conjugation-invariant function $`f : S \to M` (valued
in any additive commutative monoid $`M`) agrees on the chosen roots
$`\operatorname{inl}(\rho(\delta)) \cdot \operatorname{inr}(\sigma)` ($`\delta : H_0`) with a
function $`f_0 : H_0 \to M`, then for every element $`s : N \rtimes[\varphi] Q` over $`\sigma` whose
$`\operatorname{orderOf}(\sigma)`-th power is {forward_lean (ns := MonoidHom.IsTwistedRoot)}`inl γ`
($`\gamma : N^{\sigma}`),
$`\operatorname{indClassFun}(S, f)(s) = \operatorname{indClassFun}(H_0, f_0)(\gamma)`.

The proof works directly on the left coset sum without division or Frobenius reciprocity: the
inclusion $`N^{\sigma} / H_0 \hookrightarrow N / H \simeq (N \rtimes[\varphi] Q) / S` matches the
cosets contributing to
$`\operatorname{indClassFun}(S, f)(\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma))`
bijectively with those contributing to $`\operatorname{indClassFun}(H_0, f_0)(\gamma)`, with
identical summands.

## Main results

* {forward}`MonoidHom.IsTwistedRoot.indClassFun_eq`: induction of conjugation-invariant functions
  from $`S \le N \rtimes[\varphi] Q` commutes with descent on the coset of $`\sigma`, over any
  additive commutative monoid.
* {forward}`MonoidHom.IsTwistedRoot.indClassFunction_eq`: the bundled form for
  {name}`Subgroup.indClassFunction` on {forward_lean}`TauCeti.ClassFunction k`.

## Provenance

Adapted from the source's induction lemma for functions descending on a coset in
[src/Lib/LocalGL/Shintani/CosetRootChoice.lean][CosetRootChoice] of
https://github.com/lsernau/grh-lean (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC); proved directly on coset sums over an arbitrary {name}`AddCommMonoid` rather than through
complex inner products and Frobenius reciprocity.

## References

* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan 28 (1976), 396–414.

[CosetRootChoice]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Finset SemidirectProduct TauCeti

namespace MonoidHom.IsTwistedRoot

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {σ : Q}
  {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N}

/-- Every coset $`x H : N / H` whose representative conjugates the root $`r \gamma` into {lean}`S`
contains a point fixed by {lean}`φ σ`. -/
private theorem exists_fixed_mk_eq_of_mem (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} [Finite H] {S : Subgroup (N ⋊[φ] Q)}
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) {x : N}
    (hmem : (SemidirectProduct.inl x)⁻¹ *
      (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) *
        SemidirectProduct.inl x ∈ S) :
    ∃ v : TauCeti.fixedSubgroup (φ σ).toMonoidHom,
      (QuotientGroup.mk (v : N) : N ⧸ H) = QuotientGroup.mk x := by
  have hstab : ∀ (q : Q) {a : N}, a ∈ H → φ q a ∈ H := by
    intro q a ha
    have hq : SemidirectProduct.inr q ∈ S := (hS _).2 (by simp [H.one_mem])
    have haS : SemidirectProduct.inl a ∈ S := (hS _).2 (by simpa using ha)
    simpa [SemidirectProduct.mul_left] using (hS _).1 (S.mul_mem (S.mul_mem hq haS) (S.inv_mem hq))
  let rγ : N ⋊[φ] Q := SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ
  let t : N ⋊[φ] Q := (SemidirectProduct.inl x)⁻¹ * rγ * SemidirectProduct.inl x
  have ht_right : t.right = σ := by simp [t, rγ]
  obtain ⟨y, δ', _, ht_eq⟩ := h.exists_inl_mul_mul_inv_eq_of_mem
    (fun q ↦ hstab q) hρ t ht_right ((hS t).1 hmem)
  have hxy : SemidirectProduct.inl (x * y) * (SemidirectProduct.inl (ρ δ') *
      SemidirectProduct.inr σ) * (SemidirectProduct.inl (x * y))⁻¹ = rγ := by
    calc SemidirectProduct.inl (x * y) * (SemidirectProduct.inl (ρ δ') *
            SemidirectProduct.inr σ) * (SemidirectProduct.inl (x * y))⁻¹
        = SemidirectProduct.inl x * (SemidirectProduct.inl (y : N) *
            (SemidirectProduct.inl (ρ δ') * SemidirectProduct.inr σ) *
            (SemidirectProduct.inl (y : N))⁻¹) * (SemidirectProduct.inl x)⁻¹ := by
          simp only [map_mul, mul_inv_rev, mul_assoc]
      _ = SemidirectProduct.inl x * t * (SemidirectProduct.inl x)⁻¹ := by rw [ht_eq]
      _ = rγ := by simp [t, mul_assoc]
  exact ⟨⟨x * y, (h.map_eq_self_and_mul_mul_inv_eq hxy).1⟩,
    QuotientGroup.eq.2 (by simp [H.inv_mem y.property])⟩

/-- On a fixed-point representative $`v : N^{\sigma}`, the induction summand of {lean}`f` at
$`r \gamma` equals the induction summand of {lean}`f₀` at {lean}`γ`. -/
private theorem indTerm_root_eq (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} {S : Subgroup (N ⋊[φ] Q)}
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    {M : Type*} [Zero M]
    {f : S → M} {f₀ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) → M}
    (hdesc : ∀ δ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      f ⟨SemidirectProduct.inl (ρ δ.val) * SemidirectProduct.inr σ,
        (hS _).2 (by simpa using hρ δ.val δ.property)⟩ = f₀ δ)
    (γ v : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
    Function.indTerm f (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ)
        (SemidirectProduct.inl (v : N)) =
      Function.indTerm f₀ γ v := by
  classical
  set rγ : N ⋊[φ] Q := SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ
  have hv_fix : φ σ v = v := v.property
  have hv_inv : φ σ (v⁻¹ : N) = (v⁻¹ : N) := by rw [map_inv, hv_fix]
  have hconj : (SemidirectProduct.inl (v : N))⁻¹ * rγ * SemidirectProduct.inl (v : N) =
      SemidirectProduct.inl (ρ (v⁻¹ * γ * v)) * SemidirectProduct.inr σ := by
    have hmul : (v : N)⁻¹ * (γ : N) * ((v : N)⁻¹)⁻¹ = ((v⁻¹ * γ * v :
        TauCeti.fixedSubgroup (φ σ).toMonoidHom) : N) := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    simpa [rγ] using h.inl_mul_mul_inv (v := (v⁻¹ : N)) (γ := γ) (δ := v⁻¹ * γ * v) hv_inv hmul
  have hmem_iff : (SemidirectProduct.inl (v : N))⁻¹ * rγ * SemidirectProduct.inl (v : N) ∈ S ↔
      v⁻¹ * γ * v ∈ H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) := by
    constructor
    · intro hmem
      have hpowS := S.pow_mem hmem (orderOf σ)
      rw [hconj, h.inl_mul_inr_pow_orderOf, hS, SemidirectProduct.left_inl] at hpowS
      exact hpowS
    · intro hmem
      rw [hconj, hS]
      simpa using hρ (v⁻¹ * γ * v) hmem
  by_cases hv : v⁻¹ * γ * v ∈ H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)
  · have hmem := hmem_iff.2 hv
    simp only [Function.indTerm_apply, dite_eq_left hmem, dite_eq_left hv]
    have heq : (⟨(SemidirectProduct.inl (v : N))⁻¹ * rγ * SemidirectProduct.inl (v : N),
        hmem⟩ : S) = ⟨SemidirectProduct.inl (ρ (v⁻¹ * γ * v)) * SemidirectProduct.inr σ,
        (hS _).2 (by simpa using hρ (v⁻¹ * γ * v) hv)⟩ := Subtype.ext hconj
    rw [heq]
    exact hdesc ⟨v⁻¹ * γ * v, hv⟩
  · have hnot : (SemidirectProduct.inl (v : N))⁻¹ * rγ * SemidirectProduct.inl (v : N) ∉ S :=
      mt hmem_iff.1 hv
    simp only [Function.indTerm_apply, dite_eq_right hnot, dite_eq_right hv]

/-- *Induction commutes with descent along twisted roots.* For finite {lean}`N`, let
$`S \le N \rtimes[\varphi] Q` be a finite-index subgroup consisting of the elements with left
component in $`H \le N`, and suppose {lean}`ρ` maps $`H \cap N^{\sigma}` into {lean}`H`. If a
conjugation-invariant function $`f : S \to M` agrees on the chosen roots
$`\operatorname{inl}(\rho(\delta)) \cdot \operatorname{inr}(\sigma)` ($`\delta` in
$`H \cap N^{\sigma}`, viewed as a subgroup of $`N^{\sigma}`) with {lean}`f₀`, then
{lean}`S.indClassFun f` agrees on every {lean}`s` over {lean}`σ` with
$`s^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\gamma)` with
$`\operatorname{indClassFun}(H \cap N^{\sigma}, f_0)(\gamma)`. -/
theorem indClassFun_eq [Finite N] (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} {S : Subgroup (N ⋊[φ] Q)} [S.FiniteIndex]
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    {M : Type*} [AddCommMonoid M]
    {f : S → M} {f₀ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) → M}
    (hf : ∀ y s : S, f (s * y * s⁻¹) = f y)
    (hdesc : ∀ δ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      f ⟨SemidirectProduct.inl (ρ δ.val) * SemidirectProduct.inr σ,
        (hS _).2 (by simpa using hρ δ.val δ.property)⟩ = f₀ δ)
    {s : N ⋊[φ] Q} {γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hs : s.right = σ) (hpow : s ^ orderOf σ = SemidirectProduct.inl (γ : N)) :
    S.indClassFun f s =
      (H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFun f₀ γ := by
  classical
  let Nσ := TauCeti.fixedSubgroup (φ σ).toMonoidHom
  let H₀ : Subgroup Nσ := H.subgroupOf Nσ
  let rγ : N ⋊[φ] Q := SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ
  rw [h.apply_eq_apply_of_pow_orderOf
    (fun x g ↦ S.indClassFun_conj hf g (SemidirectProduct.inl x)) hs hpow]
  let _ := Fintype.ofFinite ((N ⋊[φ] Q) ⧸ S)
  let _ := Fintype.ofFinite (N ⧸ H)
  let _ := Fintype.ofFinite (Nσ ⧸ H₀)
  rw [S.indClassFun_eq_sum_of_smul_eq_self_mem f rγ Finset.univ (fun _ _ ↦ Finset.mem_univ _),
    H₀.indClassFun_eq_sum_of_smul_eq_self_mem f₀ γ Finset.univ (fun _ _ ↦ Finset.mem_univ _)]
  have hcomap : H = S.comap (SemidirectProduct.inl : N →* N ⋊[φ] Q) :=
    Subgroup.ext fun x ↦ by simpa [Subgroup.mem_comap] using (hS (SemidirectProduct.inl x)).symm
  have hsurj : Function.Surjective
      fun x : N ↦ (QuotientGroup.mk (SemidirectProduct.inl x : N ⋊[φ] Q) : (N ⋊[φ] Q) ⧸ S) :=
    fun q ↦ Quotient.inductionOn q fun g ↦ ⟨g.left, QuotientGroup.eq.2 ((hS _).2 (by
      simp [SemidirectProduct.mul_left, H.one_mem]))⟩
  let e : N ⧸ H ≃ (N ⋊[φ] Q) ⧸ S := (Subgroup.quotientEquivOfEq hcomap).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk SemidirectProduct.inl S hsurj)
  have he_mk (x : N) : e (QuotientGroup.mk x) = QuotientGroup.mk (SemidirectProduct.inl x) := by
    rw [Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
      TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk]
  rw [(Fintype.sum_equiv e (fun c ↦ Function.indTerm f rγ (SemidirectProduct.inl c.out)) _ fun c ↦
    Function.indTerm_eq_of_mk_eq_of_conj f hf rγ _ _ <| by
      rw [QuotientGroup.out_eq', ← he_mk, QuotientGroup.out_eq']).symm]
  let ι : Nσ ⧸ H₀ → N ⧸ H := TauCeti.QuotientGroup.mapComap Nσ.subtype H
  refine (Fintype.sum_of_injective ι (TauCeti.QuotientGroup.injective_mapComap Nσ.subtype H)
    _ _ ?_ ?_).symm
  · intro c hc
    by_contra hne
    have hmem : (SemidirectProduct.inl c.out)⁻¹ * rγ * SemidirectProduct.inl c.out ∈ S :=
      by_contra fun hnot ↦ hne (by simp [Function.indTerm_apply, hnot])
    obtain ⟨v, hv⟩ := h.exists_fixed_mk_eq_of_mem hS hρ γ hmem
    exact hc ⟨QuotientGroup.mk v,
      (TauCeti.QuotientGroup.mapComap_mk Nσ.subtype H v).trans (hv.trans (QuotientGroup.out_eq' c))⟩
  · intro d
    have hNH : (QuotientGroup.mk (ι d).out : N ⧸ H) = QuotientGroup.mk (d.out : N) :=
      ((QuotientGroup.out_eq' (ι d)).trans (congrArg ι (QuotientGroup.out_eq' d).symm)).trans
        (TauCeti.QuotientGroup.mapComap_mk Nσ.subtype H d.out)
    rw [Function.indTerm_eq_of_mk_eq_of_conj f hf rγ _ (SemidirectProduct.inl (d.out : N))
      (by rw [← he_mk, ← he_mk, hNH])]
    exact (h.indTerm_root_eq hS hρ hdesc γ d.out).symm

/-- Bundled {name}`ClassFunction` form of {name}`MonoidHom.IsTwistedRoot.indClassFun_eq`: for a
finite-index subgroup $`S = \{g \mid \operatorname{left}(g) \in H\}` of $`N \rtimes[\varphi] Q` and
a class function {lean}`f` on {lean}`S` descending on the chosen roots over {lean}`σ` to {lean}`f₀`,
the induced class function {lean}`S.indClassFunction f` descends on the coset of {lean}`σ` to
$`\operatorname{indClassFunction}(H \cap N^{\sigma}, f_0)`. -/
theorem indClassFunction_eq [Finite N] (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} {S : Subgroup (N ⋊[φ] Q)} [S.FiniteIndex]
    (hS : ∀ g : N ⋊[φ] Q, g ∈ S ↔ g.left ∈ H)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H)
    {k : Type*} [Semiring k]
    (f : ClassFunction k S)
    (f₀ : ClassFunction k (H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)))
    (hdesc : ∀ δ : H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      f.val ⟨SemidirectProduct.inl (ρ δ.val) * SemidirectProduct.inr σ,
        (hS _).2 (by simpa using hρ δ.val δ.property)⟩ = f₀.val δ)
    {s : N ⋊[φ] Q} {γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hs : s.right = σ) (hpow : s ^ orderOf σ = SemidirectProduct.inl (γ : N)) :
    (S.indClassFunction f).val s =
      ((H.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFunction f₀).val γ := by
  rw [Subgroup.indClassFunction_apply, Subgroup.indClassFunction_apply]
  exact h.indClassFun_eq hS hρ (fun y s ↦ (ClassFunction.mem_iff.1 f.property) y s) hdesc hs hpow

end MonoidHom.IsTwistedRoot
