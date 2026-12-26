/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.MilnorK.Residue
import TauCeti.LinearAlgebra.FreeModule.ModN
import TauCeti.RingTheory.MilnorK.Divisible
import TauCeti.RingTheory.MilnorK.PrincipalUnits
import TauCeti.RingTheory.Valuation.Henselian
import scripts.DocRoles

set_option doc.verso true

/-!
# Rigidity of the Milnor K-groups of a henselian discretely valued field

Let $`v : F \to \mathbb{Z}^{m0}` be a valuation on a field $`F` with valuation ring
$`\mathcal{O}_v`, principal units $`U^1 = 1 + \mathfrak{m}_v` and residue field $`k`, and let
$`t \in F^x` have order one. Suppose that $`\mathcal{O}_v` is henselian and that the natural number
$`q` is invertible in $`k`. The valuation ring is henselian in particular when $`F` is complete,
that is when $`\mathcal{O}_v` is $`\mathfrak{m}_v`-adically complete (Mathlib's instance
{name}`IsAdicComplete.henselianRing`). Then modulo $`q` the Milnor K-groups of $`F` are determined
by those of $`k`: Serre's map $`d_t = \lambda_t + \partial_v \Pi` induces, for every $`n`,

$`K_n^M(F) / q \simeq L(k)_n / q`

({forward}`Valuation.serreMapModNEquiv`), where $`A / q`
is Mathlib's {name}`ModN` of $`A` and $`q`, and $`L(k)_n` is
the degree-$`n` piece of Serre's algebra: $`L(k)_0 = K_0^M(k)`, and
$`L(k)_{n+1} = K_{n+1}^M(k) \oplus K_n^M(k) \Pi`. In positive degrees this is the isomorphism read
off by the specialization $`\lambda_t` and the residue $`\partial_v`,

$`K_{n+1}^M(F) / q \simeq K_{n+1}^M(k) / q \times K_n^M(k) / q`,
$`x \mapsto (\lambda_t x, \partial_v x)`

({forward}`Valuation.milnorSpecializationResidueModNEquiv`). Behind both lies the divisibility
criterion: $`x \in K_n^M(F)` is divisible by $`q` in $`K_n^M(F)` exactly when $`d_t x` is divisible
by $`q` in $`L(k)_n` ({forward}`Valuation.exists_nsmul_eq_serreMap_iff`).

The isomorphism holds only modulo $`q`, and it needs both hypotheses. Integrally,
$`(\lambda_t, \partial_v)` kills the nonzero class $`\{a\}` of every principal unit $`a \ne 1`. For
$`F = \mathbb{Q}_p` with $`p` odd and $`q = p`, $`K_1^M(F) / p` has order $`p^2` while
$`K_1^M(\mathbb{F}_p) / p \times K_0^M(\mathbb{F}_p) / p` has order $`p`. For $`\mathbb{Q}` with the
$`5`-adic valuation, which is not henselian, and $`q = 2`, the principal unit $`6` is not a square,
so $`\{6\}` is a nonzero class of $`K_1^M(\mathbb{Q}) / 2` with $`\lambda_5\{6\} = \{1\} = 0` and
$`\partial_5\{6\} = 0`.

## Main definitions

* {forward}`Valuation.serreMapModNEquiv`: the isomorphism $`K_n^M(F) / q \simeq L(k)_n / q` induced
  by Serre's map, in every degree $`n`, with values {forward}`Valuation.serreMapModNEquiv_mkQ`.
* {forward}`Valuation.milnorSpecializationResidueModNEquiv`: the isomorphism
  $`K_{n+1}^M(F) / q \simeq K_{n+1}^M(k) / q \times K_n^M(k) / q` induced by
  $`(\lambda_t, \partial_v)`, with values
  {forward}`Valuation.milnorSpecializationResidueModNEquiv_mkQ`.

## Main results

* {forward}`Valuation.exists_nsmul_eq_serreMap_iff`: for $`x \in K_n^M(F)`, $`d_t x \in q L(k)_n`
  exactly when $`x \in q K_n^M(F)`.

## Implementation notes

Three facts combine. Serre's map sends $`K_n^M(F)` onto $`L(k)_n`
({name}`Valuation.serreMap_surjOn_degree`). Its kernel on $`K_{n+1}^M(F)` is $`U^1 \cdot K_n^M(F)`
({name}`Valuation.serreMap_eq_zero_iff_of_mem_degree`), and it is injective on
$`K_0^M(F) = \mathbb{Z}`. By Hensel's lemma every principal unit is a $`q`-th power
({name}`ValuationSubring.exists_pow_eq_of_mem_principalUnitGroup`), so
$`U^1 \cdot K_n^M(F) \subseteq q K_{n+1}^M(F)`
({name}`TauCeti.MilnorK.exists_nsmul_eq_of_mem_span_mul`).

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Corollary III.7.3.1 and its proof.
-/

public section

open TauCeti MilnorK

open scoped WithZero

namespace Valuation

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (t : Fˣ) (ht : v.ord (t : F) = 1)

/-- Serre's map is injective on $`K_0^M(F)`. -/
private theorem eq_zero_of_mem_degree_zero_of_serreMap_eq_zero {w : MilnorK F}
    (hw : w ∈ degree F 0) (h : v.serreMap t ht w = 0) : w = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : MilnorK F) = w :=
    ⟨degreeZeroEquiv.symm ⟨w, hw⟩, by rw [← coe_degreeZeroEquiv, LinearEquiv.apply_symm_apply]⟩
  simpa using congrArg SerreAlgebra.fst h

/-- Serre's map on $`K_n^M(F)`, reduced modulo {lean}`q`: the map $`K_n^M(F) / q \to L(k)_n / q`. -/
private noncomputable def serreMapModN (q n : ℕ) :
    ModN (degree F n) q →ₗ[ZMod q]
      ModN (SerreAlgebra.degree (IsLocalRing.ResidueField v.valuationSubring) n) q :=
  -- `simpa` states the membership proof for `toIntLinearMap` itself rather than for the
  -- underlying map, so that `simp` can rewrite through `LinearMap.restrict`.
  ModN.map ((v.serreMap t ht).toAddMonoidHom.toIntLinearMap.restrict
    fun _ hx ↦ by simpa using v.serreMap_mem_degree t ht hx).toAddMonoidHom q

variable [HenselianRing v.valuationSubring (IsLocalRing.maximalIdeal v.valuationSubring)] {q : ℕ}
  (hq : (q : IsLocalRing.ResidueField v.valuationSubring) ≠ 0)
include hq

/-- *Rigidity*: if the valuation ring is henselian and {lean}`q` is invertible in the residue field,
then $`x \in K_n^M(F)` is divisible by {lean}`q` in $`K_n^M(F)` exactly when its image under Serre's
map is divisible by {lean}`q` in the degree-{lean}`n` piece $`L(k)_n` of Serre's algebra. -/
theorem exists_nsmul_eq_serreMap_iff {n : ℕ} {x : MilnorK F} (hx : x ∈ degree F n) :
    (∃ z ∈ SerreAlgebra.degree _ n, q • z = v.serreMap t ht x) ↔ ∃ y ∈ degree F n, q • y = x := by
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun ⟨y, hy, hyx⟩ ↦
    ⟨_, v.serreMap_mem_degree t ht hy, by rw [← hyx, map_nsmul]⟩⟩
  -- Lift `z` to `y ∈ K_nᴹ(F)`; then `x - q y` lies in the kernel of Serre's map.
  obtain ⟨y, hy, rfl⟩ := v.serreMap_surjOn_degree t ht n hz
  have h0 : v.serreMap t ht (x - q • y) = 0 := by simp [← hzx]
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ degree F n, q • w = x - q • y := by
    cases n with
    | zero =>
      exact ⟨0, zero_mem _, by rw [smul_zero, v.eq_zero_of_mem_degree_zero_of_serreMap_eq_zero t
        ht (sub_mem hx (nsmul_mem hy q)) h0]⟩
    | succ n =>
      -- The kernel is `U¹ · K_nᴹ(F)`, and every principal unit is a `q`-th power.
      exact MilnorK.exists_nsmul_eq_of_mem_span_mul
        (fun a ha ↦ (v.valuationSubring.exists_pow_eq_of_mem_principalUnitGroup hq ha).imp
          fun _ hb ↦ hb.2)
        ((v.serreMap_eq_zero_iff_of_mem_degree t ht (sub_mem hx (nsmul_mem hy q))).1 h0)
  exact ⟨w + y, add_mem hw hy, by rw [smul_add, hwx, sub_add_cancel]⟩

private theorem bijective_serreMapModN (n : ℕ) :
    Function.Bijective (v.serreMapModN t ht q n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, ModN.mkQ q x = c := Submodule.mkQ_surjective _ c
    rw [serreMapModN, ModN.map_mkQ, ModN.mkQ_eq_zero_iff] at hc
    obtain ⟨⟨z, hz⟩, hzx⟩ := hc
    obtain ⟨y, hy, hyx⟩ := (v.exists_nsmul_eq_serreMap_iff t ht hq x.property).1
      ⟨z, hz, by simpa using congrArg Subtype.val hzx⟩
    exact ModN.mkQ_eq_zero_iff.2 ⟨⟨y, hy⟩, Subtype.ext (by simpa using hyx)⟩
  · obtain ⟨z, rfl⟩ : ∃ z, ModN.mkQ q z = c := Submodule.mkQ_surjective _ c
    obtain ⟨x, hx, hxz⟩ := v.serreMap_surjOn_degree t ht n z.property
    exact ⟨ModN.mkQ q ⟨x, hx⟩, by simp [serreMapModN, LinearMap.restrict_apply, hxz]⟩

/-- *Rigidity of Milnor K-theory*, in every degree: if the valuation ring of {lean}`v` is henselian,
for instance complete, and {lean}`q` is invertible in the residue field $`k`, Serre's map induces an
isomorphism $`K_n^M(F) / q \simeq L(k)_n / q` onto the degree-{lean}`n` piece of Serre's algebra,
where $`L(k)_0 = K_0^M(k)` and $`L(k)_{n+1} = K_{n+1}^M(k) \oplus K_n^M(k) \Pi`
({forward}`Valuation.serreMapModNEquiv_mkQ`). -/
noncomputable def serreMapModNEquiv (n : ℕ) :
    ModN (degree F n) q ≃ₗ[ZMod q]
      ModN (SerreAlgebra.degree (IsLocalRing.ResidueField v.valuationSubring) n) q :=
  LinearEquiv.ofBijective _ (v.bijective_serreMapModN t ht hq n)

/-- The rigidity isomorphism sends the class of $`x \in K_n^M(F)` to the class of $`d_t x`. -/
@[simp]
theorem serreMapModNEquiv_mkQ (n : ℕ) (x : degree F n) :
    v.serreMapModNEquiv t ht hq n (ModN.mkQ q x) =
      ModN.mkQ q ⟨v.serreMap t ht x, v.serreMap_mem_degree t ht x.property⟩ := by
  simp [serreMapModNEquiv, serreMapModN, LinearMap.restrict_apply]

/-- *Rigidity of Milnor K-theory* in positive degrees: if the valuation ring of {lean}`v` is
henselian, for instance complete, and {lean}`q` is invertible in the residue field $`k`, the
specialization $`\lambda_t` and the residue $`\partial_v` induce an isomorphism
$`K_{n+1}^M(F) / q \simeq K_{n+1}^M(k) / q \times K_n^M(k) / q`
({forward}`Valuation.milnorSpecializationResidueModNEquiv_mkQ`). It is
{name}`Valuation.serreMapModNEquiv` in degree $`n + 1`, read through
$`L(k)_{n+1} \simeq K_{n+1}^M(k) \times K_n^M(k)` ({name}`TauCeti.SerreAlgebra.degreeSuccEquiv`). -/
noncomputable def milnorSpecializationResidueModNEquiv (n : ℕ) :
    ModN (degree F (n + 1)) q ≃ₗ[ZMod q]
      ModN (degree (IsLocalRing.ResidueField v.valuationSubring) (n + 1)) q ×
        ModN (degree (IsLocalRing.ResidueField v.valuationSubring) n) q :=
  (v.serreMapModNEquiv t ht hq (n + 1)).trans <|
    (ModN.congr (SerreAlgebra.degreeSuccEquiv n).toAddEquiv q).trans (ModN.prodLinearEquiv _ _ q)

/-- The rigidity isomorphism sends the class of $`x \in K_{n+1}^M(F)` to the classes of
$`\lambda_t x` and $`\partial_v x`. -/
@[simp]
theorem milnorSpecializationResidueModNEquiv_mkQ (n : ℕ) (x : degree F (n + 1)) :
    v.milnorSpecializationResidueModNEquiv t ht hq n (ModN.mkQ q x) =
      (ModN.mkQ q ⟨v.milnorSpecialization t ht x,
          v.milnorSpecialization_mem_degree t ht x.property⟩,
        ModN.mkQ q ⟨v.milnorResidue t ht x, v.milnorResidue_mem_degree t ht x.property⟩) := by
  simp only [milnorSpecializationResidueModNEquiv, LinearEquiv.trans_apply, serreMapModNEquiv_mkQ,
    ModN.congr_mkQ, LinearEquiv.coe_toAddEquiv, ModN.prodLinearEquiv_mkQ]
  congr 2 <;> ext <;> simp [milnorSpecialization_apply, milnorResidue_apply]

end Valuation
