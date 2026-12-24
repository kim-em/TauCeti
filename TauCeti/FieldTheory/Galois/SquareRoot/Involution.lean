/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.FieldTheory.Galois.SquareRoot.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# Involutions and products of square-root sign characters

Let $`L / K` be a field extension with $`2 \ne 0` in $`L`, and let $`b \in L` be a nonzero square
root of an element of $`K`, with sign character $`\eta`, a monoid homomorphism from
$`\operatorname{Gal}(L/K)` to $`\mathbb{Z}^\times`, satisfying $`g b = \eta(g) \cdot b`
({name}`TauCeti.exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq`). When a ring endomorphism
$`c` of $`L` with $`c(c(b)) = b` is intertwined by $`\varphi` via $`\varphi(g)(b) = c(g(c(b)))` (as
with complex conjugation on a CM field), $`g` acts on $`c(b)` by the same sign as $`\varphi g` on
$`b` ({forward}`TauCeti.apply_map_eq_zsmul_of_intertwine`), so the symmetrized sign
$`\eta(g) \cdot \eta(\varphi(g))` is $`1` iff $`g` fixes $`a \cdot b \cdot c(b)` for any nonzero
$`a \in K` ({forward}`TauCeti.mul_comp_eq_one_iff_apply_mul_map_eq_self`).

Combining this with {name}`MonoidHom.map_prod_comp_eq_top_of_apply_ne` ($`(s, s \circ \varphi)` maps
$`H` onto $`\mathbb{Z}^x \times \mathbb{Z}^x`) and its corollary
{name}`MonoidHom.exists_mul_mem_ker_and_comp_of_apply_ne` (every $`g \in G` has $`h \in H` with
$`g \cdot h` killed by both $`s` and $`s \circ \varphi`) yields that every
$`g \in \operatorname{Gal}(L/K)` has a translate $`g \cdot h` ($`h \in H`) fixing both $`b` and
$`c(b)` ({forward}`TauCeti.exists_mul_apply_eq_self_of_apply_mul_map_ne`).

## Main results

* {forward}`TauCeti.apply_map_eq_zsmul_of_intertwine`,
  {forward}`TauCeti.mul_comp_eq_one_iff_apply_mul_map_eq_self`: $`g` acts on $`c(b)` by the sign of
  $`g'` on $`b`, and $`\eta(g) \cdot \eta(\varphi(g)) = 1` iff $`g` fixes $`a \cdot b \cdot c(b)`.
* {forward}`TauCeti.exists_mul_apply_eq_self_of_apply_mul_map_ne`: every
  $`g \in \operatorname{Gal}(L/K)` has $`h \in H` with $`(g \cdot h)(b) = b` and
  $`(g \cdot h)(c(b)) = c(b)`.

## Provenance

Adapted and generalized from the KummerSign section (the source's sign lemma for complex
conjugation, the source's lemma characterizing when the symmetrized square-root character vanishes,
and the source's lemma giving a translate in the kernel of both the symmetrized character and the
character) in the file Main/QuadraticStep.lean under src/Lib/GaloisRep of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which worked over
an algebraic closure $`\Omega` of $`\mathbb{Q}` with complex conjugation and
$`\mathbb{Q}/\mathbb{Z}`-valued characters. Here the Galois sign identities hold over any field
extension $`L / K` (with $`2 \ne 0` in $`L` where needed) and any $`c` (a ring endomorphism of $`L`)
with $`c(c(b)) = b`.
-/

public section

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- *Conjugation of square-root signs.* If {lean}`c : L →+* L` satisfies {lean}`c (c b) = b`,
{lean}`g' b = c (g (c b))`, and {lean}`g' b = s • b`, then {lean}`g (c b) = s • c b`. -/
theorem apply_map_eq_zsmul_of_intertwine {b : L} (c : L →+* L) (hc : c (c b) = b)
    {g g' : L ≃ₐ[K] L} (hgg' : g' b = c (g (c b))) {s : ℤˣ} (hs : g' b = (s : ℤ) • b) :
    g (c b) = (s : ℤ) • c b := by
  apply c.injective
  simpa only [map_zsmul, hc] using hgg'.symm.trans hs

/-- *Symmetrized sign character and fixed product.* For $`b \ne 0`, $`2 \ne 0` in {lean}`L`,
{lean}`c (c b) = b`, {lean}`φ g b = c (g (c b))`, and $`g b = \eta(g) \cdot b`, we have
$`\eta(g) \cdot \eta(\varphi(g)) = 1` iff {lean}`g` fixes $`a \cdot b \cdot c(b)` (for any nonzero
$`a \in K`). -/
theorem mul_comp_eq_one_iff_apply_mul_map_eq_self (h2 : (2 : L) ≠ 0) {b : L} (hb : b ≠ 0)
    (c : L →+* L) (hc : c (c b) = b)
    (φ : (L ≃ₐ[K] L) → (L ≃ₐ[K] L)) (hφ : ∀ g : L ≃ₐ[K] L, φ g b = c (g (c b)))
    {η : (L ≃ₐ[K] L) → ℤˣ} (hη : ∀ g : L ≃ₐ[K] L, g b = (η g : ℤ) • b)
    {a : K} (ha : a ≠ 0) (g : L ≃ₐ[K] L) :
    η g * η (φ g) = 1 ↔ g (algebraMap K L a * b * c b) = algebraMap K L a * b * c b := by
  have hcb_ne : c b ≠ 0 := fun h0 ↦ hb (by rw [← hc, h0, map_zero])
  have hg_cb : g (c b) = (η (φ g) : ℤ) • c b :=
    apply_map_eq_zsmul_of_intertwine c hc (hφ g) (hη (φ g))
  exact mul_eq_one_iff_apply_mul_eq_self h2 ha hb hcb_ne (hη g) hg_cb

/-- *Simultaneous fixing of a square root and its conjugate by subgroup translates.* If
$`b^2 \in K`, {lean}`c (c b) = b`, {lean}`φ g b = c (g (c b))`, and {lean}`H` contains {lean}`σ` and
{lean}`φ σ` with {lean}`φ (φ σ) = σ` and {lean}`σ (b * c b) ≠ b * c b`, then every
{lean}`g : L ≃ₐ[K] L` has a translate $`g \cdot h` ($`h \in H`) fixing both {lean}`b` and
{lean}`c b`. -/
theorem exists_mul_apply_eq_self_of_apply_mul_map_ne {b : L}
    {x : K} (hb_sq : b ^ 2 = algebraMap K L x) (c : L →+* L) (hc : c (c b) = b)
    (φ : (L ≃ₐ[K] L) →* (L ≃ₐ[K] L))
    (hφ : ∀ g : L ≃ₐ[K] L, φ g b = c (g (c b))) {H : Subgroup (L ≃ₐ[K] L)} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ H) (hφσ : φ σ ∈ H) (hφ_inv : φ (φ σ) = σ) (hσ_ne : σ (b * c b) ≠ b * c b)
    (g : L ≃ₐ[K] L) :
    ∃ h ∈ H, (g * h) b = b ∧ (g * h) (c b) = c b := by
  obtain ⟨η, hη⟩ := exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq hb_sq
  have hne : η σ ≠ η (φ σ) := fun heq ↦ hσ_ne <| by
    have hσ_cb : σ (c b) = (η (φ σ) : ℤ) • c b :=
      apply_map_eq_zsmul_of_intertwine c hc (hφ σ) (hη (φ σ))
    simpa [heq] using apply_mul_eq_zsmul_of_apply_eq_zsmul (hη σ) hσ_cb (1 : K)
  obtain ⟨h, hh, h1, h2'⟩ :=
    φ.exists_mul_mem_ker_and_comp_of_apply_ne η.toMonoidHom hσ hφσ hφ_inv hne g
  refine ⟨h, hh, ?_, ?_⟩
  · rw [hη (g * h)]
    simpa using congrArg (fun u : ℤˣ ↦ (u : ℤ) • b) h1
  · rw [apply_map_eq_zsmul_of_intertwine c hc (hφ (g * h)) (hη (φ (g * h)))]
    simpa using congrArg (fun u : ℤˣ ↦ (u : ℤ) • c b) h2'

end TauCeti
