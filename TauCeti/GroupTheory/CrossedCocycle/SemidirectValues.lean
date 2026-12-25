/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.GroupTheory.SemidirectProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Crossed cocycles with values in a semidirect product

Let $`\Gamma` be a monoid and let $`G` act on a group $`N` by a monoid homomorphism $`\varphi` from
$`G` to {name}`MulAut` $`N`. Let $`\Gamma` act on $`N` by $`\alpha_N` and on $`G` by $`\alpha_G`, so
that $`\alpha_N(\gamma, \varphi(g, n)) = \varphi(\alpha_G(\gamma, g), \alpha_N(\gamma, n))`. Then
$`\Gamma` acts on $`N \rtimes[\varphi] G` coordinatewise ({name}`SemidirectProduct.congrHom`). For a
crossed cocycle $`c` for $`\alpha_G`, the crossed cocycles $`C` for this action with right
coordinate of $`C(\gamma)` equal to $`c(\gamma)` are the maps $`n : \Gamma \to N` with
$`n(\gamma \delta) = n(\gamma) \cdot \varphi(c(\gamma), \alpha_N(\gamma, n(\delta)))`, namely the
first coordinates of $`C`. Gauge by {name (full := SemidirectProduct.inl)}`inl` $`k` changes
$`n \gamma` into $`k \cdot n(\gamma) \cdot \varphi(c(\gamma), \alpha_N(\gamma, k)^{-1})` and does
not change $`c`.

For an abelian group $`N`, written additively, the identity is the cocycle identity for the action
$`\gamma \mapsto \varphi(c(\gamma)) \circ \alpha_N(\gamma)` of $`\Gamma` on $`N`.

## Main definitions

* {forward}`TauCeti.CrossedCocycle.ofSemidirectLeft`: the crossed cocycle
  $`\gamma \mapsto (n \gamma, c \gamma)`.
* {forward}`TauCeti.CrossedCocycle.semidirectLeftEquiv`: crossed cocycles with right coordinate $`c`
  are the maps $`n` that satisfy the identity above.

## Main results

* {forward}`TauCeti.CrossedCocycle.left_inl_smul_apply`: the first coordinate of gauge by
  {name (full := SemidirectProduct.inl)}`inl` $`k`.
* {forward}`TauCeti.CrossedCocycle.right_inl_smul_apply`: gauge by
  {name (full := SemidirectProduct.inl)}`inl` $`k` keeps the second coordinate.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021), Section VIII.2.
-/

public section

namespace TauCeti.CrossedCocycle

open SemidirectProduct

variable {Γ N G : Type*} [Monoid Γ] [Group N] [Group G] {φ : G →* MulAut N}
  {αN : Γ →* MulAut N} {αG : Γ →* MulAut G}
  (hφ : ∀ (γ : Γ) (g : G) (n : N), αN γ (φ g n) = φ (αG γ g) (αN γ n))

/-- The map $`\gamma \mapsto (n \gamma, c \gamma)` is a crossed cocycle for {name}`congrHom` when
{lean}`n` satisfies
$`n(\gamma \delta) = n(\gamma) \cdot \varphi(c(\gamma), \alpha_N(\gamma, n(\delta)))`. -/
def ofSemidirectLeft (c : CrossedCocycle αG) (n : Γ → N)
    (hn : ∀ γ δ, n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))) :
    CrossedCocycle (congrHom φ αN αG hφ) where
  toFun γ := ⟨n γ, c γ⟩
  map_mul' γ δ := by ext <;> simp [hn, c.apply_mul]

@[simp]
theorem ofSemidirectLeft_apply (c : CrossedCocycle αG) (n : Γ → N)
    (hn : ∀ γ δ, n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))) (γ : Γ) :
    ofSemidirectLeft hφ c n hn γ = ⟨n γ, c γ⟩ :=
  (rfl)

/-- Crossed cocycles for {name}`congrHom` with right coordinate {lean}`c` are equivalent to the maps
$`n : \Gamma \to N` with
$`n(\gamma \delta) = n(\gamma) \cdot \varphi(c(\gamma), \alpha_N(\gamma, n(\delta)))`, by taking the
first coordinate.
-/
def semidirectLeftEquiv (c : CrossedCocycle αG) :
    {C : CrossedCocycle (congrHom φ αN αG hφ) // ∀ γ, (C γ).right = c γ} ≃
      {n : Γ → N // ∀ γ δ, n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))} where
  toFun C := ⟨fun γ ↦ (C.val γ).left, fun γ δ ↦ by
    simpa [C.property] using congrArg SemidirectProduct.left (C.val.apply_mul γ δ)⟩
  invFun n := ⟨ofSemidirectLeft hφ c n.val n.property, fun _ ↦ rfl⟩
  left_inv C := Subtype.ext <| ext fun γ ↦ by ext <;> simp [C.property]
  right_inv n := Subtype.ext <| funext fun γ ↦ by simp

@[simp]
theorem semidirectLeftEquiv_apply_coe (c : CrossedCocycle αG)
    (C : {C : CrossedCocycle (congrHom φ αN αG hφ) // ∀ γ, (C γ).right = c γ}) (γ : Γ) :
    (semidirectLeftEquiv hφ c C : Γ → N) γ = (C.val γ).left :=
  (rfl)

@[simp]
theorem semidirectLeftEquiv_symm_apply_coe (c : CrossedCocycle αG)
    (n : {n : Γ → N // ∀ γ δ, n (γ * δ) = n γ * φ (c γ) (αN γ (n δ))}) :
    ((semidirectLeftEquiv hφ c).symm n : CrossedCocycle (congrHom φ αN αG hφ)) =
      ofSemidirectLeft hφ c n.val n.property :=
  (rfl)

/-- The first coordinate of gauge by {name (full := SemidirectProduct.inl)}`inl` $`k`: it is
{lean}`k * (C γ).left * φ (C γ).right (αN γ k)⁻¹`. -/
theorem left_inl_smul_apply (k : N) (C : CrossedCocycle (congrHom φ αN αG hφ)) (γ : Γ) :
    (((inl k : N ⋊[φ] G) • C) γ).left = k * (C γ).left * φ (C γ).right (αN γ k)⁻¹ := by
  simp [mul_assoc]

/-- Gauge by {name (full := SemidirectProduct.inl)}`inl` $`k` does not change the second coordinate.
-/
theorem right_inl_smul_apply (k : N) (C : CrossedCocycle (congrHom φ αN αG hφ)) (γ : Γ) :
    (((inl k : N ⋊[φ] G) • C) γ).right = (C γ).right := by
  simp

end TauCeti.CrossedCocycle
