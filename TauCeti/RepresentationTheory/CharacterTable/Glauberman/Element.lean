/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Sign
import TauCeti.Algebra.Group.Subgroup.ZPowers
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical extension at one acting element

Let a group $`S` act on a finite group $`\Gamma`. For an invariant irreducible character $`\chi` and
its canonical extension $`\psi` to $`\Gamma \rtimes S`, we generalize Glauberman's Corollary 4 to
arbitrary acting groups when a canonical extension is given: for each $`a : S` of finite order
coprime to $`|\Gamma|`, the function
$`t \mapsto \psi(\operatorname{inr}(a) \cdot \operatorname{inl}(t))` on $`C_{\Gamma}(a)` is a signed
irreducible character. The acting group need not be finite, cyclic or solvable. Here
$`C_{\Gamma}(a)` is {name}`FixedPoints.subgroup` of {name}`Subgroup.zpowers` $`a` acting on
$`\Gamma`, whose membership means $`a \cdot t = t`.

This elementwise form of the cyclic sign theorem allows comparison of values on different
cosets even when their acting elements generate different subgroups. In particular, the
canonical extension does not vanish at acting elements of finite order coprime to $`|\Gamma|`.

## Main results

* {forward}`TauCeti.IsCanonicalExtension.exists_sign_mul_irreducibleCharacter_zpowers`: the sign
  relation on the fixed subgroup of one element.
* {forward}`TauCeti.IsCanonicalExtension.apply_inr_ne_zero`: nonvanishing at acting elements of
  finite order coprime to $`|\Gamma|`.

## References

* G. Glauberman, _Correspondences of characters for relatively prime operator groups_,
  Canad. J. Math. 20 (1968), 1465–1488, Corollary 4, p. 1473.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] {χ : Γ → k}
  {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}

/-- *Glauberman's sign at one acting element*, generalizing Glauberman 1968, Corollary 4 to
arbitrary acting groups when a canonical extension is given. For any $`a : S`, the canonical
extension on $`a C_{\Gamma}(a)` is a signed irreducible character of $`C_{\Gamma}(a)`, assuming only
that {lean}`a` has finite order coprime to $`|\Gamma|`. No finiteness, cyclicity or solvability of
{lean}`S` is required. -/
theorem IsCanonicalExtension.exists_sign_mul_irreducibleCharacter_zpowers
    (a : S) [Finite (zpowers a)] (hcop : (Nat.card Γ).Coprime (Nat.card (zpowers a)))
    (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ∃ (ε : ℤˣ) (β : FixedPoints.subgroup (zpowers a) Γ → k),
      β ∈ irreducibleCharacters k _ ∧
        ∀ t : FixedPoints.subgroup (zpowers a) Γ,
          ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t := by
  -- Restricting the action to `⟨a⟩` agrees with the bundled action of the subgroup.
  have hφ : (MulDistribMulAction.toMulAut S Γ).comp (zpowers a).subtype =
      MulDistribMulAction.toMulAut (zpowers a) Γ := by
    ext s t
    simp [Subgroup.smul_def]
  have hres' : IsCanonicalExtension (MulDistribMulAction.toMulAut (zpowers a) Γ) χ
      (ψ ∘ SemidirectProduct.map (MonoidHom.id Γ) (zpowers a).subtype
        (fun s => by rw [← hφ]; rfl)) := by
    -- Transport `comp_map` along `hφ`; the compatibility proof of the map depends on the action.
    have key : ∀ (φ : zpowers a →* MulAut Γ), (MulDistribMulAction.toMulAut S Γ).comp
        (zpowers a).subtype = φ → ∀ hc, IsCanonicalExtension φ χ
          (ψ ∘ SemidirectProduct.map (MonoidHom.id Γ) (zpowers a).subtype hc) := by
      rintro φ rfl _
      exact hψ.comp_map (zpowers a).subtype hχ
    exact key _ hφ _
  obtain ⟨ε, β, hβ, h⟩ :=
    hres'.exists_sign_mul_irreducibleCharacter hcop hχ (zpowers_mk_self_eq_top a)
  -- The semidirect-product map includes both coordinates into the original product.
  refine ⟨ε, β, hβ, fun t => ?_⟩
  simpa only [Function.comp_apply, map_mul, SemidirectProduct.map_inl,
    SemidirectProduct.map_inr, MonoidHom.id_apply, Subgroup.coe_subtype] using h t

/-- The canonical extension of an invariant irreducible character does not vanish at an
acting element of finite order coprime to $`|\Gamma|`. -/
theorem IsCanonicalExtension.apply_inr_ne_zero
    (a : S) [Finite (zpowers a)] (hcop : (Nat.card Γ).Coprime (Nat.card (zpowers a)))
    (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ψ (inr a) ≠ 0 := by
  obtain ⟨ε, β, hβ, h⟩ := hψ.exists_sign_mul_irreducibleCharacter_zpowers a hcop hχ
  simpa using (h 1).trans_ne (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero ε))
    (apply_one_ne_zero_of_mem_irreducibleCharacters hβ))

end TauCeti
