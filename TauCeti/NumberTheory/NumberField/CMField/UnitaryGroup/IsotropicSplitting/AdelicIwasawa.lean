/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.FiniteIwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.InfiniteIwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The Iwasawa decomposition of the adelic unitary group

Let $`E` be a CM field containing a primitive fourth and a primitive seventh root of unity,
$`V = (J, x)` and $`V_0 = (J_0, x_0)` hermitian spaces with adelic frames of signs $`s` and $`s_0`,
and $`D = (k, l, \iota)` a rational isotropic splitting of $`J` over $`J_0` along $`p`, with
archimedean and finite adelic frames {name}`TauCeti.IsotropicSplitting.infiniteSplitting` and
{name}`TauCeti.IsotropicSplitting.finiteSplitting`. Let $`K_{\max} = K_{\infty}(s) \times K_0` be
the standard compact subgroup of $`G(s)` ({name}`TauCeti.adelicUnitaryGroup.maxCompact`, compact by
{name}`TauCeti.adelicUnitaryGroup.isCompact_maxCompact`). This file proves the Iwasawa decomposition
$`G(s) = P K_{\max}` for the parabolic subgroup $`P` stabilising the span of the adelic frame $`k`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.exists_mem_maxCompact_mul_mul_k_eq_k_mul`: for every ranking
  $`wt` of the frame by a preorder and every $`g \in G(s)` there is $`\kappa \in K_{\max}` such that
  $`g \kappa` carries the adelic frame $`k` to $`k b`, with
  $`b = (b_{\infty}, b_f) \in \operatorname{GL}_p(\mathbb{A})` block upper triangular for $`wt`.
* {forward}`TauCeti.IsotropicSplitting.exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi`:
  for a unit $`j` of $`E` with {forward_lean}`star j = -j`, moreover $`g \kappa = n(c, z) m(b, g_0)`
  is an adelic unipotent element ({name}`TauCeti.IsotropicSplitting.adelicUnipotent`) times the
  adelic Levi element ({name}`TauCeti.IsotropicSplitting.adelicLevi`) of the same $`b` and some
  $`g_0 \in G(s_0)`.

## Method

Both statements are glued from their archimedean and finite components:
{name}`TauCeti.IsotropicSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul`
and {name}`TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul`, and
their Levi versions. The compact elements are glued by
{name}`TauCeti.adelicUnitaryGroup.maxCompactEquiv`, the core elements by
{name}`TauCeti.adelicUnitaryGroup.prodEquiv`.

## Provenance

the source's theorem on the Iwasawa decomposition of a splitting in
[src/Lib/Adelic/Witt/IwasawaDecomposition.lean][IwasawaDecomposition] of grh-lean
(https://github.com/lsernau/grh-lean, revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright
2026 Anthropic, PBC), where the adele ring is a single ring; here the archimedean and finite
components are treated separately and glued.

## References

* J. Tits, _Reductive groups over local fields_, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.

[IwasawaDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p α : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] [Preorder α] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀}

/-- *The Iwasawa decomposition of the adelic unitary group.* Let {lean}`E` contain a primitive
fourth and a primitive seventh root of unity, and let {lean}`D` be a rational isotropic splitting of
{lean}`V` over {lean}`V₀` along {lean}`p`. For every ranking {lean}`wt` of the frame by a preorder
and every $`g \in G(s)` there is $`\kappa \in K_{\max}` such that $`g \kappa` carries the adelic
frame {name}`k` to $`k b`, componentwise at the infinite and at the finite places, for some
$`b = (b_{\infty}, b_f) \in \operatorname{GL}_p(\mathbb{A})` block upper triangular for {lean}`wt`.
-/
theorem exists_mem_maxCompact_mul_mul_k_eq_k_mul {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (D : IsotropicSplitting V.gram V₀.gram p) (wt : p → α) (g : adelicUnitaryGroup E s) :
    ∃ κ ∈ adelicUnitaryGroup.maxCompact E s, ∃ b : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E],
      (b.1 : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
      (b.2 : Matrix p p 𝔸ᶠ[E]).BlockTriangular wt ∧
      (((g * κ : adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 :
        Matrix n n (InfiniteAdeleRing E)) * D.infiniteSplitting.k =
          D.infiniteSplitting.k * (b.1 : Matrix p p (InfiniteAdeleRing E)) ∧
      (((g * κ : adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 :
        Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.k =
          D.finiteSplitting.k * (b.2 : Matrix p p 𝔸ᶠ[E]) := by
  obtain ⟨κi, hκi, bi, hbi, hi⟩ :=
    D.infiniteSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul wt
      (adelicUnitaryGroup.infinitePart E s g)
  obtain ⟨κf, hκf, bf, hbf, hf⟩ :=
    D.finiteSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul h₄ h₇ wt
      (adelicUnitaryGroup.finitePart E s g)
  refine ⟨_, ((adelicUnitaryGroup.maxCompactEquiv E s).symm (⟨κi, hκi⟩, ⟨κf, hκf⟩)).property,
    (bi, bf), hbi, hbf, ?_, ?_⟩
  · simpa only [Subgroup.coe_mul, Prod.fst_mul, adelicUnitaryGroup.coe_maxCompactEquiv_symm,
      adelicUnitaryGroup.coe_infinitePart] using hi
  · simpa only [Subgroup.coe_mul, Prod.snd_mul, adelicUnitaryGroup.coe_maxCompactEquiv_symm,
      adelicUnitaryGroup.coe_finitePart] using hf

/-- *The Iwasawa decomposition of the adelic unitary group, with the Levi decomposition.* Under the
hypotheses of {name}`exists_mem_maxCompact_mul_mul_k_eq_k_mul`, for a unit {lean}`j` of {lean}`E`
with {lean}`star j = -j`, every $`g \in G(s)` has a right translate $`g \kappa`,
$`\kappa \in K_{\max}`, that is the product $`n(c, z) m(b, g_0)` of an adelic unipotent element and
the adelic Levi element of some $`b \in \operatorname{GL}_p(\mathbb{A})` block upper triangular for
{lean}`wt` and some $`g_0 \in G(s_0)`. -/
theorem exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j) (wt : p → α)
    (g : adelicUnitaryGroup E s) :
    ∃ κ ∈ adelicUnitaryGroup.maxCompact E s, ∃ b : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E],
      (b.1 : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
      (b.2 : Matrix p p 𝔸ᶠ[E]).BlockTriangular wt ∧
      ∃ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
        (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀),
        g * κ = D.adelicUnipotent hj c z * D.adelicLevi (b, g₀) := by
  obtain ⟨κi, hκi, bi, hbi, ci, zi, gi, hi⟩ :=
    D.infiniteSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_eq_unipotent_mul_levi
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) wt (adelicUnitaryGroup.infinitePart E s g)
  obtain ⟨κf, hκf, bf, hbf, cf, zf, gf, hf⟩ :=
    D.finiteSplitting.exists_mem_integralAdelicUnitaryGroup_mul_eq_unipotent_mul_levi h₄ h₇
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) wt (adelicUnitaryGroup.finitePart E s g)
  -- The finite core element `g_f` is read in `G_f` by the inverse of the identification that
  -- `adelicLevi_snd` applies, so `MulEquiv.apply_symm_apply` reads it back.
  refine ⟨_, ((adelicUnitaryGroup.maxCompactEquiv E s).symm (⟨κi, hκi⟩, ⟨κf, hκf⟩)).property,
    (bi, bf), hbi, hbf, (ci, cf), (zi, zf),
    (adelicUnitaryGroup.prodEquiv E s₀).symm
      (gi, (MulEquiv.subgroupCongr unitaryGroupOf_one.symm).symm gf),
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · simpa only [Subgroup.coe_mul, Prod.fst_mul, adelicUnitaryGroup.coe_maxCompactEquiv_symm,
      adelicUnitaryGroup.coe_infinitePart, adelicUnipotent_fst, adelicLevi_fst,
      adelicUnitaryGroup.infinitePart_prodEquiv_symm] using congrArg Subtype.val hi
  · simpa only [Subgroup.coe_mul, Prod.snd_mul, adelicUnitaryGroup.coe_maxCompactEquiv_symm,
      adelicUnitaryGroup.coe_finitePart, adelicUnipotent_snd, adelicLevi_snd,
      adelicUnitaryGroup.finitePart_prodEquiv_symm, MulEquiv.apply_symm_apply] using hf

end TauCeti.IsotropicSplitting
