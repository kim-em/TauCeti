/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{Z}_p(1) / p^n \cong \mu_{p^n}`

Let $`K` be a commutative monoid. The projection {forward}`TauCeti.PadicTateTwist.proj` at level
$`n` of the $`p`-adic Tate twist $`\mathbb{Z}_p(1)` (that is, {name}`TauCeti.PadicTateTwist` of $`p`
and $`K`) to the group $`\mu_{p^n}(K)` of $`p^n`-th roots of unity has kernel $`p^n \mathbb{Z}_p(1)`
({forward}`TauCeti.PadicTateTwist.ker_proj`). When $`K` has enough $`p`-power roots of unity the
transition maps are surjective ({forward}`TauCeti.PadicTateTwist.tateModuleTransition_surjective`),
hence so is the projection ({forward}`TauCeti.PadicTateTwist.proj_surjective`), and the general
Tate-module isomorphism {name}`TauCeti.TateModule.quotientEquivLevel` gives
$`\mathbb{Z}_p(1) / p^n \cong \mu_{p^n}(K)`
({forward}`TauCeti.PadicTateTwist.quotientEquivRootsOfUnity`). For a field extension $`K / F`, the
projection intertwines the Galois action on $`\mathbb{Z}_p(1)` with the action of
$`\operatorname{Gal}(K / F)` on $`\mu_{p^n}(K)`
({forward}`TauCeti.PadicTateTwist.proj_galoisRepresentation`), so the isomorphism is
Galois-equivariant
({forward}`TauCeti.PadicTateTwist.quotientEquivRootsOfUnity_galoisRepresentation`).

## Main definitions

* {forward}`TauCeti.PadicTateTwist.quotientEquivRootsOfUnity` at level $`n`: an additive isomorphism
  $`\mathbb{Z}_p(1) / p^n \mathbb{Z}_p(1) \simeq_{+} \mu_{p^n}(K)`.

## Main results

* {forward}`TauCeti.PadicTateTwist.proj_eq_zero_iff`, {forward}`TauCeti.PadicTateTwist.ker_proj`:
  the kernel of $`\operatorname{proj}(n)` is $`p^n \mathbb{Z}_p(1)`.
* {forward}`TauCeti.PadicTateTwist.tateModuleTransition_surjective`,
  {forward}`TauCeti.PadicTateTwist.proj_surjective`: the transition maps and
  $`\operatorname{proj}(n)` are surjective.
* {forward}`TauCeti.PadicTateTwist.natCard_quotient_range_nsmulAddMonoidHom`:
  $`\mathbb{Z}_p(1) / p^n` has $`p^n` elements.
* {forward}`TauCeti.PadicTateTwist.proj_galoisRepresentation`: $`\operatorname{proj}(n)` is
  Galois-equivariant.
* {forward}`TauCeti.PadicTateTwist.quotientEquivRootsOfUnity_galoisRepresentation`: so is the
  quotient isomorphism.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.7.
-/

public section

noncomputable section

namespace TauCeti

namespace PadicTateTwist

variable {p : ℕ} {K : Type*} [CommMonoid K]

/-- *The kernel of the projection to $`\mu_{p^n}` is $`p^n \mathbb{Z}_p(1)`.* -/
theorem proj_eq_zero_iff {x : PadicTateTwist p K} {n : ℕ} :
    proj n x = 0 ↔ ∃ y : PadicTateTwist p K, x = p ^ n • y := by
  rw [proj_def, AddEquiv.map_eq_zero_iff]
  exact TateModule.proj_eq_zero_iff

/-- *The kernel of the projection to $`\mu_{p^n}` is the subgroup $`p^n \mathbb{Z}_p(1)`.* -/
theorem ker_proj (n : ℕ) :
    (proj (p := p) (K := K) n).ker =
      (nsmulAddMonoidHom (p ^ n) : PadicTateTwist p K →+ PadicTateTwist p K).range := by
  ext x
  rw [AddMonoidHom.mem_ker, proj_def, AddEquiv.map_eq_zero_iff, ← AddMonoidHom.mem_ker,
    TateModule.ker_proj]

/-- The transition maps $`\mu_{p^{n+1}} \to \mu_{p^n}` of $`\mathbb{Z}_p(1)` are surjective when
{lean}`K` has enough {lean}`p`-power roots of unity. -/
theorem tateModuleTransition_surjective [NeZero p] [∀ n, HasEnoughRootsOfUnity K (p ^ n)]
    (n : ℕ) : Function.Surjective (tateModuleTransition p (Additive Kˣ) n) :=
  TateModule.tateModuleTransition_surjective_of_natCard (r := 1) (NeZero.ne p)
    (fun k ↦ by simpa using natCard_tateModuleLevel (K := K) k) n

/-- *Every $`p^n`-th root of unity is a component of $`\mathbb{Z}_p(1)`*, when {lean}`K` has enough
{lean}`p`-power roots of unity. -/
theorem proj_surjective [NeZero p] [∀ n, HasEnoughRootsOfUnity K (p ^ n)] (n : ℕ) :
    Function.Surjective (proj (p := p) (K := K) n) := by
  rw [show ⇑(proj (p := p) (K := K) n) = levelAddEquivRootsOfUnity n ∘ TateModule.proj n from
    funext (proj_def n)]
  exact (levelAddEquivRootsOfUnity n).surjective.comp <|
    TateModule.proj_surjective tateModuleTransition_surjective n

/-- *$`\mathbb{Z}_p(1) / p^n \cong \mu_{p^n}`*: the projection to $`\mu_{p^n}` induces an
isomorphism from the quotient by $`p^n \mathbb{Z}_p(1)`, which is its kernel ({name}`ker_proj`). It
is the general {name}`TateModule.quotientEquivLevel` followed by {name}`levelAddEquivRootsOfUnity`.
-/
def quotientEquivRootsOfUnity [NeZero p] [∀ n, HasEnoughRootsOfUnity K (p ^ n)] (n : ℕ) :
    PadicTateTwist p K ⧸
        (nsmulAddMonoidHom (p ^ n) : PadicTateTwist p K →+ PadicTateTwist p K).range ≃+
      Additive (rootsOfUnity (p ^ n) K) :=
  (TateModule.quotientEquivLevel tateModuleTransition_surjective n).trans
    (levelAddEquivRootsOfUnity n)

@[simp]
theorem quotientEquivRootsOfUnity_mk [NeZero p] [∀ n, HasEnoughRootsOfUnity K (p ^ n)] (n : ℕ)
    (x : PadicTateTwist p K) :
    quotientEquivRootsOfUnity n (x : PadicTateTwist p K ⧸
        (nsmulAddMonoidHom (p ^ n) : PadicTateTwist p K →+ PadicTateTwist p K).range) =
      proj n x := by
  rw [quotientEquivRootsOfUnity, AddEquiv.trans_apply, TateModule.quotientEquivLevel_mk,
    proj_def]

/-- *$`\mathbb{Z}_p(1) / p^n` has $`p^n` elements* when {lean}`K` has enough {lean}`p`-power roots
of unity. -/
theorem natCard_quotient_range_nsmulAddMonoidHom [NeZero p]
    [∀ n, HasEnoughRootsOfUnity K (p ^ n)] (n : ℕ) :
    Nat.card (PadicTateTwist p K ⧸
        (nsmulAddMonoidHom (p ^ n) : PadicTateTwist p K →+ PadicTateTwist p K).range) = p ^ n :=
  (Nat.card_congr (TateModule.quotientEquivLevel tateModuleTransition_surjective n).toEquiv).trans
    (natCard_tateModuleLevel n)

section Galois

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Fact p.Prime]

/-- *The projection to $`\mu_{p^n}` is Galois-equivariant*: it carries the Galois action on
$`\mathbb{Z}_p(1)` to the action of $`\operatorname{Gal}(L / F)` on $`\mu_{p^n}(L)`. -/
theorem proj_galoisRepresentation (σ : L ≃ₐ[F] L) (x : PadicTateTwist p L) (n : ℕ) :
    proj n (galoisRepresentation (F := F) σ x) =
      Additive.ofMul (restrictRootsOfUnity σ (p ^ n) (proj n x).toMul) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  simp only [coe_proj, toMul_ofMul, restrictRootsOfUnity_coe_apply]
  exact coe_tateModuleProj_galoisRepresentation σ x n

/-- *$`\mathbb{Z}_p(1) / p^n \cong \mu_{p^n}` is Galois-equivariant.* -/
theorem quotientEquivRootsOfUnity_galoisRepresentation
    [∀ n, HasEnoughRootsOfUnity L (p ^ n)] (σ : L ≃ₐ[F] L) (x : PadicTateTwist p L) (n : ℕ) :
    quotientEquivRootsOfUnity n (QuotientAddGroup.mk (galoisRepresentation (F := F) σ x)) =
      Additive.ofMul (restrictRootsOfUnity σ (p ^ n)
        (quotientEquivRootsOfUnity n (QuotientAddGroup.mk x)).toMul) := by
  rw [quotientEquivRootsOfUnity_mk, quotientEquivRootsOfUnity_mk]
  exact proj_galoisRepresentation σ x n

end Galois

end PadicTateTwist

end TauCeti
