/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Divisibility
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility of geometric points and of Tate maps

Let $`A` be an abelian variety over a field $`K` and $`\mathcal{l}` a prime such that multiplication
by $`\mathcal{l}` on $`A` is surjective and étale; this holds whenever $`\mathcal{l}` is nonzero in
$`K`. Then the points of $`A` with values in a separably closed field $`\Omega` containing $`K` form
an $`\mathcal{l}`-divisible group: the fibre of $`[\mathcal{l}]` over an $`\Omega`-valued point is a
nonempty étale $`\Omega`-scheme, so it has an $`\Omega`-valued point. Consequently multiplication by
$`\mathcal{l}` maps the $`\mathcal{l}^{n + 1}`-torsion of $`A(K^{\mathrm{sep}})` onto its
$`\mathcal{l}^n`-torsion, every point of $`A[\mathcal{l}^n](K^{\mathrm{sep}})` is the projection of
a point of the Tate module $`T_{\mathcal{l}} A`, and
$`T_{\mathcal{l}} A / \mathcal{l}^n T_{\mathcal{l}} A \cong A[\mathcal{l}^n](K^{\mathrm{sep}})` by
{name}`TauCeti.TateModule.quotientEquivLevel`.

Divisibility of homomorphisms is detected on Tate modules: a homomorphism $`f : A \longrightarrow B`
is $`\mathcal{l}^r` times a homomorphism exactly when its Tate map $`T_{\mathcal{l}} f` is
$`\mathcal{l}^r` times a $`\mathbb{Z}_{\mathcal{l}}`-linear map. Indeed, if
$`T_{\mathcal{l}} f = \mathcal{l}^r h`, then $`f` kills every point of
$`A[\mathcal{l}^r](K^{\mathrm{sep}})`, since each is the projection of a point of
$`T_{\mathcal{l}} A`; as $`A[\mathcal{l}^r]` is étale, $`f` then kills the torsion scheme, and
{name (full := TauCeti.AlgebraicGeometry.AbelianVariety.existsUnique_comp_mulBy_eq_iff_of_etale)}`AbelianVariety.existsUnique_comp_mulBy_eq_iff_of_etale`
divides it by $`\mathcal{l}^r`.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.exists_zpow_eq_of_isSepClosed)}`AbelianVariety.exists_zpow_eq_of_isSepClosed`:
  if $`[n]` is surjective and étale, every $`\Omega`-valued point of $`A` is the $`n`-th multiple of
  one.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.tateModuleTransition_surjective)}`AbelianVariety.tateModuleTransition_surjective`:
  the transition maps of the $`\mathcal{l}`-power torsion tower of $`A(K^{\mathrm{sep}})` are
  surjective.
* {forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.exists_pow_eq_iff_exists_smul_eq_tateMap)}`AbelianVariety.exists_pow_eq_iff_exists_smul_eq_tateMap`:
  $`f` is divisible by $`\mathcal{l}^r` in $`\operatorname{Hom}(A, B)` if and only if
  $`T_{\mathcal{l}} f` is divisible by $`\mathcal{l}^r`.

## References

* J. S. Milne, _Abelian Varieties_, version 2.0 (2008), Theorem 7.2 and Remark 7.3, for the
  $`\mathcal{l}`-torsion of $`A(K^{\mathrm{sep}})`, and Lemma 10.16, for detecting divisibility on
  Tate modules.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- *Geometric points are divisible.* If multiplication by {lean}`n` on {lean}`A` is surjective and
étale, then every point of {lean}`A` with values in a separably closed field {lean}`Ω` containing
{lean}`K` is the {lean}`n`-th multiple of such a point, written $`z^n` for the group law on points.
-/
theorem exists_zpow_eq_of_isSepClosed (A : AbelianVariety K) (n : ℤ) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω] [Surjective (Hom.toSchemeHom (mulBy A n))]
    [Etale (Hom.toSchemeHom (mulBy A n))]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver) :
    ∃ z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver, z ^ n = y := by
  obtain ⟨x, hx⟩ := (Hom.toSchemeHom (mulBy A n)).surjective (y.left (default : Spec (.of Ω)))
  -- The fibre of `[n]` over `y` is étale over `Ω`, so it has an `Ω`-valued point.
  obtain ⟨l, hl, -⟩ :=
    Scheme.exists_fac_of_etale_of_isSepClosed (Hom.toSchemeHom (mulBy A n)) y.left x hx
  have hl' : l ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    rw [← Over.w (Hom.toOverHom (mulBy A n)), ← Category.assoc, hl]
    exact Over.w y
  refine ⟨Over.homMk l hl', ?_⟩
  rw [← comp_toOverHom_mulBy]
  ext1
  simpa only [Over.comp_left, Over.homMk_left] using hl

/-- *The {lean}`ℓ`-power torsion tower of $`A(K^{\mathrm{sep}})` has surjective transitions.* If
multiplication by {lean}`ℓ` on {lean}`A` is surjective and étale, then multiplication by {lean}`ℓ`
maps the $`\mathcal{l}^{n + 1}`-torsion of the points of {lean}`A` over the separable closure of
{lean}`K` onto the $`\mathcal{l}^n`-torsion. -/
theorem tateModuleTransition_surjective (A : AbelianVariety K) (ℓ : ℕ)
    [Surjective (Hom.toSchemeHom (mulBy A ℓ))] [Etale (Hom.toSchemeHom (mulBy A ℓ))] (n : ℕ) :
    Function.Surjective (tateModuleTransition ℓ A.geometricPoints n) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz⟩ := exists_zpow_eq_of_isSepClosed A ℓ x.toMul
  have hz' : ℓ • Additive.ofMul z = x := by
    rw [← ofMul_pow, ← zpow_natCast, hz, ofMul_toMul]
  refine ⟨⟨Additive.ofMul z, ?_⟩, Subtype.ext (by rw [tateModuleTransition_apply]; exact hz')⟩
  rw [AddSubgroup.torsionBy.nsmul_iff, pow_succ', mul_nsmul, hz']
  exact AddSubgroup.torsionBy.nsmul_iff.mp hx

/-- *Tate maps detect divisibility.* Let {lean}`ℓ` be a prime such that multiplication by {lean}`ℓ`
on {lean}`A` is surjective and étale, as it is when {lean}`ℓ` is nonzero in {lean}`K`. A
homomorphism $`f : A \longrightarrow B` is $`\mathcal{l}^r` times a homomorphism if and only if its
Tate map $`T_{\mathcal{l}} f` is $`\mathcal{l}^r` times a $`\mathbb{Z}_{\mathcal{l}}`-linear map
$`T_{\mathcal{l}} A \to T_{\mathcal{l}} B`. -/
theorem exists_pow_eq_iff_exists_smul_eq_tateMap {A B : AbelianVariety K} (ℓ : ℕ)
    [Fact ℓ.Prime] [Surjective (Hom.toSchemeHom (mulBy A ℓ))]
    [Etale (Hom.toSchemeHom (mulBy A ℓ))] (f : A ⟶ B) (r : ℕ) :
    (∃ h : A ⟶ B, h ^ (ℓ ^ r) = f) ↔
      ∃ h : A.tateModule ℓ →ₗ[ℤ_[ℓ]] B.tateModule ℓ, (ℓ ^ r : ℤ_[ℓ]) • h = tateMap ℓ f := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨tateMap ℓ h, by rw [tateMap_pow, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]⟩
  rintro ⟨h, hh⟩
  have : Surjective (Hom.toSchemeHom (mulBy A ((ℓ : ℤ) ^ r))) :=
    toSchemeHom_mulBy_pow_mem @Surjective.{u} A ℓ ‹_› r
  have : Etale (Hom.toSchemeHom (mulBy A ((ℓ : ℤ) ^ r))) :=
    toSchemeHom_mulBy_pow_mem @Etale.{u} A ℓ ‹_› r
  suffices hf : ∃! g : A ⟶ B, g ≫ mulBy B ((ℓ : ℤ) ^ r) = f by
    obtain ⟨g, hg, -⟩ := hf
    refine ⟨g, ?_⟩
    rw [← hg, mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id, ← Nat.cast_pow, zpow_natCast]
  refine (existsUnique_comp_mulBy_eq_iff_of_etale (SeparableClosure K) f).mpr fun x hx ↦ ?_
  -- The `ℓ ^ r`-torsion point `x` is the projection of a point `t` of the Tate module.
  obtain ⟨t, ht⟩ := TateModule.proj_surjective (tateModuleTransition_surjective A ℓ) r
    ⟨Additive.ofMul x, by
      rw [AddSubgroup.torsionBy.nsmul_iff, ← ofMul_pow, ← zpow_natCast, Nat.cast_pow, hx,
        ofMul_one]⟩
  -- The projection of `T_ℓ f t = ℓ ^ r • h t` to the `ℓ ^ r`-torsion level vanishes.
  have h0 : TateModule.proj r (tateMap ℓ f t) = 0 := by
    rw [← hh, LinearMap.smul_apply, TateModule.proj_eq_zero_iff]
    exact ⟨h t, by rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]⟩
  have hft := coe_proj_tateMap ℓ f t r
  rw [h0, ht] at hft
  exact hft.symm

end TauCeti.AlgebraicGeometry.AbelianVariety
