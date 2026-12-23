/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Galois.Topology
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import TauCeti.AlgebraicGeometry.FiniteEtale.Kummer
public import TauCeti.RingTheory.RootsOfUnity.TateModule

import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.PowFiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Kummer monodromy over an affine base

Let $`R` be a commutative ring, $`t` a unit of $`R`, and
$`x : \operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} R` a geometric point, given by
an $`R`-algebra structure on a separably closed field $`\Omega`. For $`n` invertible in $`R`, the
geometric fibre at $`x` of the Kummer cover
$`\operatorname{Spec} R[y]/(y^n - t) \longrightarrow \operatorname{Spec} R` is the set of $`n`-th
roots of the image of $`t` in $`\Omega` ({name}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquiv`).
It has cardinality $`n`
({name (full := TauCeti.FiniteEtaleScheme.card_kummerCoverFiber)}`card_kummerCoverFiber`), and when
$`x` sends $`t` to $`1` it is $`\mu_n(\Omega)`
({forward_lean (ns := TauCeti.FiniteEtaleScheme)}`kummerCoverFiberEquivRootsOfUnity`).

Suppose that every $`n`-th root of unity of $`\Omega` comes from an $`n`-th root of unity of $`R`,
as for $`R = K[T, T^{-1}]` with $`K` algebraically closed and $`n` invertible in $`K`. Then the deck
transformations $`y \mapsto \zeta y` act transitively on the fibre
({name}`TauCeti.FiniteEtaleScheme.exists_fiber_map_kummerCoverDeck_eq`). Since automorphisms of the
fibre functor commute with deck transformations, every $`\sigma \in \pi_1(\operatorname{Spec} R, x)`
multiplies all the $`n`-th roots of $`t` by one and the same root of unity
$`\chi_n(\sigma) \in \mu_n(\Omega)`. This is the level-$`n` *Kummer character*

{forward}`TauCeti.FiniteEtaleScheme.kummerMonodromyLevel`
$`\colon \pi_1(\operatorname{Spec} R, x) \to \mu_n(\Omega)`,

a locally constant homomorphism, characterized by $`\sigma \cdot y = \chi_n(\sigma) \cdot y` on the
fibre ({forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquiv_smul`). Along the maps between
Kummer covers the characters are compatible with the power maps:
$`\chi_m(\sigma)^{m / n} = \chi_n(\sigma)` for $`n \mid m`. Hence, if the hypotheses hold for every
nonzero $`m` prime to $`p`, the characters assemble into a continuous homomorphism to the
prime-to-$`p` Tate module of $`\Omega` ({forward}`TauCeti.FiniteEtaleScheme.kummerMonodromy`):

a continuous homomorphism from $`\pi_1(\operatorname{Spec} R, x)` to
$`\lim_{m \ne 0, (m, p) = 1} \mu_m(\Omega) = \hat{\mathbb{Z}}^{(p')}(1)`.

When the Kummer covers are connected, so is the base $`\operatorname{Spec} R`, and $`\pi_1` acts
transitively on their fibres, so the Kummer characters and the Tate character are surjective. For
$`R = K[T, T^{-1}]`, $`t = T` and $`K` algebraically closed of characteristic exponent $`p`, the
Kummer covers are the power maps $`z \mapsto z^m` of $`\mathbb{G}_m` over $`K`, and
{forward (full := TauCeti.FiniteEtaleScheme.kummerMonodromy)}`kummerMonodromy` is the monodromy of
the tower of these covers.

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.kummerMonodromyLevel`: the level-$`n` Kummer character a
  monoid homomorphism from $`\operatorname{Aut}(\operatorname{fiber}(x))` to {name}`rootsOfUnity`
  $`n` $`\Omega` of the unit $`t`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerMonodromy`: the compatible family of Kummer characters
  of orders prime to $`p`, a continuous homomorphism from
  $`\operatorname{Aut}(\operatorname{fiber}(x))` to {forward}`TauCeti.PrimeToPTateModule` $`p`
  $`\Omega`.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquiv_smul`,
  {forward}`TauCeti.FiniteEtaleScheme.kummerMonodromyLevel_eq_iff`: the defining property of the
  Kummer character.
* {forward}`TauCeti.FiniteEtaleScheme.kummerMonodromyLevel_apply`,
  {forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquivRootsOfUnity_smul`: when $`x` sends $`t`
  to $`1`, the Kummer character is the image of the point $`1` of the fibre $`\mu_n(\Omega)`, and
  $`\operatorname{Aut}(\operatorname{fiber}(x))` acts on $`\mu_n(\Omega)` by multiplication by it.
* {forward}`TauCeti.FiniteEtaleScheme.isLocallyConstant_kummerMonodromyLevel`: the Kummer character
  is locally constant, so continuous for the discrete topology on $`\mu_n(\Omega)`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerMonodromyLevel_pow_div`: compatibility with the power
  maps.
* {forward}`TauCeti.FiniteEtaleScheme.proj_kummerMonodromy`: projecting
  {forward (full := TauCeti.FiniteEtaleScheme.kummerMonodromy)}`kummerMonodromy` to level $`m`
  recovers {forward (full := TauCeti.FiniteEtaleScheme.kummerMonodromyLevel)}`kummerMonodromyLevel`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerMonodromyLevel_surjective`,
  {forward}`TauCeti.FiniteEtaleScheme.kummerMonodromy_surjective`: surjectivity for connected Kummer
  covers.

## References

* A. Grothendieck, _Revêtements étales et groupe fondamental (SGA 1)_, Exposé XIII, §2
  (Corollary 2.12).
* H. W. Lenstra, _Galois theory for schemes_, Section 5.
* T. Szamuely, _Galois Groups and Fundamental Groups_, Example 4.6.12 (2).
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

section KummerMonodromy

variable {R : CommRingCat.{u}} (t : Rˣ) (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]

/-- Two roots of unity that multiply a nonzero {lean}`n`-th root of {lean}`t` to the same element
agree. -/
private theorem eq_of_mul_kummerCoverFiberEquiv_eq {n : ℕ} {hn : IsUnit (n : R)}
    {ζ ξ : rootsOfUnity n Ω}
    {y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)}
    (h : ((ζ : Ωˣ) : Ω) * kummerCoverFiberEquiv t Ω n hn y =
      ((ξ : Ωˣ) : Ω) * kummerCoverFiberEquiv t Ω n hn y) : ζ = ξ :=
  Subtype.ext (Units.ext (mul_right_cancel₀ (kummerCoverFiberEquiv_ne_zero t hn y) h))

/-- An automorphism of the geometric fibre functor multiplies all {lean}`n`-th roots of {lean}`t` in
the fibre of the Kummer cover by the same root of unity. -/
private theorem exists_kummerCoverFiberEquiv_smul (n : ℕ) (hn : IsUnit (n : R))
    (hdeck : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n))
    (σ : Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω))))) :
    ∃ ζ : rootsOfUnity n Ω, ∀ y, (kummerCoverFiberEquiv t Ω n hn (σ • y) : Ω) =
      ((ζ : Ωˣ) : Ω) * kummerCoverFiberEquiv t Ω n hn y := by
  obtain ⟨y₀⟩ := nonempty_fiber_kummerCover t (Ω := Ω) hn
  obtain ⟨ξ, hξ⟩ := exists_fiber_map_kummerCoverDeck_eq t hn hdeck y₀ (σ • y₀)
  refine ⟨restrictRootsOfUnity (algebraMap R Ω) n ξ, fun y ↦ ?_⟩
  obtain ⟨η, rfl⟩ := exists_fiber_map_kummerCoverDeck_eq t hn hdeck y₀ y
  -- `σ` commutes with the deck transformation of `η`.
  rw [mulAction_naturality, ← hξ]
  simp only [kummerCoverFiberEquiv_map_kummerCoverDeck, restrictRootsOfUnity_coe_apply]
  ring

/-- *Level-{lean}`n` Kummer monodromy*, the Kummer character of the unit {lean}`t` at the geometric
point $`x : \operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} R`. For {lean}`n`
invertible in {lean}`R`, assume every {lean}`n`-th root of unity of {lean}`Ω` comes from {lean}`R`.
Then an element $`\sigma` of the étale fundamental group
$`\pi_1(\operatorname{Spec} R, x) = \operatorname{Aut}(\operatorname{fiber}(x))` multiplies every
{lean}`n`-th root of {lean}`t` in the geometric fibre of the Kummer cover by the same root of unity
$`\operatorname{kummerMonodromyLevel}(t, \Omega, n, hn, hdeck, \sigma)`
({forward}`kummerCoverFiberEquiv_smul`). -/
noncomputable def kummerMonodromyLevel (n : ℕ) (hn : IsUnit (n : R))
    (hdeck : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n)) :
    Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))) →* rootsOfUnity n Ω :=
  MonoidHom.mk' (fun σ ↦ (exists_kummerCoverFiberEquiv_smul t Ω n hn hdeck σ).choose) fun σ τ ↦ by
    obtain ⟨y₀⟩ := nonempty_fiber_kummerCover t (Ω := Ω) hn
    -- The action of `ρ` on the fibre is multiplication by the chosen root of unity.
    have hρ := fun ρ ↦ (exists_kummerCoverFiberEquiv_smul t Ω n hn hdeck ρ).choose_spec
    refine eq_of_mul_kummerCoverFiberEquiv_eq t Ω (y := y₀) ?_
    rw [← hρ (σ * τ) y₀, mul_smul, hρ σ (τ • y₀), hρ τ y₀]
    simp only [Subgroup.coe_mul, Units.val_mul, mul_assoc]

/-- *The defining property of the Kummer character*: {lean}`σ` acts on the {lean}`n`-th roots of
{lean}`t` in the geometric fibre of the Kummer cover by multiplication by
{lean}`kummerMonodromyLevel t Ω n hn hdeck σ`. -/
@[simp]
theorem kummerCoverFiberEquiv_smul (n : ℕ) (hn : IsUnit (n : R))
    (hdeck : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n))
    (σ : Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))))
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    (kummerCoverFiberEquiv t Ω n hn (σ • y) : Ω) =
      ((kummerMonodromyLevel t Ω n hn hdeck σ : Ωˣ) : Ω) * kummerCoverFiberEquiv t Ω n hn y :=
  (exists_kummerCoverFiberEquiv_smul t Ω n hn hdeck σ).choose_spec y

/-- The Kummer character is determined by the action on a single point of the geometric fibre. -/
theorem kummerMonodromyLevel_eq_iff {n : ℕ} {hn : IsUnit (n : R)}
    {hdeck : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n)}
    {σ : Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω))))} {ζ : rootsOfUnity n Ω}
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    kummerMonodromyLevel t Ω n hn hdeck σ = ζ ↔ (kummerCoverFiberEquiv t Ω n hn (σ • y) : Ω) =
      ((ζ : Ωˣ) : Ω) * kummerCoverFiberEquiv t Ω n hn y :=
  ⟨fun h ↦ h ▸ kummerCoverFiberEquiv_smul t Ω n hn hdeck σ y, fun h ↦
    eq_of_mul_kummerCoverFiberEquiv_eq t Ω
      ((kummerCoverFiberEquiv_smul t Ω n hn hdeck σ y).symm.trans h)⟩

/-- *Action on the Kummer fibre over $`1`.* When the geometric point sends {lean}`t` to $`1`, every
$`\sigma \in \operatorname{Aut}(\operatorname{fiber}(x))` multiplies elements of the Kummer fibre
$`\mu_n(\Omega)` by {lean}`kummerMonodromyLevel t Ω n hn hdeck σ`. -/
@[simp]
theorem kummerCoverFiberEquivRootsOfUnity_smul (n : ℕ) (hn : IsUnit (n : R))
    (ht : algebraMap R Ω t = 1)
    (hdeck : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n))
    (σ : Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))))
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    kummerCoverFiberEquivRootsOfUnity t Ω n hn ht (σ • y) =
      kummerMonodromyLevel t Ω n hn hdeck σ *
        kummerCoverFiberEquivRootsOfUnity t Ω n hn ht y :=
  Subtype.ext (Units.ext (by simp [kummerCoverFiberEquiv_smul t Ω n hn hdeck]))

/-- When the geometric point sends {lean}`t` to $`1`, the level-{lean}`n` Kummer character evaluates
an automorphism at the canonical point $`1` of the fibre $`\mu_n(\Omega)`. -/
theorem kummerMonodromyLevel_apply (n : ℕ) (hn : IsUnit (n : R)) (ht : algebraMap R Ω t = 1)
    (hdeck : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n))
    (σ : Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω))))) :
    kummerMonodromyLevel t Ω n hn hdeck σ =
      kummerCoverFiberEquivRootsOfUnity t Ω n hn ht
        (σ • (kummerCoverFiberEquivRootsOfUnity t Ω n hn ht).symm 1) := by
  rw [kummerCoverFiberEquivRootsOfUnity_smul t Ω n hn ht hdeck, Equiv.apply_symm_apply, mul_one]

/-- *Continuity of the Kummer character.* The Kummer character is locally constant on the profinite
group $`\pi_1(\operatorname{Spec} R, x)`: it only depends on the action on one point of the
geometric fibre of the Kummer cover, which is locally constant. -/
theorem isLocallyConstant_kummerMonodromyLevel (n : ℕ) (hn : IsUnit (n : R))
    (hdeck : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n)) :
    IsLocallyConstant (kummerMonodromyLevel t Ω n hn hdeck) := by
  obtain ⟨y⟩ := nonempty_fiber_kummerCover t (Ω := Ω) hn
  have hy : IsLocallyConstant fun σ : Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))) ↦
      σ • y :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_id.smul continuous_const)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
  filter_upwards [hy.eventually_eq σ] with τ hτ
  rw [kummerMonodromyLevel_eq_iff t Ω y, hτ, kummerCoverFiberEquiv_smul]

/-- *Compatibility with the power maps.* For $`n \mid m`, the level-{lean}`m` Kummer character
raised to the power $`m / n` is the level-{lean}`n` Kummer character: the map from the Kummer cover
of degree {lean}`m` to that of degree {lean}`n` raises roots of {lean}`t` to the power $`m / n`. -/
theorem kummerMonodromyLevel_pow_div {n m : ℕ} (hn : IsUnit (n : R)) (hm : IsUnit (m : R))
    (hdeck_n : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n))
    (hdeck_m : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) m))
    (h : n ∣ m) (σ : Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω))))) :
    (kummerMonodromyLevel t Ω m hm hdeck_m σ : Ωˣ) ^ (m / n) =
      kummerMonodromyLevel t Ω n hn hdeck_n σ := by
  obtain ⟨y⟩ := nonempty_fiber_kummerCover t (Ω := Ω) hm
  rw [← coe_rootsOfUnityPowOfDvd_apply h]
  refine congrArg Subtype.val ((kummerMonodromyLevel_eq_iff t Ω
    ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).map
      (kummerCoverMap t hn hm h) y)).mpr ?_).symm
  rw [mulAction_naturality]
  simp only [kummerCoverFiberEquiv_map_kummerCoverMap, kummerCoverFiberEquiv_smul t Ω m hm hdeck_m,
    coe_rootsOfUnityPowOfDvd_apply, mul_pow, Units.val_pow_eq_pow_val]

/-- *Surjectivity of the Kummer character.* Under the hypotheses defining the Kummer character
({lean}`n` invertible in {lean}`R` and every {lean}`n`-th root of unity of {lean}`Ω` coming from
{lean}`R`), if moreover the Kummer cover is connected, the fundamental group acts transitively on
its geometric fibre, so every {lean}`n`-th root of unity of {lean}`Ω` is a value of the Kummer
character. -/
theorem kummerMonodromyLevel_surjective (n : ℕ) (hn : IsUnit (n : R))
    (hdeck : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n))
    [hconn : IsConnected (kummerCover t n hn)] :
    Function.Surjective (kummerMonodromyLevel t Ω n hn hdeck) := by
  -- `Spec R` is connected, as the image of the connected Kummer cover under a surjective map.
  have := (isConnected_iff_connectedSpace _).mp hconn
  have : ConnectedSpace (Spec R) := (kummerCover t n hn).obj.hom.surjective.connectedSpace
    (kummerCover t n hn).obj.hom.continuous
  intro ζ
  obtain ⟨y⟩ := nonempty_fiber_kummerCover t (Ω := Ω) hn
  set e := kummerCoverFiberEquiv t Ω n hn
  have hζ : (((ζ : Ωˣ) : Ω) * e y) ^ n = algebraMap R Ω t := by
    simpa only [rootsOfUnity.smul_eq_mul] using
      (rootsOfUnity.smul_pow ζ (e y : Ω)).trans (e y).property
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut (fiber (Spec.map
    (CommRingCat.ofHom (algebraMap R Ω))))) y (e.symm ⟨_, hζ⟩)
  exact ⟨σ, (kummerMonodromyLevel_eq_iff t Ω y).mpr (by rw [hσ, e.apply_symm_apply])⟩

/-- *Assembled Kummer monodromy.* Suppose that every nonzero $`m` prime to {lean}`p` is invertible
in {lean}`R` ({lean}`hunit`) and that every $`m`-th root of unity of {lean}`Ω` comes from an $`m`-th
root of unity of {lean}`R` ({lean}`hdeck`), so that the Kummer character of the unit {lean}`t` of
every such order $`m` is defined. These characters are compatible along the power maps, so they
define a continuous homomorphism from $`\pi_1(\operatorname{Spec} R, x)` to the Tate module
$`\lim_{m \ne 0, (m, p) = 1} \mu_m(\Omega)`. -/
noncomputable def kummerMonodromy (p : ℕ)
    (hunit : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p}, IsUnit ((m : ℕ) : R))
    (hdeck : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p},
      Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) m)) :
    Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))) →ₜ* PrimeToPTateModule p Ω where
  toMonoidHom := PrimeToPTateModule.lift
    (fun m ↦ kummerMonodromyLevel t Ω m (hunit m) (hdeck m))
    fun m n σ h ↦ kummerMonodromyLevel_pow_div t Ω (hunit n) (hunit m) (hdeck n) (hdeck m) h σ
  continuous_toFun := PrimeToPTateModule.continuous_iff.mpr fun m ↦ by
    simpa only [MonoidHom.toFun_eq_coe, PrimeToPTateModule.proj_lift] using
      isLocallyConstant_kummerMonodromyLevel t Ω m (hunit m) (hdeck m)

/-- Projecting {name}`kummerMonodromy` to level {lean}`m` recovers {name}`kummerMonodromyLevel`. -/
@[simp]
theorem proj_kummerMonodromy (p : ℕ)
    (hunit : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p}, IsUnit ((m : ℕ) : R))
    (hdeck : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p},
      Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) m))
    (m : {m : ℕ // m ≠ 0 ∧ m.Coprime p})
    (σ : Aut (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω))))) :
    PrimeToPTateModule.proj m (kummerMonodromy t Ω p hunit hdeck σ) =
      kummerMonodromyLevel t Ω m (hunit m) (hdeck m) σ :=
  PrimeToPTateModule.proj_lift _ _ m σ

/-- *Surjectivity of Kummer monodromy.* Under the hypotheses defining {name}`kummerMonodromy` (every
nonzero $`m` prime to {lean}`p` invertible in {lean}`R`, and every $`m`-th root of unity of
{lean}`Ω` coming from {lean}`R`), if moreover the Kummer covers of all these orders are connected,
{name}`kummerMonodromy` maps the profinite group $`\pi_1(\operatorname{Spec} R, x)` onto the
prime-to-{lean}`p` Tate module of {lean}`Ω`. -/
theorem kummerMonodromy_surjective (p : ℕ)
    (hunit : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p}, IsUnit ((m : ℕ) : R))
    (hdeck : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p},
      Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) m))
    (hconn : ∀ m : {m : ℕ // m ≠ 0 ∧ m.Coprime p}, IsConnected (kummerCover t m (hunit m))) :
    Function.Surjective (kummerMonodromy t Ω p hunit hdeck) :=
  PrimeToPTateModule.surjective_of_forall_surjective_proj
    (kummerMonodromy t Ω p hunit hdeck).continuous fun m ↦ by
      have := hconn m
      simpa only [proj_kummerMonodromy] using
        kummerMonodromyLevel_surjective t Ω m (hunit m) (hdeck m)

end KummerMonodromy

end TauCeti.FiniteEtaleScheme
