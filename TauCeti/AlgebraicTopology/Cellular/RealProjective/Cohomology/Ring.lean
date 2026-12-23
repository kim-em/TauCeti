/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Pow
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Inclusion
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Orientation
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Dimension.FinrankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The mod $`2` cohomology ring of real projective space

Let $`a` be a class spanning $`H^1(\mathrm{RP}^N; \mathbb{F}_2)`: for $`N \ge 1` this group is
$`\mathbb{F}_2` and $`a` is its nonzero class
({forward}`TauCeti.RealProjectiveSpace.span_singleton_eq_top_iff`), while for $`N = 0` it vanishes
and $`a = 0`. This file proves that the powers $`a^d` are nonzero for every $`d \le N`
({forward}`TauCeti.RealProjectiveSpace.of_one_pow_ne_zero`), so that they span the one-dimensional
groups $`H^d(\mathrm{RP}^N; \mathbb{F}_2)`, while $`a^d = 0` for $`d > N` because the cohomology of
$`\mathrm{RP}^N` vanishes above its dimension. Equivalently, the cohomology ring is a truncated
polynomial ring (Hatcher, Theorem 3.12):

$`H^*(\mathrm{RP}^N; \mathbb{F}_2) \cong \mathbb{F}_2[a] / (a^{N + 1})`

({forward}`TauCeti.RealProjectiveSpace.singularCohomologyAlgEquiv`). The ring is the direct sum
$`\bigoplus_d H^d(\mathrm{RP}^N; \mathbb{F}_2)` with the cup product
({name}`TopCat.singularCohomologyGRing`), and the cohomology is that of singular chains with
coefficients in $`\mathbb{F}_2` ({forward}`TauCeti.RealProjectiveSpace.ModTwoCohomology`).

## The argument

The additive structure is known: $`H^d(\mathrm{RP}^N; \mathbb{F}_2)` is one-dimensional for
$`d \le N` and vanishes above
({name}`TauCeti.RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero`), and for $`N \ge 2`
the square $`a \smile a` is nonzero
({name}`TauCeti.RealProjectiveSpace.singularCup_self_eq_zero_iff`). Three inputs determine the
products.

* *Restriction.* The inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` is injective on $`H^m` for
  $`m \le n` ({name}`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_inclusion`). In degree
  one it carries the nonzero class to the nonzero class, so a nonzero power of the class of
  $`\mathrm{RP}^n` makes the same power of the class of $`\mathrm{RP}^{n+1}` nonzero, and conversely
  in degrees at most $`n`.
* *Poincaré duality for odd $`N`.* For odd $`N` the manifold $`\mathrm{RP}^N` is orientable
  ({name}`TauCeti.RealProjectiveSpace.nonempty_homologicalOrientation_projectivization_iff`), so the
  cup pairing
  $`H^p(\mathrm{RP}^N; \mathbb{F}_2) \times H^q(\mathrm{RP}^N; \mathbb{F}_2) \to \mathbb{F}_2`
  against its fundamental class is nondegenerate for $`p + q = N`
  ({name}`TauCeti.HomologicalOrientation.nondegenerate_singularCupPairing_fundamentalClassOver`): a
  nonzero class of degree $`N - 2` has a nonzero cup product with some class of degree two, which is
  a multiple of $`a^2`.
* *Induction over odd $`N`.* If $`a^{N - 2} \ne 0` on $`\mathrm{RP}^{N-2}`, restriction gives
  $`a^{N - 2} \ne 0` on $`\mathrm{RP}^N`, and duality gives $`a^{N - 2} \smile a^2 = a^N \ne 0`. For
  even $`N`, the top power $`a^N` is nonzero on $`\mathrm{RP}^{N+1}`, and restriction to
  $`\mathrm{RP}^N` is injective in degree $`N`.

Duality is used only for odd $`N`, where the integral orientation provides the fundamental class.
For even $`N` the manifold $`\mathrm{RP}^N` is not orientable and its top power is detected from
$`\mathrm{RP}^{N+1}`. For $`N = 0` the only power is $`a^0 = 1`, which is nonzero because pulling
back along a constant map $`\mathrm{RP}^1 \to \mathrm{RP}^0` is a ring map to the nonzero cohomology
ring of $`\mathrm{RP}^1`.

## Main results

* {forward}`TauCeti.RealProjectiveSpace.ModTwoCohomology.eq_zero_of_lt`:
  $`H^d(\mathrm{RP}^N; \mathbb{F}_2) = 0` for $`N < d`.
* {forward}`TauCeti.RealProjectiveSpace.span_singleton_eq_top_iff`: for $`N \ge 1`, $`a` spans
  $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` exactly when $`a \ne 0`.
* {forward}`TauCeti.RealProjectiveSpace.of_one_pow_ne_zero`: $`a^d \ne 0` for $`d \le N`.
* {forward}`TauCeti.RealProjectiveSpace.of_one_pow_eq_zero_iff`: $`a^d = 0` exactly when $`N < d`.
* {forward}`TauCeti.RealProjectiveSpace.span_singularCohomologyPow_eq_top`: the cup power $`a^d`
  ({name}`TopCat.singularCohomologyPow`) spans $`H^d(\mathrm{RP}^N; \mathbb{F}_2)` for $`d \le N`.
* {forward}`TauCeti.RealProjectiveSpace.singularCohomologyAlgEquiv`:
  $`\mathbb{F}_2[X] / (X^{N + 1}) \simeq H^*(\mathrm{RP}^N; \mathbb{F}_2)` as
  $`\mathbb{F}_2`-algebras, sending $`X` to $`a`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.12, and Section 3.3, Proposition 3.38 (the nondegeneracy of the cup
  pairing of a closed manifold over a field).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Polynomial Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti.RealProjectiveSpace

variable {N : ℕ}

/-- The cohomology $`H^d(\mathrm{RP}^N; \mathbb{F}_2)` of $`\mathrm{RP}^N` with coefficients in
$`\mathbb{F}_2`, as a type: the graded piece of degree {lean}`d` of the mod $`2` cohomology ring
$`\bigoplus_d H^d(\mathrm{RP}^N; \mathbb{F}_2)` ({name}`TopCat.singularCohomologyGRing`). -/
abbrev ModTwoCohomology (N d : ℕ) : Type :=
  (TopCat.of (RealProjectiveSpace N)).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) d

/-! ### Preliminaries -/

/-- The cohomology $`H^d(\mathrm{RP}^N; \mathbb{F}_2)` vanishes above the dimension {lean}`N`. The
unit {kw (of := CategoryTheory.MonoidalCategory.«term𝟙__»)}`𝟙_` of {lean}`ModuleCat (ZMod 2)`
is by definition {lean}`ModuleCat.of (ZMod 2) (ZMod 2)`, the coefficient ring of
{name}`TauCeti.RealProjectiveSpace.subsingleton_singularCohomology_of_lt`. -/
theorem ModTwoCohomology.eq_zero_of_lt {d : ℕ} (hd : N < d) (x : ModTwoCohomology N d) :
    x = 0 :=
  (subsingleton_singularCohomology_of_lt (k := ZMod 2) (.inl (by decide)) _ hd).elim x 0

/-- The cohomology of $`\mathrm{RP}^N` with coefficients in $`\mathbb{F}_2` is one-dimensional in
every degree $`d \le N`. -/
theorem finrank_modTwoCohomology {d : ℕ} (hd : d ≤ N) :
    finrank (ZMod 2) (ModTwoCohomology N d) = 1 := by
  have := finrank_singularCohomology_of_two_eq_zero (N := N) (k := ZMod 2) (by decide) d
  rwa [ite_eq_left_iff.2 (fun h ↦ absurd hd h)] at this

/-- For $`N \ge 1`, the group $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` has a nonzero class. -/
private theorem exists_ne_zero (hN : 1 ≤ N) :
    ∃ a : ModTwoCohomology N 1, a ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := ZMod 2)
    ((finrank_modTwoCohomology (N := N) hN).symm ▸ Nat.one_pos)
  exact exists_ne 0

/-- For $`N \ge 1`, a class $`a \in H^1(\mathrm{RP}^N; \mathbb{F}_2)` spans this one-dimensional
group exactly when it is nonzero. -/
theorem span_singleton_eq_top_iff (hN : 1 ≤ N) {a : ModTwoCohomology N 1} :
    Submodule.span (ZMod 2) {a} = ⊤ ↔ a ≠ 0 :=
  span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_modTwoCohomology hN) a

/-! ### Restriction along $`\mathrm{RP}^n \subseteq \mathrm{RP}^{n+1}` -/

/-- Restricting along the inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` carries the {lean}`d`-th
power of a degree-one class to the {lean}`d`-th power of its restriction. -/
private theorem singularCohomologyAlgHom_inclusion_of_one_pow (n : ℕ)
    (a : ModTwoCohomology (n + 1) 1) (d : ℕ) :
    TopCat.singularCohomologyAlgHom (TopCat.ofHom (inclusion n))
        (DirectSum.of (ModTwoCohomology (n + 1)) 1 a ^ d) =
      DirectSum.of (ModTwoCohomology n) 1
        (TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) 1 a) ^ d := by
  rw [map_pow, TopCat.singularCohomologyAlgHom_of]

/-- Restriction along the inclusion $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` is injective on
$`H^m(-; \mathbb{F}_2)` for $`m \le n`. -/
private theorem injective_singularCohomologyMap_inclusion (n : ℕ) {m : ℕ} (hm : m ≤ n) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.ofHom (inclusion n)) m) :=
  (ModuleCat.mono_iff_injective _).1
    (mono_singularCohomologyMap_inclusion n (ZMod 2) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) hm)

/-- Restriction along $`\mathrm{RP}^n \to \mathrm{RP}^{n+1}` keeps a nonzero class of degree
$`m \le n` nonzero. -/
private theorem singularCohomologyMap_inclusion_ne_zero {n m : ℕ} (hm : m ≤ n)
    {a : ModTwoCohomology (n + 1) m} (ha : a ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) m a ≠ 0 :=
  fun h ↦ ha (injective_singularCohomologyMap_inclusion n hm (h.trans (map_zero _).symm))

/-- A nonzero power of the restriction of a class to $`\mathrm{RP}^n` is the restriction of a
nonzero power. -/
private theorem of_one_pow_ne_zero_of_inclusion (n : ℕ)
    {a : ModTwoCohomology (n + 1) 1} {d : ℕ}
    (h : DirectSum.of (ModTwoCohomology n) 1
      (TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) 1 a) ^ d ≠ 0) :
    DirectSum.of (ModTwoCohomology (n + 1)) 1 a ^ d ≠ 0 := fun ha ↦ h <| by
  rw [← singularCohomologyAlgHom_inclusion_of_one_pow, ha, map_zero]

/-- Conversely, in degrees $`d \le n` a nonzero power on $`\mathrm{RP}^{n+1}` restricts to a nonzero
power on $`\mathrm{RP}^n`, since restriction is injective in these degrees. -/
private theorem of_one_pow_inclusion_ne_zero (n : ℕ)
    {a : ModTwoCohomology (n + 1) 1} {d : ℕ}
    (hd : d ≤ n) (h : DirectSum.of (ModTwoCohomology (n + 1)) 1 a ^ d ≠ 0) :
    DirectSum.of (ModTwoCohomology n) 1
      (TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) 1 a) ^ d ≠ 0 := by
  rw [← singularCohomologyAlgHom_inclusion_of_one_pow, of_one_pow_eq_of_apply,
    TopCat.singularCohomologyAlgHom_of]
  rw [of_one_pow_eq_of_apply] at h
  refine fun h' ↦ h ?_
  rw [injective_singularCohomologyMap_inclusion n hd
    ((DirectSum.of_injective d).eq_iff.1 (h'.trans (map_zero _).symm) |>.trans (map_zero _).symm),
    map_zero]

/-! ### Poincaré duality on $`\mathrm{RP}^N` for odd $`N` -/

/-- *The cup pairing of $`\mathrm{RP}^N` is nondegenerate for odd {lean}`N`*: a nonzero class
$`y \in H^p(\mathrm{RP}^N; \mathbb{F}_2)` has a nonzero cup product with some class of degree
$`q = N - p`. The integral orientation of $`\mathbb{RP}^N` = {lean}`ℙ ℝ (Fin (N + 1) → ℝ)` gives a
fundamental class over $`\mathbb{F}_2`, against which the cup pairing is nondegenerate, and the
homeomorphism of $`\mathrm{RP}^N` with $`\mathbb{RP}^N` transports it. -/
private theorem exists_singularCup_ne_zero_of_odd (hN : Odd N) {p q : ℕ} (h : p + q = N)
    {y : ModTwoCohomology N p} (hy : y ≠ 0) :
    ∃ z : ModTwoCohomology N q,
      (TopCat.of (RealProjectiveSpace N)).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom p q N h y z ≠
        0 := by
  obtain ⟨o⟩ := nonempty_homologicalOrientation_projectivization_iff.2 (Or.inr hN)
  have := (homeomorphProjectivization N).compactSpace
  -- Pullback along the homeomorphism `e : RPᴺ ≃ ℝℙᴺ` is an isomorphism `φ m` in every degree.
  let e := (homeomorphProjectivization N).toHomotopyEquiv
  let φ (m : ℕ) := e.singularCohomologyIso (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) m
  have hy' : (φ p).inv y ≠ 0 := fun h0 ↦ hy (by rw [← Iso.inv_hom_id_apply (φ p) y, h0, map_zero])
  obtain ⟨z', hz'⟩ : ∃ z', (TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ))).singularCupPairing (ZMod 2) h
      (o.fundamentalClassOver (Module.finrank_fin_fun ℝ) (ZMod 2)) ((φ p).inv y) z' ≠ 0 := by
    by_contra! H
    exact hy' ((o.nondegenerate_singularCupPairing_fundamentalClassOver
      (Module.finrank_fin_fun ℝ) h).1 _ H)
  refine ⟨(φ q).hom z', fun hc ↦ hz' ?_⟩
  have hc' : (φ N).hom ((TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ))).singularCup (ZMod 2) (λ_ _).inv
      (λ_ _).hom p q N h ((φ p).inv y) z') = 0 := by
    rw [← Iso.inv_hom_id_apply (φ p) y] at hc
    simp only [φ, ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom] at hc ⊢
    rwa [← TopCat.singularCup_naturality]
  rw [TopCat.singularCupPairing_apply, ← Iso.hom_inv_id_apply (φ N) (TopCat.singularCup _ _ _ _ _ _
    _ _ ((φ p).inv y) z'), hc', map_zero, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-! ### The powers of the degree-one class -/

/-- For odd {lean}`N`, the top power $`a^N` of a nonzero class
$`a \in H^1(\mathrm{RP}^N; \mathbb{F}_2)` is nonzero. -/
private theorem of_one_pow_self_ne_zero_of_odd :
    ∀ {N : ℕ}, Odd N → ∀ {a : ModTwoCohomology N 1}, a ≠ 0 →
      DirectSum.of (ModTwoCohomology N) 1 a ^ N ≠ 0
  | 0, hN, _, _ => absurd hN (by decide)
  | 1, _, a, ha => by
    rw [pow_one]
    exact fun h ↦ ha ((DirectSum.of_injective 1).eq_iff.1 (h.trans (map_zero _).symm))
  | M + 2, hN, a, ha => by
    have hM : Odd M := by simpa [Nat.odd_add] using hN
    -- Restrict `a` along `RPᴹ → RPᴹ⁺¹ → RPᴹ⁺²`; both restrictions are nonzero in degree one.
    have ha₀ := singularCohomologyMap_inclusion_ne_zero hM.pos
      (singularCohomologyMap_inclusion_ne_zero (n := M + 1) (by omega) ha)
    -- By induction `aᴹ ≠ 0` on `RPᴹ`, hence on `RPᴹ⁺²`.
    have hpow : DirectSum.of (ModTwoCohomology (M + 2)) 1 a ^ M ≠ 0 :=
      of_one_pow_ne_zero_of_inclusion (M + 1) (of_one_pow_ne_zero_of_inclusion M
        (of_one_pow_self_ne_zero_of_odd hM ha₀))
    -- Duality pairs the nonzero class `aᴹ` with a class of degree two, a multiple of `a²`.
    obtain ⟨z, hz⟩ := exists_singularCup_ne_zero_of_odd hN rfl
      (y := TopCat.singularCohomologyPow a M (mul_one M)) (fun h0 ↦
        hpow (by rw [← TopCat.of_singularCohomologyPow a M (mul_one M), h0, map_zero]))
    have hsq : (TopCat.of (RealProjectiveSpace (M + 2))).singularCup (ZMod 2) (λ_ _).inv
        (λ_ _).hom 1 1 2 rfl a a ≠ 0 :=
      fun h0 ↦ ha ((singularCup_self_eq_zero_iff (by omega)).1 h0)
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ZMod 2) _ hsq).1
      (finrank_modTwoCohomology (N := M + 2) (by omega)) z
    have hx2 : DirectSum.of (ModTwoCohomology (M + 2)) 2
        ((TopCat.of (RealProjectiveSpace (M + 2))).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom
          1 1 2 rfl a a) = DirectSum.of (ModTwoCohomology (M + 2)) 1 a ^ 2 :=
      (TopCat.of_mul_of_singularCohomology _ a a).symm.trans (pow_two _).symm
    -- So `aᴹ ⌣ (c • a²) = c • a^(M + 2)` is nonzero.
    have hprod : DirectSum.of (ModTwoCohomology (M + 2)) (M + 2)
        ((TopCat.of (RealProjectiveSpace (M + 2))).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom
          M 2 (M + 2) rfl (TopCat.singularCohomologyPow a M (mul_one M))
          (c • (TopCat.of (RealProjectiveSpace (M + 2))).singularCup (ZMod 2) (λ_ _).inv
            (λ_ _).hom 1 1 2 rfl a a)) =
        c • DirectSum.of (ModTwoCohomology (M + 2)) 1 a ^ (M + 2) := by
      rw [← TopCat.of_mul_of_singularCohomology, TopCat.of_singularCohomologyPow, DirectSum.of_smul,
        hx2, mul_smul_comm, ← pow_add]
    intro h0
    rw [h0, smul_zero] at hprod
    exact hz ((DirectSum.of_injective (M + 2)).eq_iff.1 (hprod.trans (map_zero _).symm))

/-- *The powers of the generator of $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` are nonzero up to the
dimension.* For a class {lean}`a` spanning $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` (for $`N \ge 1`, the
nonzero class: {name}`TauCeti.RealProjectiveSpace.span_singleton_eq_top_iff`) and every $`d \le N`,
the power $`a^d` in the mod $`2` cohomology ring of $`\mathrm{RP}^N` is nonzero. -/
theorem of_one_pow_ne_zero
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) {d : ℕ} (hd : d ≤ N) :
    DirectSum.of (ModTwoCohomology N) 1 a ^ d ≠ 0 := by
  rcases N with _ | N
  · -- On `RP⁰` only `d = 0` occurs. A ring map from the cohomology ring of `RP⁰` to the nontrivial
    -- one of `RP¹`, pulling back along a constant map, shows `1 ≠ 0`.
    obtain rfl : d = 0 := by omega
    obtain ⟨b, hb⟩ := exists_ne_zero (N := 1) le_rfl
    rw [pow_zero]
    intro h1
    have h1' := congrArg (TopCat.singularCohomologyAlgHom
      (TopCat.ofHom (ContinuousMap.const (RealProjectiveSpace 1) default))) h1
    rw [map_one, map_zero] at h1'
    apply of_one_pow_self_ne_zero_of_odd odd_one hb
    rw [← one_mul (_ ^ 1), h1', zero_mul]
  have ha' : a ≠ 0 := (span_singleton_eq_top_iff (by omega)).1 ha
  -- It suffices to show that the top power `aᴺ` is nonzero.
  suffices h : DirectSum.of (ModTwoCohomology (N + 1)) 1 a ^ (N + 1) ≠ 0 by
    have hsplit : DirectSum.of (ModTwoCohomology (N + 1)) 1 a ^ (N + 1) =
        DirectSum.of (ModTwoCohomology (N + 1)) 1 a ^ d *
          DirectSum.of (ModTwoCohomology (N + 1)) 1 a ^ (N + 1 - d) :=
      by rw [← pow_add, Nat.add_sub_cancel' hd]
    rw [hsplit] at h
    exact left_ne_zero_of_mul h
  rcases Nat.even_or_odd (N + 1) with hN | hN
  · -- `aᴺ⁺¹` is nonzero on `RPᴺ⁺²`, and restriction to `RPᴺ⁺¹` is injective in degree `N + 1`.
    obtain ⟨b, hb⟩ := exists_ne_zero (N := N + 1 + 1) (by omega)
    have htop := of_one_pow_self_ne_zero_of_odd (N := N + 1 + 1) hN.add_one hb
    rw [pow_succ] at htop
    have hb' := of_one_pow_inclusion_ne_zero (N + 1) le_rfl (left_ne_zero_of_mul htop)
    -- The restriction of `b` is a multiple `c • a` of the spanning class `a`.
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (ha ▸ Submodule.mem_top :
      TopCat.singularCohomologyMap (TopCat.ofHom (inclusion (N + 1))) 1 b ∈
        Submodule.span (ZMod 2) {a})
    rw [← hc, DirectSum.of_smul, smul_pow] at hb'
    exact fun h0 ↦ hb' (by rw [h0, smul_zero])
  · exact of_one_pow_self_ne_zero_of_odd hN ha'

/-- The powers of any class of $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` vanish above the dimension
{lean}`N`, since the cohomology of $`\mathrm{RP}^N` does. -/
theorem of_one_pow_eq_zero
    (a : ModTwoCohomology N 1) {d : ℕ} (hd : N < d) :
    DirectSum.of (ModTwoCohomology N) 1 a ^ d = 0 := by
  rw [of_one_pow_eq_of_apply, ModTwoCohomology.eq_zero_of_lt hd ((DirectSum.of _ 1 a ^ d) d),
    map_zero]

/-- For a class {lean}`a` spanning $`H^1(\mathrm{RP}^N; \mathbb{F}_2)`, the power $`a^d` vanishes
exactly when $`d > N`.
-/
theorem of_one_pow_eq_zero_iff
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) {d : ℕ} :
    DirectSum.of (ModTwoCohomology N) 1 a ^ d = 0 ↔ N < d :=
  ⟨fun h ↦ not_le.1 fun hd ↦ of_one_pow_ne_zero ha hd h, of_one_pow_eq_zero a⟩

/-- On $`\mathrm{RP}^N`, the cup powers $`a^d` of a class {lean}`a` spanning
$`H^1(\mathrm{RP}^N; \mathbb{F}_2)` are nonzero for $`d \le N`. -/
theorem singularCohomologyPow_ne_zero {a : ModTwoCohomology N 1}
    (ha : Submodule.span (ZMod 2) {a} = ⊤) {d : ℕ} (hd : d ≤ N) :
    TopCat.singularCohomologyPow a d (mul_one d) ≠ 0 := fun h ↦
  of_one_pow_ne_zero ha hd (by rw [← TopCat.of_singularCohomologyPow a d (mul_one d), h, map_zero])

/-- On $`\mathrm{RP}^N`, the cup power $`a^d` of a class {lean}`a` spanning
$`H^1(\mathrm{RP}^N; \mathbb{F}_2)` spans $`H^d(\mathrm{RP}^N; \mathbb{F}_2)` for $`d \le N`. -/
theorem span_singularCohomologyPow_eq_top {a : ModTwoCohomology N 1}
    (ha : Submodule.span (ZMod 2) {a} = ⊤) {d : ℕ} (hd : d ≤ N) :
    Submodule.span (ZMod 2) {TopCat.singularCohomologyPow a d (mul_one d)} = ⊤ :=
  (span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_modTwoCohomology hd) _).2
    (singularCohomologyPow_ne_zero ha hd)

/-! ### The cohomology ring -/

/-- The polynomials in a class {lean}`a` spanning $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` exhaust the
cohomology ring: every class of degree $`d \le N` is a multiple of $`a^d`, and there are no classes
above degree {lean}`N`.
-/
theorem surjective_aeval_of_one
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    Function.Surjective (aeval (R := ZMod 2) (DirectSum.of (ModTwoCohomology N) 1 a)) := by
  refine DirectSum.surjective_aeval_of_one fun d ↦ ?_
  by_cases hd : d ≤ N
  · exact (span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_modTwoCohomology hd)
      _).2 (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha hd))
  · exact eq_top_iff.2 fun x _ ↦
      ModTwoCohomology.eq_zero_of_lt (not_le.1 hd) x ▸ Submodule.zero_mem _

/-- The relations among the powers of a class {lean}`a` spanning $`H^1(\mathrm{RP}^N; \mathbb{F}_2)`
are the multiples of $`a^{N + 1} = 0`: the kernel of evaluation at {lean}`a` is generated by
$`X^{N + 1}`. -/
theorem ker_aeval_of_one
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    RingHom.ker (aeval (R := ZMod 2) (DirectSum.of (ModTwoCohomology N) 1 a) :
        (ZMod 2)[X] →+* ⨁ d, ModTwoCohomology N d) = Ideal.span {X ^ (N + 1)} :=
  DirectSum.ker_aeval_of_one (of_one_pow_eq_zero a (Nat.lt_succ_self N)) fun _ hd ↦
    smul_left_injective _ (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha hd))

/-- *The mod $`2` cohomology ring of $`\mathrm{RP}^N` is a truncated polynomial ring* (Hatcher,
Theorem 3.12): for a class {lean}`a` spanning $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` (for $`N \ge 1`,
the nonzero class), evaluating polynomials at {lean}`a` is an isomorphism of
$`\mathbb{F}_2`-algebras $`\mathbb{F}_2[X] / (X^{N + 1}) \simeq H^*(\mathrm{RP}^N; \mathbb{F}_2)`.
-/
def singularCohomologyAlgEquiv
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    ((ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ (N + 1)}) ≃ₐ[ZMod 2]
      ⨁ d, ModTwoCohomology N d :=
  DirectSum.truncatedPolynomialAlgEquiv (surjective_aeval_of_one ha)
    (of_one_pow_eq_zero a (Nat.lt_succ_self N)) fun _ hd ↦
      smul_left_injective _ (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha hd))

/-- The isomorphism $`\mathbb{F}_2[X] / (X^{N + 1}) \simeq H^*(\mathrm{RP}^N; \mathbb{F}_2)`
evaluates a polynomial at {lean}`a`. -/
@[simp]
theorem singularCohomologyAlgEquiv_mk
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) (p : (ZMod 2)[X]) :
    singularCohomologyAlgEquiv ha (Ideal.Quotient.mk _ p) =
      aeval (DirectSum.of (ModTwoCohomology N) 1 a) p :=
  DirectSum.truncatedPolynomialAlgEquiv_mk ..

end TauCeti.RealProjectiveSpace
