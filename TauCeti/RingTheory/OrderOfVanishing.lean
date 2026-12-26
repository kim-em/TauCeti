/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance and vanishing of the order of vanishing

For a Noetherian domain $`R` of Krull dimension at most one with fraction field $`K`, Mathlib's
{name}`Ring.ordFrac`, a homomorphism $`K \to \mathbb{Z}^{m0}`, extends the order of vanishing
$`\operatorname{ord}_R(x) = \operatorname{length}(R / (x))` to the fraction field. This file records
that the order of vanishing is transported by ring isomorphisms, that it turns finite products of
non-zero-divisors into sums, and that the order of a nonzero element of $`R` is trivial exactly when
that element is a unit: $`R / (x)` is the zero ring exactly when $`(x)` is the unit ideal. Mathlib
has the forward direction, {name}`Ring.ordFrac_of_isUnit`; the converse is what reads "$`f` has
order zero at a codimension-one point" as "$`f` is a unit at that point".

## Main results

* {forward}`TauCeti.Ring.ord_ringEquiv`, {forward}`TauCeti.Ring.ordMonoidWithZeroHom_ringEquiv` and
  {forward}`TauCeti.Ring.ordFrac_map_of_ringEquiv`: the order of vanishing is invariant under ring
  isomorphisms, also as a homomorphism to $`\mathbb{Z}^{m0}` and on fraction fields;
* {forward}`TauCeti.Ring.ord_algebraMap_isLocalization`: the order of the image of an element is the
  same in any two localizations at the same submonoid;
* {forward}`TauCeti.Ring.ord_eq_zero_iff`: $`\operatorname{ord}_R(x) = 0` exactly when $`x` is a
  unit;
* {forward}`TauCeti.Ring.ord_prod`: the order of a finite product of non-zero-divisors is the sum of
  the orders;
* {forward}`TauCeti.Ring.isUnit_iff_ordFrac_one`: $`x` is a unit exactly when
  $`\operatorname{ordFrac}_R(x) = 1`; this extends Mathlib's
  {name}`Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing` to Noetherian domains of dimension
  at most one.
-/

public section

namespace TauCeti

namespace Ring

open scoped nonZeroDivisors

section RingEquiv

section Ring

variable {R R' : Type*} [Ring R] [Ring R']

/-- The order of vanishing is invariant under ring isomorphisms: {lean}`σ : R ≃+* R'` induces a
{lean}`σ`-semilinear isomorphism $`R / (x) \simeq R' / (\sigma x)`, so both quotients have the same
length. -/
@[simp]
theorem ord_ringEquiv (σ : R ≃+* R') (x : R) : Ring.ord R' (σ x) = Ring.ord R x := by
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.symm (σ : R →+* R') σ.symm
  exact ((Submodule.Quotient.equiv (Ideal.span {x}) (Ideal.span {σ x}) σ.toSemilinearEquiv
    (by simp [← Ideal.submodule_span_eq, Submodule.map_span])).toLinearMap.length_eq_of_bijective
    (LinearEquiv.bijective _)).symm

end Ring

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The order of vanishing, as a homomorphism to $`\mathbb{Z}^{m0}`, is invariant under ring
isomorphisms. -/
@[simp]
theorem ordMonoidWithZeroHom_ringEquiv [Nontrivial R] [Nontrivial R'] (σ : R ≃+* R') (x : R) :
    Ring.ordMonoidWithZeroHom R' (σ x) = Ring.ordMonoidWithZeroHom R x := by
  have hmem : σ x ∈ R'⁰ ↔ x ∈ R⁰ := by
    rw [← MulEquivClass.map_nonZeroDivisors σ, Submonoid.mem_map_iff_mem σ.injective]
  by_cases hx : x ∈ R⁰ <;> simp [Ring.ordMonoidWithZeroHom_eq_ord, hx, hmem]

variable [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [IsDomain R'] [IsNoetherianRing R'] [Ring.KrullDimLE 1 R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- The order of vanishing on fraction fields is invariant under ring isomorphisms: if
{lean}`σ : R ≃+* R'` and {lean}`τ : K →+* K'` are compatible with the inclusions into the fraction
fields, then $`\operatorname{ordFrac}(R', \tau(k)) = \operatorname{ordFrac}(R, k)`. -/
theorem ordFrac_map_of_ringEquiv (σ : R ≃+* R') (τ : K →+* K')
    (h : ∀ a, τ (algebraMap R K a) = algebraMap R' K' (σ a)) (k : K) :
    Ring.ordFrac R' (τ k) = Ring.ordFrac R k := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) k
  simp [h, Ring.ordFrac_eq_ord]

end RingEquiv

/-- The order of vanishing of the image of {lean}`b` does not depend on the chosen localization of
{lean}`B` at {lean}`M`: the canonical isomorphism between two such localizations transports one to
the other. -/
theorem ord_algebraMap_isLocalization {B : Type*} [CommRing B] (M : Submonoid B)
    (S S' : Type*) [CommRing S] [CommRing S'] [Algebra B S] [Algebra B S']
    [IsLocalization M S] [IsLocalization M S'] (b : B) :
    Ring.ord S' (algebraMap B S' b) = Ring.ord S (algebraMap B S b) := by
  rw [← (IsLocalization.algEquiv M S S').commutes]
  exact ord_ringEquiv (IsLocalization.algEquiv M S S').toRingEquiv _

variable {R : Type*} [CommRing R]

/-- The order of vanishing of a ring element is zero exactly when the element is a unit: the
quotient $`R / (x)` is trivial exactly when $`(x)` is the unit ideal. -/
theorem ord_eq_zero_iff (x : R) : Ring.ord R x = 0 ↔ IsUnit x := by
  rw [Ring.ord, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
    Ideal.span_singleton_eq_top]

/-- The order of vanishing of a finite product of non-zero-divisors is the sum of their orders. -/
theorem ord_prod {ι : Type*} {s : Finset ι} {d : ι → R} (hd : ∀ i ∈ s, d i ∈ R⁰) :
    Ring.ord R (∏ i ∈ s, d i) = ∑ i ∈ s, Ring.ord R (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Ring.ord_mul' R (hd a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)]

variable [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- In a Noetherian domain of dimension at most one, an element is a unit exactly when its order
of vanishing in the fraction field is trivial. This extends Mathlib's
{name}`Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing` from discrete valuation rings to
Noetherian domains of dimension at most one, such as the local rings at the codimension-one points
of a locally Noetherian integral scheme. -/
theorem isUnit_iff_ordFrac_one {x : R} : IsUnit x ↔ Ring.ordFrac R (algebraMap R K x) = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hnz : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
  rw [Ring.ordFrac_eq_ord R, Ring.ordMonoidWithZeroHom_eq_coe R hnz hn.symm, ← ord_eq_zero_iff,
    ← hn]
  simp [← WithZero.coe_one]

end Ring

/-- The local order of {lean}`b` vanishes outside the maximal ideals containing {lean}`b`. -/
theorem support_ord_subset {B : Type*} [CommRing B] (b : B) :
    Function.support (fun m : MaximalSpectrum B ↦
      Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B _ b)) ⊆
      {m | b ∈ m.asIdeal} := by
  intro m hm
  by_contra hbm
  exact hm (Ring.ord_of_isUnit ((IsLocalization.AtPrime.isUnit_to_map_iff _ _ b).2 hbm))

section LocalLengthDecomposition

variable {A B : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]

/-- *The length of $`B / bB` as a sum of local orders* (Fulton, _Intersection Theory_, Appendix
A.3). Let {lean}`A` be a local Noetherian domain of dimension at most one and {lean}`B` a domain
finite over {lean}`A`. For $`b \ne 0`,
$`\operatorname{length}_A(B / bB) = \sum_m \operatorname{ord}_{B_m}(b) [\kappa(B_m) : \kappa(A)]`,
the sum over the maximal ideals $`m` of {lean}`B` (only those containing {lean}`b` contribute), with
the residue degree $`[\kappa(B_m) : \kappa(A)]` read as the {lean}`A`-length of $`\kappa(B_m)`. -/
theorem length_quotient_span_singleton_eq_finsum_ord [IsLocalRing A] {b : B} (hb : b ≠ 0) :
    Module.length A (B ⧸ Ideal.span {b}) =
      ∑ᶠ m : MaximalSpectrum B, Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B _ b) *
        Module.length A (IsLocalRing.ResidueField (Localization.AtPrime m.asIdeal)) := by
  have := isArtinianRing_quotient_span_singleton A hb
  rw [(Ideal.span {b}).length_quotient_eq_finsum_length_localization]
  refine finsum_congr fun m ↦ ?_
  rw [Ideal.map_span, Set.image_singleton, Ring.ord]

end LocalLengthDecomposition

section Localization

variable {B L : Type*} [CommRing B] [Field L] [Algebra B L] [IsFractionRing B L]
  (R : MaximalSpectrum B → Type*) [∀ m, CommRing (R m)] [∀ m, IsDomain (R m)]
  [∀ m, IsNoetherianRing (R m)] [∀ m, Ring.KrullDimLE 1 (R m)] [∀ m, Algebra B (R m)]
  [∀ m, IsLocalization.AtPrime (R m) m.asIdeal] [∀ m, Algebra (R m) L]
  [∀ m, IsScalarTower B (R m) L] [∀ m, IsFractionRing (R m) L]

/-- For nonzero $`b : B`, its order in a localization {lean}`R m` of {lean}`B` at a maximal ideal
{lean}`m`, computed on the fraction field {lean}`L`, is its order in $`B_m`. Here {lean}`R m` is a
Noetherian domain of Krull dimension at most one. -/
theorem ordFrac_algebraMap_eq_ofAdd_ord (m : MaximalSpectrum B) {b : B} (hb : b ≠ 0) :
    Ring.ordFrac (R m) (algebraMap B L b) = Multiplicative.ofAdd
      ((Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B _ b)).toNat : ℤ) := by
  have hy : algebraMap B (R m) b ≠ 0 := fun h ↦ hb <| IsFractionRing.injective B L <| by
    rw [IsScalarTower.algebraMap_apply B (R m) L, h, map_zero, map_zero]
  have hy' := mem_nonZeroDivisors_of_ne_zero hy
  have he : Ring.ord (R m) (algebraMap B (R m) b) =
      Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B _ b) :=
    Ring.ord_algebraMap_isLocalization m.asIdeal.primeCompl _ _ b
  have hn : Ring.ord (R m) (algebraMap B (R m) b) =
      ((Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B _ b)).toNat : ℕ∞) := by
    rw [← he, ENat.natCast_toNat (Ring.ord_ne_top hy')]
  rw [IsScalarTower.algebraMap_apply B (R m) L, Ring.ordFrac_eq_ord (R m),
    Ring.ordMonoidWithZeroHom_eq_coe (R m) hy' hn]

omit [IsFractionRing B L] in
/-- The order of $`b \in B` is trivial at every maximal ideal of {lean}`B` not containing {lean}`b`.
-/
theorem mulSupport_ordFrac_pow_subset (b : B) (d : MaximalSpectrum B → ℕ) :
    Function.mulSupport (fun m ↦ Ring.ordFrac (R m) (algebraMap B L b) ^ d m) ⊆
      {m | b ∈ m.asIdeal} := by
  intro m hm
  by_contra hbm
  refine hm ?_
  dsimp only
  rw [IsScalarTower.algebraMap_apply B (R m) L, Ring.ordFrac_of_isUnit (K := L)
    ((IsLocalization.AtPrime.isUnit_to_map_iff (R m) m.asIdeal b).2 hbm), one_pow]

end Localization

end TauCeti
