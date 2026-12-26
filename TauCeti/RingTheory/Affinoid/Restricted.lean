/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.FiniteQuotient
public import TauCeti.RingTheory.Affinoid.Continuity
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty

import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Groebner
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted series over an affinoid algebra

Let $`A` be an affinoid algebra over a complete nonarchimedean field $`K`, carrying a complete
ultrametric algebra norm, and let $`A\langle X_1, \ldots, X_m\rangle` be the Gauss-normed ring of
unit-radius restricted series over $`A`. This file proves that $`A\langle X_1, \ldots, X_m\rangle`
is again affinoid, and that $`K`-algebra maps from it to a completely normed affinoid algebra $`B`
correspond to $`K`-algebra maps $`A \to B` together with power-bounded images of the variables.

For a Tate presentation $`\pi : K\langle Y_1, \ldots, Y_n\rangle \to A`, automatic continuity makes
$`\pi` bounded and the open mapping theorem gives lifts of controlled norm. Applying $`\pi` to
coefficients is then a surjection $`K\langle Y\rangle\langle X\rangle \to A\langle X\rangle`
({name}`TauCeti.MvPowerSeries.restrictedMap_surjective`), and the iteration isomorphism
$`K\langle X, Y\rangle \cong K\langle Y\rangle\langle X\rangle`
({name}`TauCeti.MvPowerSeries.restrictedSumAlgEquiv`) presents $`A\langle X\rangle` as a quotient of
the Tate algebra in $`m + n` variables.

The universal property needs no continuity hypothesis: algebra homomorphisms from the noetherian
Banach algebras $`A` and $`A\langle X\rangle` into a completely normed affinoid algebra are
automatically continuous, so the continuous universal property
{name}`TauCeti.MvPowerSeries.existsUnique_continuous_ringHom_isRestricted_subring` applies. The
images of the variables need only be power-bounded, not of norm at most one.

## Main definitions

* {forward}`TauCeti.IsAffinoidAlgebra.restrictedLift`: the $`K`-algebra map from
  $`A\langle X_1, \ldots, X_m\rangle` to $`B` extending a $`K`-algebra map $`\varphi` from $`A` to
  $`B` and sending $`X_i` to a power-bounded $`b_i`.

## Main results

* {forward}`TauCeti.IsAffinoidAlgebra.isRestricted_subring`: $`A\langle X_1, \ldots, X_m\rangle` is
  affinoid.
* {forward}`TauCeti.IsAffinoidAlgebra.algHom_ext_isRestricted_subring`: $`K`-algebra maps
  $`A\langle X_1, \ldots, X_m\rangle \to B` agreeing on $`A` and on the variables are equal.
* {forward}`TauCeti.IsAffinoidAlgebra.continuous_algHom_quotient`,
  {forward}`TauCeti.IsAffinoidAlgebra.isPowerBounded_map_quotient_X`: $`K`-algebra maps
  $`A\langle X_1, \ldots, X_m\rangle / L \to B` are continuous and send the variables to
  power-bounded elements.
* {forward}`TauCeti.IsAffinoidAlgebra.existsUnique_algHom_isRestricted_subring`: a $`K`-algebra map
  $`\varphi : A \to B` into an affinoid algebra and power-bounded $`b_1, \ldots, b_m \in B` extend
  uniquely to a $`K`-algebra map $`A\langle X_1, \ldots, X_m\rangle \to B` sending $`X_i` to $`b_i`.

## References

* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §§1.4, 6.1.1
  and 6.1.3.
-/

public section

namespace TauCeti.IsAffinoidAlgebra

open _root_.MvPowerSeries TauCeti.MvPowerSeries

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

/-- *Restricted series over an affinoid algebra form an affinoid algebra.* For an affinoid algebra
{lean}`A` with a complete ultrametric algebra norm, the Gauss-normed algebra
$`A\langle X_1, \ldots, X_m\rangle` of unit-radius restricted series is affinoid: a Tate
presentation $`K\langle Y_1, \ldots, Y_n\rangle \to A` induces a presentation
$`K\langle X_1, \ldots, X_m, Y_1, \ldots, Y_n\rangle \to A\langle X_1, \ldots, X_m\rangle`. -/
theorem isRestricted_subring {τ : Type*} [Finite τ] (hA : IsAffinoidAlgebra K A) :
    IsAffinoidAlgebra K (IsRestricted.subring (R := A) (fun _ : τ ↦ 1)) := by
  classical
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  have := isNoetherianRing_isRestricted_subring (K := K) (c := fun _ : Fin n ↦ (1 : ℝ))
  let πL : IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1) →L[K] A :=
    ⟨π.toLinearMap, hA.continuous_algHom π⟩
  obtain ⟨C, -, hC⟩ := πL.exists_preimage_norm_le hπ
  let π' : IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1) →+* A := π
  have hπ' (r : IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) : ‖π' r‖ ≤ ‖πL‖ * ‖r‖ :=
    πL.le_opNorm r
  -- apply `π` to the coefficients of series in `X` over `K⟨Y⟩`
  let Φ := restrictedMap (c := fun _ : τ ↦ 1) π' hπ'
  let e := restrictedSumAlgEquiv (S := K) (R := K) (c := fun _ : τ ↦ (1 : ℝ))
    (d := fun _ : Fin n ↦ 1)
  have hΦ (r : K) : Φ (e (algebraMap K _ r)) = algebraMap K _ r := by
    rw [e.commutes, IsScalarTower.algebraMap_apply K
      (IsRestricted.subring (R := K) fun _ : Fin n ↦ (1 : ℝ)), restrictedMap_algebraMap]
    exact (congrArg _ (π.commutes r)).trans (IsScalarTower.algebraMap_apply K A _ r).symm
  let ψ : IsRestricted.subring (R := K) (Sum.elim (fun _ : τ ↦ (1 : ℝ)) fun _ : Fin n ↦ 1) →ₐ[K]
      IsRestricted.subring (R := A) (fun _ : τ ↦ 1) :=
    { Φ.comp (e : _ →+* _) with commutes' := hΦ }
  have hrad : (Sum.elim (fun _ : τ ↦ (1 : ℝ)) fun _ : Fin n ↦ 1) = fun _ ↦ 1 := by
    funext i
    cases i <;> rfl
  have hT : IsAffinoidAlgebra K
      (IsRestricted.subring (R := K) (Sum.elim (fun _ : τ ↦ (1 : ℝ)) fun _ : Fin n ↦ 1)) :=
    hrad ▸ isAffinoidAlgebra_tate
  exact hT.of_surjective ψ ((restrictedMap_surjective _ _ hC).comp e.surjective)

variable {k : ℕ} (hA : IsAffinoidAlgebra K A) {B : Type*} [NormedCommRing B] [NormedAlgebra K B]
  [IsUltrametricDist B] [CompleteSpace B] (hB : IsAffinoidAlgebra K B)

include hA hB in
/-- *{lean}`K`-algebra maps out of $`A\langle X_1, \ldots, X_k\rangle` are determined on {lean}`A`
and the variables.* Let {lean}`A` and {lean}`B` be affinoid algebras with complete ultrametric
algebra norms. Two {lean}`K`-algebra maps $`A\langle X_1, \ldots, X_k\rangle \to B` that agree on
{lean}`A` and on every $`X_i` are equal. No continuity is assumed: it is automatic
({name}`TauCeti.IsAffinoidAlgebra.continuous_algHom`). -/
theorem algHom_ext_isRestricted_subring
    {ψ₁ ψ₂ : IsRestricted.subring (R := A) (fun _ : Fin k ↦ 1) →ₐ[K] B}
    (hC : ∀ a, ψ₁ (algebraMap A _ a) = ψ₂ (algebraMap A _ a))
    (hX : ∀ i, ψ₁ ⟨X i, isRestricted_X _ i⟩ = ψ₂ ⟨X i, isRestricted_X _ i⟩) : ψ₁ = ψ₂ :=
  have := (hA.isRestricted_subring (τ := Fin k)).isNoetherianRing
  AlgHom.toRingHom_injective <| isRestricted_subring_ringHom_ext_of_continuous
    (hB.continuous_algHom ψ₁) (hB.continuous_algHom ψ₂) hC hX

include hA hB in
/-- *{lean}`K`-algebra maps out of a quotient of $`A\langle X_1, \ldots, X_k\rangle` are
continuous.* Let {lean}`A` and {lean}`B` be affinoid algebras with complete ultrametric algebra
norms. Every {lean}`K`-algebra map $`A\langle X_1, \ldots, X_k\rangle / L \to B` is continuous for
the quotient topology. -/
theorem continuous_algHom_quotient {L : Ideal (IsRestricted.subring (R := A) (fun _ : Fin k ↦ 1))}
    (ψ : IsRestricted.subring (R := A) (fun _ : Fin k ↦ 1) ⧸ L →ₐ[K] B) : Continuous ψ :=
  have := (hA.isRestricted_subring (τ := Fin k)).isNoetherianRing
  continuous_coinduced_dom.mpr (hB.continuous_algHom (ψ.comp (Ideal.Quotient.mkₐ K L)))

include hA hB in
/-- *{lean}`K`-algebra maps out of a quotient of $`A\langle X_1, \ldots, X_k\rangle` send the
variables to power-bounded elements.* Let {lean}`A` and {lean}`B` be affinoid algebras with complete
ultrametric algebra norms. Every {lean}`K`-algebra map $`A\langle X_1, \ldots, X_k\rangle / L \to B`
sends the image of each $`X_i` to a power-bounded element. -/
theorem isPowerBounded_map_quotient_X
    {L : Ideal (IsRestricted.subring (R := A) (fun _ : Fin k ↦ 1))}
    (ψ : IsRestricted.subring (R := A) (fun _ : Fin k ↦ 1) ⧸ L →ₐ[K] B) (i : Fin k) :
    Huber.IsPowerBounded (ψ (Ideal.Quotient.mk L ⟨X i, isRestricted_X _ i⟩)) :=
  have := (hA.isRestricted_subring (τ := Fin k)).isNoetherianRing
  hB.isPowerBounded_map (ψ.comp (Ideal.Quotient.mkₐ K L)) (isPowerBounded_X i)

/-- *The extension of a {lean}`K`-algebra map $`\varphi : A \to B` to
$`A\langle X_1, \ldots, X_k\rangle` sending each $`X_i` to $`b_i`*, for affinoid algebras {lean}`A`
and {lean}`B` with complete ultrametric algebra norms and power-bounded $`b_1, \ldots, b_k \in B`.
It is the continuous extension {name}`TauCeti.MvPowerSeries.restrictedLift`, which applies because
{lean}`φ` is automatically continuous. -/
noncomputable def restrictedLift (φ : A →ₐ[K] B) {b : Fin k → B}
    (hb : ∀ i, Huber.IsPowerBounded (b i)) :
    IsRestricted.subring (R := A) (fun _ : Fin k ↦ 1) →ₐ[K] B :=
  have := hA.isNoetherianRing
  { MvPowerSeries.restrictedLift (φ := (φ : A →+* B)) (hB.continuous_algHom φ) hb with
    commutes' r := by
      rw [IsScalarTower.algebraMap_apply K A (IsRestricted.subring (R := A) _)]
      exact (MvPowerSeries.restrictedLift_algebraMap _ hb _).trans (φ.commutes r) }

variable (φ : A →ₐ[K] B) {b : Fin k → B} (hb : ∀ i, Huber.IsPowerBounded (b i))

/-- {name}`restrictedLift` extends {lean}`φ` on {lean}`A`. -/
@[simp]
theorem restrictedLift_algebraMap (a : A) :
    restrictedLift hA hB φ hb (algebraMap A _ a) = φ a :=
  MvPowerSeries.restrictedLift_algebraMap _ hb a

/-- {name}`restrictedLift` sends each variable $`X_i` to $`b_i`. -/
@[simp]
theorem restrictedLift_X (i : Fin k) : restrictedLift hA hB φ hb ⟨X i, isRestricted_X _ i⟩ = b i :=
  MvPowerSeries.restrictedLift_X _ hb i

/-- On polynomials, {name}`restrictedLift` is evaluation at {lean}`b` with coefficients mapped by
{lean}`φ`. -/
@[simp]
theorem restrictedLift_polynomialToRestricted (p : MvPolynomial (Fin k) A) :
    restrictedLift hA hB φ hb (polynomialToRestricted (fun _ : Fin k ↦ 1) p) =
      MvPolynomial.eval₂ φ b p :=
  MvPowerSeries.restrictedLift_polynomialToRestricted _ hb p

include hA hB hb in
/-- *The universal property of restricted series over an affinoid algebra.* Let {lean}`A` and
{lean}`B` be affinoid algebras with complete ultrametric algebra norms. A {lean}`K`-algebra map
$`\varphi : A \to B` and power-bounded $`b_1, \ldots, b_k \in B` extend to exactly one
{lean}`K`-algebra map $`A\langle X_1, \ldots, X_k\rangle \to B` sending each $`X_i` to $`b_i`,
namely {name}`TauCeti.IsAffinoidAlgebra.restrictedLift`. It is continuous, as is every algebra map
between such algebras ({name}`TauCeti.IsAffinoidAlgebra.continuous_algHom`). -/
theorem existsUnique_algHom_isRestricted_subring :
    ∃! ψ : IsRestricted.subring (R := A) (fun _ : Fin k ↦ 1) →ₐ[K] B,
      (∀ a, ψ (algebraMap A _ a) = φ a) ∧ ∀ i, ψ ⟨X i, isRestricted_X _ i⟩ = b i :=
  ⟨restrictedLift hA hB φ hb, ⟨restrictedLift_algebraMap hA hB φ hb, restrictedLift_X hA hB φ hb⟩,
    fun _ ⟨hC, hX⟩ ↦ algHom_ext_isRestricted_subring hA hB
      (fun a ↦ by rw [hC, restrictedLift_algebraMap]) (fun i ↦ by rw [hX, restrictedLift_X])⟩

end TauCeti.IsAffinoidAlgebra
