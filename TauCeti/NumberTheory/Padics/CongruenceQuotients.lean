/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import TauCeti.NumberTheory.Padics.PrincipalUnits
-- Supplies compact and totally disconnected instances; `PrincipalUnits` imports it privately.
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.QuotientTower
import TauCeti.Topology.ContinuousMap.LocallyConstant
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence quotients of $`\mathbb{Z}_p^x` and functions factoring through them

Truncation modulo $`p^n` on units, the map
$`\mathbb{Z}_p^x \to (\mathbb{Z}/p^n\mathbb{Z})^x` given by {name}`PadicInt.unitsToZModPow` at
level $`n`, is a surjective continuous homomorphism with kernel the principal unit group
$`U^n = 1 + p^n \mathbb{Z}_p`, and these kernels form a neighbourhood basis of $`1`. This file records the consequences that make the
finite groups $`(\mathbb{Z}/p^n\mathbb{Z})^x` a complete system of finite coordinates for
$`\mathbb{Z}_p^x`:

* the quotient $`\mathbb{Z}_p^x / U^n` is identified with $`(\mathbb{Z}/p^n\mathbb{Z})^x`
  ({forward}`TauCeti.unitsToZModPowQuotient`), so two units have the same truncation modulo $`p^n`
  exactly when they lie in the same coset of $`U^n` ({forward}`TauCeti.unitsToZModPow_eq_iff`);
* a function on $`\mathbb{Z}_p^x` factors through truncation modulo $`p^n` exactly when it is
  invariant under translation by $`U^n` ({forward}`TauCeti.exists_comp_unitsToZModPow_eq_iff`), and
  a factorisation at level $`n` refines to every deeper level;
* every locally constant function on $`\mathbb{Z}_p^x`, with values in any type, factors through
  truncation modulo $`p^n` for some $`n`
  ({forward}`IsLocallyConstant.exists_comp_unitsToZModPow_eq`), and a locally constant homomorphism
  does so through a homomorphism
  ({forward}`IsLocallyConstant.exists_monoidHom_comp_unitsToZModPow_eq`);
* the _cylinder functions_ $`g \circ \operatorname{unitsToZModPow}(n)` are dense in
  $`C(\mathbb{Z}_p^x, R)`, with the compact-open topology, for every topological space $`R`
  ({forward}`TauCeti.dense_setOf_comp_unitsToZModPow`), since they include the locally constant
  functions, which are dense by {name}`LocallyConstant.denseRange_toContinuousMap`.

The factor of a function through the surjection $`\operatorname{unitsToZModPow}(n)` is unique
({name}`Function.Surjective.injective_comp_right` applied to
{name}`PadicInt.unitsToZModPow_surjective`, or {name}`MonoidHom.cancel_right` for homomorphisms).

These are the statements that let one integrate against a measure on $`\mathbb{Z}_p^x` through its
images on the finite groups $`(\mathbb{Z}/p^n\mathbb{Z})^x`: a test function that is locally
constant factors through some $`(\mathbb{Z}/p^n\mathbb{Z})^x`, and such test functions are dense
among all continuous ones.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, Ann. Math. Qué.
  (2024), Definitions 3.7–3.8, Remarks 3.11–3.12 and Proposition 3.16.
* Tau Ceti's {name}`TauCeti.FiniteQuotientTower`, of which the truncations form the instance
  {name}`TauCeti.FiniteQuotientTower.unitTower`; the factorisation and descent statements here are
  its general descent results read on that tower.
-/

public section

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The quotient $`\mathbb{Z}_p^x / U^n` -/

variable (p) in
/-- The *congruence quotient*
$`\mathbb{Z}_p^\times / U^n \simeq_{*} (\mathbb{Z}/p^n\mathbb{Z})^\times`, induced by the surjective
truncation {lean}`PadicInt.unitsToZModPow (p := p) n`, whose kernel is the principal unit group
$`U^n`. -/
noncomputable def unitsToZModPowQuotient (n : ℕ) :
    ℤ_[p]ˣ ⧸ unitsPrincipal p n ≃* (ZMod (p ^ n))ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_unitsToZModPow p n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (PadicInt.unitsToZModPow_surjective n))

/-- The congruence quotient sends the coset of {lean}`u` to the truncation of {lean}`u` modulo
$`p^n`. -/
@[simp]
theorem unitsToZModPowQuotient_mk (n : ℕ) (u : ℤ_[p]ˣ) :
    unitsToZModPowQuotient p n (u : ℤ_[p]ˣ ⧸ unitsPrincipal p n) =
      PadicInt.unitsToZModPow n u :=
  (rfl)

/-- The congruence quotient is the native first-isomorphism-theorem equivalence for truncation,
after identifying its kernel with the principal unit group. -/
theorem unitsToZModPowQuotient_def (n : ℕ) :
    unitsToZModPowQuotient p n =
      (QuotientGroup.quotientMulEquivOfEq (ker_unitsToZModPow p n).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective _
          (PadicInt.unitsToZModPow_surjective n)) :=
  (rfl)

/-- The inverse of the congruence quotient sends the truncation of {lean}`u` modulo $`p^n` to the
coset of {lean}`u`. -/
@[simp]
theorem unitsToZModPowQuotient_symm_apply (n : ℕ) (u : ℤ_[p]ˣ) :
    (unitsToZModPowQuotient p n).symm (PadicInt.unitsToZModPow n u) =
      (u : ℤ_[p]ˣ ⧸ unitsPrincipal p n) := by
  rw [MulEquiv.symm_apply_eq, unitsToZModPowQuotient_mk]

/-- Two units have the same truncation modulo $`p^n` exactly when they differ by an element of
$`U^n`. -/
theorem unitsToZModPow_eq_iff {n : ℕ} {u v : ℤ_[p]ˣ} :
    PadicInt.unitsToZModPow n u = PadicInt.unitsToZModPow n v ↔ u⁻¹ * v ∈ unitsPrincipal p n := by
  rw [← unitsToZModPowQuotient_mk, ← unitsToZModPowQuotient_mk, EquivLike.apply_eq_iff_eq,
    QuotientGroup.eq]

/-! ### Functions factoring through a congruence quotient -/

variable {A : Type*}

/-- A function on $`\mathbb{Z}_p^x` factors through truncation modulo $`p^n` exactly when it is
invariant under right translation by the principal unit group $`U^n`. -/
theorem exists_comp_unitsToZModPow_eq_iff {n : ℕ} {f : ℤ_[p]ˣ → A} :
    (∃ g : (ZMod (p ^ n))ˣ → A, g ∘ PadicInt.unitsToZModPow n = f) ↔
      ∀ u, ∀ k ∈ unitsPrincipal p n, f (u * k) = f u := by
  simpa only [FiniteQuotientTower.unitTower_q, FiniteQuotientTower.mem_ker_unitTower] using
    (FiniteQuotientTower.unitTower p).exists_comp_q_eq_iff

/-- A function that factors through truncation modulo $`p^n` also factors through truncation
modulo $`p^m` for every $`m \ge n`. -/
theorem exists_comp_unitsToZModPow_eq_of_le {n m : ℕ} (hnm : n ≤ m) {f : ℤ_[p]ˣ → A}
    (hf : ∃ g : (ZMod (p ^ n))ˣ → A, g ∘ PadicInt.unitsToZModPow n = f) :
    ∃ g : (ZMod (p ^ m))ˣ → A, g ∘ PadicInt.unitsToZModPow m = f := by
  simpa only [FiniteQuotientTower.unitTower_q] using
    (FiniteQuotientTower.unitTower p).exists_comp_q_eq_of_le hnm
      (by simpa only [FiniteQuotientTower.unitTower_q] using hf)

end TauCeti

namespace IsLocallyConstant

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*}

/-- *Descent of locally constant functions on $`\mathbb{Z}_p^x`.* Every locally constant function on
$`\mathbb{Z}_p^x`, with values in any type, factors through truncation modulo $`p^n` for some $`n`.
This applies in particular to every continuous map to a discrete space, by
{name}`IsLocallyConstant.iff_continuous`. -/
theorem exists_comp_unitsToZModPow_eq {f : ℤ_[p]ˣ → A} (hf : IsLocallyConstant f) :
    ∃ n, ∃ g : (ZMod (p ^ n))ˣ → A, g ∘ PadicInt.unitsToZModPow n = f := by
  simpa only [FiniteQuotientTower.unitTower_q] using
    (FiniteQuotientTower.unitTower p).exists_comp_q_eq hf

/-- Every locally constant homomorphism from $`\mathbb{Z}_p^x` to a monoid factors through
truncation modulo $`p^n`, for some $`n`, by a homomorphism. This applies in particular to every
continuous homomorphism to a discrete monoid, by {name}`IsLocallyConstant.iff_continuous`. -/
theorem exists_monoidHom_comp_unitsToZModPow_eq [Monoid A] {q : ℤ_[p]ˣ →* A}
    (hq : IsLocallyConstant q) :
    ∃ n, ∃ t : (ZMod (p ^ n))ˣ →* A,
      t.comp (PadicInt.unitsToZModPow n).toMonoidHom = q := by
  simpa only [FiniteQuotientTower.unitTower_q, ContinuousMonoidHom.coe_toMonoidHom] using
    (FiniteQuotientTower.unitTower p).exists_monoidHom_comp_q_eq hq

end IsLocallyConstant

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*}

/-- A function on $`\mathbb{Z}_p^x` is locally constant exactly when it factors through truncation
modulo $`p^n` for some $`n`. -/
theorem isLocallyConstant_iff_exists_comp_unitsToZModPow_eq {f : ℤ_[p]ˣ → A} :
    IsLocallyConstant f ↔ ∃ n, ∃ g : (ZMod (p ^ n))ˣ → A, g ∘ PadicInt.unitsToZModPow n = f := by
  refine ⟨IsLocallyConstant.exists_comp_unitsToZModPow_eq, ?_⟩
  rintro ⟨n, g, rfl⟩
  exact (IsLocallyConstant.of_discrete g).comp_continuous (PadicInt.unitsToZModPow n).continuous

/-- *Density of cylinder functions.* The continuous functions on $`\mathbb{Z}_p^x` that factor
through truncation modulo $`p^n` for some $`n` are dense in $`C(\mathbb{Z}_p^x, R)`, with the
compact-open topology, for every topological space {lean}`R`. When {lean}`R` is a uniform space,
this is the topology of uniform convergence. -/
theorem dense_setOf_comp_unitsToZModPow (R : Type*) [TopologicalSpace R] :
    Dense {F : C(ℤ_[p]ˣ, R) |
      ∃ n, ∃ g : (ZMod (p ^ n))ˣ → R, g ∘ PadicInt.unitsToZModPow n = F} :=
  -- The locally constant functions are dense, and each factors through some truncation.
  LocallyConstant.denseRange_toContinuousMap.mono <| Set.range_subset_iff.mpr fun F ↦ by
    rw [Set.mem_ofPred_eq, LocallyConstant.coe_continuousMap]
    exact F.isLocallyConstant.exists_comp_unitsToZModPow_eq

end TauCeti
