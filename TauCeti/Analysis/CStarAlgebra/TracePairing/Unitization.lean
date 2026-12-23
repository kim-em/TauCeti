/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.TracePairing.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.UnitalTracePairing
import scripts.DocRoles

set_option doc.verso true

/-!
# The pairing of positive tracial functionals with the nonunital $`K_0`-group

Let $`\tau` be a positive tracial functional on a possibly nonunital C⋆-algebra $`A`, and
$`K_0(A) = \ker (K_0(A^+) \to K_0(\mathbb{C}))` the operator $`K_0`-group
({name}`TauCeti.UnitizationKZero` applied to ℂ and $`A`). Extend $`\tau` to the unitization by
$`\tau^+(a + \lambda) = \tau(a) + \lambda`; it is tracial, though in general neither positive nor
bounded by $`1`. The *trace pairing* $`\tau_*`, an additive homomorphism from $`K_0(A)` to
$`\mathbb{R}`, ({forward}`TauCeti.PositiveTracialFunctional.unitizationKZeroPairing`) is the real
part of the unnormalized matrix trace of $`\tau^+` on $`K_0(A^+)`, restricted to $`K_0(A)`; the
value of $`\tau^+` on the scalars does not matter there
({name}`TauCeti.UnitizationKZero.tracePairing_traceExtension`). On a class $`[e] - [p]` of
$`K_0(A)`, for projections $`e` over $`A^+` and $`p` over $`\mathbb{C}`, it is the real part of
$`\sum_i \tau(\operatorname{snd}(e_{ii}))`; when $`p` is the scalar part of $`e`, this is the trace
of the matrix $`e - p` over $`A`
({forward}`TauCeti.PositiveTracialFunctional.unitizationKZeroPairing_of_mk_sub_inl_of_mk`), so
neither positivity of $`\tau^+` nor a bound on $`\|\tau\|` enters. It is natural for star
homomorphisms ({forward}`TauCeti.PositiveTracialFunctional.unitizationKZeroPairing_comp`). For
unital $`A`, it is the pairing {name}`TauCeti.PositiveTracialFunctional.kZeroPairing` with the
projection $`K_0`-group under the isomorphism $`K_0(A) \simeq_{+} K_0^p(A)` of
{name}`TauCeti.UnitizationKZero.unitalEquiv`
({forward}`TauCeti.PositiveTracialFunctional.kZeroPairing_unitalEquiv`).

## References

* B. Blackadar, _K-Theory for Operator Algebras_, 2nd ed., Cambridge University Press (1998),
  §6.9.
-/

public section

noncomputable section

open Matrix Algebra

namespace TauCeti

namespace PositiveTracialFunctional

section NonUnital

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : PositiveTracialFunctional A) {m : Type*} [Fintype m]

/-- The *trace pairing* $`\tau_*`, an additive homomorphism from $`K_0(A)` to $`\mathbb{R}`, of a
positive tracial functional with the operator $`K_0`-group of a possibly nonunital C⋆-algebra: the
real part of the unnormalized matrix trace of $`\tau^+(a + \lambda) = \tau(a) + \lambda` on
$`K_0(A^+)`, restricted to $`K_0(A)` ({name}`TauCeti.UnitizationKZero.tracePairing_traceExtension`).
-/
def unitizationKZeroPairing : UnitizationKZero ℂ A →+ ℝ :=
  Complex.reAddGroupHom.comp (UnitizationKZero.tracePairing (τ : A →+ ℂ) τ.map_mul_comm)

/-- Unfolding {name}`TauCeti.PositiveTracialFunctional.unitizationKZeroPairing`. -/
theorem unitizationKZeroPairing_apply (x : UnitizationKZero ℂ A) :
    τ.unitizationKZeroPairing x =
      (UnitizationKZero.tracePairing (τ : A →+ ℂ) τ.map_mul_comm x).re :=
  (rfl)

/-- *The pairing on a representative.* Let {lean}`e` be a projection over $`A^+` and {lean}`p` a
projection over $`\mathbb{C}`. If $`[e] - [p]` lies in $`K_0(A)`, it pairs to the real part of
{lean}`∑ i, τ ((e i i).snd)`. When {lean}`p` is the scalar part of {lean}`e`
({name}`TauCeti.UnitizationKZero.of_mk_sub_inl_of_mk_mem`), this is the trace of $`e - p`. -/
theorem unitizationKZeroPairing_of_mk_sub_inl_of_mk {e : Matrix m m (Unitization ℂ A)}
    (he : IsStarProjection e) {p : Matrix m m ℂ} (hp : IsStarProjection p)
    (hx : GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
      UnitizationKZero.inl ℂ A (GrothendieckAddGroup.of (ProjectionMonoid.mk p hp)) ∈
        UnitizationKZero ℂ A) :
    τ.unitizationKZeroPairing ⟨_, hx⟩ = (∑ i, τ ((e i i).snd)).re := by
  rw [unitizationKZeroPairing_apply, UnitizationKZero.tracePairing_of_mk_sub_inl_of_mk]
  simp

/-- *Naturality.* For a star homomorphism $`\varphi : A \to B` and a positive tracial functional
{lean}`τ` on {lean}`B`, the pairing of $`\tau \circ \varphi` is the pairing of {lean}`τ` composed
with $`\varphi_* : K_0(A) \to K_0(B)`. -/
theorem unitizationKZeroPairing_comp (τ : PositiveTracialFunctional B) (φ : A →⋆ₙₐ[ℂ] B) :
    (τ.comp φ).unitizationKZeroPairing =
      τ.unitizationKZeroPairing.comp (UnitizationKZero.map φ) := by
  rw [unitizationKZeroPairing, unitizationKZeroPairing, AddMonoidHom.comp_assoc,
    ← UnitizationKZero.tracePairing_comp_map]
  congr 1
  exact UnitizationKZero.tracePairing_congr (AddMonoidHom.ext fun a ↦ by simp) _ _

end NonUnital

section Unital

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : PositiveTracialFunctional A)

/-- *Agreement with the operator $`K_0`-group.* For unital {lean}`A`, the pairing of {lean}`τ` with
$`K_0(A) = \ker (K_0(A^+) \to K_0(\mathbb{C}))` is $`\tau_*` composed with
$`K_0(A) \simeq_{+} K_0^p(A)`. -/
theorem kZeroPairing_unitalEquiv (x : UnitizationKZero ℂ A) :
    τ.kZeroPairing (UnitizationKZero.unitalEquiv ℂ A x) = τ.unitizationKZeroPairing x := by
  rw [kZeroPairing_apply, unitizationKZeroPairing_apply,
    UnitizationKZero.tracePairing_unitalEquiv]

end Unital

end PositiveTracialFunctional

end TauCeti
