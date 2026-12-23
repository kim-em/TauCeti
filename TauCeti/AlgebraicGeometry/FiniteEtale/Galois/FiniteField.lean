/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.FieldTheory.Finite.Galois.ZHat
public import TauCeti.RepresentationTheory.OfMulAction.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The étale fundamental group of a finite field

For a finite field $`k` and a separably closed algebraic extension $`\Omega` of $`k`, for instance
an algebraic closure, the étale fundamental group of $`\operatorname{Spec} k` at the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} k` is the profinite integers: it is
$`\operatorname{Gal}(\Omega/k)` as a topological group
({name}`CategoryTheory.PreGaloisCategory.toAutContinuousMulEquiv`), and
$`\operatorname{Gal}(\Omega/k) \simeq_{t*} \hat{\mathbb{Z}}` with the arithmetic Frobenius going to
the canonical generator ({name}`TauCeti.FiniteField.galoisGroupEquivZHat`).

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.etaleFundamentalGroupFiniteFieldEquivZHat`: the étale
  fundamental group of $`\operatorname{Spec} k` at $`\operatorname{Spec} \Omega` is
  $`\hat{\mathbb{Z}}`, with the automorphism given by the arithmetic Frobenius going to
  {name (full := TauCeti.zHat.gen)}`zHat.gen`
  ({forward (full := TauCeti.FiniteEtaleScheme.etaleFundamentalGroupFiniteFieldEquivZHat_toAut_frobenius)}`etaleFundamentalGroupFiniteFieldEquivZHat_toAut_frobenius`).
  It agrees with
  {name (full := TauCeti.FiniteField.galoisGroupEquivZHat)}`FiniteField.galoisGroupEquivZHat`
  through {name (full := CategoryTheory.PreGaloisCategory.toAut)}`toAut`
  ({forward (full := TauCeti.FiniteEtaleScheme.etaleFundamentalGroupFiniteFieldEquivZHat_toAut)}`etaleFundamentalGroupFiniteFieldEquivZHat_toAut`),
  and its inverse is the lift of Frobenius
  ({forward (full := TauCeti.FiniteEtaleScheme.etaleFundamentalGroupFiniteFieldEquivZHat_symm_apply)}`etaleFundamentalGroupFiniteFieldEquivZHat_symm_apply`).

* {forward}`TauCeti.FiniteEtaleScheme.trace_inv_frobenius_pow_eq_card_fixedPoints`: the trace of
  geometric Frobenius to the power $`r` on the permutation module of the geometric points of a
  finite étale $`k`-scheme equals the fixed-point count. For positive $`r`, these are the points
  defined over the degree-$`r` extension of $`k`. This is the degree-zero finite étale case of the
  Grothendieck–Lefschetz trace formula.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable (k Ω : Type u) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  [IsSepClosed Ω]

/-- *The étale fundamental group of a finite field is $`\hat{\mathbb{Z}}`.* For a finite field
{lean}`k` and a separably closed algebraic extension {lean}`Ω`, the étale fundamental group of
$`\operatorname{Spec} k` at the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} k` is isomorphic to
$`\hat{\mathbb{Z}}` as a topological group. -/
def etaleFundamentalGroupFiniteFieldEquivZHat :
    EtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ≃ₜ* zHat.{u} :=
  (toAutContinuousMulEquiv (fiber (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    Gal(Ω/k)).symm.trans (FiniteField.galoisGroupEquivZHat k Ω)

/-- On the automorphism of the geometric fibre functor given by
$`\sigma \in \operatorname{Gal}(\Omega/k)`, the equivalence is
{name}`FiniteField.galoisGroupEquivZHat`. -/
@[simp]
theorem etaleFundamentalGroupFiniteFieldEquivZHat_toAut
    (σ : Gal(Ω/k)) :
    etaleFundamentalGroupFiniteFieldEquivZHat k Ω (toAut _ Gal(Ω/k) σ) =
      FiniteField.galoisGroupEquivZHat k Ω σ := by
  rw [← toAutContinuousMulEquiv_apply]
  simp [etaleFundamentalGroupFiniteFieldEquivZHat, -toAutContinuousMulEquiv_apply]

/-- The inverse equivalence sends $`x : \hat{\mathbb{Z}}` to the automorphism of the geometric fibre
functor given by {name}`zHat.lift` of the arithmetic Frobenius of {lean}`Ω`, evaluated at {lean}`x`.
-/
@[simp]
theorem etaleFundamentalGroupFiniteFieldEquivZHat_symm_apply (x : zHat.{u}) :
    (etaleFundamentalGroupFiniteFieldEquivZHat k Ω).symm x =
      toAut _ Gal(Ω/k)
        (zHat.lift (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k Ω) x) := by
  rw [ContinuousMulEquiv.symm_apply_eq,
    etaleFundamentalGroupFiniteFieldEquivZHat_toAut,
    ← FiniteField.galoisGroupEquivZHat_symm_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The automorphism of the geometric fibre functor given by the arithmetic Frobenius of {lean}`Ω`
corresponds to the canonical generator of $`\hat{\mathbb{Z}}`. -/
theorem etaleFundamentalGroupFiniteFieldEquivZHat_toAut_frobenius :
    etaleFundamentalGroupFiniteFieldEquivZHat k Ω
      (toAut _ Gal(Ω/k)
        (_root_.FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)) = zHat.gen := by
  rw [etaleFundamentalGroupFiniteFieldEquivZHat_toAut,
    FiniteField.galoisGroupEquivZHat_apply_frobenius]

variable {k Ω}

/-- For a finite étale scheme over a finite field, the trace of a power of geometric Frobenius on
its permutation module of geometric points equals its fixed-point count in the coefficient
semiring. Geometric Frobenius is the inverse of {name}`FiniteField.frobeniusAlgEquivOfAlgebraic`. -/
theorem trace_inv_frobenius_pow_eq_card_fixedPoints (X : FiniteEtaleScheme (Spec (.of k)))
    (R : Type*) [CommSemiring R] (r : ℕ) :
    LinearMap.trace R _
      (Representation.ofMulAction R Gal(Ω/k) ((fiber (Spec.algebraMap k Ω)).obj X)
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω ^ r)⁻¹) =
      (Nat.card {x : (fiber (Spec.algebraMap k Ω)).obj X //
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω ^ r)⁻¹ • x = x} : R) :=
  Representation.trace_ofMulAction R _

end TauCeti.FiniteEtaleScheme
