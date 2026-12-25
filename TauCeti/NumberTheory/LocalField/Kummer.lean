/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of $`H^1` with roots-of-unity coefficients over a local field

Let $`K` be a nonarchimedean local field. For $`\mathcal{l}` invertible in $`K` the group
$`K^x / (K^x)^l` of power classes is finite ({name}`TauCeti.finiteIndex_range_powMonoidHom`), so by
the Kummer isomorphism {name}`TauCeti.kummerIso` so is $`H^1(G_K, \mu_{\mathcal{l}})`. When $`K`
contains a primitive $`n`th root of unity, every cyclic trivial $`G_K`-module of order
$`\mathcal{l} \mid n` is a copy of $`\mu_{\mathcal{l}}`, and its $`H^1` is finite. This is the input
from Kummer theory to the finiteness of the Galois cohomology of a finite module over a local field.

## Main results

* {forward}`TauCeti.finite_H1_of_isPrimitiveRoot_of_natCard_dvd`: $`H^1(G_K, M)` is finite for every
  cyclic trivial discrete module $`M` of order dividing $`n`, when $`K` contains a primitive $`n`th
  root of unity.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. II, §5.2, proof of Proposition 14.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. VII, §1.
-/

public section

namespace TauCeti

open ContCohomology

/-- *$`H^1` of a cyclic trivial module over a local field.* Let {lean}`K` be a nonarchimedean local
field containing a primitive {lean}`n`th root of unity, and {lean}`H` a topological group isomorphic
to $`G_K`. Then $`H^1(H, M)` is finite for every cyclic discrete {lean}`H`-module {lean}`M` of order
dividing {lean}`n` on which {lean}`H` acts trivially. Continuity of the action, needed to state
$`H^1(H, M)`, holds automatically because the action is trivial; the final argument defaults to that
proof, so callers never need to supply it. -/
theorem finite_H1_of_isPrimitiveRoot_of_natCard_dvd (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {H : Type*} [Group H] [TopologicalSpace H]
    (φ : AbsoluteGaloisGroup K ≃ₜ* H) (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction H M] [IsAddCyclic M]
    (hMn : Nat.card M ∣ n) (htriv : ∀ (h : H) (m : M), h • m = m)
    (_ : ContinuousSMul H M := continuousSMul_of_forall_smul_eq_self htriv) :
    Finite (H1 H M) := by
  have : NeZero (Nat.card M) := ⟨fun h ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ hMn))⟩
  -- `ζ ^ (n / ℓ)` is a primitive `ℓ`th root of unity in `K`, for `ℓ = Nat.card M`
  have hζℓ : IsPrimitiveRoot (ζ ^ (n / Nat.card M)) (Nat.card M) := by
    have h := hζ.pow_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hMn) (NeZero.pos _)).ne'
      (Nat.div_dvd_of_dvd hMn)
    rwa [Nat.div_div_self hMn (NeZero.ne n)] at h
  -- `Kˣ ⧸ (Kˣ)ˡ` is finite, since `ℓ` is invertible in `K`
  have := hζℓ.neZero'
  have : (powerSubgroup Kˣ (Nat.card M)).FiniteIndex := by
    rw [powerSubgroup_eq_range_powMonoidHom]
    exact finiteIndex_range_powMonoidHom (NeZero.ne ((Nat.card M : ℕ) : K))
  have : Finite (powerClassQuotient Kˣ (Nat.card M)) := Subgroup.finite_quotient_of_finiteIndex
  exact finite_H1_of_isPrimitiveRoot_of_natCard_eq hζℓ φ M rfl htriv

end TauCeti
