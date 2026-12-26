/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RingTheory.Valuation.PValuation.Henselian
import TauCeti.RingTheory.Valuation.PValuation.Henselization
import scripts.DocRoles

set_option doc.verso true

/-!
# p-adically closed fields

A p-valued field $`(K, V)` of p-rank $`d` is _p-adically closed_ when it has no proper algebraic
extension $`(L, W)`, with $`W` pulling back to $`V`, that is again p-valued of p-rank $`d`. This is
the p-adic analogue of a real closed field, with the p-valuation in place of the ordering. The
extensions $`L` range over the universe of $`K`.

The basic examples are the finite extensions of henselian discretely p-valued fields: if $`V_0` is a
henselian p-valuation of p-rank $`d` on $`K_0` in which every ideal is principal, and $`V` prolongs
$`V_0` to a finite extension $`K`, then $`(K, V)` is p-adically closed of p-rank
$`d \cdot [K : K_0]`. Indeed, for $`x` in an algebraic extension $`(L, W)` of p-rank
$`d \cdot [K : K_0]`, the valuation subring of $`K(x)` induced by $`W` prolongs $`V_0`, so it has
p-rank $`d \cdot [K(x) : K_0]`; the p-rank does not drop from $`K(x)` to $`L`, which forces
$`[K(x) : K] = 1`.

## Main definitions and results

* {forward}`TauCeti.IsPadicallyClosed` applied to $`p`, $`d` and $`V`: the valuation subring $`V` is
  a p-valuation of p-rank $`d` with no proper algebraic extension of the same p-rank.
* {forward}`TauCeti.IsPadicallyClosed.of_comap_eq`: a valuation subring prolonging a henselian
  p-valuation of p-rank $`d` with every ideal principal to a finite extension $`K / K_0` is
  p-adically closed of p-rank $`d \cdot [K : K_0]`.
* {forward}`TauCeti.IsPadicallyClosed.henselianLocalRing`: a p-adically closed valuation subring is
  henselian, since the henselization is an algebraic extension of the same p-rank.

## References

* A. Prestel and P. Roquette, _Formally p-adic Fields_, Lecture Notes in Mathematics 1050,
  Springer, 1984, §3 (p.33) and Thm. 3.1 (p.34).
-/

public section

open IsLocalRing Module

namespace TauCeti

universe u

variable {K : Type u} [Field K] {p d : ℕ} {V : ValuationSubring K}

variable (p d V) in
/-- A valuation subring {lean}`V` of {lean}`K` is _p-adically closed of p-rank {lean}`d`_ when it is
a p-valuation of p-rank {lean}`d` and every algebraic extension $`L` of {lean}`K`, in the universe
of {lean}`K`, carrying a p-valuation $`W` of p-rank {lean}`d` that pulls back to {lean}`V`, is
{lean}`K` itself: {name}`algebraMap` from {lean}`K` to $`L` is surjective. -/
structure IsPadicallyClosed : Prop where
  /-- A p-adically closed valuation subring is a p-valuation of the given p-rank. -/
  isPValuation : IsPValuation p d V
  /-- An algebraic extension carrying a p-valuation of the same p-rank prolonging {lean}`V` is
  trivial. -/
  algebraMap_surjective_of_comap_eq (L : Type u) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (W : ValuationSubring L) :
    W.comap (algebraMap K L) = V → IsPValuation p d W → Function.Surjective (algebraMap K L)

/-- *Finite extensions of henselian discretely p-valued fields are p-adically closed.* Let
{lean}`V₀` be a p-valuation of p-rank {lean}`d` on {lean}`K₀` whose ring is henselian with every
ideal principal, and let {lean}`V` prolong {lean}`V₀` to a finite extension $`K / K_0`. Then
{lean}`V` is p-adically closed of p-rank $`d \cdot [K : K_0]`. -/
theorem IsPadicallyClosed.of_comap_eq {K₀ : Type*} [Field K₀] [Algebra K₀ K]
    [FiniteDimensional K₀ K] {V₀ : ValuationSubring K₀} (h : IsPValuation p d V₀)
    [HenselianRing V₀ (maximalIdeal V₀)] [IsPrincipalIdealRing V₀]
    (hV : V.comap (algebraMap K₀ K) = V₀) : IsPadicallyClosed p (d * finrank K₀ K) V := by
  refine ⟨h.of_comap_eq hV, fun L _ _ _ W hW hWp x ↦ ?_⟩
  let : Algebra K₀ L := ((algebraMap K L).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K L := IsScalarTower.of_algebraMap_eq' rfl
  let M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional K₀ M := Module.Finite.trans K M
  -- The valuation subring of `M = K(x)` induced by `W` prolongs `V`, hence `V₀`.
  have hMK : (W.comap (algebraMap M L)).comap (algebraMap K M) = V := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hW]
  have hM₀ : (W.comap (algebraMap M L)).comap (algebraMap K₀ M) = V₀ := by
    rw [IsScalarTower.algebraMap_eq K₀ K M, ← ValuationSubring.comap_comap, hMK, hV]
  -- Its p-rank `d · [M : K₀] = d · [K : K₀] · [M : K]` is at most that of `W`.
  have hle := (h.of_comap_eq hM₀).rank_le_of_comap_eq hWp rfl
  rw [← Module.finrank_mul_finrank K₀ K M, ← mul_assoc] at hle
  have hpos : 0 < d * finrank K₀ K := Nat.mul_pos h.rank_pos finrank_pos
  have hM : finrank K M = 1 :=
    le_antisymm ((mul_le_iff_le_one_right hpos).mp hle) finrank_pos
  exact IntermediateField.mem_bot.mp (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp hM)

/-- *p-adically closed fields are henselian* (Prestel–Roquette, Thm. 3.1). If {lean}`V` is
p-adically closed of p-rank {lean}`d`, then {lean}`V` is a henselian local ring. -/
theorem IsPadicallyClosed.henselianLocalRing (h : IsPadicallyClosed p d V) :
    HenselianLocalRing V :=
  V.henselianLocalRing_iff_bijective_algebraMap.mpr ⟨(algebraMap K _).injective,
    h.algebraMap_surjective_of_comap_eq _ V.henselization V.comap_henselization
      h.isPValuation.henselization⟩

end TauCeti
