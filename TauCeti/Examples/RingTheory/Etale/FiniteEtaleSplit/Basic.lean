/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
import TauCeti.RingTheory.Henselian.Strict
import Mathlib.NumberTheory.Padics.Complex
import TauCeti.RingTheory.AdjoinRoot.Separable

set_option doc.verso true

/-!
# Tests for rings without nonsplit finite étale covers

Separably closed fields, such as $`\mathbb{C}_p`, their finite products, strictly Henselian local
rings, and the zero ring have no nonsplit finite étale covers; $`\mathbb{Q}` has one,
$`\mathbb{Q}[X] / (X^2 - 2)`, and so does the complete field $`\mathbb{Q}_p`,
$`\mathbb{Q}_p[X] / (X^2 - p)`. Over a nonzero ring the zero algebra is totally split but has no
section, so the section criterion must be restricted to faithfully flat algebras.
-/

open Polynomial

namespace TauCeti

/-- _test_isSepClosed_: for a field the condition is separable closedness. -/
example (K : Type) [Field K] : IsFiniteEtaleSplit K ↔ IsSepClosed K :=
  isFiniteEtaleSplit_iff_isSepClosed K

/-- _test_Cp_: `ℂ_[p]` is algebraically closed, so it has no nonsplit finite étale covers. -/
example (p : ℕ) [Fact p.Prime] : IsFiniteEtaleSplit ℂ_[p] :=
  inferInstance

/-- _test_strictlyHenselian_: a Henselian local ring with separably closed residue field has no
nonsplit finite étale covers, although it need be neither a field nor reduced. -/
example (R : Type) [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)] :
    IsFiniteEtaleSplit R :=
  inferInstance

/-- _test_zero_: the zero ring has no nonsplit finite étale covers. -/
example : IsFiniteEtaleSplit (ZMod 1) :=
  inferInstance

/-- _test_pi_: a product of separably closed fields has no nonsplit finite étale covers, although
its finite étale algebras may have different ranks over the two factors. -/
example (K₁ K₂ : Type) [Field K₁] [Field K₂] [IsSepClosed K₁] [IsSepClosed K₂] :
    IsFiniteEtaleSplit (K₁ × K₂) :=
  inferInstance

/-- _test_not_rat_: `X ^ 2 - 2` is separable over `ℚ` without a rational root. -/
example : ¬ IsFiniteEtaleSplit ℚ := by
  intro _
  have hs : (X ^ 2 - C (2 : ℚ)).Separable := separable_X_pow_sub_C _ (by norm_num) (by norm_num)
  obtain ⟨r, hr⟩ := IsFiniteEtaleSplit.exists_root (monic_X_pow_sub_C _ (by norm_num))
    (by rw [natDegree_X_pow_sub_C]; norm_num) (separable_iff_isUnit_mk_derivative.mp hs)
  have hr' : r ^ 2 - 2 = 0 := by simpa using hr
  have h2 : IsSquare ((2 : ℕ) : ℚ) := ⟨r, by push_cast; linear_combination -hr'⟩
  exact Nat.prime_two.not_isSquare (Rat.isSquare_natCast_iff.mp h2)

/-- _test_not_Qp_: completeness is not enough. `X ^ 2 - p` is separable over `ℚ_[p]`, also for
`p = 2`, but has no root, since `p` has odd valuation. -/
example (p : ℕ) [Fact p.Prime] : ¬ IsFiniteEtaleSplit ℚ_[p] := by
  intro _
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hs : (X ^ 2 - C (p : ℚ_[p])).Separable := separable_X_pow_sub_C _ (by norm_num) hp
  obtain ⟨r, hr⟩ := IsFiniteEtaleSplit.exists_root (monic_X_pow_sub_C _ (by norm_num))
    (by rw [natDegree_X_pow_sub_C]; norm_num) (separable_iff_isUnit_mk_derivative.mp hs)
  have hr' : r ^ 2 = p := by simpa [sub_eq_zero] using hr
  have h := congrArg Padic.valuation hr'
  rw [Padic.valuation_pow, Padic.valuation_p] at h
  omega

/-- _test_zero_algebra_has_no_section_: over a nonzero ring the zero algebra is totally split
but has no section. -/
example (R : Type) [CommRing R] [Nontrivial R] :
    Algebra.IsTotallySplit R (Fin 0 → R) ∧ IsEmpty ((Fin 0 → R) →ₐ[R] R) :=
  ⟨.of_subsingleton R _, ⟨fun σ ↦ one_ne_zero <|
    (map_one σ).symm.trans ((congrArg σ (Subsingleton.elim 1 0)).trans (map_zero σ))⟩⟩

/-- _test_exists_root_: a monic polynomial of positive degree whose derivative is a unit modulo it
has a root. -/
example (R : Type) [CommRing R] [IsFiniteEtaleSplit R] (P : R[X]) (hP : P.Monic)
    (hd : 0 < P.natDegree) (hu : IsUnit (AdjoinRoot.mk P (derivative P))) : ∃ r, P.IsRoot r :=
  IsFiniteEtaleSplit.exists_root hP hd hu

end TauCeti
