/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Verschiebung on the sheaves of Witt vectors of a scheme

Let $`X` be a scheme and $`p` a prime. The Verschiebung $`V`, which shifts the Witt coordinates of a
Witt vector one place to the right, is additive but not multiplicative, so on the sheaves $`W_nO_X`
and $`WO_X` of Witt vectors it is a map of sheaves of abelian groups. This file defines its
iterates $`V^k : W_nO_X \to W_{n+k}O_X` and $`V^k : WO_X \to WO_X`, computes them on sections, and
shows that they are monomorphisms whose composite with the truncation to the first $`k` Witt
coordinates vanishes, and that they commute with the truncations to the retained coordinates.
The Verschiebung sequences of the Witt ideal sheaves are in
{module -checked}`TauCeti.AlgebraicGeometry.Scheme.WittVector.Ideal.Verschiebung`.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.truncatedWittVectorSheafIterateVerschiebung`,
  {forward}`AlgebraicGeometry.Scheme.wittVectorSheafIterateVerschiebung`: the iterated Verschiebungs
  $`V^k : W_nO_X \to W_{n+k}O_X` and $`V^k : WO_X \to WO_X`.

## Main results

* {forward (full := AlgebraicGeometry.Scheme.truncatedWittVectorSheafIterateVerschiebung_truncatedWittVectorAddCommGrpSheafTruncate)}`truncatedWittVectorSheafIterateVerschiebung_truncatedWittVectorAddCommGrpSheafTruncate`,
  {forward (full := AlgebraicGeometry.Scheme.wittVectorSheafIterateVerschiebung_wittVectorAddCommGrpSheafTruncate)}`wittVectorSheafIterateVerschiebung_wittVectorAddCommGrpSheafTruncate`:
  truncating $`V^k` to the first $`k` Witt coordinates gives zero.
* {forward (full := AlgebraicGeometry.Scheme.truncatedWittVectorSheafIterateVerschiebung_truncatedWittVectorAddCommGrpSheafTruncate_add)}`truncatedWittVectorSheafIterateVerschiebung_truncatedWittVectorAddCommGrpSheafTruncate_add`,
  {forward (full := AlgebraicGeometry.Scheme.wittVectorSheafIterateVerschiebung_wittVectorAddCommGrpSheafTruncate_add)}`wittVectorSheafIterateVerschiebung_wittVectorAddCommGrpSheafTruncate_add`:
  $`V^k` commutes with the truncations $`W_{n+k}O_X \to W_{m+k}O_X` and $`WO_X \to W_{n+k}O_X`.

All of these are in the namespace {name}`AlgebraicGeometry.Scheme`.

## References

* P. Berthelot, S. Bloch and H. Esnault, _On Witt vector cohomology for singular varieties_,
  Compos. Math. 143 (2007), §2, opening paragraphs.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u})

/-- The iterated Verschiebung $`V^k : W_nO_X \to W_{n+k}O_X`, a map of sheaves of abelian groups. On
sections it shifts the Witt coordinates {lean}`k` places to the right, inserting zeros. -/
noncomputable def truncatedWittVectorSheafIterateVerschiebung (n k : ℕ) :
    X.truncatedWittVectorAddCommGrpSheaf p n ⟶ X.truncatedWittVectorAddCommGrpSheaf p (n + k) :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom (TruncatedWittVector.iterateVerschiebung n k)
      naturality U V i := by
        ext x
        exact (TruncatedWittVector.map_iterateVerschiebung n k _ x).symm }

/-- On sections over {lean}`U`, $`V^k : W_nO_X \to W_{n+k}O_X` is the iterated Verschiebung of
$`W_n(\Gamma(X, U))`. -/
@[simp]
theorem truncatedWittVectorSheafIterateVerschiebung_hom_app_apply (n k : ℕ) (U : X.Opens)
    (x : TruncatedWittVector p n Γ(X, U)) :
    (X.truncatedWittVectorSheafIterateVerschiebung p n k).hom.app (op U) x =
      TruncatedWittVector.iterateVerschiebung n k x :=
  (rfl)

/-- The iterated Verschiebung $`V^k : WO_X \to WO_X`, an endomorphism of sheaves of abelian groups.
On sections it shifts the Witt coordinates {lean}`k` places to the right, inserting zeros. -/
noncomputable def wittVectorSheafIterateVerschiebung (k : ℕ) :
    X.wittVectorAddCommGrpSheaf p ⟶ X.wittVectorAddCommGrpSheaf p :=
  ObjectProperty.homMk
    -- `V` is an additive endomorphism; as an element of the monoid `AddMonoid.End`, its `k`-th
    -- power is its `k`-th iterate (`AddMonoid.End.coe_pow`). A type ascription does not select
    -- the power of `AddMonoid.End`, since `V` is elaborated as an `AddMonoidHom` first.
    { app U := AddCommGrpCat.ofHom
        ((show AddMonoid.End (WittVector p Γ(X, U.unop)) from WittVector.verschiebung) ^ k)
      naturality U V i := by
        ext x : 2
        exact (congrFun (AddMonoid.End.coe_pow _ _ k) _).trans <|
          (WittVector.map_iterate_verschiebung _ x k).symm.trans <|
            congrArg _ (congrFun (AddMonoid.End.coe_pow _ _ k) x).symm }

/-- On sections over {lean}`U`, $`V^k : WO_X \to WO_X` is the iterated Verschiebung of
$`W(\Gamma(X, U))`. -/
@[simp]
theorem wittVectorSheafIterateVerschiebung_hom_app_apply (k : ℕ) (U : X.Opens)
    (x : WittVector p Γ(X, U)) :
    (X.wittVectorSheafIterateVerschiebung p k).hom.app (op U) x =
      WittVector.verschiebung^[k] x :=
  congrFun (AddMonoid.End.coe_pow _ _ k) x

/-- The iterated Verschiebung $`V^k : W_nO_X \to W_{n+k}O_X` is a monomorphism. -/
instance (n k : ℕ) : Mono (X.truncatedWittVectorSheafIterateVerschiebung p n k) :=
  Sheaf.mono_of_injective _ fun ⟨U⟩ x y h ↦ TruncatedWittVector.iterateVerschiebung_injective n k <|
    (X.truncatedWittVectorSheafIterateVerschiebung_hom_app_apply p n k U x).symm.trans <|
      h.trans (X.truncatedWittVectorSheafIterateVerschiebung_hom_app_apply p n k U y)

/-- The iterated Verschiebung $`V^k : WO_X \to WO_X` is a monomorphism. -/
instance (k : ℕ) : Mono (X.wittVectorSheafIterateVerschiebung p k) :=
  Sheaf.mono_of_injective _ fun ⟨U⟩ x y h ↦ (WittVector.verschiebung_injective p _).iterate k <|
    (X.wittVectorSheafIterateVerschiebung_hom_app_apply p k U x).symm.trans <|
      h.trans (X.wittVectorSheafIterateVerschiebung_hom_app_apply p k U y)

/-- Truncating $`V^k x \in W_{n+k}O_X` to its first {lean}`k` Witt coordinates gives zero. -/
@[reassoc (attr := simp)]
theorem truncatedWittVectorSheafIterateVerschiebung_truncatedWittVectorAddCommGrpSheafTruncate
    (n k : ℕ) :
    X.truncatedWittVectorSheafIterateVerschiebung p n k ≫
        X.truncatedWittVectorAddCommGrpSheafTruncate p (Nat.le_add_left k n) = 0 := by
  ext ⟨U⟩ x
  have hx : TruncatedWittVector.iterateVerschiebung n k x ∈
      RingHom.ker (TruncatedWittVector.truncate (p := p) (R := Γ(X, U)) (Nat.le_add_left k n)) := by
    rw [← SetLike.mem_coe, TruncatedWittVector.ker_truncate_eq_range_iterateVerschiebung]
    exact ⟨x, rfl⟩
  refine (X.truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply p _ U _).trans ?_
  exact (congrArg _ (X.truncatedWittVectorSheafIterateVerschiebung_hom_app_apply p n k U x)).trans
    (RingHom.mem_ker.1 hx :)

/-- Truncating $`V^k x \in WO_X` to its first {lean}`k` Witt coordinates gives zero. -/
@[reassoc (attr := simp)]
theorem wittVectorSheafIterateVerschiebung_wittVectorAddCommGrpSheafTruncate (k : ℕ) :
    X.wittVectorSheafIterateVerschiebung p k ≫ X.wittVectorAddCommGrpSheafTruncate p k = 0 := by
  ext ⟨U⟩ x
  have hx : (WittVector.verschiebung (p := p) (R := Γ(X, U)))^[k] x ∈
      RingHom.ker (WittVector.truncate k) :=
    (WittVector.mem_ker_truncate _ _).2 fun _ hi ↦
      WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  refine (X.wittVectorAddCommGrpSheafTruncate_hom_app_apply p k U _).trans ?_
  exact (congrArg _ (X.wittVectorSheafIterateVerschiebung_hom_app_apply p k U x)).trans
    (RingHom.mem_ker.1 hx :)

/-- $`V^k : W_nO_X \to W_{n+k}O_X` commutes with the truncations $`W_{n+k}O_X \to W_{m+k}O_X` and
$`W_nO_X \to W_mO_X` to the retained Witt coordinates. -/
@[reassoc (attr := simp)]
theorem truncatedWittVectorSheafIterateVerschiebung_truncatedWittVectorAddCommGrpSheafTruncate_add
    {m n : ℕ} (k : ℕ) (h : m + k ≤ n + k) :
    X.truncatedWittVectorSheafIterateVerschiebung p n k ≫
        X.truncatedWittVectorAddCommGrpSheafTruncate p h =
      X.truncatedWittVectorAddCommGrpSheafTruncate p (Nat.le_of_add_le_add_right h) ≫
        X.truncatedWittVectorSheafIterateVerschiebung p m k := by
  ext ⟨U⟩ x
  refine (X.truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply p _ U _).trans ?_
  refine (congrArg _
    (X.truncatedWittVectorSheafIterateVerschiebung_hom_app_apply p n k U x)).trans ?_
  refine (TruncatedWittVector.truncate_iterateVerschiebung k _ x).trans ?_
  exact ((X.truncatedWittVectorSheafIterateVerschiebung_hom_app_apply p m k U _).trans
    (congrArg _ (X.truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply p _ U x))).symm

/-- $`V^k : WO_X \to WO_X` followed by the truncation $`WO_X \to W_{n+k}O_X` is the truncation
$`WO_X \to W_nO_X` followed by $`V^k : W_nO_X \to W_{n+k}O_X`. -/
@[reassoc (attr := simp)]
theorem wittVectorSheafIterateVerschiebung_wittVectorAddCommGrpSheafTruncate_add (n k : ℕ) :
    X.wittVectorSheafIterateVerschiebung p k ≫ X.wittVectorAddCommGrpSheafTruncate p (n + k) =
      X.wittVectorAddCommGrpSheafTruncate p n ≫
        X.truncatedWittVectorSheafIterateVerschiebung p n k := by
  ext ⟨U⟩ x
  refine (X.wittVectorAddCommGrpSheafTruncate_hom_app_apply p _ U _).trans ?_
  refine (congrArg _ (X.wittVectorSheafIterateVerschiebung_hom_app_apply p k U x)).trans ?_
  refine (TruncatedWittVector.iterateVerschiebung_wittVector_truncate n k x).symm.trans ?_
  exact ((X.truncatedWittVectorSheafIterateVerschiebung_hom_app_apply p n k U _).trans
    (congrArg _ (X.wittVectorAddCommGrpSheafTruncate_hom_app_apply p n U x))).symm

end AlgebraicGeometry.Scheme
