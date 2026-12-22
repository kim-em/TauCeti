/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Torsion
public import TauCeti.Algebra.Homology.Ext.Total
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.Torsion.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphism actions and transfer injectivity for $`\operatorname{Ext}` and
{name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`

In an abelian category $`C` with {name (full := CategoryTheory.HasExt)}`HasExt` (at universe $`w`)
for $`C`, pulling back Mathlib's $`\operatorname{End} Y`-action along a ring homomorphism
$`\rho : k \to \operatorname{End} Y` from a characteristic-zero division semiring $`k` (via
{name}`HasUniqueDiv.of_ringHom`) shows that $`\operatorname{Ext}^n(X, Y)` and
$`\operatorname{TotalExt}(X, Y)` have unique division. Combined with additivity of
{name (full := CategoryTheory.Abelian.Ext.mk₀)}`Ext.mk₀`, we obtain transfer injectivity on
$`\operatorname{Ext}` and {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`: if
$`\nu \gg \alpha = n \cdot l`, precomposition by $`l` is injective, and $`n \cdot \cdot` is
injective on $`\operatorname{Ext}^m(N, F)` (resp.
{name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt` of $`N` and $`F`) — for instance when
$`n \ne 0` under unique division from an endomorphism action on $`F` — then precomposition by
$`\alpha` is injective.

## Main results

* {forward}`CategoryTheory.Abelian.Ext.hasUniqueDiv_of_endHom`,
  {forward}`CategoryTheory.Abelian.TotalExt.hasUniqueDiv_of_endHom`: unique division of
  $`\operatorname{Ext}` and {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt` when a
  characteristic-zero division semiring acts on the target.
* {forward}`CategoryTheory.Abelian.Ext.precomp_mk₀_precomp_mk₀_of_comp_eq_nsmul`: the identity
  $`\nu^* \circ \alpha^* = n \cdot l^*` behind the transfer argument on $`\operatorname{Ext}`.
* {forward}`CategoryTheory.Abelian.Ext.precomp_mk₀_injective_of_comp_eq_nsmul`,
  {forward}`CategoryTheory.Abelian.Ext.precomp_mk₀_injective_of_comp_eq_nsmul_of_endHom`,
  {forward}`CategoryTheory.Abelian.TotalExt.mk₀_comp_injective_of_comp_eq_nsmul`: transfer
  injectivity on $`\operatorname{Ext}` and
  {name (full := CategoryTheory.Abelian.TotalExt)}`TotalExt`.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Ch. 3.
* [grh-lean](https://github.com/lsernau/grh-lean) (commit cf8d57980d503952316f62ee86a46790e7d60e8c;
  Apache 2.0, Copyright 2026 Anthropic, PBC), files
  src/Lib/Cohomology/PointClass/ProjectiveSpace.lean (the source's transfer injectivity lemma for
  maps on H) and src/Lib/Cohomology/Hodge/CupProduct.lean (the source's lemma expressing scalar
  multiplication on TotalH as a composition, the source's lemma on composition with a scalar
  multiple in TotalH).
-/

public section

open CategoryTheory

universe w v u
namespace CategoryTheory.Abelian
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace Ext
variable {X Y N' N Q F : C}

/-- If a characteristic-zero division semiring acts on {lean}`Y`, then $`\operatorname{Ext}^n(X, Y)`
has unique division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionSemiring k] [CharZero k]
    (ρ : k →+* End Y) (n : ℕ) : HasUniqueDiv (Ext.{w} X Y n) :=
  HasUniqueDiv.of_ringHom (R := End Y) ρ

/-- If $`\nu \gg \alpha = n \cdot l`, precomposing with {lean}`α` then {lean}`ν` equals {lean}`n`
times precomposing with {lean}`l`. -/
lemma precomp_mk₀_precomp_mk₀_of_comp_eq_nsmul {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n : ℕ}
    (h_comp : ν ≫ α = n • l) (m : ℕ) (x : Ext.{w} N F m) :
    (Ext.mk₀ ν).precomp F (zero_add m) ((Ext.mk₀ α).precomp F (zero_add m) x) =
      n • (Ext.mk₀ l).precomp F (zero_add m) x := by
  have h : (Ext.mk₀ (ν ≫ α)).precomp F (zero_add m) x =
      (Ext.mk₀ (n • l)).precomp F (zero_add m) x := by rw [h_comp]
  rw [Ext.precomp_mk₀_comp, Function.comp_apply] at h
  rw [h, Ext.mk₀_nsmul]
  exact Ext.nsmul_comp n (Ext.mk₀ l) x (zero_add m)

/-- Transfer injectivity for contravariant {name}`Ext`: if $`\nu \gg \alpha = n \cdot l`,
precomposition with {lean}`l` is injective on $`\operatorname{Ext}^m(-, F)`, and $`n \cdot \cdot` is
injective on $`\operatorname{Ext}^m(N, F)`, then precomposition with {lean}`α` is injective on
$`\operatorname{Ext}^m(-, F)`. -/
lemma precomp_mk₀_injective_of_comp_eq_nsmul {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n m : ℕ}
    (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m)))
    (hn : Function.Injective (fun x : Ext.{w} N F m ↦ n • x)) :
    Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) := by
  have hcomp :
      ((Ext.mk₀ ν).precomp F (zero_add m)) ∘ ((Ext.mk₀ α).precomp F (zero_add m)) =
        ((Ext.mk₀ l).precomp F (zero_add m)) ∘ (fun x : Ext.{w} N F m ↦ n • x) := by
    funext x
    exact (precomp_mk₀_precomp_mk₀_of_comp_eq_nsmul h_comp m x).trans
      (map_nsmul ((Ext.mk₀ l).precomp F (zero_add m)) n x).symm
  exact Function.Injective.of_comp (hcomp ▸ hl.comp hn)

/-- Transfer injectivity when a characteristic-zero division semiring acts on {lean}`F`. -/
lemma precomp_mk₀_injective_of_comp_eq_nsmul_of_endHom {k : Type*} [DivisionSemiring k] [CharZero k]
    (ρ : k →+* End F) {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N} {n m : ℕ}
    (hn : n ≠ 0) (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective ((Ext.mk₀ l).precomp F (zero_add m))) :
    Function.Injective ((Ext.mk₀ α).precomp F (zero_add m)) := by
  have _ := hasUniqueDiv_of_endHom (X := N) ρ m
  exact precomp_mk₀_injective_of_comp_eq_nsmul h_comp hl (nsmul_right_injective hn)

end Ext

namespace TotalExt

variable {X Y : C}

/-- If a characteristic-zero division semiring acts on {lean}`Y`, then {lean}`TotalExt X Y` has
unique division. -/
lemma hasUniqueDiv_of_endHom {k : Type*} [DivisionSemiring k] [CharZero k]
    (ρ : k →+* End Y) : HasUniqueDiv (TotalExt.{w} X Y) :=
  HasUniqueDiv.of_ringHom (R := End Y) ρ

/-- Transfer injectivity for contravariant {name}`TotalExt`: if $`\nu \gg \alpha = n \cdot l`,
precomposition with {lean}`l` is injective on {name}`TotalExt`$`(-,` {lean}`F`$`)`, and
$`n \cdot \cdot` is injective on {lean}`TotalExt N F`, then precomposition with {lean}`α` is
injective on {name}`TotalExt`$`(-,` {lean}`F`$`)`. -/
lemma mk₀_comp_injective_of_comp_eq_nsmul {Q N' N F : C} {α : N' ⟶ N} {ν : Q ⟶ N'} {l : Q ⟶ N}
    {n : ℕ} (h_comp : ν ≫ α = n • l)
    (hl : Function.Injective (TotalExt.comp (Z := F) (TotalExt.mk₀.{w} l)))
    (hn : Function.Injective (fun x : TotalExt.{w} N F ↦ n • x)) :
    Function.Injective (TotalExt.comp (Z := F) (TotalExt.mk₀.{w} α)) := by
  have hcomp :
      TotalExt.comp (Z := F) (TotalExt.mk₀.{w} ν) ∘
        TotalExt.comp (Z := F) (TotalExt.mk₀.{w} α) =
        TotalExt.comp (Z := F) (TotalExt.mk₀.{w} l) ∘ (fun x : TotalExt.{w} N F ↦ n • x) := by
    funext x
    simp only [Function.comp_apply]
    rw [← TotalExt.comp_assoc, TotalExt.mk₀_comp_mk₀, h_comp, TotalExt.mk₀_nsmul, map_nsmul,
      AddMonoidHom.nsmul_apply, ← map_nsmul]
  exact Function.Injective.of_comp (hcomp ▸ hl.comp hn)

end TotalExt

end CategoryTheory.Abelian
