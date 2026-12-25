/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Basic
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of morphisms, equivalences, and automorphisms under scalar restriction

This file develops functorial restriction of morphisms, equivalences, and automorphisms of balanced
root pairings to the restriction $`\operatorname{restrictScalars'}(P, K)` (and
{name}`RootPairing.restrictScalars` of $`P` to $`K`).

## Main definitions

* {forward}`RootPairing.Hom.restrictScalars'` and {forward}`RootPairing.Equiv.restrictScalars'`:
  functorial restriction of morphisms and equivalences of balanced root pairings to
  the restriction $`\operatorname{restrictScalars'}(K)`.
* {forward}`RootPairing.Equiv.restrictScalars'Hom` (and
  {forward}`RootPairing.Equiv.restrictScalarsHom`): the group homomorphism from
  {name}`RootPairing.Aut` of $`P` to {name}`RootPairing.Aut` of {name}`RootPairing.restrictScalars'`
  of $`P` to $`K` restricting automorphisms to the $`K`-spans.

## Main results

* {forward}`RootPairing.Equiv.map_span_root`, {forward}`RootPairing.Equiv.map_span_coroot`: an
  equivalence of root pairings carries the $`K`-spans of the roots and of the coroots onto each
  other.
* {forward}`RootPairing.Hom.restrictScalars'_id`, {forward}`RootPairing.Hom.restrictScalars'_comp`,
  {forward}`RootPairing.Equiv.restrictScalars'_id`,
  {forward}`RootPairing.Equiv.restrictScalars'_comp`, and
  {forward}`RootPairing.Equiv.restrictScalars'_symm`: functoriality of restriction.
* {forward}`RootPairing.Equiv.restrictScalars'_reflection`: reflections of $`P` restrict to those of
  the restriction $`\operatorname{restrictScalars'}(P, K)`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §1.
* M. Demazure, A. Grothendieck (eds.), _Schémas en groupes III_ (SGA 3), Exposé XXI, §§1, 6.
-/

public section

open Function Set Submodule

namespace RootPairing

section HomEquiv

variable {ι ι₂ L M N M₂ N₂ : Type*} [Field L]
  [AddCommGroup M] [AddCommGroup N] [Module L M] [Module L N]
  [AddCommGroup M₂] [AddCommGroup N₂] [Module L M₂] [Module L N₂]
  {P : RootPairing ι L M N} {Q : RootPairing ι₂ L M₂ N₂}
  (K : Type*) [Field K] [Algebra K L]
  [Module K M] [Module K N] [IsScalarTower K L M] [IsScalarTower K L N]
  [Module K M₂] [Module K N₂] [IsScalarTower K L M₂] [IsScalarTower K L N₂]
  [P.IsBalanced] [Q.IsBalanced] [P.IsValuedIn K] [Q.IsValuedIn K]

/-- Restriction of a morphism of balanced root pairings to the restriction
$`\operatorname{restrictScalars'}(K)`. -/
noncomputable def Hom.restrictScalars' (f : P.Hom Q) :
    (P.restrictScalars' K).Hom (Q.restrictScalars' K) where
  weightMap := (f.weightMap.restrictScalars K).restrict fun _ hx ↦ by
    simpa only [LinearMap.restrictScalars_apply, rootSpan] using f.weightMap_mem_rootSpan hx
  coweightMap := (f.coweightMap.restrictScalars K).restrict fun _ hy ↦ by
    simpa only [LinearMap.restrictScalars_apply, corootSpan] using f.coweightMap_mem_corootSpan hy
  indexEquiv := f.indexEquiv
  weight_coweight_transpose := by
    ext y x
    apply FaithfulSMul.algebraMap_injective K L
    simpa using congr($f.weight_coweight_transpose (y : N₂) (x : M))
  root_weightMap := by
    ext i
    exact f.root_weightMap_apply P Q i
  coroot_coweightMap := by
    ext j
    exact f.coroot_coweightMap_apply P Q j

/-- The weight map of {lean}`f.restrictScalars' K` is the restriction of {lean}`f.weightMap`. -/
@[simp]
theorem Hom.coe_weightMap_restrictScalars' (f : P.Hom Q) (x : span K (range P.root)) :
    ((f.restrictScalars' K).weightMap x : M₂) = f.weightMap x :=
  (rfl)

/-- The coweight map of {lean}`f.restrictScalars' K` is the restriction of {lean}`f.coweightMap`. -/
@[simp]
theorem Hom.coe_coweightMap_restrictScalars' (f : P.Hom Q) (y : span K (range Q.coroot)) :
    ((f.restrictScalars' K).coweightMap y : N) = f.coweightMap y :=
  (rfl)

/-- {name}`Hom.restrictScalars'` preserves the root-index equivalence. -/
@[simp]
theorem Hom.indexEquiv_restrictScalars' (f : P.Hom Q) :
    (f.restrictScalars' K).indexEquiv = f.indexEquiv :=
  (rfl)

/-- {name}`Hom.restrictScalars'` sends the identity morphism to the identity morphism. -/
@[simp]
theorem Hom.restrictScalars'_id :
    (Hom.id P).restrictScalars' K = Hom.id (P.restrictScalars' K) := by
  ext <;> rfl

/-- {name}`Hom.restrictScalars'` commutes with composition of morphisms. -/
@[simp]
theorem Hom.restrictScalars'_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [AddCommGroup N₃]
    [Module L M₃] [Module L N₃] {S : RootPairing ι₃ L M₃ N₃} [Module K M₃] [Module K N₃]
    [IsScalarTower K L M₃] [IsScalarTower K L N₃] [S.IsBalanced] [S.IsValuedIn K]
    (g : Q.Hom S) (f : P.Hom Q) :
    (Hom.comp g f).restrictScalars' K =
      Hom.comp (g.restrictScalars' K) (f.restrictScalars' K) := by
  ext <;> rfl

omit [Module K N] [IsScalarTower K L N] [Module K N₂] [IsScalarTower K L N₂] [P.IsBalanced]
  [Q.IsBalanced] [P.IsValuedIn K] [Q.IsValuedIn K] in
/-- An equivalence of root pairings carries the {lean}`K`-span of the roots onto the {lean}`K`-span
of the roots. -/
theorem Equiv.map_span_root (e : P.Equiv Q) :
    (span K (range P.root)).map (e.weightEquiv.restrictScalars K : M →ₗ[K] M₂) =
      span K (range Q.root) := by
  rw [Submodule.map_span, ← Set.range_comp]
  have h : (e.weightEquiv.restrictScalars K : M →ₗ[K] M₂) ∘ P.root = Q.root ∘ e.indexEquiv :=
    funext fun i ↦ by simp [Hom.root_weightMap_apply]
  rw [h, EquivLike.range_comp]

omit [Module K M] [IsScalarTower K L M] [Module K M₂] [IsScalarTower K L M₂] [P.IsBalanced]
  [Q.IsBalanced] [P.IsValuedIn K] [Q.IsValuedIn K] in
/-- An equivalence of root pairings carries the {lean}`K`-span of the coroots of its target onto the
{lean}`K`-span of the coroots of its source. -/
theorem Equiv.map_span_coroot (e : P.Equiv Q) :
    (span K (range Q.coroot)).map (e.coweightEquiv.restrictScalars K : N₂ →ₗ[K] N) =
      span K (range P.coroot) := by
  rw [Submodule.map_span, ← Set.range_comp]
  have h : (e.coweightEquiv.restrictScalars K : N₂ →ₗ[K] N) ∘ Q.coroot =
      P.coroot ∘ e.indexEquiv.symm :=
    funext fun i ↦ by simp [Hom.coroot_coweightMap_apply]
  rw [h, EquivLike.range_comp]

/-- Restriction of an equivalence of balanced root pairings to the restriction
$`\operatorname{restrictScalars'}(K)`. -/
noncomputable def Equiv.restrictScalars' (e : P.Equiv Q) :
    (P.restrictScalars' K).Equiv (Q.restrictScalars' K) :=
  { e.toHom.restrictScalars' K with
    bijective_weightMap :=
      ((e.weightEquiv.restrictScalars K).ofSubmodules _ _ (e.map_span_root K)).bijective
    bijective_coweightMap :=
      ((e.coweightEquiv.restrictScalars K).ofSubmodules _ _ (e.map_span_coroot K)).bijective }

/-- The underlying morphism of {lean}`e.restrictScalars' K` is {lean}`e.toHom.restrictScalars' K`.
-/
@[simp]
theorem Equiv.toHom_restrictScalars' (e : P.Equiv Q) :
    (e.restrictScalars' K).toHom = e.toHom.restrictScalars' K :=
  (rfl)

/-- The weight equivalence of {lean}`e.restrictScalars' K` is the restriction of
{lean}`e.weightEquiv`. -/
theorem Equiv.coe_weightEquiv_restrictScalars' (e : P.Equiv Q) (x : span K (range P.root)) :
    ((e.restrictScalars' K).weightEquiv x : M₂) = e.weightEquiv x :=
  (rfl)

/-- The coweight equivalence of {lean}`e.restrictScalars' K` is the restriction of
{lean}`e.coweightEquiv`. -/
theorem Equiv.coe_coweightEquiv_restrictScalars' (e : P.Equiv Q) (y : span K (range Q.coroot)) :
    ((e.restrictScalars' K).coweightEquiv y : N) = e.coweightEquiv y :=
  (rfl)

-- Not `@[simp]`: `Equiv.toHom_restrictScalars'` and `Hom.indexEquiv_restrictScalars'` are
-- `@[simp]`, so `simp` already reduces the LHS to `e.toHom.indexEquiv` (`simpNF`).
/-- {name}`Equiv.restrictScalars'` preserves the root-index equivalence. -/
theorem Equiv.indexEquiv_restrictScalars' (e : P.Equiv Q) :
    (e.restrictScalars' K).indexEquiv = e.indexEquiv :=
  (rfl)

/-- {name}`Equiv.restrictScalars'` sends the identity equivalence to the identity equivalence. -/
@[simp]
theorem Equiv.restrictScalars'_id :
    (Equiv.id P).restrictScalars' K = Equiv.id (P.restrictScalars' K) := by
  ext <;> rfl

/-- {name}`Equiv.restrictScalars'` commutes with composition of equivalences. -/
@[simp]
theorem Equiv.restrictScalars'_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [AddCommGroup N₃]
    [Module L M₃] [Module L N₃] {S : RootPairing ι₃ L M₃ N₃} [Module K M₃] [Module K N₃]
    [IsScalarTower K L M₃] [IsScalarTower K L N₃] [S.IsBalanced] [S.IsValuedIn K]
    (g : Q.Equiv S) (f : P.Equiv Q) :
    (Equiv.comp g f).restrictScalars' K =
      Equiv.comp (g.restrictScalars' K) (f.restrictScalars' K) := by
  ext <;> rfl

/-- {name}`Equiv.restrictScalars'` commutes with inversion of equivalences. -/
@[simp]
theorem Equiv.restrictScalars'_symm (e : P.Equiv Q) :
    (Equiv.symm P Q e).restrictScalars' K =
      Equiv.symm (P.restrictScalars' K) (Q.restrictScalars' K) (e.restrictScalars' K) := by
  refine Equiv.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun y ↦ ?_) rfl
  · refine (e.restrictScalars' K).bijective_weightMap.1 ?_
    rw [Equiv.inv_weightMap, LinearEquiv.coe_toLinearMap,
      (e.restrictScalars' K).weightMap_weightEquiv_symm]
    exact Subtype.ext (by simp [Equiv.toHom_restrictScalars'])
  · refine (e.restrictScalars' K).bijective_coweightMap.1 ?_
    rw [Equiv.inv_coweightMap, LinearEquiv.coe_toLinearMap,
      (e.restrictScalars' K).coweightMap_coweightEquiv_symm]
    exact Subtype.ext (by simp [Equiv.toHom_restrictScalars'])

end HomEquiv

section Aut

variable {ι L M N : Type*} [Field L] [AddCommGroup M] [AddCommGroup N] [Module L M] [Module L N]
  (P : RootPairing ι L M N) (K : Type*) [Field K] [Algebra K L]
  [Module K M] [Module K N] [IsScalarTower K L M] [IsScalarTower K L N]
  [P.IsBalanced]

section Valued

variable [P.IsValuedIn K]

/-- The group homomorphism restricting automorphisms of {lean}`P` to automorphisms of
{lean}`P.restrictScalars' K`. -/
noncomputable def Equiv.restrictScalars'Hom : P.Aut →* (P.restrictScalars' K).Aut where
  toFun g := g.restrictScalars' K
  map_one' := Equiv.restrictScalars'_id K
  map_mul' g h := Equiv.restrictScalars'_comp K g h

/-- {name}`Equiv.restrictScalars'Hom` evaluates to {name}`Equiv.restrictScalars'`. -/
@[simp]
theorem Equiv.restrictScalars'Hom_apply (g : P.Aut) :
    Equiv.restrictScalars'Hom P K g = g.restrictScalars' K :=
  (rfl)

/-- The action of {lean}`g.restrictScalars' K` on {lean}`span K (range P.root)` is the restriction
of the action of {lean}`g` on {lean}`M`. -/
@[simp]
theorem coe_restrictScalars'_smul (g : P.Aut) (x : span K (range P.root)) :
    ((g.restrictScalars' K • x : span K (range P.root)) : M) = g • (x : M) :=
  (rfl)

/-- {name}`Equiv.restrictScalars'` sends each reflection automorphism of {lean}`P` to the
corresponding reflection automorphism of {lean}`P.restrictScalars' K`. -/
@[simp]
theorem Equiv.restrictScalars'_reflection (i : ι) :
    (Equiv.reflection P i).restrictScalars' K =
      Equiv.reflection (P.restrictScalars' K) i := by
  refine Equiv.ext (LinearMap.ext fun x ↦ Subtype.ext ?_) (LinearMap.ext fun y ↦ Subtype.ext ?_) rfl
  · simp [← Equiv.weightEquiv_apply]
  · simp [← Equiv.coweightEquiv_apply]

end Valued

/-- Restriction of automorphisms for a crystallographic balanced root pairing. -/
noncomputable abbrev Equiv.restrictScalarsHom [P.IsCrystallographic] :
    P.Aut →* (P.restrictScalars K).Aut :=
  have := IsValuedIn.trans P K ℤ
  Equiv.restrictScalars'Hom P K

end Aut

end RootPairing
