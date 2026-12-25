/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TypeA.Presentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Type $`A` minimal coset representatives

On a finite reduced crystallographic root pairing $`(P, b)` of Cartan type $`A_n` over a commutative
domain of characteristic zero, a weight $`\lambda` that lies off every simple root wall
($`\langle \lambda, \alpha_i^\vee \rangle \ne 0` for all $`i` in the support of $`b`, so
$`\operatorname{wallIndices}(P, b, \mathrm{lam}) = \emptyset`; when $`\lambda` is dominant this
means $`\lambda` is regular and its stabilizer $`W_\lambda` is trivial) has all $`(n + 1)!` Weyl
group elements as minimal coset representatives.

This file lifts the marked Weyl group isomorphism {name}`RootPairing.typeAWeylGroupEquiv` to the
subtype of minimal coset representatives ({forward}`RootPairing.typeAMinimalCosetRepEquiv`),
transfers the Bruhat order along it and its inverse, and records the cardinality $`(n + 1)!`.

## Main definitions

* {forward}`RootPairing.typeAMinimalCosetRepEquiv`: Bruhat-preserving equivalence between minimal
  coset representatives for $`\operatorname{wallIndices}(P, b, \mathrm{lam})` in type $`A_n` (when
  $`\langle \lambda, \alpha_i^\vee \rangle \ne 0` for all $`i` in the support of $`b`) and
  {forward_lean}`Equiv.Perm (Fin (n + 1))`.

## Main results

* {forward}`RootPairing.typeAMinimalCosetRepEquiv_apply` and
  {forward}`RootPairing.coe_typeAMinimalCosetRepEquiv_symm`: defining evaluation lemmas relating
  {forward (full := RootPairing.typeAMinimalCosetRepEquiv)}`typeAMinimalCosetRepEquiv` to
  {name}`RootPairing.typeAWeylGroupEquiv`.
* {forward}`RootPairing.bruhatLE_typeAMinimalCosetRepEquiv_iff` and
  {forward}`RootPairing.bruhatLE_typeAMinimalCosetRepEquiv_symm_iff`:
  {forward (full := RootPairing.typeAMinimalCosetRepEquiv)}`typeAMinimalCosetRepEquiv` and its
  inverse preserve and reflect the Bruhat order.
* {forward}`RootPairing.card_minimalCosetRep_of_hasCartanType_A`: in type $`A_n` off all simple root
  walls, there are $`(n + 1)!` minimal coset representatives for
  $`\operatorname{wallIndices}(P, b, \mathrm{lam})`.

## References

* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, GTM 231, Springer (2005), §§2.2–2.5.
-/

public section

open TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {lam : M}

/-- On a root pairing of Cartan type $`A_n` at a weight $`\lambda` off all simple root walls
($`\langle \lambda, \alpha_i^\vee \rangle \ne 0` for all $`i` in the support of $`b`, so
{lean}`P.wallIndices b lam = ∅`; when $`\lambda` is dominant this means $`\lambda` is regular and
$`W_\lambda` is trivial), the minimal coset representatives for {lean}`P.wallIndices b lam` identify
with {lean}`Equiv.Perm (Fin (n + 1))` via {name}`RootPairing.typeAWeylGroupEquiv`. -/
noncomputable def typeAMinimalCosetRepEquiv {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    (hreg : ∀ i : b.support, P.coroot' i lam ≠ 0) :
    {w // (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w} ≃
      Equiv.Perm (Fin (n + 1)) where
  toFun u := P.typeAWeylGroupEquiv b e he u.val
  invFun σ := ⟨(P.typeAWeylGroupEquiv b e he).symm σ, by
    have hwall : P.wallIndices b lam = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ hreg i (mem_wallIndices.mp hi)
    simp [hwall]⟩
  left_inv u := Subtype.ext ((P.typeAWeylGroupEquiv b e he).symm_apply_apply u.val)
  right_inv σ := (P.typeAWeylGroupEquiv b e he).apply_symm_apply σ

/-- Applying {name}`typeAMinimalCosetRepEquiv` applies {name}`RootPairing.typeAWeylGroupEquiv` to
the underlying Weyl group element. -/
@[simp]
theorem typeAMinimalCosetRepEquiv_apply {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    (hreg : ∀ i : b.support, P.coroot' i lam ≠ 0)
    (u : {w // (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w}) :
    P.typeAMinimalCosetRepEquiv b e he hreg u = P.typeAWeylGroupEquiv b e he u.val :=
  (rfl)

/-- The underlying Weyl group element of {lean}`(P.typeAMinimalCosetRepEquiv b e he hreg).symm σ` is
{lean}`(P.typeAWeylGroupEquiv b e he).symm σ`. -/
@[simp]
theorem coe_typeAMinimalCosetRepEquiv_symm {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    (hreg : ∀ i : b.support, P.coroot' i lam ≠ 0) (σ : Equiv.Perm (Fin (n + 1))) :
    ((P.typeAMinimalCosetRepEquiv b e he hreg).symm σ).val =
      (P.typeAWeylGroupEquiv b e he).symm σ :=
  (rfl)

/-- {name}`typeAMinimalCosetRepEquiv` preserves and reflects the Bruhat order. -/
-- Fires before `typeAMinimalCosetRepEquiv_apply` unfolds the equivalence to `typeAWeylGroupEquiv`.
@[simp↓]
theorem bruhatLE_typeAMinimalCosetRepEquiv_iff {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    (hreg : ∀ i : b.support, P.coroot' i lam ≠ 0)
    {u v : {w // (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w}} :
    (permCoxeterSystem (n + 1)).BruhatLE
        (P.typeAMinimalCosetRepEquiv b e he hreg u)
        (P.typeAMinimalCosetRepEquiv b e he hreg v) ↔
      (weylCoxeterSystem P b).BruhatLE u.val v.val :=
  P.bruhatLE_typeAWeylGroupEquiv_iff b e he

/-- The inverse of {name}`typeAMinimalCosetRepEquiv` preserves and reflects the Bruhat order. -/
-- Fires before `coe_typeAMinimalCosetRepEquiv_symm` unfolds the inverse to `typeAWeylGroupEquiv`.
@[simp↓]
theorem bruhatLE_typeAMinimalCosetRepEquiv_symm_iff {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    (hreg : ∀ i : b.support, P.coroot' i lam ≠ 0)
    {σ τ : Equiv.Perm (Fin (n + 1))} :
    (weylCoxeterSystem P b).BruhatLE
        ((P.typeAMinimalCosetRepEquiv b e he hreg).symm σ).val
        ((P.typeAMinimalCosetRepEquiv b e he hreg).symm τ).val ↔
      (permCoxeterSystem (n + 1)).BruhatLE σ τ :=
  P.bruhatLE_typeAWeylGroupEquiv_symm_iff b e he

/-- On a root pairing of Cartan type $`A_n` at a weight $`\lambda` off all simple root walls, there
are $`(n + 1)!` minimal coset representatives for {lean}`P.wallIndices b lam`. -/
theorem card_minimalCosetRep_of_hasCartanType_A {n : ℕ} (hA : HasCartanType P b (.A n))
    (hreg : ∀ i : b.support, P.coroot' i lam ≠ 0) :
    Nat.card {w // (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w} =
      (n + 1).factorial := by
  obtain ⟨e, he⟩ := (hasCartanType_iff b (.A n)).mp hA
  rw [DynkinType.cartanMatrix_A] at he
  rw [Nat.card_congr (P.typeAMinimalCosetRepEquiv b e he hreg), Nat.card_perm, Nat.card_fin]
  simp

end RootPairing
