/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Hom.Basic
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Basic
import TauCeti.RingTheory.FormalGroup.AddInv
import TauCeti.RingTheory.FormalGroup.Obstruction
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric 2-cocycles of a formal group law

Let $`F` be a formal group law over a commutative ring $`R`. A power series $`\Phi(X, Y)` is a
*symmetric 2-cocycle* of $`F` ({forward}`FormalGroup.IsSymmetricCocycle`) if
$`\Phi(Y, X) = \Phi(X, Y)` and

  $`\Phi(X, Y) + \Phi(F(X, Y), Z) = \Phi(X, F(Y, Z)) + \Phi(Y, Z)`.

These are the symmetric 2-cocycles of the formal group $`F` with coefficients in the additive group
$`R`, as in Lubin and Tate. The cocycle identity is that of Lazard's additive 2-cocycles
({name}`MvPolynomial.IsAddCocycle₂`), with the additive law $`X + Y` replaced by $`F` and
polynomials by power series. They are closed under sums and scalar multiples.

The *coboundary* of a power series $`g` is its additivity defect $`g(F(X, Y)) - g(X) - g(Y)`, the
homomorphism defect {name}`FormalGroup.homDefect` of $`g` from $`F` towards the additive law
$`\mathbb{G}_a`
({name}`FormalGroup.homDefect_𝔾ₐ`). For commutative $`F` every coboundary is a symmetric 2-cocycle
({forward}`FormalGroup.isSymmetricCocycle_homDefect_𝔾ₐ`), and the leading term of any symmetric
2-cocycle without constant term is a multiple of the Lazard cocycle $`C_n`
({forward}`FormalGroup.IsSymmetricCocycle.exists_homogeneousComponent_eq_smul_lazardCocycle`).

Lubin and Tate describe the first-order deformations of $`F` by symmetric 2-cocycles modulo
coboundaries. For a law of finite height in characteristic $`p`, the degrees in which a symmetric
2-cocycle can fail to be a coboundary are determined in
{module -checked}`TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Height`.

## Main definitions

* {forward}`FormalGroup.IsSymmetricCocycle`: symmetric 2-cocycles of a formal group law.

## Main results

* {forward}`FormalGroup.IsSymmetricCocycle.add`, {forward}`FormalGroup.IsSymmetricCocycle.smul`, and
  their consequences: symmetric 2-cocycles are closed under sums and scalar multiples, and $`-\Phi`
  is a symmetric 2-cocycle exactly when $`\Phi` is
  ({forward}`FormalGroup.IsSymmetricCocycle.neg_iff`).
* {forward}`FormalGroup.isSymmetricCocycle_homDefect_𝔾ₐ`: coboundaries of a commutative formal group
  law are symmetric 2-cocycles.
* {forward}`FormalGroup.IsSymmetricCocycle.exists_homogeneousComponent_eq_smul_lazardCocycle`: the
  degree-$`n` part of a symmetric 2-cocycle vanishing below degree $`n \ne 0` is a multiple of
  $`C_n`.

## References

* J. Lubin and J. Tate, _Formal moduli for one-parameter formal Lie groups_, Bull. Soc. Math.
  France 94 (1966), §1.
* M. Lazard, _Sur les groupes de Lie formels à un paramètre_, Bull. Soc. Math. France 83 (1955).
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {R : Type*} [CommRing R] (F : FormalGroup R)

/-- A *symmetric 2-cocycle* of the formal group law {lean}`F`, with coefficients in the additive
group: a power series $`\Phi(X, Y)` with $`\Phi(Y, X) = \Phi(X, Y)` and
$`\Phi(X, Y) + \Phi(F(X, Y), Z) = \Phi(X, F(Y, Z)) + \Phi(Y, Z)`. -/
structure IsSymmetricCocycle (Φ : MvPowerSeries (Fin 2) R) : Prop where
  /-- Symmetry: $`\Phi(Y, X) = \Phi(X, Y)`. -/
  subst_swap : Φ.subst ![X 1, X 0] = Φ
  /-- The 2-cocycle identity $`\Phi(X, Y) + \Phi(F(X, Y), Z) = \Phi(X, F(Y, Z)) + \Phi(Y, Z)`. -/
  subst_add_subst_eq : Φ.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1] +
      Φ.subst ![F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2] =
    Φ.subst ![X 0, F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]] +
      Φ.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]

namespace IsSymmetricCocycle

variable {F} {Φ Ψ : MvPowerSeries (Fin 2) R}

/-- Zero is a symmetric 2-cocycle. -/
@[simp]
theorem zero : F.IsSymmetricCocycle 0 := by
  have h0 {τ : Type} (a : Fin 2 → MvPowerSeries τ R) :
      (0 : MvPowerSeries (Fin 2) R).subst a = 0 := by
    rw [← MvPolynomial.coe_zero, subst_coe, map_zero]
  exact ⟨h0 _, by rw [h0, h0, h0, h0]⟩

/-- The sum of symmetric 2-cocycles is a symmetric 2-cocycle. -/
theorem add (hΦ : F.IsSymmetricCocycle Φ) (hΨ : F.IsSymmetricCocycle Ψ) :
    F.IsSymmetricCocycle (Φ + Ψ) where
  subst_swap := by
    rw [subst_add .X_X, hΦ.subst_swap, hΨ.subst_swap]
  subst_add_subst_eq := by
    rw [subst_add .X_X, subst_add (.cons_subst_zero_left 0 1 2 F.zero_constantCoeff),
      subst_add (.cons_subst_zero_right 0 1 2 F.zero_constantCoeff), subst_add .X_X]
    linear_combination hΦ.subst_add_subst_eq + hΨ.subst_add_subst_eq

/-- A scalar multiple of a symmetric 2-cocycle is a symmetric 2-cocycle. -/
theorem smul (hΦ : F.IsSymmetricCocycle Φ) (c : R) : F.IsSymmetricCocycle (c • Φ) where
  subst_swap := by
    rw [subst_smul .X_X, hΦ.subst_swap]
  subst_add_subst_eq := by
    rw [subst_smul .X_X, subst_smul (.cons_subst_zero_left 0 1 2 F.zero_constantCoeff),
      subst_smul (.cons_subst_zero_right 0 1 2 F.zero_constantCoeff), subst_smul .X_X,
      ← smul_add, ← smul_add,
      hΦ.subst_add_subst_eq]

/-- The negative of a symmetric 2-cocycle is a symmetric 2-cocycle. -/
theorem neg (hΦ : F.IsSymmetricCocycle Φ) : F.IsSymmetricCocycle (-Φ) := by
  simpa using hΦ.smul (-1)

/-- $`-\Phi` is a symmetric 2-cocycle exactly when {lean}`Φ` is. -/
@[simp]
theorem neg_iff : F.IsSymmetricCocycle (-Φ) ↔ F.IsSymmetricCocycle Φ :=
  ⟨fun h ↦ by simpa using h.neg, neg⟩

/-- The difference of symmetric 2-cocycles is a symmetric 2-cocycle. -/
theorem sub (hΦ : F.IsSymmetricCocycle Φ) (hΨ : F.IsSymmetricCocycle Ψ) :
    F.IsSymmetricCocycle (Φ - Ψ) := by
  simpa only [sub_eq_add_neg] using hΦ.add hΨ.neg

/-- A finite sum of symmetric 2-cocycles is a symmetric 2-cocycle. -/
theorem sum {ι : Type*} {s : Finset ι} {Φ : ι → MvPowerSeries (Fin 2) R}
    (hΦ : ∀ i ∈ s, F.IsSymmetricCocycle (Φ i)) : F.IsSymmetricCocycle (∑ i ∈ s, Φ i) :=
  Finset.sum_induction Φ F.IsSymmetricCocycle (fun _ _ ↦ add) zero hΦ

/-- *Leading terms of symmetric 2-cocycles.* If a symmetric 2-cocycle {lean}`Φ` vanishes below
degree $`n \ne 0`, its degree-{lean}`n` part is a multiple $`c C_n` of the Lazard cocycle. -/
theorem exists_homogeneousComponent_eq_smul_lazardCocycle (hΦ : F.IsSymmetricCocycle Φ) {n : ℕ}
    (hn : n ≠ 0) (hΦn : n ≤ Φ.order) :
    ∃ c : R, homogeneousComponent n Φ = ↑(c • TauCeti.lazardCocycle n R) := by
  refine F.exists_homogeneousComponent_eq_smul_lazardCocycle hn hΦn hΦ.subst_swap ?_
  rw [hΦ.subst_add_subst_eq, add_sub_cancel_left, sub_self, order_zero]
  exact le_top

end IsSymmetricCocycle

/-- *Coboundaries are cocycles.* For a commutative formal group law {lean}`F`, the coboundary
$`g(F(X, Y)) - g(X) - g(Y)` of any power series {lean}`g` is a symmetric 2-cocycle of {lean}`F`. -/
theorem isSymmetricCocycle_homDefect_𝔾ₐ [F.IsComm] (g : PowerSeries R) :
    F.IsSymmetricCocycle (F.homDefect 𝔾ₐ g) where
  subst_swap := by
    have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
    rw [subst_homDefect_𝔾ₐ F g (hX 1) (hX 0), F.comm' (hX 1) (hX 0), finTwo_X_eq_X, subst_self,
      homDefect_𝔾ₐ]
    simp only [id]
    ring
  subst_add_subst_eq := by
    have hX (i : Fin 3) := PowerSeries.HasSubst.X (S := R) i
    rw [subst_homDefect_𝔾ₐ F g (hX 0) (hX 1),
      subst_homDefect_𝔾ₐ F g (F.hasSubst_subst_pair (hX 0) (hX 1)) (hX 2),
      subst_homDefect_𝔾ₐ F g (hX 0) (F.hasSubst_subst_pair (hX 1) (hX 2)),
      subst_homDefect_𝔾ₐ F g (hX 1) (hX 2), F.assoc' (hX 0) (hX 1) (hX 2)]
    ring

end FormalGroup
