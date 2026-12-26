/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Simple
public import TauCeti.CategoryTheory.Monoidal.Rigid.Simple
public import TauCeti.RepresentationTheory.Character.Basic
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic
public import TauCeti.RepresentationTheory.FDRep.Invariants
public import TauCeti.RepresentationTheory.FDRep.Pivotal
public import TauCeti.RepresentationTheory.Simple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius–Schur indicators in $`\operatorname{FDRep}(k, G)`

We compute the Ng–Schauenburg Frobenius–Schur indicators of a finite-dimensional representation $`V`
in {name}`FDRep` $`k` $`G` equipped with the standard spherical structure
({module}`TauCeti.RepresentationTheory.FDRep.Pivotal`) when $`G` is finite and $`|G|` is invertible
in $`k`: for every $`n : \mathbb{N}+`,

{lean}`∀ {k : Type} {G : Type} [Field k] [Group G] [Fintype G] [Invertible (Nat.card G : k)] (V : FDRep k G) (n : ℕ+), TauCeti.frobeniusSchurIndicator k V n = (Nat.card G : k)⁻¹ * ∑ g : G, V.character (g ^ (n : ℕ))`
({forward}`FDRep.frobeniusSchurIndicator_fdRep`).

Specializing to $`n = 2` shows that the categorical second Frobenius–Schur indicator agrees with the
representation-theoretic indicator $`\nu(V) = |G|^{-1} \sum_{g} \chi_V(g^2)`
({forward}`FDRep.frobeniusSchurIndicator_fdRep_two`). Combining this identification with the
categorical trichotomy in {module}`TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Simple`
yields the self-duality criterion $`\nu(V) \neq 0 \iff V \cong V^\vee` (an isomorphism in
{name}`FDRep` $`k` $`G`) and the
$`\{1, 0, -1\}` trichotomy for any simple $`V` in {name}`FDRep` $`k` $`G` over an algebraically
closed field in which $`|G|` is invertible (including characteristic $`2` when $`|G|` is odd).

Note that invertibility of $`|G|` in $`k` is genuinely required to equate the categorical indicator
with the character average: for $`G = C_2` and $`k = \mathbb{F}_2`, the trivial $`1`-dimensional
representation has $`\dim_k \operatorname{Hom}(\mathbb{1}, V \otimes V) = 1` and identity rotation,
so its categorical indicator is $`1`, whereas $`|G|^{-1}` vanishes in $`\mathbb{F}_2`.

## Main results

* {forward}`FDRep.frobeniusSchurIndicator_fdRep`:
  $`\nu_n(V) = |G|^{-1} \sum_{g \in G} \chi_V(g^{n})` for an instance {name}`Invertible` stating
  that $`|G|` is invertible in $`k` (and {forward}`FDRep.frobeniusSchurIndicator_fdRep_of_charZero`
  without an explicit invertibility hypothesis in characteristic zero).
* {forward}`FDRep.frobeniusSchurIndicator_fdRep_eq_zero_iff_of_coprime`: for a simple $`V` and $`n`
  coprime to $`|G|`, the categorical $`n`-th indicator is $`0` exactly when the character of $`V` is
  nontrivial.
* {forward}`FDRep.frobeniusSchurIndicator_fdRep_two`,
  {forward}`Representation.frobeniusSchurIndicator_fdRepOf_two`, and
  {forward}`Representation.frobeniusSchurIndicator_fdRep_ofShrink_two`: agreement of the categorical
  $`n = 2` indicator with {name}`FDRep.frobeniusSchurIndicator` and
  {name}`TauCeti.Representation.frobeniusSchurIndicator`.
* {forward}`FDRep.frobeniusSchurIndicator_eq_one_or_eq_zero_or_eq_neg_one`,
  {forward}`FDRep.frobeniusSchurIndicator_ne_zero_iff`, and
  {forward}`FDRep.frobeniusSchurIndicator_eq_zero_iff`: categorical trichotomy and self-duality
  criterion for simple representations whenever $`|G|` is invertible in an algebraically closed
  field $`k`.

## References

* S.-H. Ng, P. Schauenburg, _Higher Frobenius–Schur indicators for pivotal categories_, in
  _Hopf algebras and generalizations_, Contemp. Math. *441* (2007), 63–90, §§4–5
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §4.7
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe u v w

namespace FDRep

section Indicator

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]

/-- In {lean}`FDRep k G` with its standard spherical structure, the {lean}`n`-th Frobenius–Schur
indicator of {lean}`V` equals {lean}`(Nat.card G : k)⁻¹ * ∑ g : G, V.character (g ^ (n : ℕ))`
whenever $`|G|` is invertible in {lean}`k`. -/
theorem frobeniusSchurIndicator_fdRep [Invertible (Nat.card G : k)] (V : FDRep k G) (n : ℕ+) :
    TauCeti.frobeniusSchurIndicator k V n =
      (Nat.card G : k)⁻¹ * ∑ g : G, V.character (g ^ (n : ℕ)) := by
  rw [frobeniusSchurIndicator_eq_trace_rightComp, FDRep.trace_rightComp_tensorUnit]
  refine congrArg ((Nat.card G : k)⁻¹ * ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
  have htr := congrArg (fun ψ : 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) ↦ ψ.hom.hom 1)
    (Action.trace_ρ_comp_tensorPowShiftIso_hom V g n.natPred)
  simp only [FGModuleCat.trace_hom_hom_one, FGModuleCat.hom_hom_comp, FDRep.hom_hom_action_ρ,
    PNat.natPred_add_one] at htr
  exact htr

/-- In characteristic zero, $`|G|` is automatically invertible in {lean}`k`, so the {lean}`n`-th
categorical Frobenius–Schur indicator of {lean}`V : FDRep k G` is
$`|G|^{-1}` times {lean}`∑ g : G, V.character (g ^ (n : ℕ))`. -/
theorem frobeniusSchurIndicator_fdRep_of_charZero [CharZero k] (V : FDRep k G) (n : ℕ+) :
    TauCeti.frobeniusSchurIndicator k V n =
      (Nat.card G : k)⁻¹ * ∑ g : G, V.character (g ^ (n : ℕ)) := by
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact frobeniusSchurIndicator_fdRep V n

end Indicator

section Coprime

variable {k : Type u} {G : Type v} [Field k] [Group G] [Invertible (Nat.card G : k)]

/-- *The categorical {lean}`n`-th Frobenius-Schur indicator of a simple object of {lean}`FDRep k G`,
for {lean}`n` coprime to $`|G|`, is $`0` exactly when its character is nontrivial.* For a group of
odd order this applies to the second indicator ($`n = 2`, via {name}`Odd.coprime_two_right`); for
instance, each of the two nontrivial one-dimensional representations of $`C_3` has categorical
second indicator $`0`. -/
theorem frobeniusSchurIndicator_fdRep_eq_zero_iff_of_coprime (V : FDRep k G)
    [CategoryTheory.Simple V] {n : ℕ+} (hn : (Nat.card G).Coprime n) :
    TauCeti.frobeniusSchurIndicator k V n = 0 ↔ V.character ≠ fun _ => 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h =>
    Invertible.ne_zero (Nat.card G : k) (by rw [h, Nat.cast_zero])
  let _ : Fintype G := Fintype.ofFinite G
  have := isIrreducible_of_simple V
  rw [frobeniusSchurIndicator_fdRep V n]
  simpa only [character_ρ, funext (character_ρ V)] using
    Representation.card_inv_mul_sum_char_pow_eq_zero_iff_of_coprime V.ρ hn

end Coprime

section Two

variable {k : Type} {G : Type v} [Field k] [Group G] [Fintype G] [Invertible (Nat.card G : k)]

/-- The categorical second Frobenius–Schur indicator of {lean}`V : FDRep k G` agrees with the
character-average indicator {lean}`FDRep.frobeniusSchurIndicator V`. -/
theorem frobeniusSchurIndicator_fdRep_two (V : FDRep k G) :
    TauCeti.frobeniusSchurIndicator k V 2 = FDRep.frobeniusSchurIndicator V := by
  rw [frobeniusSchurIndicator_fdRep, FDRep.frobeniusSchurIndicator_def,
    TauCeti.Representation.frobeniusSchurIndicator_def]
  simp [FDRep.character_ρ]

end Two

end FDRep

namespace Representation

variable {k : Type} {G : Type v} [Field k] [Group G] [Fintype G] [Invertible (Nat.card G : k)]

/-- The categorical second Frobenius–Schur indicator of {lean}`FDRep.of ρ` agrees with
{lean}`TauCeti.Representation.frobeniusSchurIndicator ρ`. -/
theorem frobeniusSchurIndicator_fdRepOf_two {W : Type} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (ρ : Representation k G W) :
    TauCeti.frobeniusSchurIndicator k (FDRep.of ρ) 2 =
      TauCeti.Representation.frobeniusSchurIndicator ρ := by
  rw [FDRep.frobeniusSchurIndicator_fdRep_two, FDRep.frobeniusSchurIndicator_def, FDRep.of_ρ']

/-- The categorical second Frobenius–Schur indicator of {lean}`FDRep.ofShrink ρ` agrees with
{lean}`TauCeti.Representation.frobeniusSchurIndicator ρ` for representations in any universe. -/
theorem frobeniusSchurIndicator_fdRep_ofShrink_two {W : Type w} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (ρ : Representation k G W) :
    TauCeti.frobeniusSchurIndicator k (FDRep.ofShrink ρ) 2 =
      TauCeti.Representation.frobeniusSchurIndicator ρ := by
  rw [FDRep.frobeniusSchurIndicator_fdRep_two, FDRep.frobeniusSchurIndicator_def]
  exact TauCeti.Representation.frobeniusSchurIndicator_eq_of_equiv (FDRep.ofShrinkEquiv ρ)

end Representation

namespace FDRep

variable {k : Type} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
  [Invertible (Nat.card G : k)] (V : FDRep k G) [Simple V]

/-- Over any algebraically closed field in which $`|G|` is invertible (characteristic two included
when $`|G|` is odd), the Frobenius–Schur indicator of a simple {lean}`V : FDRep k G` takes only the
values $`1`, $`0`, or $`-1`. -/
theorem frobeniusSchurIndicator_eq_one_or_eq_zero_or_eq_neg_one :
    FDRep.frobeniusSchurIndicator V = 1 ∨ FDRep.frobeniusSchurIndicator V = 0 ∨
      FDRep.frobeniusSchurIndicator V = -1 := by
  rw [← FDRep.frobeniusSchurIndicator_fdRep_two]
  exact TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_zero_or_eq_neg_one k V

/-- Over an algebraically closed field in which $`|G|` is invertible, the Frobenius–Schur indicator
of a simple representation {lean}`V : FDRep k G` is nonzero if and only if {lean}`V` is isomorphic
to its dual {lean}`Vᘁ`. -/
theorem frobeniusSchurIndicator_ne_zero_iff :
    FDRep.frobeniusSchurIndicator V ≠ 0 ↔ Nonempty (V ≅ Vᘁ) := by
  rw [← FDRep.frobeniusSchurIndicator_fdRep_two]
  exact TauCeti.frobeniusSchurIndicator_two_ne_zero_iff k V

/-- Over an algebraically closed field in which $`|G|` is invertible, the Frobenius–Schur indicator
of a simple representation {lean}`V : FDRep k G` is zero if and only if {lean}`V` is not isomorphic
to its dual {lean}`Vᘁ`. -/
theorem frobeniusSchurIndicator_eq_zero_iff :
    FDRep.frobeniusSchurIndicator V = 0 ↔ IsEmpty (V ≅ Vᘁ) := by
  rw [← FDRep.frobeniusSchurIndicator_fdRep_two]
  exact TauCeti.frobeniusSchurIndicator_two_eq_zero_iff k V

end FDRep
