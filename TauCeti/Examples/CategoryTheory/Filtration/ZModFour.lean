/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Category.ModuleCat.Filtration.Graded
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Category.ModuleCat.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: graded pieces do not determine a finitely filtered object

The filtration $`F^0 = \mathbb{Z}/4`, $`F^1 = 2\mathbb{Z}/4`, $`F^2 = 0` of $`\mathbb{Z}/4`
({forward (full := TauCeti.Examples.ZModFourFiltration.zmodFourFiltration)}`zmodFourFiltration`) is
finite, with $`gr^0 \cong gr^1 \cong \mathbb{Z}/2`
({forward (full := TauCeti.Examples.ZModFourFiltration.nonempty_gr_zmodFour_iso)}`nonempty_gr_zmodFour_iso`).
The module $`\mathbb{Z}/2 \oplus \mathbb{Z}/2`, filtered by its first summand
({forward (full := TauCeti.Examples.ZModFourFiltration.kleinFiltration)}`kleinFiltration`), is also
finitely filtered and has the same graded pieces in every degree
({forward (full := TauCeti.Examples.ZModFourFiltration.nonempty_gr_iso)}`nonempty_gr_iso`), but is
not isomorphic to $`\mathbb{Z}/4`
({forward (full := TauCeti.Examples.ZModFourFiltration.not_nonempty_iso)}`not_nonempty_iso`): in
$`\mathbb{Z}/4` the element $`1` has $`2 \cdot 1 \ne 0`.

Both filtrations are $`\mathbb{Z}`-modules with steps $`M` in degrees $`p \le 0`, a submodule $`N`
in degree $`1` and $`0` in degrees $`p \ge 2`
({forward}`TauCeti.Examples.ZModFourFiltration.threeStep` applied to $`N`). The graded pieces are
computed through their cardinalities
({name}`CategoryTheory.FilteredObject.card_step_eq_card_mul_card_gr`): both modules have four
elements and $`N` two, so $`gr^0` and $`gr^1` have two elements and the others one, and
$`\mathbb{Z}`-modules of the same prime order are isomorphic
({name}`ModuleCat.nonempty_iso_of_card_eq_prime`). Hence $`gr^p \cong \mathbb{Z}/2` for
$`p \in \{0, 1\}`
({forward (full := TauCeti.Examples.ZModFourFiltration.nonempty_gr_threeStep_iso)}`nonempty_gr_threeStep_iso`)
and $`gr^p = 0` otherwise
({forward (full := TauCeti.Examples.ZModFourFiltration.isZero_gr_threeStep)}`isZero_gr_threeStep`);
for the two filtrations these are
{forward (full := TauCeti.Examples.ZModFourFiltration.nonempty_gr_zmodFour_iso)}`nonempty_gr_zmodFour_iso`,
{forward (full := TauCeti.Examples.ZModFourFiltration.nonempty_gr_klein_iso)}`nonempty_gr_klein_iso`,
{forward (full := TauCeti.Examples.ZModFourFiltration.isZero_gr_zmodFour)}`isZero_gr_zmodFour` and
{forward (full := TauCeti.Examples.ZModFourFiltration.isZero_gr_klein)}`isZero_gr_klein`.
-/

public section

open CategoryTheory Limits FilteredObject

namespace TauCeti.Examples.ZModFourFiltration

variable {M : Type} [AddCommGroup M]

/-- The steps $`F^p = M` for $`p \le 0`, $`F^1 = N` and $`F^p = 0` for $`p \ge 2`. -/
def threeStep (N : Submodule ℤ M) (p : ℤ) : Submodule ℤ M :=
  if p ≤ 0 then ⊤ else if p = 1 then N else ⊥

/-- The steps {lean}`threeStep N` decrease. -/
theorem antitone_threeStep (N : Submodule ℤ M) : Antitone (threeStep N) := fun p q hpq ↦ by
  unfold threeStep
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega

/-- The cardinality of the step $`F^p`, when $`|M| = 4` and $`|N| = 2`. -/
private theorem card_threeStep {N : Submodule ℤ M} (hM : Nat.card M = 4) (hN : Nat.card N = 2)
    (p : ℤ) : Nat.card (threeStep N p) = if p ≤ 0 then 4 else if p = 1 then 2 else 1 := by
  unfold threeStep
  split_ifs
  · rw [Nat.card_congr Submodule.topEquiv.toEquiv, hM]
  · exact hN
  · exact Nat.card_unique

/-- The cardinality of $`gr^p`, when $`|M| = 4` and $`|N| = 2`: two for $`p \in \{0, 1\}`, one
otherwise. -/
private theorem card_gr_threeStep {N : Submodule ℤ M} (hM : Nat.card M = 4)
    (hN : Nat.card N = 2) (p : ℤ) :
    Nat.card ((gr (C := ModuleCat ℤ) p).obj (ofAntitone _ (antitone_threeStep N))) =
      if p = 0 ∨ p = 1 then 2 else 1 := by
  have h := card_step_eq_card_mul_card_gr _ (antitone_threeStep N) p
  rw [card_threeStep hM hN, card_threeStep hM hN] at h
  split_ifs at h ⊢ <;> omega

/-- $`gr^p = 0` for the filtration with steps {lean}`threeStep N` when $`p \notin \{0, 1\}`, if
$`|M| = 4` and $`|N| = 2`. -/
theorem isZero_gr_threeStep {N : Submodule ℤ M} (hM : Nat.card M = 4) (hN : Nat.card N = 2)
    {p : ℤ} (hp : ¬ (p = 0 ∨ p = 1)) :
    IsZero ((gr (C := ModuleCat ℤ) p).obj (ofAntitone _ (antitone_threeStep N))) := by
  have h := card_gr_threeStep hM hN p
  rw [ite_eq_right hp] at h
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact ModuleCat.isZero_of_subsingleton _

/-- $`gr^p \cong \mathbb{Z}/2` for the filtration with steps {lean}`threeStep N` when
$`p \in \{0, 1\}`, if $`|M| = 4` and $`|N| = 2`. -/
theorem nonempty_gr_threeStep_iso {N : Submodule ℤ M} (hM : Nat.card M = 4)
    (hN : Nat.card N = 2) {p : ℤ} (hp : p = 0 ∨ p = 1) :
    Nonempty ((gr (C := ModuleCat ℤ) p).obj (ofAntitone _ (antitone_threeStep N)) ≅
      ModuleCat.of ℤ (ZMod 2)) :=
  ModuleCat.nonempty_iso_of_card_eq_prime Nat.prime_two
    (by simpa only [ite_eq_left hp] using card_gr_threeStep hM hN p) (by simp)

/-- $`2\mathbb{Z}/4`, the submodule of $`\mathbb{Z}/4` generated by $`2`. -/
abbrev twoZModFour : Submodule ℤ (ZMod 4) :=
  (AddSubgroup.zmultiples (2 : ZMod 4)).toIntSubmodule

/-- The filtration $`F^0 = \mathbb{Z}/4`, $`F^1 = 2\mathbb{Z}/4`, $`F^2 = 0` of $`\mathbb{Z}/4`. -/
noncomputable abbrev zmodFourFiltration : FilteredObject (ModuleCat ℤ) ℤᵒᵖ :=
  ofAntitone _ (antitone_threeStep twoZModFour)

/-- $`\mathbb{Z}/2 \oplus \mathbb{Z}/2`, filtered by its first summand:
$`F^0 = \mathbb{Z}/2 \oplus \mathbb{Z}/2`, $`F^1 = \mathbb{Z}/2 \oplus 0`, $`F^2 = 0`. -/
noncomputable abbrev kleinFiltration : FilteredObject (ModuleCat ℤ) ℤᵒᵖ :=
  ofAntitone _ (antitone_threeStep (LinearMap.range (LinearMap.inl ℤ (ZMod 2) (ZMod 2))))

/-- $`2\mathbb{Z}/4` has two elements. -/
private theorem card_twoZModFour : Nat.card twoZModFour = 2 := by
  -- `AddSubgroup.toIntSubmodule` keeps the carrier, so the two subtypes are the same type, and
  -- Mathlib computes the cardinality of `zmultiples` as an additive order.
  change Nat.card (AddSubgroup.zmultiples (2 : ZMod 4)) = 2
  rw [Nat.card_zmultiples, ← Nat.cast_ofNat (R := ZMod 4) (n := 2),
    ZMod.addOrderOf_coe _ (by norm_num)]
  rfl

/-- The first summand of $`\mathbb{Z}/2 \oplus \mathbb{Z}/2` has two elements. -/
private theorem card_inl : Nat.card (LinearMap.range (LinearMap.inl ℤ (ZMod 2) (ZMod 2))) = 2 := by
  rw [← Nat.card_congr (LinearEquiv.ofInjective _ LinearMap.inl_injective).toEquiv,
    Nat.card_zmod]

/-- The filtration with steps {lean}`threeStep N` is finite: $`F^0 = M` and $`F^2 = 0`. -/
theorem isFinite_threeStep (N : Submodule ℤ M) : (ofAntitone _ (antitone_threeStep N)).IsFinite :=
  IsFinite.mk (a := 0) (b := 2) (by simp [threeStep, step_ofSubmodules])
    (by simp [threeStep, step_ofSubmodules])

/-- The filtration $`F^0 = \mathbb{Z}/4`, $`F^1 = 2\mathbb{Z}/4`, $`F^2 = 0` of $`\mathbb{Z}/4` is
finite. -/
theorem isFinite_zmodFourFiltration : zmodFourFiltration.IsFinite :=
  isFinite_threeStep _

/-- The filtration of $`\mathbb{Z}/2 \oplus \mathbb{Z}/2` by its first summand is finite. -/
theorem isFinite_kleinFiltration : kleinFiltration.IsFinite :=
  isFinite_threeStep _

/-- $`gr^p = 0` for the filtration of $`\mathbb{Z}/4` when $`p \notin \{0, 1\}`. -/
theorem isZero_gr_zmodFour {p : ℤ} (hp : ¬ (p = 0 ∨ p = 1)) :
    IsZero ((gr p).obj zmodFourFiltration) :=
  isZero_gr_threeStep (by simp) card_twoZModFour hp

/-- $`gr^p = 0` for the filtration of $`\mathbb{Z}/2 \oplus \mathbb{Z}/2` by its first summand when
$`p \notin \{0, 1\}`. -/
theorem isZero_gr_klein {p : ℤ} (hp : ¬ (p = 0 ∨ p = 1)) :
    IsZero ((gr p).obj kleinFiltration) :=
  isZero_gr_threeStep (by simp) card_inl hp

/-- $`gr^p \cong \mathbb{Z}/2` for the filtration of $`\mathbb{Z}/4` when $`p \in \{0, 1\}`. -/
theorem nonempty_gr_zmodFour_iso {p : ℤ} (hp : p = 0 ∨ p = 1) :
    Nonempty ((gr p).obj zmodFourFiltration ≅ ModuleCat.of ℤ (ZMod 2)) :=
  nonempty_gr_threeStep_iso (by simp) card_twoZModFour hp

/-- $`gr^p \cong \mathbb{Z}/2` for the filtration of $`\mathbb{Z}/2 \oplus \mathbb{Z}/2` by its
first summand when $`p \in \{0, 1\}`. -/
theorem nonempty_gr_klein_iso {p : ℤ} (hp : p = 0 ∨ p = 1) :
    Nonempty ((gr p).obj kleinFiltration ≅ ModuleCat.of ℤ (ZMod 2)) :=
  nonempty_gr_threeStep_iso (by simp) card_inl hp

/-- The filtrations of $`\mathbb{Z}/4` and of $`\mathbb{Z}/2 \oplus \mathbb{Z}/2` have isomorphic
graded pieces in every degree. -/
theorem nonempty_gr_iso (p : ℤ) :
    Nonempty ((gr p).obj zmodFourFiltration ≅ (gr p).obj kleinFiltration) := by
  by_cases hp : p = 0 ∨ p = 1
  · obtain ⟨e₁⟩ := nonempty_gr_zmodFour_iso hp
    obtain ⟨e₂⟩ := nonempty_gr_klein_iso hp
    exact ⟨e₁ ≪≫ e₂.symm⟩
  · exact ⟨(isZero_gr_zmodFour hp).iso (isZero_gr_klein hp)⟩

/-- *The graded pieces do not determine the object*: $`\mathbb{Z}/4` and
$`\mathbb{Z}/2 \oplus \mathbb{Z}/2` are not isomorphic, although their filtrations have isomorphic
graded pieces ({name}`nonempty_gr_iso`). -/
theorem not_nonempty_iso : ¬ Nonempty (zmodFourFiltration.X ≅ kleinFiltration.X) := by
  rintro ⟨e⟩
  -- The underlying objects of `ofSubmodules` filtrations are `ModuleCat.of ℤ (ZMod 4)` and
  -- `ModuleCat.of ℤ (ZMod 2 × ZMod 2)` by definition, so `e` is a linear equivalence between them.
  let f : ZMod 4 ≃ₗ[ℤ] ZMod 2 × ZMod 2 := e.toLinearEquiv
  -- `ℤ/2 ⊕ ℤ/2` has characteristic two, so `2 • f 1 = f 1 + f 1 = 0`.
  have h : f ((2 : ℤ) • 1) = 0 := by
    rw [map_zsmul, two_zsmul]
    exact CharTwo.add_self_eq_zero _
  rw [LinearEquiv.map_eq_zero_iff] at h
  exact absurd h (by decide)

end TauCeti.Examples.ZModFourFiltration
