/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootDatum
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Diagonal.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl group of the diagonal torus of the symplectic group

The Weyl group of the type $`C_m` root datum {name}`TauCeti.Symplectic.diagonalRootDatum` of
$`\operatorname{Sp}_{2m}` is the hyperoctahedral group
$`\operatorname{Sym}(\mathrm{Bool}) \wr \operatorname{Sym}(m)` of signed permutations of the
coordinates. This file constructs that identification integrally, for every rank $`m` including
$`m = 0`.

The comparison goes through the signed basis characters $`\pm e_a` of the character lattice. Every
root reflection permutes them: the long reflections in $`\pm 2e_i` change the sign of $`e_i`, the
reflections in $`e_i - e_j` exchange $`e_i` and $`e_j`, and those in $`\pm (e_i + e_j)` exchange
$`e_i` with $`-e_j`. Hence every Weyl element permutes the $`2m` signed characters compatibly with
negation, and it is determined by that permutation. Conversely the sign changes and the
transpositions generate the hyperoctahedral group, so its imprimitive action on
{forward_lean}`Fin m × Bool` is exactly the image.

Over a domain with a unit different from its inverse, the normalizer quotient of the diagonal torus
in $`\operatorname{Sp}_{2m}(k)` is the same hyperoctahedral group
({name}`TauCeti.GLSymplecticFin.diagonalNormalizerQuotientMulEquivWreathProduct`). Composing the two
identifications, the final section identifies the group-of-points Weyl group $`N(T)(k)/T(k)` with
the Weyl group of the root datum, the class of each Weyl representative $`n_{\alpha}` going to the
reflection in $`\alpha`. In rank zero this comparison holds over every commutative ring,
without a separating unit.

## Main definitions

* {forward}`TauCeti.Symplectic.signedCharacter`: the signed basis character $`\pm e_a` labelled by
  {forward_lean (ns := TauCeti.Symplectic)}`((a, s) : Fin m × Bool)`.
* {forward}`TauCeti.Symplectic.diagonalWreathProductMulEquivWeylGroup`: the multiplicative
  equivalence from $`\operatorname{Sym}(\mathrm{Bool}) \wr \operatorname{Sym}(m)` to the Weyl group
  of {forward_lean (ns := TauCeti.Symplectic)}`diagonalRootDatum`.
* {forward}`TauCeti.Symplectic.diagonalNormalizerQuotientMulEquivWeylGroup`: the multiplicative
  equivalence from the normalizer quotient of the diagonal torus in $`\operatorname{Sp}_{2m}(k)` to
  the Weyl group of {forward_lean (ns := TauCeti.Symplectic)}`diagonalRootDatum`.

## Main results

* {forward}`TauCeti.Symplectic.diagonalWreathProductMulEquivWeylGroup_smul_single`: a signed
  permutation sends the character $`n \cdot e_a` to $`\pm n \cdot e_{\pi a}`, the sign being its
  sign change at $`\pi a`;
  {forward}`TauCeti.Symplectic.diagonalWreathProductMulEquivWeylGroup_smul_apply` is the same action
  in coordinates, and
  {forward}`TauCeti.Symplectic.diagonalWreathProductMulEquivWeylGroup_smul_signedCharacter` the
  action on the signed basis characters.
* {forward}`TauCeti.Symplectic.card_weylGroup_diagonalRootDatum`: the Weyl group has $`2^m m!`
  elements.
* {forward}`TauCeti.Symplectic.diagonalWreathProductMulEquivWeylGroup_inl_mulSingle_swap`: the sign
  change of the $`i`-th coordinate is the reflection in the long root $`2e_i`.
* {forward}`TauCeti.Symplectic.diagonalWreathProductMulEquivWeylGroup_inr_swap`: the transposition
  of the $`i`-th and $`j`-th coordinates is the reflection in the short root $`e_i - e_j`.
* {forward}`TauCeti.Symplectic.diagonalNormalizerQuotientMulEquivWeylGroup_smul_single`: a
  normalizer class moving the coordinate line of $`e_a` to the line of $`\pm e_b` sends
  $`n \cdot e_a` to $`\pm n \cdot e_b`.
* {forward}`TauCeti.Symplectic.diagonalNormalizerQuotientMulEquivWeylGroup_positiveLongRootWeylElement`
  and
  {forward}`TauCeti.Symplectic.diagonalNormalizerQuotientMulEquivWeylGroup_differenceShortRootWeylElement`:
  the classes of the Weyl representatives $`n_{2e_i}` and $`n_{e_i-e_j}` are the reflections in
  $`2e_i` and $`e_i - e_j`;
  {forward}`TauCeti.Symplectic.diagonalNormalizerQuotientMulEquivWeylGroup_symm_ofIdx_positiveLong`
  and
  {forward}`TauCeti.Symplectic.diagonalNormalizerQuotientMulEquivWeylGroup_symm_ofIdx_difference`
  state the converse.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate III (the Weyl group of $`C_m`).
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, Section 12.1.
* J. S. Milne, _Algebraic Groups_ (2017), Example 21.2 and Section 21.1.

The shape of the comparison follows
{name (scope := "TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.WeylGroup.Basic")}`TauCeti.SpecialLinear.diagonalPermMulEquivWeylGroup`,
and the hyperoctahedral group is {name}`TauCeti.WreathProduct` with its imprimitive action.
-/

public section

namespace TauCeti.Symplectic

open GLSymplecticFin

universe u

noncomputable section

variable {m : ℕ}

/-- The signed basis character $`\pm e_a`: the sign is negative exactly when the {name}`Bool` is
{name}`true`. -/
def signedCharacter (z : Fin m × Bool) : ULift.{u} (Fin m) →₀ ℤ :=
  Finsupp.single (ULift.up z.1) (if z.2 then -1 else 1)

/-- The coordinates of the signed basis character $`\pm e_a`. -/
theorem signedCharacter_apply (z : Fin m × Bool) (a : Fin m) :
    signedCharacter.{u} z (ULift.up a) = if a = z.1 then (if z.2 then -1 else 1) else 0 := by
  classical
  rw [signedCharacter, Finsupp.single_apply]
  simp only [ULift.up_inj, eq_comm]

/-- Distinct labels give distinct signed basis characters. -/
theorem signedCharacter_injective :
    Function.Injective (signedCharacter.{u} (m := m)) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  have hb := congrArg (fun x ↦ x (ULift.up b)) h
  simp only [signedCharacter_apply, ite_true] at hb
  have hab : b = a := by
    by_contra hab
    simp only [hab, ite_false] at hb
    cases t <;> simp at hb
  subst hab
  cases s <;> cases t <;> simp_all

/-- Flipping the sign label negates the signed basis character. -/
theorem signedCharacter_not (z : Fin m × Bool) :
    signedCharacter.{u} (z.1, !z.2) = -signedCharacter.{u} z := by
  rcases z with ⟨a, s⟩
  cases s <;> simp [signedCharacter]

private theorem swap_up (i j c : Fin m) :
    Equiv.swap (ULift.up.{u} i) (ULift.up j) (ULift.up c) = ULift.up (Equiv.swap i j c) := by
  simp only [Equiv.swap_apply_def, ULift.up_inj]
  split_ifs <;> rfl

/-- Reflection in the long root $`2e_i` changes the sign of $`e_i`. -/
private theorem reflection_positiveLong_signedCharacter (i : Fin m) (z : Fin m × Bool) :
    (diagonalRootDatum.{u} m).reflection (.positiveLong i) (signedCharacter z) =
      signedCharacter (z.1, if z.1 = i then !z.2 else z.2) := by
  rcases z with ⟨a, s⟩
  refine Finsupp.ext fun ⟨c⟩ ↦ ?_
  rw [diagonalRootDatum_reflection_positiveLong_apply]
  simp only [ULift.up_inj, signedCharacter_apply]
  cases s <;> split_ifs <;> simp_all

/-- Reflection in the short root $`e_i - e_j` exchanges $`e_i` and $`e_j`. -/
private theorem reflection_difference_signedCharacter {i j : Fin m} (hij : i ≠ j)
    (z : Fin m × Bool) :
    (diagonalRootDatum.{u} m).reflection (.difference i j hij) (signedCharacter z) =
      signedCharacter (Equiv.swap i j z.1, z.2) := by
  refine Finsupp.ext fun ⟨c⟩ ↦ ?_
  rw [diagonalRootDatum_reflection_difference_apply, swap_up]
  simp only [signedCharacter_apply, Equiv.swap_apply_eq_iff]

/-- Each root reflection sends a signed basis character to a signed basis character. -/
private theorem exists_reflection_signedCharacter (p : RootSubgroupIndex m) (z : Fin m × Bool) :
    ∃ z', (diagonalRootDatum.{u} m).reflection p (signedCharacter z) = signedCharacter z' := by
  classical
  rcases z with ⟨a, s⟩
  cases p with
  | positiveLong i => exact ⟨_, reflection_positiveLong_signedCharacter i _⟩
  | negativeLong i =>
    refine ⟨(a, if a = i then !s else s), Finsupp.ext fun ⟨c⟩ ↦ ?_⟩
    rw [diagonalRootDatum_reflection_negativeLong_apply]
    simp only [ULift.up_inj, signedCharacter_apply]
    cases s <;> split_ifs <;> simp_all
  | difference i j hij => exact ⟨_, reflection_difference_signedCharacter hij _⟩
  | positiveSum i j hij =>
    refine ⟨(Equiv.swap i j a, if a = i ∨ a = j then !s else s), Finsupp.ext fun ⟨c⟩ ↦ ?_⟩
    rw [diagonalRootDatum_reflection_positiveSum_apply, swap_up]
    simp only [ULift.up_inj, signedCharacter_apply, Equiv.swap_apply_eq_iff]
    cases s <;> split_ifs <;> simp_all [Equiv.swap_apply_def]
  | negativeSum i j hij =>
    refine ⟨(Equiv.swap i j a, if a = i ∨ a = j then !s else s), Finsupp.ext fun ⟨c⟩ ↦ ?_⟩
    rw [diagonalRootDatum_reflection_negativeSum_apply, swap_up]
    simp only [ULift.up_inj, signedCharacter_apply, Equiv.swap_apply_eq_iff]
    cases s <;> split_ifs <;> simp_all [Equiv.swap_apply_def]

/-- Every Weyl element sends a signed basis character to a signed basis character. -/
private theorem exists_smul_signedCharacter (w : (diagonalRootDatum.{u} m).weylGroup)
    (z : Fin m × Bool) : ∃ z', w • signedCharacter z = signedCharacter z' := by
  obtain ⟨g, hg⟩ := w
  rw [Subgroup.mk_smul]
  induction hg using RootPairing.weylGroup.induction generalizing z with
  | mem p =>
    rw [RootPairing.Equiv.reflection_smul]
    exact exists_reflection_signedCharacter p z
  | one => exact ⟨z, one_smul _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨z₁, h₁⟩ := hy z
    obtain ⟨z₂, h₂⟩ := hx z₁
    exact ⟨z₂, by rw [mul_smul, h₁, h₂]⟩

/-- The signed basis character to which a Weyl element sends a given one. -/
private def signedPermFun (w : (diagonalRootDatum.{u} m).weylGroup) (z : Fin m × Bool) :
    Fin m × Bool :=
  (exists_smul_signedCharacter w z).choose

private theorem smul_signedCharacter (w : (diagonalRootDatum.{u} m).weylGroup)
    (z : Fin m × Bool) : w • signedCharacter z = signedCharacter (signedPermFun w z) :=
  (exists_smul_signedCharacter w z).choose_spec

/-- The permutation of the signed basis characters induced by a Weyl element. -/
private def signedPermEquiv (w : (diagonalRootDatum.{u} m).weylGroup) :
    Equiv.Perm (Fin m × Bool) where
  toFun := signedPermFun w
  invFun := signedPermFun w⁻¹
  left_inv z := signedCharacter_injective.{u} <| by
    rw [← smul_signedCharacter, ← smul_signedCharacter, inv_smul_smul]
  right_inv z := signedCharacter_injective.{u} <| by
    rw [← smul_signedCharacter, ← smul_signedCharacter, smul_inv_smul]

/-- The permutation representation of the Weyl group on the signed basis characters. -/
private def signedPerm : (diagonalRootDatum.{u} m).weylGroup →* Equiv.Perm (Fin m × Bool) where
  toFun := signedPermEquiv
  map_one' := Equiv.ext fun z ↦ signedCharacter_injective.{u} <| by
    rw [Equiv.Perm.one_apply, signedPermEquiv, Equiv.coe_fn_mk, ← smul_signedCharacter, one_smul]
  map_mul' v w := Equiv.ext fun z ↦ signedCharacter_injective.{u} <| by
    simp only [signedPermEquiv, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    rw [← smul_signedCharacter, ← smul_signedCharacter, ← smul_signedCharacter, mul_smul]

private theorem signedCharacter_signedPerm (w : (diagonalRootDatum.{u} m).weylGroup)
    (z : Fin m × Bool) : signedCharacter (signedPerm w z) = w • signedCharacter z :=
  (smul_signedCharacter w z).symm

private theorem signedPerm_injective : Function.Injective (signedPerm.{u} (m := m)) := by
  intro v w h
  refine RootPairing.weylGroup.ext fun x ↦ ?_
  induction x using Finsupp.induction_linear with
  | zero => rw [smul_zero, smul_zero]
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | single a n =>
    have hsingle : Finsupp.single a n = n • signedCharacter.{u} (a.down, false) := by
      simp [signedCharacter]
    rw [hsingle, smul_comm v n, smul_comm w n, ← signedCharacter_signedPerm,
      ← signedCharacter_signedPerm, h]

/-- The permutation of a Weyl element commutes with negation of the signed characters. -/
private theorem signedPerm_not (w : (diagonalRootDatum.{u} m).weylGroup) (z : Fin m × Bool) :
    signedPerm w (z.1, !z.2) = ((signedPerm w z).1, !(signedPerm w z).2) :=
  signedCharacter_injective.{u} <| by
    rw [signedCharacter_signedPerm, signedCharacter_not, signedCharacter_not,
      signedCharacter_signedPerm, smul_neg]

private theorem signedPerm_ofIdx_positiveLong (i : Fin m) :
    signedPerm (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.positiveLong i)) =
      WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin m) Bool
        (SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true))) := by
  classical
  refine Equiv.ext fun ⟨a, s⟩ ↦ signedCharacter_injective.{u} ?_
  rw [signedCharacter_signedPerm, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, reflection_positiveLong_signedCharacter]
  by_cases h : a = i
  · subst h
    cases s <;> simp
  · simp [h]

private theorem signedPerm_ofIdx_difference {i j : Fin m} (hij : i ≠ j) :
    signedPerm (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.difference i j hij)) =
      WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin m) Bool
        (SemidirectProduct.inr (Equiv.swap i j)) := by
  refine Equiv.ext fun z ↦ signedCharacter_injective.{u} ?_
  rw [signedCharacter_signedPerm, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, reflection_difference_signedCharacter]
  simp

/-- The Weyl group acts on the signed characters exactly through the hyperoctahedral group. -/
private theorem range_signedPerm :
    (signedPerm.{u} (m := m)).range =
      (WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin m) Bool).range := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact WreathProduct.mem_range_imprimitiveToPerm_bool_iff.mpr (signedPerm_not w)
  · rintro _ ⟨x, rfl⟩
    exact WreathProduct.mem_of_inl_mulSingle_swap_mem_of_inr_swap_mem
      (H := signedPerm.range.comap _) (fun i ↦ ⟨_, signedPerm_ofIdx_positiveLong i⟩)
      (fun i j hij ↦ ⟨_, signedPerm_ofIdx_difference hij⟩) x

variable (m) in
/-- *The Weyl group of $`\operatorname{Sp}_{2m}`.* The Weyl group of the type $`C_m` root datum of
the diagonal torus of $`\operatorname{Sp}_{2m}` is the hyperoctahedral group
$`\operatorname{Sym}(\mathrm{Bool}) \wr \operatorname{Sym}(m)` of signed permutations of the
coordinates. A signed permutation acts on the character lattice by permuting the coordinate
characters $`e_a` and changing their signs; see
{forward}`TauCeti.Symplectic.diagonalWreathProductMulEquivWeylGroup_smul_single`. -/
def diagonalWreathProductMulEquivWeylGroup :
    WreathProduct (Equiv.Perm Bool) (Fin m) ≃* (diagonalRootDatum.{u} m).weylGroup :=
  ((MonoidHom.ofInjective
      (WreathProduct.imprimitiveToPerm_injective (Equiv.Perm Bool) (Fin m) Bool)).trans
    (MulEquiv.subgroupCongr range_signedPerm.symm)).trans
      (MonoidHom.ofInjective signedPerm_injective).symm

private theorem signedPerm_diagonalWreathProductMulEquivWeylGroup
    (w : WreathProduct (Equiv.Perm Bool) (Fin m)) :
    signedPerm (diagonalWreathProductMulEquivWeylGroup.{u} m w) =
      WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin m) Bool w := by
  rw [diagonalWreathProductMulEquivWeylGroup, MulEquiv.trans_apply,
    MonoidHom.apply_ofInjective_symm]
  simp [MonoidHom.ofInjective_apply]

/-- A signed permutation {lean}`w` sends the signed basis character labelled {lean}`z` to the one
labelled by the image of {lean}`z` under the imprimitive action of {lean}`w` on
{lean}`Fin m × Bool`. -/
theorem diagonalWreathProductMulEquivWeylGroup_smul_signedCharacter
    (w : WreathProduct (Equiv.Perm Bool) (Fin m)) (z : Fin m × Bool) :
    diagonalWreathProductMulEquivWeylGroup.{u} m w • signedCharacter z =
      signedCharacter (WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin m) Bool w z) := by
  rw [← signedPerm_diagonalWreathProductMulEquivWeylGroup.{u}, signedCharacter_signedPerm]

/-- A signed permutation {lean}`w` sends the character $`n \cdot e_a` to $`\pm n \cdot e_{\pi a}`,
where $`\pi` is the permutation {lean}`w.right` of the coordinates and the sign is negative exactly
when {lean}`w` changes the sign of the coordinate $`\pi a`. -/
@[simp]
theorem diagonalWreathProductMulEquivWeylGroup_smul_single
    (w : WreathProduct (Equiv.Perm Bool) (Fin m)) (a : Fin m) (n : ℤ) :
    diagonalWreathProductMulEquivWeylGroup.{u} m w • Finsupp.single (ULift.up a) n =
      Finsupp.single (ULift.up (w.right a)) (if w.left (w.right a) false then -n else n) := by
  have hsingle : Finsupp.single (ULift.up.{u} a) n = n • signedCharacter.{u} (a, false) := by
    simp [signedCharacter]
  rw [hsingle, smul_comm, ← signedCharacter_signedPerm,
    signedPerm_diagonalWreathProductMulEquivWeylGroup, WreathProduct.imprimitiveToPerm_apply]
  split_ifs with h <;> simp [signedCharacter, h]

/-- In coordinates, the {lean}`b`-th coordinate of a character moved by a signed permutation
{lean}`w` is the $`\pi^{-1} b`-th coordinate of the character, where $`\pi` is {lean}`w.right`,
negated exactly when {lean}`w` changes the sign of {lean}`b`. -/
@[simp]
theorem diagonalWreathProductMulEquivWeylGroup_smul_apply
    (w : WreathProduct (Equiv.Perm Bool) (Fin m)) (x : ULift.{u} (Fin m) →₀ ℤ) (b : Fin m) :
    (diagonalWreathProductMulEquivWeylGroup.{u} m w • x) (ULift.up b) =
      if w.left b false then -x (ULift.up (w.right.symm b))
        else x (ULift.up (w.right.symm b)) := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a, w.right a = b := ⟨w.right.symm b, w.right.apply_symm_apply b⟩
  rw [Equiv.symm_apply_apply]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [smul_add, add_apply, hx, hy]
    split_ifs <;> simp only [add_apply, neg_add]
  | single c n =>
    obtain ⟨c⟩ := c
    rw [diagonalWreathProductMulEquivWeylGroup_smul_single]
    simp only [Finsupp.single_apply, ULift.up_inj, (w.right).injective.eq_iff]
    split_ifs <;> simp_all

/-- The sign change of the {lean}`i`-th coordinate is the reflection in the long root $`2e_i`. -/
@[simp]
theorem diagonalWreathProductMulEquivWeylGroup_inl_mulSingle_swap (i : Fin m) :
    diagonalWreathProductMulEquivWeylGroup.{u} m
        (SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true))) =
      RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.positiveLong i) := by
  apply signedPerm_injective
  rw [signedPerm_diagonalWreathProductMulEquivWeylGroup, signedPerm_ofIdx_positiveLong]

/-- The transposition of the {lean}`i`-th and {lean}`j`-th coordinates is the reflection in the
short root $`e_i - e_j`. -/
@[simp]
theorem diagonalWreathProductMulEquivWeylGroup_inr_swap {i j : Fin m} (hij : i ≠ j) :
    diagonalWreathProductMulEquivWeylGroup.{u} m (SemidirectProduct.inr (Equiv.swap i j)) =
      RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.difference i j hij) := by
  apply signedPerm_injective
  rw [signedPerm_diagonalWreathProductMulEquivWeylGroup, signedPerm_ofIdx_difference]

/-- The reflection in the long root $`2e_i` is the sign change of the {lean}`i`-th coordinate. -/
@[simp]
theorem diagonalWreathProductMulEquivWeylGroup_symm_ofIdx_positiveLong (i : Fin m) :
    (diagonalWreathProductMulEquivWeylGroup.{u} m).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.positiveLong i)) =
      SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true)) := by
  rw [MulEquiv.symm_apply_eq, diagonalWreathProductMulEquivWeylGroup_inl_mulSingle_swap]

/-- The reflection in the short root $`e_i - e_j` is the transposition of the {lean}`i`-th and
{lean}`j`-th coordinates. -/
@[simp]
theorem diagonalWreathProductMulEquivWeylGroup_symm_ofIdx_difference {i j : Fin m}
    (hij : i ≠ j) :
    (diagonalWreathProductMulEquivWeylGroup.{u} m).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.difference i j hij)) =
      SemidirectProduct.inr (Equiv.swap i j) := by
  rw [MulEquiv.symm_apply_eq, diagonalWreathProductMulEquivWeylGroup_inr_swap hij]

variable (m) in
/-- *The Weyl group of $`\operatorname{Sp}_{2m}` has $`2^m m!` elements*, as many as the signed
permutations of {lean}`m` coordinates. -/
theorem card_weylGroup_diagonalRootDatum :
    Nat.card (diagonalRootDatum.{u} m).weylGroup = 2 ^ m * m.factorial := by
  rw [← Nat.card_congr (diagonalWreathProductMulEquivWeylGroup.{u} m).toEquiv,
    WreathProduct.card]
  simp [Fintype.card_perm]

/-! ### The normalizer quotient of the diagonal torus -/

section Normalizer

/-- In rank zero, the paired diagonal normalizer quotient agrees with the root-datum Weyl
group over any commutative ring: both groups are trivial. -/
def diagonalNormalizerQuotientMulEquivWeylGroupOfIsEmpty
    (k : Type*) [CommRing k] (m : ℕ) [IsEmpty (Fin m)] :
    Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m) ≃*
      (diagonalRootDatum.{u} m).weylGroup :=
  (diagonalNormalizerQuotientMulEquivWreathProductOfIsEmpty k m).trans
    (diagonalWreathProductMulEquivWeylGroup m)

/-- Every normalizer class maps to the identity Weyl element in rank zero. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroupOfIsEmpty_apply
    (k : Type*) [CommRing k] (m : ℕ) [IsEmpty (Fin m)]
    (q : Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m)) :
    diagonalNormalizerQuotientMulEquivWeylGroupOfIsEmpty.{u} k m q = 1 := by
  rw [Subsingleton.elim q 1, map_one]

variable {k : Type*} [CommRing k] [IsCancelMulZero k] (c : kˣ) (hc : c ≠ c⁻¹)

variable (m) in
/-- *The Weyl group of $`\operatorname{Sp}_{2m}` as a normalizer quotient.* Over a domain with a
unit $`c \ne c^{-1}`, the normalizer quotient $`N(T)(k)/T(k)` of the diagonal torus of
$`\operatorname{Sp}_{2m}(k)` is the Weyl group of the type $`C_m` root datum
{name}`diagonalRootDatum`. Both are identified with the hyperoctahedral group
$`\operatorname{Sym}(\mathrm{Bool}) \wr \operatorname{Sym}(m)`. -/
def diagonalNormalizerQuotientMulEquivWeylGroup :
    Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m) ≃*
      (diagonalRootDatum.{u} m).weylGroup :=
  (diagonalNormalizerQuotientMulEquivWreathProduct c hc).trans
    (diagonalWreathProductMulEquivWeylGroup m)

/-- If the class {lean}`q` moves the coordinate line of the character $`e_a` to the line of $`e_b`
(for {lean}`s = false`) or of $`-e_b` (for {lean}`s = true`), then its Weyl element sends
$`n \cdot e_a` to $`n \cdot e_b` or $`-n \cdot e_b` respectively. -/
theorem diagonalNormalizerQuotientMulEquivWeylGroup_smul_single
    (q : Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m)) {a b : Fin m} {s : Bool}
    (h : diagonalNormalizerQuotientPerm c hc q (Fin.castAdd m a) =
      signedCoordinateEquiv m (b, s)) (n : ℤ) :
    diagonalNormalizerQuotientMulEquivWeylGroup.{u} m c hc q • Finsupp.single (ULift.up a) n =
      Finsupp.single (ULift.up b) (if s then -n else n) := by
  have hmove : diagonalNormalizerQuotientMulEquivWreathProduct c hc q • (a, false) = (b, s) := by
    apply (signedCoordinateEquiv m).injective
    simp only [WreathProduct.imprimitive_smul, Equiv.Perm.smul_def]
    rw [signedCoordinateEquiv_diagonalNormalizerQuotientMulEquivWreathProduct_apply c hc q
        (a, false),
      signedCoordinateEquiv_false, h]
  simp only [WreathProduct.imprimitive_smul, Prod.mk.injEq, Equiv.Perm.smul_def] at hmove
  rw [diagonalNormalizerQuotientMulEquivWeylGroup, MulEquiv.trans_apply,
    diagonalWreathProductMulEquivWeylGroup_smul_single, hmove.2, hmove.1]

/-- The class of the long-root Weyl representative $`n_{2e_i}` is the reflection in $`2e_i`. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_positiveLongRootWeylElement (i : Fin m) :
    diagonalNormalizerQuotientMulEquivWeylGroup.{u} m c hc
        ((⟨positiveLongRootWeylElement i,
          positiveLongRootWeylElement_mem_normalizer_diagonalTorus i⟩ :
          Subgroup.normalizer (GLSymplecticFin.diagonalTorus k m : Set (GLSymplecticFin m k))) :
          Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m)) =
      RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.positiveLong i) := by
  rw [diagonalNormalizerQuotientMulEquivWeylGroup, MulEquiv.trans_apply,
    diagonalNormalizerQuotientMulEquivWreathProduct_positiveLongRootWeylElement,
    diagonalWreathProductMulEquivWeylGroup_inl_mulSingle_swap]

/-- The class of the short-root Weyl representative $`n_{e_i-e_j}` is the reflection in
$`e_i - e_j`. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_differenceShortRootWeylElement
    {i j : Fin m} (hij : i ≠ j) :
    diagonalNormalizerQuotientMulEquivWeylGroup.{u} m c hc
        ((⟨differenceShortRootWeylElement hij,
          differenceShortRootWeylElement_mem_normalizer_diagonalTorus hij⟩ :
          Subgroup.normalizer (GLSymplecticFin.diagonalTorus k m : Set (GLSymplecticFin m k))) :
          Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m)) =
      RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.difference i j hij) := by
  rw [diagonalNormalizerQuotientMulEquivWeylGroup, MulEquiv.trans_apply,
    diagonalNormalizerQuotientMulEquivWreathProduct_differenceShortRootWeylElement,
    diagonalWreathProductMulEquivWeylGroup_inr_swap]

/-- The reflection in the long root $`2e_i` is the class of the Weyl representative $`n_{2e_i}`. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_symm_ofIdx_positiveLong (i : Fin m) :
    (diagonalNormalizerQuotientMulEquivWeylGroup.{u} m c hc).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.positiveLong i)) =
      ((⟨positiveLongRootWeylElement i,
          positiveLongRootWeylElement_mem_normalizer_diagonalTorus i⟩ :
          Subgroup.normalizer (GLSymplecticFin.diagonalTorus k m : Set (GLSymplecticFin m k))) :
          Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m)) := by
  rw [MulEquiv.symm_apply_eq,
    diagonalNormalizerQuotientMulEquivWeylGroup_positiveLongRootWeylElement]

/-- The reflection in the short root $`e_i - e_j` is the class of the Weyl representative
$`n_{e_i-e_j}`. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivWeylGroup_symm_ofIdx_difference {i j : Fin m}
    (hij : i ≠ j) :
    (diagonalNormalizerQuotientMulEquivWeylGroup.{u} m c hc).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{u} m) (.difference i j hij)) =
      ((⟨differenceShortRootWeylElement hij,
          differenceShortRootWeylElement_mem_normalizer_diagonalTorus hij⟩ :
          Subgroup.normalizer (GLSymplecticFin.diagonalTorus k m : Set (GLSymplecticFin m k))) :
          Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m)) := by
  rw [MulEquiv.symm_apply_eq,
    diagonalNormalizerQuotientMulEquivWeylGroup_differenceShortRootWeylElement]

end Normalizer

end

end TauCeti.Symplectic
