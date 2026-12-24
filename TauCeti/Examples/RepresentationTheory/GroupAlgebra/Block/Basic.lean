/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Criterion
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples of block idempotents of group algebras

Block idempotents ({name}`TauCeti.IsBlockIdempotent`) of small group algebras, computed by hand.

* *$`\mathbb{F}_2[C_2]`*: $`1` is the only block idempotent; $`\varepsilon = 1 + t` satisfies
  $`\varepsilon^2 = 0`, so $`\mathbb{F}_2[C_2] \cong \mathbb{F}_2[\varepsilon]/(\varepsilon^2)` and
  $`\varepsilon` is not idempotent.
* *$`\mathbb{F}_3[C_2]`*: $`e_+ = -(1 + t)` and $`e_- = -(1 - t)`, that is $`(1 \pm t)/2`, are block
  idempotents; their sum $`1` is a central idempotent which is not primitive.
* *$`\mathbb{F}_2[C_3]` and $`K[C_3]`*: $`1 + r + r^2` and $`r + r^2` are blocks of
  $`\mathbb{F}_2[C_3]`. Over a field $`K` of characteristic $`2` containing a root $`\alpha` of
  $`X^2 + X + 1`, for instance $`\mathbb{F}_4`, the image of $`r + r^2` is the sum of the two blocks
  $`1 + \alpha^2 r + \alpha r^2` and $`1 + \alpha r + \alpha^2 r^2` of $`K[C_3]`, so scalar
  extension does not preserve primitivity.
* *$`\mathbb{F}_2[S_3]` and $`\mathbb{F}_3[S_3]`*: $`\mathbb{F}_2[S_3]` has the blocks
  $`1 + \rho + \rho^2` and $`\rho + \rho^2`
  ({forward (full := TauCeti.GroupAlgebraBlockExamples.ρ)}`ρ` a $`3`-cycle), with sum $`1` and
  product $`0`; $`1` is the only block of $`\mathbb{F}_3[S_3]`.
* *Lifts to $`\mathbb{Z}_2`*: the only block of $`\mathbb{Z}_2[1]` is $`1`, although the maximal
  ideal $`(2)` of $`\mathbb{Z}_2` is not nilpotent; the blocks $`1 + r + r^2` and $`r + r^2` of
  $`\mathbb{F}_2[C_3]` lift to the blocks $`(1 + r + r^2)/3` and $`(2 - r - r^2)/3` of
  $`\mathbb{Z}_2[C_3]`; the ordinary idempotents $`(1 \pm t)/2` are not in $`\mathbb{Z}_2[C_2]`,
  whose only block is $`1`.

The finite computations go through the criteria on coefficient functions
{name}`TauCeti.isBlockIdempotent_of_coeff` and {name}`TauCeti.eq_of_isBlockIdempotent_of_coeff`,
which {name}`decide` checks, and the blocks whose block algebra is the coefficient field go through
{name}`TauCeti.isBlockIdempotent_of_mul_of_eq_smul`.
-/

public section

namespace TauCeti.GroupAlgebraBlockExamples

open _root_.MonoidAlgebra

/-- {name}`id` only identifies conjugate elements. -/
private theorem isConj_of_id_eq {G : Type*} [Group G] (g h : G) (hgh : id g = id h) :
    IsConj g h := by
  rw [id_eq, id_eq] at hgh
  exact hgh ▸ IsConj.refl g

/-- The coefficient function of $`1` in the group algebra, read in the centre. -/
private theorem coeff_one_center {k G : Type*} [CommSemiring k] [Group G] [DecidableEq G] :
    ⇑((1 : Subalgebra.center k (MonoidAlgebra k G)) : MonoidAlgebra k G).coeff =
      fun g ↦ if g = 1 then 1 else 0 := by
  funext g
  rw [OneMemClass.coe_one, one_def, coeff_single, Finsupp.single_apply]

/-! ## The cyclic group of order $`2` -/

/-- The cyclic group {name}`C₂` of order $`2`. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The generator {name}`t` of {name}`C₂`. -/
abbrev t : C₂ := Multiplicative.ofAdd 1

/-- In $`\mathbb{F}_2[C_2]` the element $`\varepsilon = 1 + t` squares to $`0`, so
$`\mathbb{F}_2[C_2] \cong \mathbb{F}_2[\varepsilon]/(\varepsilon^2)`. -/
theorem one_add_of_t_mul_self_eq_zero :
    (1 + of (ZMod 2) C₂ t) * (1 + of (ZMod 2) C₂ t) = 0 := by
  refine ext (Finsupp.ext fun g ↦ ?_)
  simp only [coeff_mul_eq_sum, coeff_add, add_apply, coeff_zero, zero_apply,
    of_apply, one_def, coeff_single, Finsupp.single_apply]
  revert g
  decide

/-- In $`\mathbb{F}_2[C_2]` the element $`\varepsilon = 1 + t` is nonzero. -/
theorem one_add_of_t_ne_zero : 1 + of (ZMod 2) C₂ t ≠ 0 := by
  intro h
  have := congr_arg (fun x : MonoidAlgebra (ZMod 2) C₂ ↦ x.coeff 1) h
  revert this
  simp only [coeff_add, add_apply, coeff_zero, zero_apply, of_apply,
    one_def, coeff_single, Finsupp.single_apply]
  decide

/-- In $`\mathbb{F}_2[C_2]` the element $`\varepsilon = 1 + t` is not idempotent. -/
theorem not_isIdempotentElem_one_add_of_t : ¬ IsIdempotentElem (1 + of (ZMod 2) C₂ t) :=
  fun h ↦ one_add_of_t_ne_zero (h.eq.symm.trans one_add_of_t_mul_self_eq_zero)

/-- *$`\mathbb{F}_2[C_2]` has a single block*: its only block idempotent is $`1`. -/
theorem isBlockIdempotent_iff_eq_one_zmod_two_c₂
    (b : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) C₂)) :
    IsBlockIdempotent b ↔ b = 1 := by
  refine ⟨eq_of_isBlockIdempotent_of_coeff id isConj_of_id_eq coeff_one_center
    (by decide), ?_⟩
  rintro rfl
  exact isBlockIdempotent_of_coeff id isConj_of_id_eq coeff_one_center
    (by decide) (by decide) (by decide)

/-- The block idempotent $`e_+ = -(1 + t)`, that is $`(1 + t)/2`, of $`\mathbb{F}_3[C_2]`. -/
noncomputable abbrev ePlus : MonoidAlgebra (ZMod 3) C₂ := -(1 + of (ZMod 3) C₂ t)

/-- The block idempotent $`e_- = -(1 - t)`, that is $`(1 - t)/2`, of $`\mathbb{F}_3[C_2]`. -/
noncomputable abbrev eMinus : MonoidAlgebra (ZMod 3) C₂ := -(1 - of (ZMod 3) C₂ t)

/-- $`e_+ = (1 + t)/2` is a block idempotent of $`\mathbb{F}_3[C_2]`. -/
theorem isBlockIdempotent_ePlus : IsBlockIdempotent (toCenter ePlus) := by
  refine isBlockIdempotent_of_coeff id isConj_of_id_eq (χ := fun _ ↦ 2) ?_ (by decide)
    (by decide) (by decide)
  funext g
  revert g
  simp only [coe_toCenter, coeff_neg, coeff_add, coeff_neg, _root_.neg_apply, _root_.add_apply,
    of_apply, one_def, coeff_single, Finsupp.single_apply]
  decide

/-- $`e_- = (1 - t)/2` is a block idempotent of $`\mathbb{F}_3[C_2]`. -/
theorem isBlockIdempotent_eMinus : IsBlockIdempotent (toCenter eMinus) := by
  refine isBlockIdempotent_of_coeff id isConj_of_id_eq
    (χ := fun g ↦ if g = 1 then 2 else 1) ?_ (by decide) (by decide) (by decide)
  funext g
  revert g
  simp only [coe_toCenter, coeff_neg, coeff_sub, coeff_neg, _root_.neg_apply, _root_.sub_apply,
    of_apply, one_def, coeff_single, Finsupp.single_apply]
  decide

/-- In $`\mathbb{F}_3[C_2]` the blocks $`e_+` and $`e_-` form a complete orthogonal family of
idempotents. -/
theorem completeOrthogonalIdempotents_ePlus_eMinus :
    CompleteOrthogonalIdempotents ![toCenter ePlus, toCenter eMinus] := by
  refine CompleteOrthogonalIdempotents.pair_iffₛ.mpr ⟨Subtype.ext (ext (Finsupp.ext fun g ↦ ?_)),
    Subtype.ext (ext (Finsupp.ext fun g ↦ ?_))⟩
  · revert g
    simp only [MulMemClass.coe_mul, coe_toCenter, coeff_mul_eq_sum, coeff_neg, coeff_sub,
      coeff_add, coeff_neg, _root_.neg_apply, _root_.sub_apply, _root_.add_apply,
      ZeroMemClass.coe_zero, coeff_zero, _root_.zero_apply, of_apply, one_def, coeff_single,
      Finsupp.single_apply]
    decide
  · revert g
    simp only [AddMemClass.coe_add, coe_toCenter, coeff_neg, coeff_sub, coeff_add,
      coeff_neg, _root_.neg_apply, _root_.sub_apply, _root_.add_apply, OneMemClass.coe_one,
      of_apply, one_def, coeff_single, Finsupp.single_apply]
    decide

/-- *$`1` is not a block of $`\mathbb{F}_3[C_2]`*: it is a central idempotent, the sum of the two
orthogonal block idempotents $`e_+` and $`e_-`, so it is not primitive. -/
theorem not_isBlockIdempotent_one_zmod_three_c₂ :
    ¬ IsBlockIdempotent (1 : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) C₂)) := by
  have hc := completeOrthogonalIdempotents_ePlus_eMinus
  have hsum := hc.complete
  rw [Fin.sum_univ_two] at hsum
  rw [← hsum]
  exact not_isPrimitiveIdempotent_add isBlockIdempotent_ePlus isBlockIdempotent_eMinus
    (hc.ortho (by decide)) (hc.ortho (by decide))

/-! ### The cyclic group of order $`3` -/

/-- The cyclic group {name}`C₃` of order $`3`. -/
abbrev C₃ : Type := Multiplicative (ZMod 3)

/-- The generator {name}`r` of {name}`C₃`. -/
abbrev r : C₃ := Multiplicative.ofAdd 1

/-- The block idempotent $`1 + r + r^2` of $`\mathbb{F}_2[C_3]`. -/
theorem isBlockIdempotent_one_add_r_add_r_sq :
    IsBlockIdempotent (toCenter (1 + of (ZMod 2) C₃ r + of (ZMod 2) C₃ (r ^ 2))) := by
  refine isBlockIdempotent_of_coeff id isConj_of_id_eq (χ := fun _ ↦ 1) ?_ (by decide)
    (by decide) (by decide)
  funext g
  revert g
  simp only [coe_toCenter, coeff_add, add_apply, of_apply, one_def, coeff_single,
    Finsupp.single_apply]
  decide

/-- The block idempotent $`r + r^2` of $`\mathbb{F}_2[C_3]`. -/
theorem isBlockIdempotent_r_add_r_sq :
    IsBlockIdempotent (toCenter (of (ZMod 2) C₃ r + of (ZMod 2) C₃ (r ^ 2))) := by
  refine isBlockIdempotent_of_coeff id isConj_of_id_eq (χ := fun g ↦ if g = 1 then 0 else 1) ?_
    (by decide) (by decide) (by decide)
  funext g
  revert g
  simp only [coe_toCenter, coeff_add, add_apply, of_apply, coeff_single,
    Finsupp.single_apply]
  decide

section ScalarExtension

variable {K : Type*} [Field K] {α : K}

/-- The element $`1 + \alpha^2 r + \alpha r^2` of $`K[C_3]`. For a root {lean}`α` of $`X^2 + X + 1`
in characteristic $`2` it is a block idempotent ({forward}`isBlockIdempotent_eOne`). -/
noncomputable abbrev eOne (α : K) : MonoidAlgebra K C₃ :=
  1 + α ^ 2 • of K C₃ r + α • of K C₃ (r ^ 2)

/-- The element $`1 + \alpha r + \alpha^2 r^2` of $`K[C_3]`. For a root {lean}`α` of $`X^2 + X + 1`
in characteristic $`2` it is a block idempotent ({forward}`isBlockIdempotent_eTwo`). -/
noncomputable abbrev eTwo (α : K) : MonoidAlgebra K C₃ :=
  1 + α • of K C₃ r + α ^ 2 • of K C₃ (r ^ 2)

/-- A sum over {name}`C₃` is the sum of the values at $`1`, {name}`r` and $`r^2`. -/
theorem sum_c₃ {M : Type*} [AddCommMonoid M] (f : C₃ → M) :
    ∑ g, f g = f 1 + f r + f (r ^ 2) := by
  rw [show (Finset.univ : Finset C₃) = {1, r, r ^ 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), add_assoc]

/-- A root of $`X^2 + X + 1` is a cube root of unity. -/
private theorem cube_eq_one (hα : α ^ 2 + α + 1 = 0) : α ^ 3 = 1 := by
  linear_combination (α - 1) * hα

/-- {name}`r` acts on $`1 + \alpha^2 r + \alpha r^2` by {lean}`α`. -/
theorem eOne_mul_of (hα : α ^ 2 + α + 1 = 0) (g : C₃) :
    eOne α * of K C₃ g = (if g = 1 then 1 else if g = r then α else α ^ 2) • eOne α := by
  refine ext (Finsupp.ext fun h ↦ ?_)
  fin_cases g <;> fin_cases h <;>
    simp +decide [coeff_mul_single_apply, Finsupp.single_apply, one_def] <;>
    grind [cube_eq_one hα]

/-- If {lean}`α` is a root of $`X^2 + X + 1`, then so is $`\alpha^2`. -/
private theorem sq_sq_add_sq_add_one_eq_zero (hα : α ^ 2 + α + 1 = 0) :
    (α ^ 2) ^ 2 + α ^ 2 + 1 = 0 := by
  linear_combination hα + α * cube_eq_one hα

/-- If {lean}`α` is a root of $`X^2 + X + 1`, then $`(\alpha^2)^2 = \alpha`. -/
private theorem sq_sq_eq_self (hα : α ^ 2 + α + 1 = 0) : (α ^ 2) ^ 2 = α := by
  linear_combination α * cube_eq_one hα

/-- $`1 + \alpha r + \alpha^2 r^2` is $`1 + \beta^2 r + \beta r^2` for the other root
$`\beta = \alpha^2` of $`X^2 + X + 1`. -/
theorem eTwo_eq_eOne_pow_two_arg (hα : α ^ 2 + α + 1 = 0) : eTwo α = eOne (α ^ 2) := by
  rw [eTwo, eOne, sq_sq_eq_self hα]

/-- {name}`r` acts on $`1 + \alpha r + \alpha^2 r^2` by $`\alpha^2`. -/
theorem eTwo_mul_of (hα : α ^ 2 + α + 1 = 0) (g : C₃) :
    eTwo α * of K C₃ g = (if g = 1 then 1 else if g = r then α ^ 2 else α) • eTwo α := by
  rw [eTwo_eq_eOne_pow_two_arg hα, eOne_mul_of (sq_sq_add_sq_add_one_eq_zero hα), sq_sq_eq_self hα]

/-- For a root {lean}`α` of $`X^2 + X + 1`, the elements $`1 + \alpha^2 r + \alpha r^2` and
$`1 + \alpha r + \alpha^2 r^2` of $`K[C_3]` are orthogonal. -/
theorem eOne_mul_eTwo (hα : α ^ 2 + α + 1 = 0) : eOne α * eTwo α = 0 := by
  rw [mul_eq_smul_of_mul_of_eq_smul (eOne_mul_of hα)]
  convert zero_smul K (eOne α)
  rw [sum_c₃]
  simp +decide [one_def]
  grind

variable [CharP K 2]

/-- Over a field of characteristic $`2` containing a root {lean}`α` of $`X^2 + X + 1`, for instance
$`\mathbb{F}_4`, $`1 + \alpha^2 r + \alpha r^2` is a block idempotent of $`K[C_3]`. -/
theorem isBlockIdempotent_eOne (hα : α ^ 2 + α + 1 = 0) : IsBlockIdempotent (toCenter (eOne α)) :=
  isBlockIdempotent_of_mul_of_eq_smul _ (by simpa only [coe_toCenter] using eOne_mul_of hα)
    (by simp +decide [one_def]) <| by
    rw [sum_c₃]
    simp +decide [one_def]
    grind [cube_eq_one hα]

/-- Over a field of characteristic $`2` containing a root {lean}`α` of $`X^2 + X + 1`, for instance
$`\mathbb{F}_4`, $`1 + \alpha r + \alpha^2 r^2` is a block idempotent of $`K[C_3]`. -/
theorem isBlockIdempotent_eTwo (hα : α ^ 2 + α + 1 = 0) :
    IsBlockIdempotent (toCenter (eTwo α)) := by
  rw [eTwo_eq_eOne_pow_two_arg hα]
  exact isBlockIdempotent_eOne (sq_sq_add_sq_add_one_eq_zero hα)

/-- *Scalar extension splits a block.* Along $`\mathbb{F}_2 \to K`, for a field {lean}`K` of
characteristic $`2` containing a root {lean}`α` of $`X^2 + X + 1`, the block $`r + r^2` of
$`\mathbb{F}_2[C_3]` maps to the sum of the two blocks $`1 + \alpha^2 r + \alpha r^2` and
$`1 + \alpha r + \alpha^2 r^2` of $`K[C_3]`. -/
theorem centerMapRingHom_r_add_r_sq (hα : α ^ 2 + α + 1 = 0) :
    centerMapRingHom C₃ (ZMod.castHom (dvd_refl 2) K)
        (toCenter (of (ZMod 2) C₃ r + of (ZMod 2) C₃ (r ^ 2))) =
      toCenter (eOne α) + toCenter (eTwo α) := by
  refine Subtype.ext (ext (Finsupp.ext fun h ↦ ?_))
  fin_cases h <;>
    simp +decide [Finsupp.single_apply, one_def] <;> grind

/-- *Scalar extension does not preserve primitivity.* The image in $`K[C_3]` of the block
$`r + r^2` of $`\mathbb{F}_2[C_3]` is not a block idempotent. -/
theorem not_isBlockIdempotent_centerMapRingHom_r_add_r_sq (hα : α ^ 2 + α + 1 = 0) :
    ¬ IsBlockIdempotent (centerMapRingHom C₃ (ZMod.castHom (dvd_refl 2) K)
        (toCenter (of (ZMod 2) C₃ r + of (ZMod 2) C₃ (r ^ 2)))) := by
  rw [centerMapRingHom_r_add_r_sq hα]
  have h : toCenter (eOne α) * toCenter (eTwo α) = 0 := by
    rw [← map_mul, eOne_mul_eTwo hα, map_zero]
  exact not_isPrimitiveIdempotent_add (isBlockIdempotent_eOne hα) (isBlockIdempotent_eTwo hα) h
    ((mul_comm _ _).trans h)

end ScalarExtension

/-- {forward_lean}`𝔽₄ = GaloisField 2 2` contains a root of $`X^2 + X + 1`. -/
theorem exists_sq_add_self_add_one_eq_zero_galoisField_two_two :
    ∃ α : GaloisField 2 2, α ^ 2 + α + 1 = 0 := by
  classical
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨α, hα0, hα1⟩ : ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 := by
    by_contra! h
    have hsurj : Function.Surjective fun b : Bool ↦ if b then (1 : GaloisField 2 2) else 0 :=
      fun a ↦ (em (a = 0)).elim (fun h0 ↦ ⟨false, by simp [h0]⟩) fun h0 ↦ ⟨true, by simp [h a h0]⟩
    have := Fintype.card_le_of_surjective _ hsurj
    rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_bool] at this
    omega
  have h3 : α ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one α hα0
    rwa [← Nat.card_eq_fintype_card, hcard] at this
  refine ⟨α, ?_⟩
  have : (α - 1) * (α ^ 2 + α + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hα1)

/-! ### The symmetric group on three letters -/

/-- The symmetric group {name}`S₃`. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

/-- The $`3`-cycle $`\rho = (0 1 2)` of {name}`S₃`. -/
abbrev ρ : S₃ := finRotate 3

/-- The transposition $`s = (0\ 1)` of {name}`S₃`. -/
abbrev s : S₃ := Equiv.swap 0 1

/-- The classes of {name}`S₃`: the identity, the $`3`-cycles and the transpositions. -/
def classOfS₃ (g : S₃) : Fin 3 :=
  if g = 1 then 0 else if g * g * g = 1 then 1 else 2

/-- {name}`classOfS₃` only identifies conjugate elements. -/
theorem isConj_of_classOfS₃_eq (g h : S₃) (hgh : classOfS₃ g = classOfS₃ h) : IsConj g h := by
  revert g h
  simp only [isConj_iff, classOfS₃]
  decide +kernel

/-- {lean}`g` is conjugate to {name}`ρ` exactly when it is a $`3`-cycle. -/
theorem isConj_ρ_iff (g : S₃) : IsConj g ρ ↔ g ≠ 1 ∧ g * g * g = 1 := by
  revert g
  simp only [isConj_iff]
  decide +kernel

/-- {lean}`g` is conjugate to {name}`s` exactly when it is a transposition. -/
theorem isConj_s_iff (g : S₃) : IsConj g s ↔ g ≠ 1 ∧ g * g = 1 := by
  revert g
  simp only [isConj_iff]
  decide +kernel

/-- $`1 + \rho + \rho^2` is central in $`\mathbb{F}_2[S_3]`. -/
theorem one_add_of_ρ_add_of_ρ_sq_mem_center :
    1 + of (ZMod 2) S₃ ρ + of (ZMod 2) S₃ (ρ ^ 2) ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) S₃) := by
  rw [← conjInvariants_top, mem_conjInvariants_iff_coeff]
  simp only [Subgroup.mem_top, forall_const, coeff_add, add_apply, of_apply,
    one_def, coeff_single, Finsupp.single_apply]
  decide +kernel

/-- $`\rho + \rho^2` is central in $`\mathbb{F}_2[S_3]`. -/
theorem of_ρ_add_of_ρ_sq_mem_center :
    of (ZMod 2) S₃ ρ + of (ZMod 2) S₃ (ρ ^ 2) ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) S₃) := by
  rw [← conjInvariants_top, mem_conjInvariants_iff_coeff]
  simp only [Subgroup.mem_top, forall_const, coeff_add, add_apply, of_apply, coeff_single,
    Finsupp.single_apply]
  decide +kernel

/-- The block idempotent $`1 + \rho + \rho^2` of $`\mathbb{F}_2[S_3]`. -/
noncomputable def blockOneS₃ : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) S₃) :=
  ⟨_, one_add_of_ρ_add_of_ρ_sq_mem_center⟩

/-- The block idempotent $`\rho + \rho^2` of $`\mathbb{F}_2[S_3]`. -/
noncomputable def blockTwoS₃ : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) S₃) :=
  ⟨_, of_ρ_add_of_ρ_sq_mem_center⟩

/-- {name}`blockOneS₃` is $`1 + \rho + \rho^2`. -/
theorem coe_blockOneS₃ : (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) =
    1 + of (ZMod 2) S₃ ρ + of (ZMod 2) S₃ (ρ ^ 2) := by
  rw [blockOneS₃]

/-- {name}`blockTwoS₃` is $`\rho + \rho^2`. -/
theorem coe_blockTwoS₃ : (blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃) =
    of (ZMod 2) S₃ ρ + of (ZMod 2) S₃ (ρ ^ 2) := by
  rw [blockTwoS₃]

/-- The coefficient function of $`1 + \rho + \rho^2` is the indicator of $`\{g \mid g^3 = 1\}`. -/
theorem coeff_blockOneS₃ : ⇑(blockOneS₃ : MonoidAlgebra (ZMod 2) S₃).coeff =
    fun g ↦ if g * g * g = 1 then 1 else 0 := by
  funext g
  revert g
  simp only [blockOneS₃, coeff_add, add_apply, of_apply, one_def, coeff_single,
    Finsupp.single_apply]
  decide +kernel

/-- The coefficient function of $`\rho + \rho^2` is the indicator of the $`3`-cycles. -/
theorem coeff_blockTwoS₃ : ⇑(blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃).coeff =
    fun g ↦ if g ≠ 1 ∧ g * g * g = 1 then 1 else 0 := by
  funext g
  revert g
  simp only [blockTwoS₃, coeff_add, add_apply, of_apply, coeff_single,
    Finsupp.single_apply]
  decide +kernel

/-- $`1 + \rho + \rho^2` is a block idempotent of $`\mathbb{F}_2[S_3]`. -/
theorem isBlockIdempotent_blockOneS₃ : IsBlockIdempotent blockOneS₃ :=
  isBlockIdempotent_of_coeff classOfS₃ isConj_of_classOfS₃_eq coeff_blockOneS₃
    (by decide +kernel) (by decide +kernel) (by simp only [classOfS₃]; decide +kernel)

/-- $`\rho + \rho^2` is a block idempotent of $`\mathbb{F}_2[S_3]`. -/
theorem isBlockIdempotent_blockTwoS₃ : IsBlockIdempotent blockTwoS₃ :=
  isBlockIdempotent_of_coeff classOfS₃ isConj_of_classOfS₃_eq coeff_blockTwoS₃
    (by decide +kernel) (by decide +kernel) (by simp only [classOfS₃]; decide +kernel)

/-- The blocks of $`\mathbb{F}_2[S_3]` sum to $`1`. -/
theorem blockOneS₃_add_blockTwoS₃ : blockOneS₃ + blockTwoS₃ = 1 := by
  refine Subtype.ext (ext (Finsupp.ext fun g ↦ ?_))
  rw [Subalgebra.coe_add, coeff_add, add_apply, coeff_blockOneS₃, coeff_blockTwoS₃,
    OneMemClass.coe_one, one_def, coeff_single, Finsupp.single_apply]
  revert g
  decide +kernel

/-- The blocks of $`\mathbb{F}_2[S_3]` are orthogonal. -/
theorem blockOneS₃_mul_blockTwoS₃ : blockOneS₃ * blockTwoS₃ = 0 := by
  refine Subtype.ext (ext (Finsupp.ext fun g ↦ ?_))
  rw [Subalgebra.coe_mul, coeff_mul_eq_sum, coeff_blockOneS₃, coeff_blockTwoS₃]
  revert g
  simp only [ZeroMemClass.coe_zero, coeff_zero, zero_apply]
  decide +kernel

/-- *$`\mathbb{F}_3[S_3]` has a single block*: its only block idempotent is $`1`. -/
theorem isBlockIdempotent_iff_eq_one_zmod_three_s₃
    (b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃)) :
    IsBlockIdempotent b ↔ b = 1 := by
  refine ⟨eq_of_isBlockIdempotent_of_coeff classOfS₃ isConj_of_classOfS₃_eq coeff_one_center
    (by simp only [classOfS₃]; decide +kernel), ?_⟩
  rintro rfl
  exact isBlockIdempotent_of_coeff classOfS₃ isConj_of_classOfS₃_eq coeff_one_center
    (by decide +kernel) (by decide +kernel) (by simp only [classOfS₃]; decide +kernel)

/-! ### Lifting blocks to $`\mathbb{Z}_2` -/

section Lift

open _root_.IsLocalRing

/-- Reduction modulo $`2` detects blocks: a central idempotent of $`\mathbb{Z}_2[G]` is a block
idempotent exactly when its reduction in $`\mathbb{F}_2[G]` is. -/
theorem isBlockIdempotent_centerMapRingHom_toZMod_iff {G : Type*} [Group G] [Finite G]
    {b : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] G)} (hb : IsIdempotentElem b) :
    IsBlockIdempotent (centerMapRingHom G PadicInt.toZMod b) ↔ IsBlockIdempotent b :=
  isBlockIdempotent_centerMapRingHom_iff (maximalIdeal ℤ_[2]) (ZMod.ringHom_surjective _)
    PadicInt.ker_toZMod hb

/-- Two block idempotents of $`\mathbb{Z}_2[G]` with the same reduction in $`\mathbb{F}_2[G]` are
equal. -/
theorem eq_of_centerMapRingHom_toZMod_eq {G : Type*} [Group G] [Finite G]
    {b c : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] G)} (hb : IsBlockIdempotent b)
    (hc : IsBlockIdempotent c)
    (h : centerMapRingHom G PadicInt.toZMod b = centerMapRingHom G PadicInt.toZMod c) :
    b = c :=
  (bijOn_centerMapRingHom_isBlockIdempotent (maximalIdeal ℤ_[2]) (ZMod.ringHom_surjective _)
    PadicInt.ker_toZMod).injOn hb hc h

/-- If $`1` is the only block idempotent of $`\mathbb{F}_2[G]`, then $`1` is the only block
idempotent of $`\mathbb{Z}_2[G]`. -/
private theorem isBlockIdempotent_iff_eq_one_padicInt_of_zmod {G : Type*} [Group G] [Finite G]
    (h : ∀ c : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) G), IsBlockIdempotent c ↔ c = 1)
    (b : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] G)) : IsBlockIdempotent b ↔ b = 1 := by
  have h1 : IsBlockIdempotent (1 : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] G)) := by
    rw [← isBlockIdempotent_centerMapRingHom_toZMod_iff .one, map_one, h]
  refine ⟨fun hb ↦ eq_of_centerMapRingHom_toZMod_eq hb h1 ?_, fun h' ↦ h' ▸ h1⟩
  rw [map_one, ← h]
  exact (isBlockIdempotent_centerMapRingHom_toZMod_iff hb.isIdempotentElem).mpr hb

/-- The maximal ideal $`(2)` of $`\mathbb{Z}_2` is not nilpotent. -/
theorem not_isNilpotent_maximalIdeal_padicInt_two : ¬ IsNilpotent (maximalIdeal ℤ_[2]) := by
  rintro ⟨n, hn⟩
  have h2 : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat]
    decide
  have : (2 : ℤ_[2]) ^ n ∈ maximalIdeal ℤ_[2] ^ n := Ideal.pow_mem_pow h2 n
  rw [hn, Submodule.zero_eq_bot, Ideal.mem_bot] at this
  exact pow_ne_zero n two_ne_zero this

/-- *Blocks of $`\mathbb{Z}_2[1]`.* The only block idempotent of $`\mathbb{Z}_2[1]` is $`1`, the
lift of the block $`1` of $`\mathbb{F}_2[1]`, although the maximal ideal of $`\mathbb{Z}_2` is not
nilpotent ({name}`not_isNilpotent_maximalIdeal_padicInt_two`). -/
theorem isBlockIdempotent_iff_eq_one_padicInt_unit
    (b : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] Unit)) : IsBlockIdempotent b ↔ b = 1 :=
  isBlockIdempotent_iff_eq_one_padicInt_of_zmod (fun c ↦ ⟨eq_of_isBlockIdempotent_of_coeff id
    isConj_of_id_eq coeff_one_center (by decide), fun h ↦ h ▸ isBlockIdempotent_of_coeff id
    isConj_of_id_eq coeff_one_center (by decide) (by decide) (by decide)⟩) b

/-- $`3` is a unit of $`\mathbb{Z}_2`. -/
theorem exists_three_mul_eq_one_padicInt_two : ∃ u : ℤ_[2], 3 * u = 1 := by
  have : IsUnit (3 : ℤ_[2]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat]
    decide
  obtain ⟨u, hu⟩ := this.exists_right_inv
  exact ⟨u, hu⟩

variable {u : ℤ_[2]}

/-- The inverse of $`3` in $`\mathbb{Z}_2` reduces to $`1` modulo $`2`. -/
private theorem toZMod_eq_one (hu : 3 * u = 1) : PadicInt.toZMod u = 1 := by
  have := congr_arg PadicInt.toZMod hu
  rw [map_mul, map_one, map_ofNat] at this
  revert this
  generalize PadicInt.toZMod u = a
  revert a
  decide

/-- The coefficients of $`(1 + r + r^2)/3` in $`\mathbb{Z}_2[C_3]`. -/
theorem coeff_smul_one_add_r_add_r_sq :
    ⇑(u • (1 + of ℤ_[2] C₃ r + of ℤ_[2] C₃ (r ^ 2))).coeff = fun _ ↦ u := by
  funext g
  fin_cases g <;> simp +decide [one_def, Finsupp.single_apply]

/-- $`(1 + r + r^2)/3` is idempotent in $`\mathbb{Z}_2[C_3]`. -/
theorem isIdempotentElem_smul_one_add_r_add_r_sq (hu : 3 * u = 1) :
    IsIdempotentElem (u • (1 + of ℤ_[2] C₃ r + of ℤ_[2] C₃ (r ^ 2))) := by
  refine ext (DFunLike.coe_injective (funext fun g ↦ ?_))
  rw [coeff_mul_eq_sum, coeff_smul_one_add_r_add_r_sq, sum_c₃]
  linear_combination u * hu

/-- $`(2 - r - r^2)/3 = 1 - (1 + r + r^2)/3` in $`\mathbb{Z}_2[C_3]`. -/
theorem smul_two_sub_r_sub_r_sq (hu : 3 * u = 1) :
    u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2)) =
      1 - u • (1 + of ℤ_[2] C₃ r + of ℤ_[2] C₃ (r ^ 2)) := by
  refine ext (Finsupp.ext fun g ↦ ?_)
  fin_cases g <;> simp +decide [one_def, Finsupp.single_apply]
  grind

/-- The reduction of $`(1 + r + r^2)/3 \in \mathbb{Z}_2[C_3]` in $`\mathbb{F}_2[C_3]` is
$`1 + r + r^2` (here $`u = 1/3`). -/
theorem centerMapRingHom_toZMod_smul_one_add_r_add_r_sq (hu : 3 * u = 1) :
    centerMapRingHom C₃ PadicInt.toZMod
        (toCenter (u • (1 + of ℤ_[2] C₃ r + of ℤ_[2] C₃ (r ^ 2)))) =
      toCenter (1 + of (ZMod 2) C₃ r + of (ZMod 2) C₃ (r ^ 2)) := by
  refine Subtype.ext (ext (Finsupp.ext fun g ↦ ?_))
  rw [coe_centerMapRingHom, coe_toCenter, coeff_mapRingHom, coeff_smul_one_add_r_add_r_sq,
    toZMod_eq_one hu]
  fin_cases g <;> simp +decide [one_def, Finsupp.single_apply]

/-- *Lifting the blocks of $`\mathbb{F}_2[C_3]`.* $`(1 + r + r^2)/3`, the lift of the block
$`1 + r + r^2` of $`\mathbb{F}_2[C_3]` ({name}`centerMapRingHom_toZMod_smul_one_add_r_add_r_sq`), is
a block idempotent of $`\mathbb{Z}_2[C_3]` (here $`u = 1/3`). -/
theorem isBlockIdempotent_smul_one_add_r_add_r_sq (hu : 3 * u = 1) :
    IsBlockIdempotent (toCenter (u • (1 + of ℤ_[2] C₃ r + of ℤ_[2] C₃ (r ^ 2)))) := by
  refine (isBlockIdempotent_centerMapRingHom_toZMod_iff (G := C₃)
    ((isIdempotentElem_smul_one_add_r_add_r_sq hu).map toCenter)).mp ?_
  rw [centerMapRingHom_toZMod_smul_one_add_r_add_r_sq hu]
  exact isBlockIdempotent_one_add_r_add_r_sq

/-- The reduction of $`(2 - r - r^2)/3 \in \mathbb{Z}_2[C_3]` in $`\mathbb{F}_2[C_3]` is $`r + r^2`
(here $`u = 1/3`). -/
theorem centerMapRingHom_toZMod_smul_two_sub_r_sub_r_sq (hu : 3 * u = 1) :
    centerMapRingHom C₃ PadicInt.toZMod
        (toCenter (u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2)))) =
      toCenter (of (ZMod 2) C₃ r + of (ZMod 2) C₃ (r ^ 2)) := by
  refine Subtype.ext (ext (Finsupp.ext fun g ↦ ?_))
  rw [coe_centerMapRingHom, coe_toCenter, smul_two_sub_r_sub_r_sq hu, map_sub, map_one,
    coeff_sub, sub_apply, coeff_mapRingHom, coeff_smul_one_add_r_add_r_sq,
    toZMod_eq_one hu]
  fin_cases g <;> simp +decide [one_def, Finsupp.single_apply]

/-- *Lifting the blocks of $`\mathbb{F}_2[C_3]`.* $`(2 - r - r^2)/3`, the lift of the block
$`r + r^2` of $`\mathbb{F}_2[C_3]` ({name}`centerMapRingHom_toZMod_smul_two_sub_r_sub_r_sq`), is a
block idempotent of $`\mathbb{Z}_2[C_3]` (here $`u = 1/3`). -/
theorem isBlockIdempotent_smul_two_sub_r_sub_r_sq (hu : 3 * u = 1) :
    IsBlockIdempotent (toCenter (u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2)))) := by
  have he : IsIdempotentElem (u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2))) := by
    rw [smul_two_sub_r_sub_r_sq hu]
    exact (isIdempotentElem_smul_one_add_r_add_r_sq hu).one_sub
  rw [← isBlockIdempotent_centerMapRingHom_toZMod_iff (G := C₃) (he.map toCenter),
    centerMapRingHom_toZMod_smul_two_sub_r_sub_r_sq hu]
  exact isBlockIdempotent_r_add_r_sq

/-- The ordinary idempotents $`(1 \pm t)/2` of $`\mathbb{Q}_2[C_2]` are not in $`\mathbb{Z}_2[C_2]`:
no $`x \in \mathbb{Z}_2[C_2]` satisfies $`2 x = 1 + t` or $`2 x = 1 - t`, since the coefficient of
$`1` would be $`1/2`. -/
theorem two_smul_ne_one_add_of_t_and_one_sub_of_t (x : MonoidAlgebra ℤ_[2] C₂) :
    (2 : ℤ_[2]) • x ≠ 1 + of ℤ_[2] C₂ t ∧ (2 : ℤ_[2]) • x ≠ 1 - of ℤ_[2] C₂ t := by
  have key (y : MonoidAlgebra ℤ_[2] C₂) (hy : y.coeff 1 = 1) : (2 : ℤ_[2]) • x ≠ y := by
    intro h
    have := congr_arg (fun z : MonoidAlgebra ℤ_[2] C₂ ↦ PadicInt.toZMod (z.coeff 1)) h
    simp only [coeff_smul_apply, smul_eq_mul, map_mul, map_ofNat, hy, map_one] at this
    revert this
    generalize PadicInt.toZMod (x.coeff 1) = a
    revert a
    decide
  exact ⟨key _ (by simp +decide [one_def]), key _ (by simp +decide [one_def])⟩

/-- *Blocks of $`\mathbb{Z}_2[C_2]`.* The only block idempotent of $`\mathbb{Z}_2[C_2]` is $`1`,
matching the single block of $`\mathbb{F}_2[C_2]`. -/
theorem isBlockIdempotent_iff_eq_one_padicInt_c₂
    (b : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] C₂)) : IsBlockIdempotent b ↔ b = 1 :=
  isBlockIdempotent_iff_eq_one_padicInt_of_zmod isBlockIdempotent_iff_eq_one_zmod_two_c₂ b

end Lift

end TauCeti.GroupAlgebraBlockExamples
