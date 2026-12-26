/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation of character idempotents at characters

Let $`O` be a commutative ring, $`H` a finite commutative group, and $`\chi`, a monoid homomorphism
from $`H` to $`O^{\times}`, a character of $`H` with character idempotent
$`e_{\chi} = (\#H)^{-1} \sum_{a \in H} \chi(a)^{-1} a \in O[H]`
({name}`TauCeti.charIdempotent` of $`\chi`). This file computes the character evaluations
{name}`MonoidHom.charEval` of $`e_{\chi}` and of its
pushforward into $`O[G]` along a subgroup inclusion $`H \le G`:

* {forward}`MonoidHom.charEval_charIdempotent_self`: when $`\#H` is a unit in $`O`,
  $`\chi(e_{\chi}) = 1` over any commutative ring $`O`.
* {forward}`MonoidHom.charEval_charIdempotent_of_ne`: over a domain $`O`, $`\psi(e_{\chi}) = 0` for
  $`\chi \ne \psi`, without assuming $`\#H` is a unit.
* {forward}`MonoidHom.charEval_charIdempotent`: over a domain in which $`\#H` is a unit,
  $`\psi(e_{\chi}) = \delta_{\chi\psi}`.
* {forward}`MonoidHom.charEval_mapDomainAlgHom_charIdempotent_mul_eq_zero`: over a domain $`O`, if
  $`\psi` vanishes on $`x` whenever it restricts to $`\chi`, then $`\psi(e_{\chi} \cdot x) = 0`.

Together with completeness $`\sum_{\chi} e_{\chi} = 1` ({name}`TauCeti.sum_charIdempotent`) these
values split the group algebra, after any base change: for a domain $`O` with enough roots of unity
in which $`\#H` is a unit and any commutative $`O`-algebra $`A`, evaluation at the characters
$`\chi`, a monoid homomorphism from $`H` to $`O^{\times}`, is an $`A`-algebra isomorphism
$`A[H] \simeq_{A} \prod_{\chi} A` ({forward}`TauCeti.MonoidAlgebra.charEvalPiAlgEquiv`), with
inverse $`f \mapsto \sum_{\chi} f(\chi) e_{\chi}`. The coefficient ring $`A` need not be a domain,
and need not contain more roots of unity than the image of $`O`.
-/

public section

namespace MonoidHom

section CommRing

variable {O H G : Type*} [CommRing O] [CommGroup H] [Fintype H] [CommGroup G]

/-- When $`\#H` is a unit in {lean}`O`, a character {lean}`χ` evaluates to $`1` on its own character
idempotent $`e_{\chi}`. No domain hypothesis on {lean}`O` is required. -/
@[simp]
theorem charEval_charIdempotent_self (hH : IsUnit (Fintype.card H : O)) (χ : H →* Oˣ) :
    χ.charEval (TauCeti.charIdempotent χ) = 1 := by
  let := Fintype.ofFinite (⊤ : Subgroup H)
  rw [TauCeti.charIdempotent_eq_smul_subgroupCharSum, map_smul,
    MonoidHom.charEval_subgroupCharSum_of_le_ker χ⁻¹ χ ⊤ (fun h _ ↦ by simp [MonoidHom.mem_ker]),
    Subgroup.card_top, smul_eq_mul, Nat.card_eq_fintype_card, Ring.inverse_mul_cancel _ hH]

/-- Over a domain, a character {lean}`ψ` vanishes on the character idempotent $`e_{\chi}` of any
distinct character $`\chi \ne \psi`. No unit hypothesis on $`\#H` is required. -/
@[simp]
theorem charEval_charIdempotent_of_ne [IsDomain O] {χ ψ : H →* Oˣ} (h : χ ≠ ψ) :
    ψ.charEval (TauCeti.charIdempotent χ) = 0 := by
  classical
  let := Fintype.ofFinite (⊤ : Subgroup H)
  rw [TauCeti.charIdempotent_eq_smul_subgroupCharSum, map_smul,
    MonoidHom.charEval_subgroupCharSum_inv_top, ite_eq_right h, smul_zero]

/-- Over a domain in which $`\#H` is a unit, $`e_{\chi}` evaluates to the Kronecker delta at
characters of {lean}`H`. -/
theorem charEval_charIdempotent [IsDomain O] [DecidableEq (H →* Oˣ)]
    (hH : IsUnit (Nat.card H : O)) (χ ψ : H →* Oˣ) :
    ψ.charEval (TauCeti.charIdempotent χ) = if χ = ψ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact charEval_charIdempotent_self (Nat.card_eq_fintype_card (α := H) ▸ hH) χ
  · exact charEval_charIdempotent_of_ne h

omit [Fintype H] in
/-- Over a domain {lean}`O`, if {lean}`ψ : G →* Oˣ` vanishes on $`x : O[G]` whenever {lean}`ψ`
restricts to {lean}`χ` on {lean}`H`, then {lean}`ψ` vanishes on $`e_{\chi} \cdot x` unconditionally.
No unit hypothesis on $`\#H` is required. -/
theorem charEval_mapDomainAlgHom_charIdempotent_mul_eq_zero [IsDomain O] {H : Subgroup G}
    [Fintype H] {χ : H →* Oˣ} {x : MonoidAlgebra O G} {ψ : G →* Oˣ}
    (hx : ψ.comp H.subtype = χ → ψ.charEval x = 0) :
    ψ.charEval (MonoidAlgebra.mapDomainAlgHom O O H.subtype (TauCeti.charIdempotent χ) * x) =
      0 := by
  rw [map_mul]
  by_cases hψ : ψ.comp H.subtype = χ
  · rw [hx hψ, mul_zero]
  · simp only [MonoidAlgebra.mapDomainAlgHom_apply, charEval_mapDomain,
      charEval_charIdempotent_of_ne (Ne.symm hψ), zero_mul]

end CommRing

section BaseChange

open MonoidAlgebra

variable {O A H : Type*} [CommRing O] [CommRing A] [Algebra O A] [CommGroup H] [Fintype H]

/-- Multiplying the image in $`A[H]` of a character idempotent $`e_{\chi}` by {lean}`x` scales it by
the value of {lean}`x` at {lean}`χ`. -/
theorem mul_mapAlgHom_charIdempotent (χ : H →* Oˣ) (x : MonoidAlgebra A H) :
    x * mapAlgHom H (Algebra.ofId O A) (TauCeti.charIdempotent χ) =
      ((Units.map (algebraMap O A : O →* A)).comp χ).charEval x •
        mapAlgHom H (Algebra.ofId O A) (TauCeti.charIdempotent χ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | single h a =>
    have h1 : single h a = a • single h (1 : A) := by rw [smul_single', mul_one]
    -- The one real step: `h e_χ = χ(h) e_χ` in `O[H]`, pushed into `A[H]`.
    have h2 : single h (1 : A) * mapAlgHom H (Algebra.ofId O A) (TauCeti.charIdempotent χ) =
        algebraMap O A (χ h) • mapAlgHom H (Algebra.ofId O A) (TauCeti.charIdempotent χ) := by
      rw [← map_one (Algebra.ofId O A), ← mapAlgHom_single, ← map_mul,
        TauCeti.single_mul_charIdempotent, map_smul, algebraMap_smul]
    rw [h1, smul_mul_assoc, h2, smul_smul]
    simp

end BaseChange

end MonoidHom

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

section BaseChange

variable {O A H : Type*} [CommRing O] [CommRing A] [Algebra O A] [CommGroup H] [Fintype H]
  [IsDomain O]

/-- The images in $`A[H]` of the character idempotents still evaluate to the Kronecker delta at the
characters of {lean}`H`. -/
theorem charEval_mapAlgHom_charIdempotent [DecidableEq (H →* Oˣ)] (hH : IsUnit (Nat.card H : O))
    (χ ψ : H →* Oˣ) :
    ((Units.map (algebraMap O A : O →* A)).comp ψ).charEval
        (mapAlgHom H (Algebra.ofId O A) (charIdempotent χ)) =
      if χ = ψ then 1 else 0 := by
  rw [MonoidHom.charEval_mapAlgHom, MonoidHom.charEval_charIdempotent hH]
  split_ifs <;> simp

/-- The joint evaluation $`A[H] \to \prod_{\chi} A` at the characters $`\chi`, a monoid homomorphism
from $`H` to $`O^{\times}`, is inverted by $`f \mapsto \sum_{\chi} f(\chi) e_{\chi}`. -/
private theorem charEval_sum_smul_mapAlgHom_charIdempotent (hH : IsUnit (Nat.card H : O))
    (f : (H →* Oˣ) → A) (ψ : H →* Oˣ) :
    ((Units.map (algebraMap O A : O →* A)).comp ψ).charEval
        (∑ χ, f χ • mapAlgHom H (Algebra.ofId O A) (charIdempotent χ)) = f ψ := by
  classical
  rw [map_sum, Finset.sum_eq_single ψ]
  · rw [map_smul, charEval_mapAlgHom_charIdempotent hH]
    simp
  · intro χ _ hχ
    rw [map_smul, charEval_mapAlgHom_charIdempotent hH]
    simp [hχ]
  · simp

variable [HasEnoughRootsOfUnity O (Monoid.exponent H)]

/-- The images in $`A[H]` of the character idempotents still sum to $`1`. -/
theorem sum_mapAlgHom_charIdempotent (hH : IsUnit (Nat.card H : O)) :
    ∑ χ : H →* Oˣ, mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) = 1 := by
  rw [← map_sum, sum_charIdempotent hH, map_one]

variable (O) in
/-- *Splitting a group algebra by characters.* Let {lean}`H` be a finite commutative group and
{lean}`O` a domain with enough roots of unity in which $`\#H` is a unit. For every commutative
{lean}`O`-algebra {lean}`A`, evaluation at the characters $`\chi`, a monoid homomorphism from $`H`
to $`O^{\times}`,, pushed into {lean}`A`, is an {lean}`A`-algebra isomorphism
$`A[H] \simeq_{A} \prod_{\chi} A`. Its inverse sends $`f` to $`\sum_{\chi} f(\chi) e_{\chi}`, where
$`e_{\chi}` is the character idempotent of $`\chi`, an element of $`O[H]` mapped to $`A[H]`
({forward}`TauCeti.MonoidAlgebra.charEvalPiAlgEquiv_symm_apply`). -/
noncomputable def charEvalPiAlgEquiv (hH : IsUnit (Nat.card H : O)) :
    _root_.MonoidAlgebra A H ≃ₐ[A] ((H →* Oˣ) → A) :=
  AlgEquiv.ofBijective
    (AlgHom.pi fun χ ↦ ((Units.map (algebraMap O A : O →* A)).comp χ).charEval) <|
    Function.bijective_iff_has_inverse.2
      ⟨fun f ↦ ∑ χ, f χ • mapAlgHom H (Algebra.ofId O A) (charIdempotent χ),
        fun x ↦ by
          simp_rw [AlgHom.pi_apply, ← MonoidHom.mul_mapAlgHom_charIdempotent, ← Finset.mul_sum,
            sum_mapAlgHom_charIdempotent hH, mul_one],
        fun f ↦ funext fun ψ ↦ charEval_sum_smul_mapAlgHom_charIdempotent hH f ψ⟩

/-- The {lean}`χ`-coordinate of {name}`charEvalPiAlgEquiv` is evaluation at {lean}`χ`. -/
@[simp]
theorem charEvalPiAlgEquiv_apply (hH : IsUnit (Nat.card H : O)) {x : _root_.MonoidAlgebra A H}
    {χ : H →* Oˣ} :
    charEvalPiAlgEquiv O hH x χ = ((Units.map (algebraMap O A : O →* A)).comp χ).charEval x :=
  (rfl)

/-- {name}`charEvalPiAlgEquiv` sends {lean}`single h a` to the family $`\chi \mapsto a \chi(h)`. -/
theorem charEvalPiAlgEquiv_single (hH : IsUnit (Nat.card H : O)) (h : H) (a : A)
    (χ : H →* Oˣ) :
    charEvalPiAlgEquiv O hH (single h a) χ = a * algebraMap O A (χ h) := by
  simp

/-- The inverse of {name}`charEvalPiAlgEquiv` is $`f \mapsto \sum_{\chi} f(\chi) e_{\chi}`. -/
theorem charEvalPiAlgEquiv_symm_apply (hH : IsUnit (Nat.card H : O)) (f : (H →* Oˣ) → A) :
    (charEvalPiAlgEquiv O hH).symm f =
      ∑ χ, f χ • mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) := by
  rw [AlgEquiv.symm_apply_eq]
  exact funext fun ψ ↦ (charEval_sum_smul_mapAlgHom_charIdempotent hH f ψ).symm

end BaseChange

end TauCeti.MonoidAlgebra
