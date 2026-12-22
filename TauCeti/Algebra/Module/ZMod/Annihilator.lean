/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.Dual
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.FiniteAbelian.Duality
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.RingTheory.RootsOfUnity.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Annihilators in biadditive pairings into $`\mathbb{Z}/n`

Let $`n \ne 0`, let $`N` be an additive commutative group killed by $`n`, and suppose the left
adjoint $`e`, an additive homomorphism from $`M` to the additive homomorphisms from $`N` to
$`\operatorname{ZMod}(n)`, is bijective. The annihilator of a subgroup $`H \le N` is the kernel of
the restricted pairing {name}`AddMonoidHom.compl₂` of $`e` with {name}`AddSubgroup.subtype` of $`H`.
Its {name}`Nat.card` equals the index of $`H`, and
{lean}`∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] {n : ℕ} (e : M →+ N →+ ZMod n) (H : AddSubgroup N), Nat.card (e.compl₂ H.subtype).ker * Nat.card H = Nat.card M`.
Neither identity requires finiteness. The first gives zero on both sides when $`H` has infinite
index; the second gives zero on both sides whenever $`N` (and hence $`M`) is infinite.

Consequently, when $`M` is finite, a subgroup $`U \le M` orthogonal to $`H` satisfies
{forward_lean}`Nat.card U * Nat.card H ≤ Nat.card M`.

When $`N` is finite, an arbitrary subgroup $`U \le M` equals this annihilator if and only if it is
orthogonal to $`H` and {forward_lean}`Nat.card U * Nat.card H = Nat.card M`. This counting criterion
upgrades orthogonality and order computations to equality of local conditions under finite Tate
pairings. It works for composite $`n`, without choosing module structures or bases. Bijectivity of
the left adjoint is not asserted to be two-sided perfection for infinite $`N`.

The proofs use Mathlib's identification of the kernel of character restriction with the characters
of the quotient, {name}`TauCeti.natCard_addMonoidHom_zmod` for their order, and Mathlib's
character-duality theorem {name}`CommGroup.forall_monoidHom_apply_eq_one_iff` for
{forward}`AddMonoidHom.ker_flip_compl₂_subtype_ker_compl₂_subtype_zmod`, with companions for
pairings valued in an arbitrary group $`C` with an additive isomorphism
$`C \simeq_{+} \operatorname{ZMod}(n)`.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, §2, for the application to local
  conditions under Tate duality.
-/

public section

namespace AddMonoidHom

variable {n : ℕ} [NeZero n] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  (e : M →+ N →+ ZMod n)

/-- If $`n \ne 0`, {lean}`N` is killed by {lean}`n`, and the left adjoint {lean}`e` is bijective,
the annihilator of {lean}`H` has {name}`Nat.card` equal to $`[N : H]`. No finiteness is required. -/
theorem natCard_ker_compl₂_subtype_eq_index_zmod (he : Function.Bijective e)
    (hN : ∀ y : N, n • y = 0) (H : AddSubgroup N) :
    Nat.card (e.compl₂ H.subtype).ker = H.index := by
  let E := Equiv.ofBijective e he
  have hmem (x : M) : x ∈ (e.compl₂ H.subtype).ker ↔
      E x ∈ (domRestrictHom H (ZMod n)).ker := by
    rw [mem_ker_compl₂_subtype_iff, mem_ker, AddMonoidHom.ext_iff]
    simp only [domRestrictHom_apply, domRestrict_apply, E, Equiv.ofBijective_apply, zero_apply,
      Subtype.forall]
  rw [Nat.card_congr (Equiv.subtypeEquiv E hmem),
    Nat.card_congr (domRestrictHomKerEquiv (ZMod n) H).toEquiv,
    TauCeti.natCard_addMonoidHom_zmod]
  · rfl
  · intro y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    rw [← map_nsmul, hN, map_zero]

/-- If $`n \ne 0`, {lean}`N` is killed by {lean}`n`, and the left adjoint {lean}`e` is bijective,
the product of the {name}`Nat.card`s of the annihilator and {lean}`H` equals {lean}`Nat.card M`. No
finiteness is required. -/
theorem natCard_ker_compl₂_subtype_mul_natCard_zmod (he : Function.Bijective e)
    (hN : ∀ y : N, n • y = 0) (H : AddSubgroup N) :
    Nat.card (e.compl₂ H.subtype).ker * Nat.card H = Nat.card M := by
  rw [e.natCard_ker_compl₂_subtype_eq_index_zmod he hN, H.index_mul_card,
    Nat.card_congr (Equiv.ofBijective e he), TauCeti.natCard_addMonoidHom_zmod hN]

/-- If $`n \ne 0`, {lean}`N` is killed by {lean}`n`, the left adjoint {lean}`e` is bijective and
{lean}`M` is finite, then orthogonal subgroups $`U \le M` and $`H \le N` satisfy
{lean}`Nat.card U * Nat.card H ≤ Nat.card M`. -/
theorem natCard_mul_natCard_le_zmod [Finite M] (he : Function.Bijective e)
    (hN : ∀ y : N, n • y = 0) {U : AddSubgroup M} {H : AddSubgroup N}
    (horth : ∀ x ∈ U, ∀ y ∈ H, e x y = 0) : Nat.card U * Nat.card H ≤ Nat.card M := by
  rw [← e.natCard_ker_compl₂_subtype_mul_natCard_zmod he hN H]
  refine Nat.mul_le_mul_right _ (AddSubgroup.card_le_of_le fun x hx ↦ ?_)
  ext ⟨y, hy⟩
  exact horth x hx y hy

/-- For finite {lean}`N` killed by $`n \ne 0` and bijective left adjoint {lean}`e`, a subgroup
$`U \le M` equals the annihilator of {lean}`H` if and only if {lean}`U` is orthogonal to {lean}`H`
and {lean}`Nat.card U * Nat.card H = Nat.card M`. -/
theorem eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_zmod [Finite N]
    (he : Function.Bijective e) (hN : ∀ y : N, n • y = 0) (U : AddSubgroup M) (H : AddSubgroup N) :
    U = (e.compl₂ H.subtype).ker ↔
      (∀ x ∈ U, ∀ y ∈ H, e x y = 0) ∧ Nat.card U * Nat.card H = Nat.card M := by
  have : Finite (N →+ ZMod n) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite M := Finite.of_injective e he.1
  have hle : U ≤ (e.compl₂ H.subtype).ker ↔ ∀ x ∈ U, ∀ y ∈ H, e x y = 0 := by
    simp only [IsMemLE.le_iff_mem_imp_mem, mem_ker_compl₂_subtype_iff]
  constructor
  · intro h
    exact ⟨hle.mp h.le, h ▸ e.natCard_ker_compl₂_subtype_mul_natCard_zmod he hN H⟩
  · rintro ⟨horth, hcard⟩
    apply AddSubgroup.eq_of_le_of_card_ge (hle.mpr horth)
    have h := e.natCard_ker_compl₂_subtype_mul_natCard_zmod he hN H
    exact (Nat.mul_right_cancel Nat.card_pos (h.trans hcard.symm)).le

/-- *Double-annihilator theorem for finite $`\mathbb{Z}/n`-pairings.* For finite {lean}`N` killed by
$`n \ne 0` and bijective left adjoint {lean}`e : M →+ N →+ ZMod n`, the annihilator under
{lean}`e.flip` of the annihilator of $`H \le N` is {lean}`H` itself. -/
@[simp]
theorem ker_flip_compl₂_subtype_ker_compl₂_subtype_zmod [Finite N] (he : Function.Bijective e)
    (hN : ∀ y : N, n • y = 0) (H : AddSubgroup N) :
    (e.flip.compl₂ (e.compl₂ H.subtype).ker.subtype).ker = H := by
  have := TauCeti.hasEnoughRootsOfUnity_multiplicative_zmod_exponent hN
  ext y
  have hyH : y ∈ H ↔ Multiplicative.ofAdd y ∈ H.toSubgroup := by
    rw [Multiplicative.mem_toSubgroup, toAdd_ofAdd]
  rw [mem_ker_compl₂_subtype_iff, hyH,
    ← CommGroup.forall_monoidHom_apply_eq_one_iff (Multiplicative (ZMod n)) H.toSubgroup,
    (AddMonoidHom.toMultiplicativeUnits.surjective.comp he.2).forall]
  refine forall_congr' fun x ↦ ?_
  simp [AddMonoidHom.toMultiplicativeUnits_apply_apply, mem_ker_compl₂_subtype_iff,
    Multiplicative.mem_toSubgroup, flip_apply]

/-- For finite {lean}`N` killed by $`n \ne 0`, a group {lean}`C` equipped with
{lean}`eC : C ≃+ ZMod n`, and a pairing {lean}`d : M →+ N →+ C` whose left adjoint is bijective, a
subgroup $`U \le M` equals the annihilator of $`H \le N` if and only if {lean}`U` is orthogonal to
{lean}`H` and {lean}`Nat.card U * Nat.card H = Nat.card M`. -/
theorem eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_of_addEquiv_zmod
    {C : Type*} [AddCommGroup C] [Finite N] (d : M →+ N →+ C) (eC : C ≃+ ZMod n)
    (hd : Function.Bijective d) (hN : ∀ y : N, n • y = 0) (U : AddSubgroup M) (H : AddSubgroup N) :
    U = (d.compl₂ H.subtype).ker ↔
      (∀ x ∈ U, ∀ y ∈ H, d x y = 0) ∧ Nat.card U * Nat.card H = Nat.card M := by
  let e : M →+ N →+ ZMod n := d.compr₂ eC.toAddMonoidHom
  have he : Function.Bijective e := eC.addMonoidHomCongrRight.bijective.comp hd
  rw [← ker_compl₂_compr₂_of_injective d H.subtype eC.toAddMonoidHom eC.injective,
    e.eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_zmod he hN]
  simp [e]

/-- *Double-annihilator theorem for {lean}`C`-valued pairings ({lean}`C ≃+ ZMod n`).* For finite
{lean}`N` killed by $`n \ne 0` and a pairing {lean}`d : M →+ N →+ C` whose left adjoint is
bijective, the annihilator under {lean}`d.flip` of the annihilator of $`H \le N` is {lean}`H`
itself. -/
theorem ker_flip_compl₂_subtype_ker_compl₂_subtype_of_addEquiv_zmod
    {C : Type*} [AddCommGroup C] [Finite N] (d : M →+ N →+ C) (eC : C ≃+ ZMod n)
    (hd : Function.Bijective d) (hN : ∀ y : N, n • y = 0) (H : AddSubgroup N) :
    (d.flip.compl₂ (d.compl₂ H.subtype).ker.subtype).ker = H := by
  let e : M →+ N →+ ZMod n := d.compr₂ eC.toAddMonoidHom
  have he : Function.Bijective e := eC.addMonoidHomCongrRight.bijective.comp hd
  have hflip : e.flip = d.flip.compr₂ eC.toAddMonoidHom := by
    ext x y
    simp only [e, AddMonoidHom.flip_apply, AddMonoidHom.compr₂_apply]
  rw [← ker_compl₂_compr₂_of_injective d.flip (d.compl₂ H.subtype).ker.subtype
      eC.toAddMonoidHom eC.injective, ← hflip,
    ← ker_compl₂_compr₂_of_injective d H.subtype eC.toAddMonoidHom eC.injective,
    e.ker_flip_compl₂_subtype_ker_compl₂_subtype_zmod he hN]

end AddMonoidHom
