/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Representation
import TauCeti.GroupTheory.FreeGroup.Centralizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel {forward_lean (ns := TauCeti.FreeGroup)}`IA` in rank one and in rank at least three

The kernel $`\operatorname{IA}_{\iota}` of the abelianization representation $`B`, a group
homomorphism from $`\operatorname{Aut}(F_{\iota})` to $`\operatorname{GL}_{\iota}(\mathbb{Z})`,
contains the inner automorphisms ({name}`FreeGroup.conj_mem_IA`). This file compares the two in the
ranks where the answer needs no presentation of $`\operatorname{Aut}(F_{\iota})`.

In rank at most one the free group is commutative, so its commutator subgroup is trivial and
$`\operatorname{IA}_{\iota}` is trivial; then $`B` is an isomorphism
$`\operatorname{Aut}(F_{\iota}) \cong \operatorname{GL}_{\iota}(\mathbb{Z})`.

In rank at least three $`\operatorname{IA}_{\iota}` is strictly larger than the group of inner
automorphisms. For distinct generators $`g_a`, $`g_b`, $`g_c`, the commutator of the transvections
$`g_a \mapsto g_a g_b^m` and $`g_a \mapsto g_a g_c^n` sends $`g_a` to $`g_a [g_b^m, g_c^n]` and
fixes every other generator. It acts trivially on the abelianization, but for $`m, n \ne 0` it is
not inner: an inner automorphism fixing $`g_b` and $`g_c` is conjugation by an element commuting
with both, which is trivial. Hence the induced representation
$`\operatorname{Out}(F_{\iota}) \to \operatorname{GL}_{\iota}(\mathbb{Z})` is not injective. (In
rank two $`\operatorname{IA}_{\iota}` consists of the inner automorphisms, by a theorem of Nielsen
that is not proved here.)

## Main results

* {forward}`TauCeti.FreeGroup.commutatorElement_nielsenMul_of_left`,
  {forward}`TauCeti.FreeGroup.commutatorElement_nielsenMul_of_ne`: the values of the commutator of
  two transvections of the same generator on the generators.
* {forward}`TauCeti.FreeGroup.commutatorElement_nielsenMul_mem_IA`: that commutator lies in
  {forward_lean (ns := TauCeti.FreeGroup)}`IA`.
* {forward}`TauCeti.FreeGroup.mk_commutatorElement_nielsenMul_ne_one`: it is not inner when the two
  multiplying generators are distinct and the exponents are nonzero.
* {forward}`TauCeti.FreeGroup.not_injective_outerAutToGL`: in rank at least three, the
  representation $`\operatorname{Out}(F_{\iota}) \to \operatorname{GL}_{\iota}(\mathbb{Z})` is not
  injective.
* {forward}`TauCeti.FreeGroup.IA_eq_bot_of_subsingleton`,
  {forward}`TauCeti.FreeGroup.autToGL_bijective_of_subsingleton`: in rank at most one,
  $`\operatorname{IA}_{\iota}` is trivial and $`B` is bijective.

## References

* W. Magnus, _Über $`n`-dimensionale Gittertransformationen_, Acta Math. 64 (1935), 353–367 (the
  automorphisms $`g_a \mapsto g_a [g_b, g_c]` among the generators of $`\operatorname{IA}_{\iota}`).
-/

public section

namespace TauCeti.FreeGroup

open _root_.FreeGroup
open scoped commutatorElement

/-! ### The commutator of two transvections of the same generator -/

section Commutator

variable {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (m n : ℤ)

/-- The commutator of the transvections $`g_a \mapsto g_a g_b^m` and $`g_a \mapsto g_a g_c^n` sends
$`g_a` to $`g_a [g_b^m, g_c^n]`. -/
@[simp] theorem commutatorElement_nielsenMul_of_left :
    ⁅(nielsenMul a b hab m : MulAut (_root_.FreeGroup α)), nielsenMul a c hac n⁆ (of a) =
      of a * ⁅of b ^ m, of c ^ n⁆ := by
  simp [commutatorElement_def, MulAut.inv_apply, hab.symm, hac.symm, mul_assoc]

/-- The commutator of the transvections $`g_a \mapsto g_a g_b^m` and $`g_a \mapsto g_a g_c^n` fixes
every generator other than $`g_a`. -/
@[simp] theorem commutatorElement_nielsenMul_of_ne {x : α} (hx : x ≠ a) :
    ⁅(nielsenMul a b hab m : MulAut (_root_.FreeGroup α)), nielsenMul a c hac n⁆ (of x) = of x := by
  simp [commutatorElement_def, MulAut.inv_apply, hx]

/-- The commutator of two transvections of the same generator acts trivially on the
abelianization. -/
theorem commutatorElement_nielsenMul_mem_IA [DecidableEq α] [Fintype α] :
    ⁅(nielsenMul a b hab m : MulAut (_root_.FreeGroup α)), nielsenMul a c hac n⁆ ∈ IA α := by
  rw [mem_IA_iff_forall_inv_mul_mem_commutator]
  intro x
  by_cases hx : x = a
  · subst hx
    rw [commutatorElement_nielsenMul_of_left, inv_mul_cancel_left]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · rw [commutatorElement_nielsenMul_of_ne _ _ _ _ hx, inv_mul_cancel]
    exact Subgroup.one_mem _

/-- *An automorphism in {name}`IA` that is not inner.* For distinct generators $`g_a`, $`g_b`,
$`g_c` and nonzero {lean}`m`, {lean}`n`, the automorphism $`g_a \mapsto g_a [g_b^m, g_c^n]` fixing
the other generators is not inner. -/
theorem mk_commutatorElement_nielsenMul_ne_one (hbc : b ≠ c) (hm : m ≠ 0) (hn : n ≠ 0) :
    ((⁅nielsenMul a b hab m, nielsenMul a c hac n⁆ : MulAut (_root_.FreeGroup α)) :
      OuterAut (_root_.FreeGroup α)) ≠ 1 := by
  rw [Ne, OuterAut.mk_eq_one_iff]
  rintro ⟨g, hg⟩
  -- Conjugation by `g` fixes `g_b` and `g_c`, so `g` commutes with both and is trivial.
  have hcomm {x : α} (hx : x ≠ a) : Commute g (of x) := by
    have := DFunLike.congr_fun hg (of x)
    rwa [MulAut.conj_apply, commutatorElement_nielsenMul_of_ne _ _ _ _ hx, mul_inv_eq_iff_eq_mul]
      at this
  obtain rfl := eq_one_of_commute_of_of_commute_of hbc (hcomm hab.symm) (hcomm hac.symm)
  have := DFunLike.congr_fun hg (of a)
  rw [_root_.map_one, MulAut.one_apply, commutatorElement_nielsenMul_of_left, left_eq_mul,
    commutatorElement_eq_one_iff_commute, commute_of_zpow_of_zpow_iff hbc] at this
  tauto

end Commutator

/-! ### Rank at least three -/

section Fintype

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- *$`\operatorname{Out}(F_{\iota}) \to \operatorname{GL}_{\iota}(\mathbb{Z})` is not injective in
rank at least three*: the image of $`\operatorname{IA}_{\iota}` in $`\operatorname{Out}(F_{\iota})`
is nontrivial. -/
theorem not_injective_outerAutToGL (h : 2 < Fintype.card ι) :
    ¬Function.Injective (outerAutToGL (ι := ι)) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 h
  rw [← MonoidHom.ker_eq_bot_iff, ker_outerAutToGL, Subgroup.eq_bot_iff_forall, not_forall]
  exact ⟨_, not_imp.2 ⟨Subgroup.mem_map_of_mem _ (commutatorElement_nielsenMul_mem_IA hab hac 1 1),
    mk_commutatorElement_nielsenMul_ne_one hab hac 1 1 hbc one_ne_zero one_ne_zero⟩⟩

/-! ### Rank at most one -/

/-- In rank at most one $`\operatorname{IA}_{\iota}` is trivial: the free group is commutative, so
an automorphism acting trivially on the abelianization is the identity. -/
theorem IA_eq_bot_of_subsingleton [Subsingleton ι] : IA ι = ⊥ := by
  have hcomm : commutator (_root_.FreeGroup ι) = ⊥ := by
    rw [commutator_eq_bot_iff_center_eq_top, center_eq_top_of_subsingleton]
  refine (Subgroup.eq_bot_iff_forall _).2 fun γ hγ =>
    MulEquiv.toMonoidHom_injective <| FreeGroup.ext_hom _ _ fun j => ?_
  rw [mem_IA_iff_forall_inv_mul_mem_commutator, hcomm] at hγ
  simpa using (inv_mul_eq_one.1 (Subgroup.mem_bot.1 (hγ j))).symm

/-- In rank at most one the abelianization representation is bijective. -/
theorem autToGL_bijective_of_subsingleton [Subsingleton ι] :
    Function.Bijective (autToGL (ι := ι)) :=
  ⟨(MonoidHom.ker_eq_bot_iff _).1 (IA_eq_ker.symm.trans IA_eq_bot_of_subsingleton),
    autToGL_surjective⟩

end Fintype

end TauCeti.FreeGroup
