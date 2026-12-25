/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.Basic
public import TauCeti.GroupTheory.GroupAction.ConjAct
import scripts.DocRoles

set_option doc.verso true

/-!
# Moving the base point of a decomposition quotient

$`\operatorname{DecompQuotient}(\Gamma_1, \Gamma_2, g)` is $`\Gamma_1` modulo $`g\Gamma_2 g^{-1}`
viewed as a subgroup of $`\Gamma_1` via {name}`Subgroup.subgroupOf`, so it depends on $`g` only
through the conjugate $`g\Gamma_2 g^{-1}`. The conjugation facts themselves are general subgroup
theory and live in {module}`TauCeti.GroupTheory.GroupAction.ConjAct`
({name}`Subgroup.conjAct_smul_mul_right_of_mem_normalizer` and
{name}`Subgroup.subgroupOf_conjAct_smul_mul_left_of_mem_normalizer`); this file turns them into
equivalences of the quotients:

* moving the base point on the *left* by anything normalizing $`\Gamma_1` conjugates the stabilizer,
  hence gives $`\Gamma_1/\operatorname{Stab}(hg) \simeq \Gamma_1/\operatorname{Stab}(g)`;
* moving it on the *right* by anything normalizing $`\Gamma_2` changes the stabilizer not at all, so
  the two-sided move reduces to the left one.

Ported from the AINTLIB [LeanModularForms](https://github.com/CBirkbeck/AINTLIB) project,
[LeanModularForms/HeckeRIngs/AbstractHeckeRing/StabConjugation.lean](https://github.com/CBirkbeck/AINTLIB/blob/main/LeanModularForms/HeckeRIngs/AbstractHeckeRing/StabConjugation.lean)
(Chris Birkbeck). The source states these for a bundled Hecke pair structure and for $`g` in the
ambient submonoid $`\Delta`; neither is used by the arguments, so they are stated here for arbitrary
subgroups, an arbitrary $`g : G`, and multipliers taken from the normalizers.

## Main results

* {forward}`DoubleCoset.decompQuotientEquivMulLeft`,
  {forward}`DoubleCoset.decompQuotientEquivMulLeftRight`: the equivalences of decomposition
  quotients induced by moving the base point.
* {forward}`DoubleCoset.decompQuotientEquivMulLeft_mk`,
  {forward}`DoubleCoset.decompQuotientEquivMulLeftRight_mk`: what each does to a representative.
-/

public section

open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G]

/-- Moving the base point on the left by anything normalizing {lean}`Γ₁` is an equivalence of
decomposition quotients, $`\Gamma_1/\operatorname{Stab}(hg) \simeq \Gamma_1/\operatorname{Stab}(g)`,
induced by $`\sigma \mapsto h^{-1}\sigma h`.

Well-definedness is {name}`Subgroup.subgroupOf_conjAct_smul_mul_left_of_mem_normalizer`: the two
stabilizers differ by that conjugation, so it carries one coset relation to the other. -/
noncomputable def decompQuotientEquivMulLeft (Γ₁ Γ₂ : Subgroup G) (g : G)
    (h : Subgroup.normalizer (Γ₁ : Set G)) :
    DecompQuotient Γ₁ Γ₂ ((h : G) * g) ≃ DecompQuotient Γ₁ Γ₂ g :=
  (Subgroup.quotientEquivOfEq
      (Γ₁.subgroupOf_conjAct_smul_mul_left_of_mem_normalizer Γ₂ g h)).trans <|
    Quotient.congr (Γ₁.normalizerMonoidHom h).symm.toEquiv fun a b ↦ by
      simp only [QuotientGroup.leftRel_apply, Subgroup.mem_map_equiv,
        MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_inv, ← map_mul]

/-- What {name}`decompQuotientEquivMulLeft` does to a representative: it conjugates by $`h^{-1}`.

Deliberately _not_ {attr}`@[simp]`. The left-hand side is not in simp normal form and cannot be made
so: {name}`QuotientGroup.mk`'s implicit subgroup argument comes from the type index
{lean}`DecompQuotient Γ₁ Γ₂ (↑h * g)`, and simp rewrites {lean}`ConjAct.toConjAct (↑h * g)` inside
it to {lean}`ConjAct.toConjAct (↑h : G) * ConjAct.toConjAct g` via {name}`ConjAct.toConjAct_mul`.
the script scripts/lint-env.sh reports exactly that as a {name}`Batteries.Linter.simpNF` violation.
Rewrite with this lemma by name.
-/
lemma decompQuotientEquivMulLeft_mk (Γ₁ Γ₂ : Subgroup G) (g : G)
    (h : Subgroup.normalizer (Γ₁ : Set G)) (x : Γ₁) :
    decompQuotientEquivMulLeft Γ₁ Γ₂ g h (QuotientGroup.mk x) =
      QuotientGroup.mk ((Γ₁.normalizerMonoidHom h).symm x) :=
  -- `(rfl)` rather than `rfl`: the equivalences are not `@[expose]`, so the parentheses opt
  -- out of exporting the definitional equality that this lemma exists to replace.
  (rfl)

/-- Moving the base point on both sides — on the left by anything normalizing {lean}`Γ₁`, on the
right by anything normalizing {lean}`Γ₂` — is again an equivalence of decomposition quotients. Right
multiplication contributes nothing ({name}`Subgroup.conjAct_smul_mul_right_of_mem_normalizer`), so
this is {name}`decompQuotientEquivMulLeft` after re-associating. -/
noncomputable def decompQuotientEquivMulLeftRight (Γ₁ Γ₂ : Subgroup G) (g : G)
    (h : Subgroup.normalizer (Γ₁ : Set G)) {k : G} (hk : k ∈ Subgroup.normalizer Γ₂) :
    DecompQuotient Γ₁ Γ₂ ((h : G) * g * k) ≃ DecompQuotient Γ₁ Γ₂ g :=
  (Subgroup.quotientEquivOfEq (by rw [mul_assoc])).trans
    ((decompQuotientEquivMulLeft Γ₁ Γ₂ (g * k) h).trans
      (Subgroup.quotientEquivOfEq
        (by rw [Γ₂.conjAct_smul_mul_right_of_mem_normalizer g hk])))

/-- What {name}`decompQuotientEquivMulLeftRight` does to a representative. Not {attr}`@[simp]`, for
the same reason as {name}`decompQuotientEquivMulLeft_mk`. -/
lemma decompQuotientEquivMulLeftRight_mk (Γ₁ Γ₂ : Subgroup G) (g : G)
    (h : Subgroup.normalizer (Γ₁ : Set G)) {k : G} (hk : k ∈ Subgroup.normalizer Γ₂) (x : Γ₁) :
    decompQuotientEquivMulLeftRight Γ₁ Γ₂ g h hk (QuotientGroup.mk x) =
      QuotientGroup.mk ((Γ₁.normalizerMonoidHom h).symm x) :=
  (rfl)

end DoubleCoset

namespace TauCeti

open DoubleCoset

/-- Finiteness of the right-coset decomposition is independent of the representative
chosen in a double coset. -/
theorem finite_decompQuotient_inv_of_mem_doubleCoset {G : Type*} [Group G]
    {H K : Subgroup G} {g δ : G} [Finite (DecompQuotient K H g⁻¹)]
    (hδ : δ ∈ doubleCoset g H K) : Finite (DecompQuotient K H δ⁻¹) := by
  obtain ⟨h, hh, k, hk, rfl⟩ := mem_doubleCoset.mp hδ
  rw [mul_inv_rev, mul_inv_rev, ← mul_assoc]
  exact (decompQuotientEquivMulLeftRight K H g⁻¹
    ⟨k⁻¹, Subgroup.le_normalizer (K.inv_mem hk)⟩
    (Subgroup.le_normalizer (H.inv_mem hh))).finite_iff.mpr inferInstance

end TauCeti
