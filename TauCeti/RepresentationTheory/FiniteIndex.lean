/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.RelativeNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting to a finite-index subgroup and coming back

Let $`S` be a subgroup of finite index in a group $`G`. Coinduction from $`S` to $`G` is right
adjoint to restriction ({name}`Rep.resCoindAdjunction`), and, because the index is finite, also left
adjoint to it ({name}`Rep.coindResAdjunction`). For a $`G`-representation $`A` this gives two maps

$`A \longrightarrow \operatorname{Coind}_S^G(\operatorname{Res}_S A) \longrightarrow A`,

the unit of the first adjunction, $`a \mapsto (g \mapsto g \cdot a)`, and the counit of the second,
the _trace_ $`f \mapsto \sum g^{-1} \cdot f(g)` over representatives $`g` of the right cosets of
$`S`. Their composite is multiplication by the index $`[G : S]`. This is the identity behind the
normalization $`\operatorname{cor} \circ \operatorname{res} = [G : S]` of group-cohomological
corestriction.

Because the index is finite, induction $`\operatorname{Ind}_S^G` is identified with coinduction
({name}`Rep.indCoindIso`), and the same identity holds for the unit
$`A \longrightarrow \operatorname{Ind}_S^G(\operatorname{Res}_S A)` of restriction–induction
followed by the counit $`\operatorname{Ind}_S^G(\operatorname{Res}_S A) \longrightarrow A` of
induction–restriction. That form is behind the normalization of the transfer in group homology.

## Main results

* {forward}`Subgroup.coindResAdjunction_counit_app_hom_apply`: the trace sums $`g^{-1} \cdot f g`
  over the chosen representatives $`g` of the right cosets of $`S`; each summand depends only on the
  right coset of $`g` ({forward}`Subgroup.ρ_inv_coind_val_eq_of_rightRel`).
* {forward}`TauCeti.Rep.resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app`: the
  composite of the unit and the trace is $`[G : S] \cdot 𝟙 A`.
* {forward}`TauCeti.Rep.resIndAdjunction_unit_app_comp_indResAdjunction_counit_app`: the same
  identity with coinduction replaced by induction, through Mathlib's identification
  {name}`Rep.indCoindIso`.
* {forward}`Rep.coinvariantsMk_coindToInd_unit`: in the $`G`-coinvariants of
  $`\operatorname{Ind}_S^G(\operatorname{Res}_S A)`, the unit
  $`A \longrightarrow \operatorname{Ind}_S^G(\operatorname{Res}_S A)` sends $`a` to the class of
  $`1 \otimes \sum_{q \in G / S} q^{-1} \cdot a`, the relative transfer
  {name}`Representation.relTransfer`.
* {forward}`Representation.indCoindEquiv`: for a finite-index subgroup, {name}`Rep.indToCoind` as an
  equivalence of representations
  $`\operatorname{ind}_{S}(\rho) \simeq \operatorname{coind}_{S}(\rho)` (induced along the inclusion
  of $`S`), with no universe constraint.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §9.
-/

public section

open CategoryTheory

namespace Subgroup

open Rep

universe u v w

variable {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

omit [S.FiniteIndex] in
/-- The summand $`y \mapsto y^{-1} \cdot F y` of the trace depends only on the right coset $`S y`:
for {lean}`F` in $`\operatorname{Coind}_S^G(\operatorname{Res}_S A)` and $`y, y'` in the same right
coset of {lean}`S`, $`y^{-1} \cdot F y = y'^{-1} \cdot F y'`. -/
theorem ρ_inv_coind_val_eq_of_rightRel {A : Rep.{w} k G} (F : coind S.subtype (res S.subtype A))
    {y y' : G} (h : QuotientGroup.rightRel S y y') :
    A.ρ y⁻¹ (F.val y) = A.ρ y'⁻¹ (F.val y') := by
  rw [QuotientGroup.rightRel_apply] at h
  have hF := F.property ⟨y' * y⁻¹, h⟩ y
  simp only [Subgroup.coe_subtype, res_obj_ρ, inv_mul_cancel_right] at hF
  rw [hF, ← mul_apply_eq_comp, MonoidHom.comp_apply, Subgroup.coe_subtype, ← map_mul]
  congr 2
  group

open Classical in
/-- *The trace as a sum over right cosets.* For a finite-index subgroup $`S \le G`, the counit
$`\operatorname{Coind}_S^G(\operatorname{Res}_S A) \longrightarrow A` of coinduction–restriction
sends {lean}`f` to $`\sum g^{-1} \cdot f(g)`, the sum over the representatives
$`g = \operatorname{out}(q)` of the right cosets $`q = S g`. -/
theorem coindResAdjunction_counit_app_hom_apply (A : Rep.{max w u v} k G)
    (f : coind S.subtype (res S.subtype A)) :
    ((coindResAdjunction.{w, u, v} k S).counit.app A).hom f =
      ∑ q : Quotient (QuotientGroup.rightRel S), A.ρ (q.out)⁻¹ (f.val q.out) := by
  -- The trace evaluated on a class `⟦g ⊗ b⟧` is `g⁻¹ • b`.
  have hcounit (g : G) (b : A) : ((indResAdjunction k S.subtype).counit.app A).hom
      (Representation.IndV.mk S.subtype (res S.subtype A).ρ g b) = A.ρ g⁻¹ b := by
    simp [indResAdjunction, indResHomEquiv]
  have h : (indCoindIso.{max w u v} (res S.subtype A)).inv.hom f =
      coindToInd (res S.subtype A) f :=
    LinearMap.congr_fun (indCoindIso_inv_hom_toLinearMap.{max w u v} (res S.subtype A)) _
  rw [coindResAdjunction_counit_app, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, h,
    coindToInd_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq q]
  rw [Quotient.liftOn_mk, hcounit]

end Subgroup

namespace Rep

universe u v t

/-- The finite-index induction–coinduction comparison is the native map on each vector. -/
theorem indCoindIso_hom_hom_apply {k : Type u} {G : Type v} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)] [S.FiniteIndex]
    (A : Rep.{max t u} k S) (a : ind S.subtype A) :
    (indCoindIso A).hom.hom a = indToCoind A a :=
  LinearMap.congr_fun (indCoindIso_hom_hom_toLinearMap A) a

end Rep

namespace TauCeti

open _root_.Rep

universe u

section Generators

universe v w

/-- Mathlib's induction-to-coinduction map sends a tensor generator to the function supported
on its right coset, with value {lean}`a` at {lean}`g`. -/
-- Keep the auxiliary-function equation for explicit rewriting: it exposes a decidability instance.
theorem indToCoind_mk {k : Type u} {G : Type v} [CommRing k] [Group G] {S : Subgroup G}
    [DecidableRel (QuotientGroup.rightRel S)] {A : _root_.Rep.{w} k S} (g : G) (a : A) :
    (indToCoind A (Representation.IndV.mk S.subtype A.ρ g a)).val = indToCoindAux A g a := by
  simpa [indToCoind, Representation.IndV.mk] using
    (LinearMap.codRestrict_apply (Representation.coindV S.subtype A.ρ)
      (indToCoindAux A g) (h := fun _ _ _ ↦ by simp) a)

end Generators

end TauCeti

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] {S : Subgroup G}
  [DecidableRel (QuotientGroup.rightRel S)] [S.FiniteIndex]

/-- *Induction is coinduction for a finite-index subgroup*, as representations: Mathlib's map
{name}`Rep.indToCoind` from the tensor model {lean}`ind S.subtype ρ` to the function model
{lean}`coind S.subtype ρ`, with inverse {name}`Rep.coindToInd`. Unlike {name}`Rep.indCoindIso`, this
places no universe constraint on {lean}`V`. -/
noncomputable def indCoindEquiv (ρ : Representation k S V) :
    Equiv (ind S.subtype ρ) (coind S.subtype ρ) :=
  .mk (LinearEquiv.ofLinearMap (_root_.Rep.of ρ).indToCoind (_root_.Rep.of ρ).coindToInd
    (_root_.Rep.coindToInd_indToCoind _) (_root_.Rep.indToCoind_coindToInd _)) fun g ↦ by
      refine IndV.hom_ext _ _ fun w ↦ LinearMap.ext fun v ↦ Subtype.ext (funext fun x ↦ ?_)
      -- Evaluate only the outer compositions: `simp` would also unfold the reducible `IndV.mk`.
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      conv_rhs => rw [LinearMap.comp_apply, LinearMap.comp_apply]
      -- On a generator `⟦w ⊗ v⟧` both sides are `Rep.indToCoindAux` (`TauCeti.indToCoind_mk`);
      -- the right-hand side is the function model evaluated at `x * g`.
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofLinearMap, ind_mk, TauCeti.indToCoind_mk]
      exact (_root_.Rep.indToCoindAux_fst_mul_inv (A := _root_.Rep.of ρ) w g x v).trans
        (congrFun (TauCeti.indToCoind_mk (A := _root_.Rep.of ρ) w v) (x * g)).symm

/-- {name}`indCoindEquiv` is Mathlib's comparison map {name}`Rep.indToCoind`. -/
@[simp]
theorem indCoindEquiv_apply (ρ : Representation k S V) (x : IndV S.subtype ρ) :
    indCoindEquiv ρ x = (_root_.Rep.of ρ).indToCoind x :=
  (rfl)

/-- The inverse of {name}`indCoindEquiv` is Mathlib's map {name}`Rep.coindToInd`. -/
@[simp]
theorem indCoindEquiv_symm_apply (ρ : Representation k S V) (F : coindV S.subtype ρ) :
    (indCoindEquiv ρ).symm F = (_root_.Rep.of ρ).coindToInd F :=
  (rfl)

end Representation

namespace TauCeti.Rep

open _root_.Rep

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

open Classical in
/-- *Unit followed by trace is the index.* For a finite-index subgroup $`S \le G`, the unit
$`A \longrightarrow \operatorname{Coind}_S^G(\operatorname{Res}_S A)` of restriction–coinduction
followed by the counit $`\operatorname{Coind}_S^G(\operatorname{Res}_S A) \longrightarrow A` of
coinduction–restriction is multiplication by $`[G : S]`. -/
theorem resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app
    (A : Rep.{u} k G) :
    (resCoindAdjunction k S.subtype).unit.app A ≫ (coindResAdjunction.{u, u, u} k S).counit.app A =
      S.index • 𝟙 A := by
  rw [← Nat.cast_smul_eq_nsmul k]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, coindResAdjunction_counit_app,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  have h : (Hom.hom (indCoindIso (res S.subtype A)).inv)
      ((Hom.hom ((resCoindAdjunction k S.subtype).unit.app A)) a) =
      coindToInd (res S.subtype A) ((Hom.hom ((resCoindAdjunction k S.subtype).unit.app A)) a) :=
    LinearMap.congr_fun (indCoindIso_inv_hom_toLinearMap (res S.subtype A)) _
  -- The trace evaluated on a class `⟦g ⊗ b⟧` is `g⁻¹ • b`; the unit evaluated at `g` is `g • a`.
  have hcounit (g : G) (b : A) : ((indResAdjunction k S.subtype).counit.app A).hom
      (Representation.IndV.mk S.subtype (res S.subtype A).ρ g b) = A.ρ g⁻¹ b := by
    simp [indResAdjunction, indResHomEquiv]
  have hunit (g : G) : (((resCoindAdjunction k S.subtype).unit.app A).hom a).val g = A.ρ g a := rfl
  rw [h, coindToInd_apply, map_sum]
  refine (Finset.sum_congr rfl (g := fun _ => a) fun q _ => ?_).trans ?_
  · induction q using Quotient.inductionOn with
    | h g =>
      rw [Quotient.liftOn_mk, hcounit, hunit, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self]
  · rw [Finset.sum_const, Finset.card_univ, QuotientGroup.card_quotient_rightRel, Rep.smul_hom,
      Representation.IntertwiningMap.smul_apply, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul]
    -- `a` lives in `(𝟭 _).obj A`, so `Rep.hom_id` does not match syntactically; the identity
    -- morphism acts as the identity by definition.
    rfl

open Classical in
/-- *Unit followed by counit is the index, for induction.* For a finite-index subgroup $`S \le G`,
the unit $`A \longrightarrow \operatorname{Ind}_S^G(\operatorname{Res}_S A)` of
restriction–induction followed by the counit
$`\operatorname{Ind}_S^G(\operatorname{Res}_S A) \longrightarrow A` of induction–restriction is
multiplication by $`[G : S]`. -/
@[reassoc]
theorem resIndAdjunction_unit_app_comp_indResAdjunction_counit_app (A : Rep.{u} k G) :
    (resIndAdjunction.{u, u, u} k S).unit.app A ≫ (indResAdjunction k S.subtype).counit.app A =
      S.index • 𝟙 A := by
  rw [resIndAdjunction_unit_app, Category.assoc, ← coindResAdjunction_counit_app]
  exact resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app S A

end TauCeti.Rep

/-! ### The unit of restriction–induction in coinvariants -/

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

-- In the `G`-coinvariants of an induced representation `Ind_S^G A`, the class of `⟦h ⊗ a⟧` does
-- not depend on `h ∈ G`: the element is `h⁻¹` acting on `⟦1 ⊗ a⟧`.
private theorem coinvariantsMk_indVMk (S : Subgroup G) (A : Rep k S) (h : G) (a : A.V) :
    Representation.Coinvariants.mk (Representation.ind S.subtype A.ρ)
        (Representation.IndV.mk S.subtype A.ρ h a) =
      Representation.Coinvariants.mk (Representation.ind S.subtype A.ρ)
        (Representation.IndV.mk S.subtype A.ρ 1 a) := by
  have hmk : Representation.IndV.mk S.subtype A.ρ h a =
      Representation.ind S.subtype A.ρ h⁻¹ (Representation.IndV.mk S.subtype A.ρ 1 a) := by
    rw [Representation.ind_mk, one_mul, inv_inv]
  rw [hmk, Representation.Coinvariants.mk_self_apply]

-- In the `G`-coinvariants of an induced representation `Ind_S^G A`, acting by `s ∈ S` on the
-- second factor of `⟦1 ⊗ a⟧` does not change its class: `⟦1 ⊗ s • a⟧ = ⟦s⁻¹ ⊗ a⟧` in `Ind_S^G A`,
-- and `coinvariantsMk_indVMk` removes the `s⁻¹`.
private theorem coinvariantsMk_indVMk_one_apply (S : Subgroup G) (A : Rep k S) (s : S) (a : A.V) :
    Representation.Coinvariants.mk (Representation.ind S.subtype A.ρ)
        (Representation.IndV.mk S.subtype A.ρ 1 (A.ρ s a)) =
      Representation.Coinvariants.mk (Representation.ind S.subtype A.ρ)
        (Representation.IndV.mk S.subtype A.ρ 1 a) := by
  have hbal : Representation.IndV.mk S.subtype A.ρ 1 (A.ρ s a) =
      Representation.IndV.mk S.subtype A.ρ (s⁻¹ : S) a := by
    -- `IndV.mk S.subtype A.ρ h a` is the class of `single h 1 ⊗ₜ a` in the coinvariants of the
    -- tensor product, where `mk_tmul_inv` moves `s⁻¹` from the left factor to the right one.
    simpa only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      InvMemClass.coe_inv, inv_inv, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Representation.ofMulAction_single, smul_eq_mul, mul_one] using
      Representation.Coinvariants.mk_tmul_inv ((Representation.leftRegular k G).comp S.subtype)
        A.ρ (MonoidAlgebra.single 1 1) a s⁻¹
  rw [hbal, coinvariantsMk_indVMk]

open scoped Classical in
/-- *The unit of $`\operatorname{Res} \dashv \operatorname{Ind}`, read in coinvariants, is the
relative transfer.* For a finite-index subgroup $`S \le G`, the unit
$`M \longrightarrow \operatorname{Ind}_S^G \operatorname{Res}_S M` sends {lean}`m` to
$`\sum_i [g_i \otimes g_i \cdot m]` over right coset representatives $`g_i`; in the
{lean}`G`-coinvariants of $`\operatorname{Ind}_S^G \operatorname{Res}_S M` this is the class of
$`[1 \otimes \sum_{q \in G / S} q^{-1} \cdot m]`. The right coset $`S g` is matched with the left
coset $`g^{-1} S`, and each summand depends only on its coset. -/
theorem coinvariantsMk_coindToInd_unit (M : Rep k G) (S : Subgroup G) [S.FiniteIndex]
    (m : M.V) :
    Representation.Coinvariants.mk (Representation.ind S.subtype (res S.subtype M).ρ)
        (coindToInd (res S.subtype M) (((resCoindAdjunction k S.subtype).unit.app M).hom m)) =
      Representation.Coinvariants.mk (Representation.ind S.subtype (res S.subtype M).ρ)
        (Representation.IndV.mk S.subtype (res S.subtype M).ρ 1
          (Representation.relTransfer M.ρ S m)) := by
  rw [coindToInd_apply, map_sum, Representation.relTransfer_apply, map_sum, map_sum]
  refine Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel S) _ _
    fun c => ?_
  induction c using Quotient.inductionOn with
  | h g =>
    set q : G ⧸ S := QuotientGroup.quotientRightRelEquivQuotientLeftRel S (Quotient.mk _ g)
      with _
    have hq' : q = ((g⁻¹ : G) : G ⧸ S) := rfl
    have hs : (q.out : G)⁻¹ * g⁻¹ ∈ S := QuotientGroup.eq.mp (q.out_eq'.trans hq')
    have hg : (q.out : G)⁻¹ = ((⟨_, hs⟩ : S) : G) * g := by simp
    have h1 := coinvariantsMk_indVMk S (res S.subtype M) g (M.ρ g m)
    have h2 := coinvariantsMk_indVMk_one_apply S (res S.subtype M) ⟨_, hs⟩ (M.ρ g m)
    rw [hg, map_mul, mul_apply_eq_comp]
    exact h1.trans h2.symm

end Rep
