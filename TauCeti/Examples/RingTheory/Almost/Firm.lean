/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Almost.Firm

set_option doc.verso true

/-!
# Examples of firm modules

These examples test the action map $`\tilde{m} \otimes_V M \to M`, the equivalence
$`\tilde{m} \otimes_V m \simeq \tilde{m}`, firm modules, the functor
$`M \mapsto \tilde{m} \otimes_V M` and its right adjoint
$`N \mapsto \operatorname{Hom}_V(\tilde{m}, N)`:

* over the classical setup $`(\mathbb{Z}, \mathbb{Z})` the action map and the equivalence are
  computed on explicit tensors, fixing the scalar conventions, and both vanish for the zero setup;
* $`\tilde{m}` and every module are firm for the classical setup, $`\tilde{m}` is firm for every
  setup, $`\mathbb{Z}` is not firm for the zero setup of $`\mathbb{Z}`, and a firm almost zero
  module is zero;
* the functor {name (full := TauCeti.Almost.BasicSetup.firm)}`firm` kills $`V / m` for every setup
  and every module for the zero setup, but not $`\mathbb{Z}` for the classical setup;
* the unit and counit of {name (full := TauCeti.Almost.BasicSetup.firm)}`firm` ⊣
  {name (full := TauCeti.Almost.BasicSetup.closure)}`closure` are coevaluation and evaluation,
  {name}`closure` kills every firm module for the zero setup but not
  $`\operatorname{firm}(\mathbb{Z})` for the classical setup, firm modules form an abelian category,
  and {name (full := TauCeti.Almost.BasicSetup.firm)}`firm` is an exact localization functor for the
  almost isomorphisms.

## References

* B. Bhatt, _Lecture notes for a class on perfectoid spaces_, §4.1, Construction 4.1.5.
-/

open CategoryTheory Limits TensorProduct TauCeti.Almost TauCeti.Almost.BasicSetup

variable {V : Type*} [CommRing V]

/-! ### The action map and the equivalence $`\tilde{m} \otimes_V m \simeq \tilde{m}` -/

-- Over `(ℤ, ℤ)`, `(2 ⊗ 3) ⊗ 5 + (7 ⊗ 11) ⊗ 13 ↦ 2 * 3 * 5 + 7 * 11 * 13 = 1031`.
example : (classical ℤ).tildeAct ℤ
    (((⟨2, by simp⟩ : (classical ℤ).ideal) ⊗ₜ (⟨3, by simp⟩ : (classical ℤ).ideal)) ⊗ₜ (5 : ℤ) +
      ((⟨7, by simp⟩ : (classical ℤ).ideal) ⊗ₜ (⟨11, by simp⟩ : (classical ℤ).ideal)) ⊗ₜ
        (13 : ℤ)) = 1031 := by
  simp only [map_add, tildeAct_tmul, tildeMul_tmul, smul_eq_mul]
  norm_num

example : (classical V).tildeAct V
    (((⟨1, by simp⟩ : (classical V).ideal) ⊗ₜ (⟨1, by simp⟩ : (classical V).ideal)) ⊗ₜ (1 : V)) =
      1 := by
  simp

-- For the zero setup, `m~ = 0`, so the action map is zero.
example (M : Type*) [AddCommGroup M] [Module V M] : (zero V).tildeAct M = 0 := by
  have : Subsingleton ((zero V).tilde ⊗[V] M) :=
    ((zero V).isAlmostZero_iff_subsingleton_tilde_tensor M).mp isAlmostZero_zero
  exact Subsingleton.elim _ _

-- Classically, `(1 ⊗ 1) ⊗ 1 ↦ 1 ⊗ 1`.
example : (classical V).tildeTensorIdealEquiv
    (((⟨1, by simp⟩ : (classical V).ideal) ⊗ₜ (⟨1, by simp⟩ : (classical V).ideal)) ⊗ₜ
      (⟨1, by simp⟩ : (classical V).ideal)) =
      (⟨1, by simp⟩ : (classical V).ideal) ⊗ₜ (⟨1, by simp⟩ : (classical V).ideal) := by
  simp

-- Over `(ℤ, ℤ)`, followed by multiplication, `(2 ⊗ 3) ⊗ 5 + (7 ⊗ 11) ⊗ 13 ↦ 1031`.
example : (classical ℤ).tildeMul ((classical ℤ).tildeTensorIdealEquiv
    (((⟨2, by simp⟩ : (classical ℤ).ideal) ⊗ₜ (⟨3, by simp⟩ : (classical ℤ).ideal)) ⊗ₜ
        (⟨5, by simp⟩ : (classical ℤ).ideal) +
      ((⟨7, by simp⟩ : (classical ℤ).ideal) ⊗ₜ (⟨11, by simp⟩ : (classical ℤ).ideal)) ⊗ₜ
        (⟨13, by simp⟩ : (classical ℤ).ideal))) = 1031 := by
  simp only [map_add, tildeTensorIdealEquiv_tmul, map_smul, tildeMul_tmul, smul_eq_mul]
  norm_num

-- For the zero setup, the equivalence is between zero modules.
example : Subsingleton ((zero V).tilde ⊗[V] (zero V).ideal) :=
  inferInstance

-- The factors of `m~` commute.
example (S : BasicSetup V) (x y : S.ideal) : (x ⊗ₜ[V] y : S.tilde) = y ⊗ₜ x :=
  S.tmul_comm x y

/-! ### Firm modules -/

example (S : BasicSetup V) : S.IsFirm S.tilde :=
  S.isFirm_tilde

example (M : Type*) [AddCommGroup M] [Module V M] : (classical V).IsFirm M :=
  isFirm_classical M

-- `ℤ` is not firm for the zero setup of `ℤ`: the image of its action map is `0`.
example : ¬ (zero ℤ).IsFirm ℤ := by
  rw [isFirm_self_iff, zero_ideal]
  exact bot_ne_top

-- For the zero setup, firm means zero.
example : (zero V).IsFirm Unit :=
  (isFirm_zero_iff Unit).mpr inferInstance

-- A firm module killed by `m` is zero; `V ⧸ m` is almost zero, so it is firm only if it is zero.
example (S : BasicSetup V) (h : S.IsFirm (V ⧸ S.ideal)) : Subsingleton (V ⧸ S.ideal) :=
  h.subsingleton_of_isAlmostZero S.isAlmostZero_quotient

/-! ### The functor {name}`firm` -/

-- `firm` kills `V ⧸ m`.
example (S : BasicSetup V) : IsZero (S.firm.obj (ModuleCat.of V (V ⧸ S.ideal))) :=
  (S.isZero_firm_obj_iff (ModuleCat.of V (V ⧸ S.ideal))).mpr S.isAlmostZero_quotient

-- For the zero setup, `firm` sends every module to zero.
example (M : ModuleCat.{0} ℤ) : IsZero ((zero ℤ).firm.obj M) :=
  ((zero ℤ).isZero_firm_obj_iff M).mpr isAlmostZero_zero

-- For the classical setup, `firm` does not kill `ℤ`.
example : ¬ IsZero ((classical ℤ).firm.obj (ModuleCat.of ℤ ℤ)) := by
  rw [isZero_firm_obj_iff, isAlmostZero_classical_iff]
  intro h
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-! ### The functor {name (full := TauCeti.Almost.BasicSetup.closure)}`closure`, the adjunction
{name (full := TauCeti.Almost.BasicSetup.firm)}`firm` ⊣
{name (full := TauCeti.Almost.BasicSetup.closure)}`closure` and the localization -/

-- The counit of `firm ⊣ closure` evaluates: `t ⊗ g ↦ g t`.
example (S : BasicSetup V) (N : S.Firm) (t : S.tilde) (g : ModuleCat.of V S.tilde ⟶ N.obj) :
    (S.firmAdj.counit.app N).hom.hom (t ⊗ₜ g) = g t := by
  rw [firmAdj_counit_app_hom]
  rfl

-- The unit of `firm ⊣ closure` is `x ↦ (t ↦ t ⊗ x)`.
example (S : BasicSetup V) (M : ModuleCat V) (x : M) (t : S.tilde) :
    ((S.firmAdj.unit.app M).hom x).hom t = t ⊗ₜ x := by
  rw [firmAdj_unit_app]
  rfl

-- For the classical setup, `closure` does not kill `firm ℤ`: `closure` is faithful.
example : ¬ IsZero ((classical ℤ).closure.obj ((classical ℤ).firm.obj (ModuleCat.of ℤ ℤ))) := by
  intro h
  have := IsZero.of_full_of_faithful_of_isZero (classical ℤ).closure _ h
  rw [isZero_firm_obj_iff, isAlmostZero_classical_iff] at this
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

-- For the zero setup, `closure` sends every firm module to zero.
example (N : (zero ℤ).Firm) : IsZero ((zero ℤ).closure.obj N) := by
  have : Subsingleton N.obj := (isFirm_zero_iff N.obj).mp (((zero ℤ).isFirm_iff _).mp N.property)
  -- The elements of `(ihom m~).obj N` are the morphisms `m~ ⟶ N`, and `N = 0`.
  rw [closure_obj]
  exact @ModuleCat.isZero_of_subsingleton _ _ _
    ⟨fun f g ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩

-- Firm modules form an abelian category, and `firm` is exact.
example (S : BasicSetup V) : Abelian S.Firm :=
  inferInstance

example (S : BasicSetup V) : PreservesFiniteLimits S.firm ∧ PreservesFiniteColimits S.firm :=
  ⟨inferInstance, inferInstance⟩

-- `firm` localizes `ModuleCat V` at the almost isomorphisms.
example (S : BasicSetup V) : S.firm.IsLocalization S.almostZero.isoModSerre :=
  inferInstance
