/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic

set_option doc.verso true

/-!
# The torsor of pivotal structures

Let $`C` be a rigid monoidal category, and write $`\operatorname{Aut}_\otimes(\mathbb{1}_C)` for
the commutative group of monoidal natural automorphisms of the identity functor, formalized as
{name}`CategoryTheory.Aut` of {name}`CategoryTheory.LaxMonoidalFunctor.of` applied to the
identity functor. An element $`u` of this group acts on a pivotal structure
$`\varphi \colon \mathbb{1}_C \cong D`, where $`D` is {name}`TauCeti.doubleRightDualFunctor`,
by precomposition, giving the pivotal structure $`u \cdot \varphi` with components
$`\varphi_X \circ u_X`; this is again monoidal, since monoidal natural transformations compose.

Conversely, two pivotal structures $`\varphi` and $`\psi` differ by the monoidal automorphism
$`\varphi \mathbin{/_s} \psi := \psi^{-1} \circ \varphi` of $`\mathbb{1}_C`, and
$`(\varphi \mathbin{/_s} \psi) \cdot \psi = \varphi`. So the action is free and transitive:
whenever $`C` admits a pivotal structure at all, its pivotal structures form a torsor over
$`\operatorname{Aut}_\otimes(\mathbb{1}_C)`. Whether a pivotal structure exists is a separate
question, so the torsor instance carries a hypothesis that {name}`TauCeti.PivotalCategory` on
$`C` is {name}`Nonempty`.

This reduces classifying the pivotal structures of $`C` to computing
$`\operatorname{Aut}_\otimes(\mathbb{1}_C)`, which for a fusion category over an algebraically
closed field of characteristic zero is the character group of the universal grading group.

## Main declarations

* {forward}`TauCeti.PivotalCategory.instMulAction`: the action of
  $`\operatorname{Aut}_\otimes(\mathbb{1}_C)` on pivotal structures, computed by
  {forward}`TauCeti.PivotalCategory.smul_pivotalIso` and, on objects,
  {forward}`TauCeti.PivotalCategory.smul_pivotalIsoApp`;
* {forward}`TauCeti.PivotalCategory.instSDiv`: the monoidal automorphism
  $`\varphi \mathbin{/_s} \psi` relating two pivotal structures, computed by
  {forward}`TauCeti.PivotalCategory.forgetAut_sdiv`;
* {forward}`TauCeti.PivotalCategory.instTorsor`: the pivotal structures of $`C`, if there are
  any, form a torsor over $`\operatorname{Aut}_\otimes(\mathbb{1}_C)`, with
  {name}`Nonempty`-free cancellation and fixed-point simp lemmas
  {forward}`TauCeti.PivotalCategory.smul_left_inj`,
  {forward}`TauCeti.PivotalCategory.smul_eq_self_iff`, and
  {forward}`TauCeti.PivotalCategory.self_eq_smul_iff`;
* {forward}`TauCeti.PivotalCategory.equivOfMulEquiv` and
  {forward}`TauCeti.PivotalCategory.existsUnique_smul_eq`: relative to a chosen pivotal
  structure, an identification of $`\operatorname{Aut}_\otimes(\mathbb{1}_C)` with a group
  $`H` parametrizes the pivotal structures by $`H`.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §4.7
* [A. Henriques, D. Penneys, J. Tener, _Categorified trace for module tensor categories over
  braided tensor categories_](https://arxiv.org/abs/1509.02937), §2.1
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti.PivotalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- A monoidal natural automorphism $`u` of {lean}`𝟭 C` acts on a pivotal structure $`\varphi` by
precomposition: $`u \cdot \varphi` has pivotal isomorphism $`u \ll\gg \varphi`. -/
noncomputable instance instSMul : SMul (Aut (LaxMonoidalFunctor.of (𝟭 C))) (PivotalCategory C) where
  smul u P :=
    { pivotalIso := (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso ≪≫ P.pivotalIso
      pivotalIso_isMonoidal := by
        have := P.pivotalIso_isMonoidal
        rw [Iso.trans_hom]
        infer_instance }

/-- The pivotal isomorphism of $`u \cdot \varphi` is $`u \ll\gg \varphi`. -/
@[simp]
theorem smul_pivotalIso (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (P : PivotalCategory C) :
    (u • P).pivotalIso = (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso ≪≫ P.pivotalIso :=
  (rfl)

/-- The component of a twisted pivotal structure is the automorphism component followed by the
original pivotal component. -/
@[simp]
theorem smul_pivotalIsoApp (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (P : PivotalCategory C)
    (X : C) :
    @pivotalIsoApp C _ _ _ (u • P) X =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.app X ≪≫ @pivotalIsoApp C _ _ _ P X := by
  -- Chaining equalities avoids rewriting the implicit object of the double-dual functor.
  exact (Iso.ext (@pivotalIso_hom_app C _ _ _ (u • P) X)).symm.trans
    ((congrArg (fun φ ↦ φ.app X) (smul_pivotalIso u P)).trans
      ((NatIso.trans_app _ _ X).trans
        (congrArg (_ ≪≫ ·) (Iso.ext (@pivotalIso_hom_app C _ _ _ P X)))))

/-- The monoidal natural automorphisms of {lean}`𝟭 C` act on the pivotal structures of {lean}`C`. -/
noncomputable instance instMulAction :
    MulAction (Aut (LaxMonoidalFunctor.of (𝟭 C))) (PivotalCategory C) where
  one_smul P := by
    ext : 1
    simp
  mul_smul u v P := by
    ext : 1
    -- The action is by precomposition, so `u * v` acts as `v ≪≫ u`; the group is commutative.
    rw [smul_pivotalIso, smul_pivotalIso, smul_pivotalIso, mul_comm', map_mul, Aut.mul_asIso,
      Iso.trans_assoc]

/-- The monoidal natural automorphism $`\varphi /_s \psi := \varphi \ll\gg \psi^{-1}` of {lean}`𝟭 C`
relating two pivotal structures $`\varphi` and $`\psi` on {lean}`C`. -/
noncomputable instance instSDiv : SDiv (Aut (LaxMonoidalFunctor.of (𝟭 C))) (PivotalCategory C) where
  -- The instance argument of `isoMk` is stated for `(LaxMonoidalFunctor.of (𝟭 C)).toFunctor`,
  -- which is `𝟭 C` only up to unfolding, so it is supplied explicitly.
  sdiv P Q := Aut.of <| @LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _
    (P.pivotalIso ≪≫ Q.pivotalIso.symm)
    (by
      have := P.pivotalIso_isMonoidal
      have := Q.pivotalIso_isMonoidal
      exact (inferInstance : NatTrans.IsMonoidal (P.pivotalIso.hom ≫ Q.pivotalIso.inv)))

/-- The underlying natural automorphism of $`\varphi /_s \psi` is $`\varphi \ll\gg \psi^{-1}`. -/
@[simp]
theorem forgetAut_sdiv (P Q : PivotalCategory C) :
    LaxMonoidalFunctor.forgetAut (𝟭 C) (P /ₛ Q) = Aut.of (P.pivotalIso ≪≫ Q.pivotalIso.symm) :=
  Aut.ext (Iso.ext (LaxMonoidalFunctor.forgetAut_apply_asIso_hom _ _))

/-- *The torsor of pivotal structures.* If a rigid monoidal category admits a pivotal
structure, then the monoidal natural automorphisms of its identity functor act freely and
transitively on its pivotal structures. -/
noncomputable instance instTorsor [Nonempty (PivotalCategory C)] :
    Torsor (Aut (LaxMonoidalFunctor.of (𝟭 C))) (PivotalCategory C) where
  sdiv_smul' P Q := by
    ext : 1
    simp
  smul_sdiv' u P := by
    apply LaxMonoidalFunctor.forgetAut_injective
    ext : 1
    simp

/-- Acting on a pivotal structure {lean}`P` by two monoidal automorphisms of {lean}`𝟭 C` produces
equal pivotal structures if and only if the automorphisms are equal, without needing an ambient
{name}`Nonempty` typeclass assumption. -/
@[simp]
theorem smul_left_inj (P : PivotalCategory C)
    {v u : Aut (LaxMonoidalFunctor.of (𝟭 C))} :
    v • P = u • P ↔ v = u := by
  have : Nonempty (PivotalCategory C) := ⟨P⟩
  exact smul_right_cancel_iff P

/-- A torsor modification $`u \cdot P` fixes {lean}`P` if and only if $`u = 1`. -/
@[simp]
theorem smul_eq_self_iff (P : PivotalCategory C)
    {u : Aut (LaxMonoidalFunctor.of (𝟭 C))} :
    u • P = P ↔ u = 1 :=
  ⟨fun h ↦ (smul_left_inj P).mp (h.trans (one_smul _ P).symm),
    fun h ↦ by rw [h, one_smul]⟩

/-- Symmetric form of {name}`PivotalCategory.smul_eq_self_iff`. -/
@[simp]
theorem self_eq_smul_iff (P : PivotalCategory C)
    {u : Aut (LaxMonoidalFunctor.of (𝟭 C))} :
    P = u • P ↔ u = 1 :=
  eq_comm.trans (smul_eq_self_iff P)

section Equiv

variable {H : Type*} [Mul H]

/-- Relative to a chosen pivotal structure {lean}`P`, an isomorphism
$`e : \operatorname{Aut}_\otimes(\mathbb{1}_C) \simeq_{*} H` parametrizes the pivotal structures of
{lean}`C` by {lean}`H`: $`Q` corresponds to $`e(Q /_s P)`, and $`h` to the twist of {lean}`P` by
{lean}`e.symm` applied to $`h`. -/
noncomputable def equivOfMulEquiv (e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* H)
    (P : PivotalCategory C) : PivotalCategory C ≃ H := by
  letI : Nonempty (PivotalCategory C) := ⟨P⟩
  exact (Equiv.smulConst P).symm.trans e.toEquiv

/-- The parameter of {lean}`Q` relative to {lean}`P` is the image of the automorphism
{lean}`Q /ₛ P`. -/
@[simp]
theorem equivOfMulEquiv_apply (e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* H)
    (P Q : PivotalCategory C) : equivOfMulEquiv e P Q = e (Q /ₛ P) :=
  (rfl)

/-- A parameter {lean}`h` corresponds to the twist of {lean}`P` by the automorphism
{lean}`e.symm h`. -/
@[simp]
theorem equivOfMulEquiv_symm_apply (e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* H)
    (P : PivotalCategory C) (h : H) : (equivOfMulEquiv e P).symm h = e.symm h • P :=
  (rfl)

/-- Given an isomorphism $`e : \operatorname{Aut}_\otimes(\mathbb{1}_C) \simeq_{*} H`, any two
pivotal structures {lean}`P` and {lean}`Q` differ by the automorphism {lean}`e.symm` applied to $`h`
for exactly one $`h : H`. -/
theorem existsUnique_smul_eq (e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* H)
    (P Q : PivotalCategory C) : ∃! h : H, e.symm h • P = Q := by
  simpa only [equivOfMulEquiv_symm_apply] using
    (equivOfMulEquiv e P).symm.bijective.existsUnique Q

end Equiv

end TauCeti.PivotalCategory
