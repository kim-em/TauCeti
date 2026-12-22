/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Monoidal trivializations of the double dual of finite-dimensional Hopf modules

Let $`H` be a Hopf algebra over a field $`k` and let $`g` be a unit of $`H` implementing the square
of the antipode, $`S^2(a) = g a g^{-1}`. For every finite-dimensional $`H`-module $`M`, the map
$`j_M : m \mapsto (\varphi \mapsto \varphi(g m))` is an isomorphism $`M \cong M^{\vee\vee}` with the
double right dual of
{forward (full := TauCeti.FiniteHopfModuleCat.instRightRigidCategory)}`instRightRigidCategory`, and
these isomorphisms are natural in $`M`. This is the natural isomorphism
{forward (full := TauCeti.FiniteHopfModuleCat.unitEvalNatIso)}`unitEvalNatIso`, applied to $`g` and
the hypothesis on it, from $`\mathbf{1}` to
{name (full := TauCeti.doubleRightDualFunctor)}`doubleRightDualFunctor`.

If $`g` is moreover group-like, $`\Delta g = g \otimes g` and $`\varepsilon(g) = 1`, then $`j` is
compatible with the tensor and unit comparisons of the strong monoidal double right dual functor, so
that it is a monoidal natural isomorphism
({forward (full := TauCeti.FiniteHopfModuleCat.unitEvalNatIso_isMonoidal)}`unitEvalNatIso_isMonoidal`).
This is the datum of a pivotal structure on finite-dimensional $`H`-modules: Tau Ceti's
{forward_lean (ns := TauCeti.FiniteHopfModuleCat)}`PivotalCategory` asks for exactly such a monoidal
natural isomorphism, for any rigid structure extending
{forward (full := TauCeti.FiniteHopfModuleCat.instRightRigidCategory)}`instRightRigidCategory`. The
bijectivity of the antipode needed for left duals follows from the same hypothesis on $`g`, by
{name}`TauCeti.HopfAlgebra.antipode_bijective_of_antipode_antipode`, and
{forward (full := TauCeti.FiniteHopfModuleCat.pivotalCategory)}`pivotalCategory` is the resulting
pivotal structure for the rigid structure
{forward (full := TauCeti.FiniteHopfModuleCat.rigidCategory)}`rigidCategory` whose left duals are
the inverse-antipode contragredients. For $`U_q(sl_2)` the element $`g = K^{-1}` satisfies both
hypotheses.

The comparison is described on elements, $`(j_M m)(\varphi) = \varphi(g m)`
({forward (full := TauCeti.FiniteHopfModuleCat.dualEquiv_unitEvalIso_hom_apply)}`dualEquiv_unitEvalIso_hom_apply`),
so that it can be computed against the element forms of evaluation, transposition and the tensor
product pairing from {module}`TauCeti.Algebra.Category.FiniteHopfModuleCat.RightRigid`.

## Main declarations

* {forward}`TauCeti.FiniteHopfModuleCat.unitEvalIso`: the isomorphism $`M \cong M^{\vee\vee}`,
  $`m \mapsto (\varphi \mapsto \varphi(g m))`.
* {forward}`TauCeti.FiniteHopfModuleCat.unitEvalNatIso`: these isomorphisms as a natural isomorphism
  $`\mathbf{1} \cong \operatorname{doubleRightDualFunctor}`.
* {forward}`TauCeti.FiniteHopfModuleCat.unitEvalIso_unit_hom`,
  {forward}`TauCeti.FiniteHopfModuleCat.unitEvalIso_tensor_hom` and
  {forward}`TauCeti.FiniteHopfModuleCat.unitEvalNatIso_isMonoidal`: for group-like $`g`, the natural
  isomorphism is monoidal.
* {forward}`TauCeti.FiniteHopfModuleCat.pivotalCategory`: for group-like $`g`, the pivotal structure
  with pivotal isomorphism
  {forward (full := TauCeti.FiniteHopfModuleCat.unitEvalNatIso)}`unitEvalNatIso`
  applied to $`g`, and
  {forward (full := TauCeti.FiniteHopfModuleCat.pivotalIsoApp_pivotalCategory)}`pivotalIsoApp_pivotalCategory`
  for its components.

## References

* C. Kassel, _Quantum Groups_, Graduate Texts in Mathematics 155, Chapter XIV, for duals and
  the double dual of modules over a Hopf algebra.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor Categories_, Mathematical Surveys and
  Monographs 205, Sections 2.10 and 4.7, for the pivotal structure on modules over a Hopf
  algebra given by a group-like element implementing $`S^2`.

The proofs of
{forward (full := TauCeti.FiniteHopfModuleCat.unitEvalIso_unit_hom)}`unitEvalIso_unit_hom` and
{forward (full := TauCeti.FiniteHopfModuleCat.unitEvalIso_tensor_hom)}`unitEvalIso_tensor_hom` are
modelled on Tau Ceti's unit and tensor compatibility proofs for the Drinfeld isomorphism,
{name (scope := "TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld")}`TauCeti.drinfeldIso_unit_hom` and
{name (scope := "TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld")}`TauCeti.braiding_hom_comp_braiding_hom_comp_drinfeldIso_tensor_hom`
in {module -checked}`TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal

namespace TauCeti.FiniteHopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

variable (g : Hˣ) (hg : ∀ a : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k a) = g * a * ↑g⁻¹)

/-- If the unit {lean}`g` implements the square of the antipode,
$`m \mapsto (\varphi \mapsto \varphi(g m))` is an isomorphism of a finite-dimensional module with
its double right dual. -/
def unitEvalIso (M : FiniteHopfModuleCat k H) : M ≅ (Mᘁ)ᘁ :=
  (unitEvalEquiv k H M g hg).toFiniteHopfModuleCatIso

/-- The underlying map of the double dual comparison is the module-level comparison
{name}`BialgebraModule.unitEvalEquiv`. -/
theorem unitEvalIso_hom_hom (M : FiniteHopfModuleCat k H) :
    (unitEvalIso g hg M).hom.hom.hom = (unitEvalEquiv k H M g hg).toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_hom_hom _

/-- The underlying map of the inverse double dual comparison is the inverse module-level
comparison. -/
theorem unitEvalIso_inv_hom (M : FiniteHopfModuleCat k H) :
    (unitEvalIso g hg M).inv.hom.hom = (unitEvalEquiv k H M g hg).symm.toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_inv_hom _

/-- The double dual comparison sends {lean}`m` to the functional $`\varphi \mapsto \varphi(g m)`. -/
@[simp]
theorem dualEquiv_unitEvalIso_hom_apply (M : FiniteHopfModuleCat k H) (m : M)
    (φ : (Mᘁ : FiniteHopfModuleCat k H)) :
    dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H) ((unitEvalIso g hg M).hom.hom.hom m) φ =
      dualEquiv k H M φ ((g : H) • m) := by
  rw [unitEvalIso_hom_hom]
  exact dualEquiv_unitEvalEquiv_apply k H M g hg m φ

/-- The double dual comparison is natural: the double mate of {lean}`f` is its conjugate by the
comparison. -/
@[reassoc]
theorem unitEvalIso_hom_naturality {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    f ≫ (unitEvalIso g hg N).hom = (unitEvalIso g hg M).hom ≫ fᘁᘁ := by
  refine rightHom_ext (X := Nᘁ) ?_
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_eq_rightMate (rightAdjointMate f),
    whiskerRight_rightMate_evaluation]
  ext m φ
  simp [f.hom.hom.map_smul]

/-- The double dual comparisons $`m \mapsto (\varphi \mapsto \varphi(g m))` as a natural isomorphism
from the identity functor to the double right dual functor. -/
def unitEvalNatIso : 𝟭 (FiniteHopfModuleCat k H) ≅ doubleRightDualFunctor _ :=
  NatIso.ofComponents (unitEvalIso g hg) (unitEvalIso_hom_naturality g hg)

/-- The components of {name}`unitEvalNatIso` are the double dual comparisons. -/
@[simp]
theorem unitEvalNatIso_hom_app (M : FiniteHopfModuleCat k H) :
    (unitEvalNatIso g hg).hom.app M = (unitEvalIso g hg M).hom :=
  (rfl)

/-- The inverse components of {name}`unitEvalNatIso` are the inverse double dual comparisons. -/
@[simp]
theorem unitEvalNatIso_inv_app (M : FiniteHopfModuleCat k H) :
    (unitEvalNatIso g hg).inv.app M = (unitEvalIso g hg M).inv :=
  (rfl)

variable {g}

/-- For group-like {lean}`g`, the double dual comparison at the unit object is the unit comparison
of the double right dual functor. -/
theorem unitEvalIso_unit_hom (hg₁ : IsGroupLikeElem k (g : H)) :
    (unitEvalIso g hg (𝟙_ (FiniteHopfModuleCat k H))).hom =
      ε (doubleRightDualFunctor (FiniteHopfModuleCat k H)) := by
  refine Eq.trans ?_ (doubleRightDualFunctor_ε _).symm
  -- The right dual of the unit is the one chosen by the rigid structure.
  refine rightHom_ext
    (X := (RightRigidCategory.rightDual (𝟙_ (FiniteHopfModuleCat k H))).rightDual) ?_
  -- Both sides become maps `𝟙_ ⊗ (𝟙_)ᘁ ⟶ 𝟙_`; the right side is the left unitor followed by the
  -- identification `(𝟙_)ᘁ ≅ 𝟙_`.
  simp only [comp_whiskerRight, Category.assoc, whiskerRight_rightMate_evaluation]
  rw [rightDualIso_inv_whiskerRight_evaluation, ExactPairing.unit_evaluation, ← unitors_equal,
    leftUnitor_naturality]
  ext c ψ
  simp only [hom_hom_comp, LinearMap.comp_apply, whiskerRight_tmul, evaluation_tmul,
    dualEquiv_unitEvalIso_hom_apply, leftUnitor_hom_tmul]
  -- The identification `(𝟙_)ᘁ ≅ 𝟙_` evaluates a functional at the unit of `k`.
  have hu := whiskerRight_comp_tmul (rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ (FiniteHopfModuleCat k H))).exact exactPairingUnit)
    ((trivialEquiv k H) c • ψ) ((trivialEquiv k H).symm 1)
  rw [ExactPairing.unit_evaluation, rightUnitor_hom_tmul, evaluation_tmul,
    LinearEquiv.apply_symm_apply, one_smul] at hu
  rw [hu]
  refine congrArg _ ?_
  -- `g` acts on the unit object by its counit, which is `1`.
  have hgc : (g : H) • c = (trivialEquiv k H) c • (trivialEquiv k H).symm 1 :=
    (trivialEquiv k H).injective <| by
      rw [trivialEquiv_smul, hg₁.counit_eq_one, one_mul, map_smul, LinearEquiv.apply_symm_apply,
        smul_eq_mul, mul_one]
  rw [hgc, map_smul]
  -- The scalar actions on `(𝟙_)ᘁ` and on the contragredient carrier agree definitionally.
  exact (LinearMap.congr_fun (map_smul (dualEquiv k H _) _ ψ) _).symm

/-- For group-like {lean}`g`, the double dual comparison of a tensor product is the tensor product
of the comparisons, followed by the tensor comparison of the double right dual functor. -/
theorem unitEvalIso_tensor_hom (hg₁ : IsGroupLikeElem k (g : H))
    (X Y : FiniteHopfModuleCat k H) :
    (unitEvalIso g hg (X ⊗ Y)).hom =
      ((unitEvalIso g hg X).hom ⊗ₘ (unitEvalIso g hg Y).hom) ≫
        μ (doubleRightDualFunctor _) X Y := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (doubleRightDualFunctor_μ _ X Y).symm)
  refine rightHom_ext (X := (X ⊗ Y)ᘁ) ?_
  -- Evaluate both sides against `(X ⊗ Y)ᘁ`. On the right, the comparison
  -- `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` moves to the front and the evaluation becomes that of the tensor product
  -- pairing of `(Yᘁ, Yᘁᘁ)` and `(Xᘁ, Xᘁᘁ)`.
  simp only [comp_whiskerRight, Category.assoc,
    rightAdjointMate_eq_rightMate (rightDualTensorIso X Y).hom, whiskerRight_rightMate_evaluation,
    rightDualTensorIso_inv_whiskerRight_evaluation]
  rw [← whisker_exchange_assoc]
  ext z ψ
  induction z using Tensor.inductionOn (R := k) (H := H) (M := X) (N := Y) with
  | hadd z z' hz hz' => rw [add_tmul, map_add, map_add, hz, hz']
  | htmul x y =>
    -- After the comparisons, the tensor product pairing of the double duals is the tensor product
    -- pairing of `(X, Xᘁ)` and `(Y, Yᘁ)` evaluated at `g x ⊗ g y`.
    have key (w : ↑((Yᘁ : FiniteHopfModuleCat k H) ⊗ (Xᘁ : FiniteHopfModuleCat k H))) :
        (ε_ ((Yᘁ : FiniteHopfModuleCat k H) ⊗ (Xᘁ : FiniteHopfModuleCat k H))
            (((Xᘁ : FiniteHopfModuleCat k H)ᘁ : FiniteHopfModuleCat k H) ⊗
              ((Yᘁ : FiniteHopfModuleCat k H)ᘁ : FiniteHopfModuleCat k H))).hom.hom
            (tmul k H (tmul k H ((unitEvalIso g hg X).hom.hom.hom x)
              ((unitEvalIso g hg Y).hom.hom.hom y)) w) =
          (ε_ (X ⊗ Y) ((Yᘁ : FiniteHopfModuleCat k H) ⊗ (Xᘁ : FiniteHopfModuleCat k H))).hom.hom
            (tmul k H w (tmul k H ((g : H) • x) ((g : H) • y) : ↑(X ⊗ Y))) := by
      induction w using Tensor.inductionOn (R := k) (H := H)
        (M := (Yᘁ : FiniteHopfModuleCat k H)) (N := (Xᘁ : FiniteHopfModuleCat k H)) with
      | hadd w w' hw hw' => rw [tmul_add, add_tmul, map_add, map_add, hw, hw']
      | htmul β α =>
        simp only [tensor_evaluation_tmul, dualEquiv_unitEvalIso_hom_apply, mul_comm]
    -- The comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` carries the tensor product pairing to the evaluation
    -- of `(X ⊗ Y, (X ⊗ Y)ᘁ)`.
    have hψ := whiskerRight_comp_tmul (rightDualTensorIso_hom_whiskerRight_evaluation X Y) ψ
      (tmul k H ((g : H) • x) ((g : H) • y))
    rw [evaluation_tmul] at hψ
    -- A group-like element acts diagonally on a tensor product.
    have hgxy : (g : H) • (tmul k H x y : ↑(X ⊗ Y)) = tmul k H ((g : H) • x) ((g : H) • y) :=
      (tensorEquiv k H X Y).injective <| by
        rw [tensorEquiv_smul_of_comul_eq_tmul hg₁.comul_eq_tmul_self]
        simp
    simp only [hom_hom_comp, LinearMap.comp_apply, whiskerRight_tmul, whiskerLeft_tmul,
      tensorHom_tmul, evaluation_tmul, dualEquiv_unitEvalIso_hom_apply, key, hψ, hgxy]

/-- For a group-like unit {lean}`g` implementing the square of the antipode, the double dual
comparisons $`m \mapsto (\varphi \mapsto \varphi(g m))` form a monoidal natural isomorphism from the
identity functor to the double right dual functor. -/
theorem unitEvalNatIso_isMonoidal (hg₁ : IsGroupLikeElem k (g : H)) :
    NatTrans.IsMonoidal (unitEvalNatIso g hg).hom where
  -- The unit and tensor comparisons of the identity functor are identities.
  unit := (Category.id_comp _).trans (unitEvalIso_unit_hom hg hg₁)
  tensor X Y := (Category.id_comp _).trans (unitEvalIso_tensor_hom hg hg₁ X Y)

/-- For a group-like unit {lean}`g` implementing the square of the antipode, the double dual
comparisons $`m \mapsto (\varphi \mapsto \varphi(g m))` form a pivotal structure on
finite-dimensional {lean}`H`-modules. The rigid structure is {name}`rigidCategory`, whose left duals
are the inverse-antipode contragredients; the bijectivity of the antipode it needs is deduced from
{lean}`hg`. This differs from {name}`pivotalCategoryOfRightRigid`, whose left duals are the right
duals themselves. Not an instance, since it depends on the choice of {lean}`g`. -/
@[instance_reducible]
def pivotalCategory (hg₁ : IsGroupLikeElem k (g : H)) :
    letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
    PivotalCategory (FiniteHopfModuleCat k H) :=
  letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
  { pivotalIso := unitEvalNatIso g hg
    pivotalIso_isMonoidal := unitEvalNatIso_isMonoidal hg hg₁ }

/-- The components of the pivotal structure {name}`pivotalCategory` are the double dual
comparisons. -/
@[simp]
theorem pivotalIsoApp_pivotalCategory (hg₁ : IsGroupLikeElem k (g : H))
    (M : FiniteHopfModuleCat k H) :
    letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
    letI := pivotalCategory hg hg₁
    pivotalIsoApp M = unitEvalIso g hg M :=
  letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
  letI := pivotalCategory hg hg₁
  Iso.ext (pivotalIso_hom_app M).symm

end TauCeti.FiniteHopfModuleCat
