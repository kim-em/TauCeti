/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.RightRigid
public import TauCeti.Algebra.HopfAlgebra.Module.LeftDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Left duals of finite-dimensional Hopf algebra modules

Let $`H` be a Hopf algebra over a field $`k` whose antipode $`S` is bijective. This file equips the
monoidal category {name (full := TauCeti.FiniteHopfModuleCat)}`FiniteHopfModuleCat` $`k` $`H` of
finite-dimensional $`H`-modules with left duals, and so with a rigid structure. The left dual of
$`M` is its inverse-antipode contragredient $`\operatorname{leftDual}(hS, M)`, the linear dual on
which $`H` acts by $`(a \varphi)(m) = \varphi(S^{-1}(a) m)`. Its evaluation
$`M \otimes {}^{\vee}M \to \mathbb{1}` is $`m \otimes \varphi \mapsto \varphi m`, which is
$`H`-linear by the identity $`S^{-1}(a_2) a_1 = \varepsilon(a) 1`.

The zigzag identities of $`{}^{\vee}M` with $`M` are transported, by
{name}`CategoryTheory.exactPairingCongrRight`, from the right duality of $`{}^{\vee}M` with its
contragredient $`({}^{\vee}M)^{\vee}` along the evaluation isomorphism
$`M \cong ({}^{\vee}M)^{\vee}`, which is $`H`-linear because the twists by $`S^{-1}` and by $`S`
cancel. This is the same construction as for the left duals of finite-dimensional vector spaces in
{name (scope := "TauCeti.Algebra.Category.FGModuleCat.Rigid")}`TauCeti.FGModuleCat.leftExactPairing`.

The bijectivity of the antipode is an explicit hypothesis hS, and the left duals depend on it
through the action of $`S^{-1}`. The rigid structure
{forward}`TauCeti.FiniteHopfModuleCat.rigidCategory` applied to hS is therefore a definition and not
an instance; statements about its left duals install it locally. No commutativity, cocommutativity,
or finite-dimensionality hypothesis is imposed on $`H` for
{forward (full := TauCeti.FiniteHopfModuleCat.rigidCategory)}`rigidCategory`. The right duals are
those of {name}`TauCeti.FiniteHopfModuleCat.instRightRigidCategory`.

When $`H` is cocommutative, $`S` is involutive
({name}`TauCeti.HopfAlgebra.antipode_bijective_of_isCocomm`) with $`S^{-1} = S`, so
{forward}`TauCeti.FiniteHopfModuleCat.cocommRigidCategory` for $`k` and $`H` specializes
{forward (full := TauCeti.FiniteHopfModuleCat.rigidCategory)}`rigidCategory` and
{forward (full := TauCeti.FiniteHopfModuleCat.leftDualIsoDual)}`leftDualIsoDual` identifies
{forward}`TauCeti.FiniteHopfModuleCat.leftDual` of the hypothesis hS and $`M` with
$`\operatorname{dual}(M)` by the identity on linear functionals.

## Main declarations

* {forward}`TauCeti.FiniteHopfModuleCat.leftDual`: the inverse-antipode contragredient of a
  finite-dimensional module.
* {forward}`TauCeti.FiniteHopfModuleCat.leftDualEvalIso`: the evaluation isomorphism
  $`M \cong ({}^{\vee}M)^{\vee}`.
* {forward}`TauCeti.FiniteHopfModuleCat.leftDualEvaluation` and
  {forward}`TauCeti.FiniteHopfModuleCat.leftDualCoevaluation`: evaluation
  $`M \otimes {}^{\vee}M \to \mathbb{1}` and coevaluation $`\mathbb{1} \to {}^{\vee}M \otimes M`.
* {forward}`TauCeti.FiniteHopfModuleCat.leftExactPairing`: the inverse-antipode contragredient is an
  exact left dual.
* {forward}`TauCeti.FiniteHopfModuleCat.rigidCategory`: finite-dimensional modules over a Hopf
  algebra with bijective antipode form a rigid monoidal category.
* {forward}`TauCeti.FiniteHopfModuleCat.leftDualIsoDual` and
  {forward}`TauCeti.FiniteHopfModuleCat.cocommRigidCategory`: for cocommutative $`H`, the
  isomorphism $`\operatorname{leftDual}(hS, M) \cong \operatorname{dual}(M)` ($`S^{-1} = S`) and the
  specialized rigid structure.

## References

See C. Kassel, _Quantum Groups_, Chapter XIV, and Etingof--Gelaki--Nikshych--Ostrik,
_Tensor Categories_, Section 2.10, for left and right duals of modules over a Hopf algebra.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.FiniteHopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

section BijectiveAntipode

variable (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

/-- The inverse-antipode contragredient of a finite-dimensional module: its linear dual, on
which {lean}`H` acts through the inverse of the antipode. -/
-- Expose the body so that the carrier is definitionally the contragredient carrier, while the
-- semireducible definition keeps instance search on the category's own module instances.
@[expose]
def leftDual (M : FiniteHopfModuleCat k H) : FiniteHopfModuleCat k H :=
  of (LeftDual k H M hS)

/-- Evaluation identifies a finite-dimensional module with the contragredient of its
inverse-antipode contragredient. -/
def leftDualEvalIso (M : FiniteHopfModuleCat k H) : M ≅ dual (leftDual hS M) :=
  (leftDualEvalEquiv k H M hS).toFiniteHopfModuleCatIso

/-- The underlying map of the evaluation isomorphism is the module-level evaluation
equivalence. -/
@[simp]
theorem leftDualEvalIso_hom_hom (M : FiniteHopfModuleCat k H) :
    (leftDualEvalIso hS M).hom.hom.hom = (leftDualEvalEquiv k H M hS).toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_hom_hom _

/-- The underlying map of the inverse evaluation isomorphism is the inverse module-level
evaluation equivalence. -/
@[simp]
theorem leftDualEvalIso_inv_hom (M : FiniteHopfModuleCat k H) :
    (leftDualEvalIso hS M).inv.hom.hom = (leftDualEvalEquiv k H M hS).symm.toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_inv_hom _

/-- Evaluation $`m \otimes \varphi \mapsto \varphi m` of the inverse-antipode contragredient, as a
morphism $`M \otimes {}^{\vee}M \to \mathbb{1}`: the evaluation of the right duality of
$`{}^{\vee}M`, precomposed with the evaluation isomorphism. -/
def leftDualEvaluation (M : FiniteHopfModuleCat k H) :
    M ⊗ leftDual hS M ⟶ 𝟙_ (FiniteHopfModuleCat k H) :=
  (leftDualEvalIso hS M).hom ▷ leftDual hS M ≫ dualEvaluation (leftDual hS M)

/-- Evaluation of the inverse-antipode contragredient applies the functional to the vector. -/
@[simp]
theorem leftDualEvaluation_tmul (M : FiniteHopfModuleCat k H) (m : M) (φ : leftDual hS M) :
    (leftDualEvaluation hS M).hom.hom (tmul k H m φ) =
      (trivialEquiv k H).symm (leftDualEquiv k H M hS φ m) := by
  rw [leftDualEvaluation, hom_hom_comp, LinearMap.comp_apply, whiskerRight_tmul,
    dualEvaluation_tmul, leftDualEvalIso_hom_hom]
  -- The carrier of `leftDual hS M` is definitionally `LeftDual k H M hS`, but not syntactically.
  exact congrArg _ (dualEquiv_leftDualEvalEquiv_apply k H M hS m φ)

/-- Coevaluation into the tensor product of the inverse-antipode contragredient with the module, as
a morphism $`\mathbb{1} \to {}^{\vee}M \otimes M`: the coevaluation of the right duality of
$`{}^{\vee}M`, followed by the inverse evaluation isomorphism on the second factor. -/
def leftDualCoevaluation (M : FiniteHopfModuleCat k H) :
    𝟙_ (FiniteHopfModuleCat k H) ⟶ leftDual hS M ⊗ M :=
  dualCoevaluation (leftDual hS M) ≫ leftDual hS M ◁ (leftDualEvalIso hS M).inv

/-- The underlying map of the left coevaluation is the module-level coevaluation {name}`dualCoeval`
of the inverse-antipode contragredient, followed by inverse evaluation on the second factor. -/
@[simp]
theorem leftDualCoevaluation_hom_hom (M : FiniteHopfModuleCat k H) :
    (leftDualCoevaluation hS M).hom.hom =
      tensorMap k H LinearMap.id (leftDualEvalEquiv k H M hS).symm.toLinearMap ∘ₗ
        dualCoeval k H (leftDual hS M) := by
  rw [leftDualCoevaluation, hom_hom_comp, whiskerLeft_hom_hom, leftDualEvalIso_inv_hom,
    dualCoevaluation_hom_hom]
  -- The two sides differ only in the presentation of the carriers' module instances, which
  -- agree definitionally.
  rfl

/-- The inverse-antipode contragredient is an exact left dual of a finite-dimensional module.
The zigzag identities are transported by {name}`exactPairingCongrRight` from the right duality of
$`{}^{\vee}M` along the evaluation isomorphism $`M \cong ({}^{\vee}M)^{\vee}`. -/
@[instance_reducible]
def leftExactPairing (M : FiniteHopfModuleCat k H) : ExactPairing (leftDual hS M) M where
  evaluation' := leftDualEvaluation hS M
  coevaluation' := leftDualCoevaluation hS M
  evaluation_coevaluation' :=
    (exactPairingCongrRight (leftDualEvalIso hS M)).evaluation_coevaluation'
  coevaluation_evaluation' :=
    (exactPairingCongrRight (leftDualEvalIso hS M)).coevaluation_evaluation'

/-- Finite-dimensional modules over a Hopf algebra with bijective antipode form a rigid monoidal
category. The left dual of $`M` is its inverse-antipode contragredient
{forward}`TauCeti.FiniteHopfModuleCat.leftDual` of the hypothesis hS and $`M`, with evaluation
{name}`leftDualEvaluation` and coevaluation {name}`leftDualCoevaluation`. The right duals are the
contragredients of {name}`instRightRigidCategory`. Not an instance, as the left duals depend on the
explicit bijectivity hypothesis {lean}`hS`. -/
@[expose, instance_reducible]
def rigidCategory : RigidCategory (FiniteHopfModuleCat k H) where
  toRightRigidCategory := instRightRigidCategory
  leftDual M := { leftDual := leftDual hS M, exact := leftExactPairing hS M }

/-- The chosen left dual is the inverse-antipode contragredient. -/
@[simp]
theorem rigidCategory_leftDual (M : FiniteHopfModuleCat k H) :
    letI := rigidCategory hS
    (ᘁM) = leftDual hS M :=
  (rfl)

/-- The evaluation of the chosen left dual is {name}`leftDualEvaluation`. -/
@[simp]
theorem rigidCategory_evaluation (M : FiniteHopfModuleCat k H) :
    letI := rigidCategory hS
    ε_ (ᘁM) M = leftDualEvaluation hS M :=
  (rfl)

/-- The coevaluation of the chosen left dual is {name}`leftDualCoevaluation`. -/
@[simp]
theorem rigidCategory_coevaluation (M : FiniteHopfModuleCat k H) :
    letI := rigidCategory hS
    η_ (ᘁM) M = leftDualCoevaluation hS M :=
  (rfl)

end BijectiveAntipode

section Cocommutative

variable [Coalgebra.IsCocomm k H]

section LeftDualIsoDual

variable (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

/-- Over a cocommutative Hopf algebra, $`S^{-1} = S`, so the identity on underlying linear
functionals is an isomorphism {lean}`leftDual hS M ≅ dual M` in {lean}`FiniteHopfModuleCat k H`. -/
def leftDualIsoDual (M : FiniteHopfModuleCat k H) : leftDual hS M ≅ dual M :=
  (leftDualEquivDual k H M hS).toFiniteHopfModuleCatIso

/-- The underlying map of {name}`leftDualIsoDual` is {name}`leftDualEquivDual`. -/
@[simp]
theorem leftDualIsoDual_hom_hom (M : FiniteHopfModuleCat k H) :
    (leftDualIsoDual hS M).hom.hom.hom = (leftDualEquivDual k H M hS).toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_hom_hom _

/-- The underlying map of the inverse of {name}`leftDualIsoDual` is the inverse of
{name}`leftDualEquivDual`. -/
@[simp]
theorem leftDualIsoDual_inv_hom (M : FiniteHopfModuleCat k H) :
    (leftDualIsoDual hS M).inv.hom.hom = (leftDualEquivDual k H M hS).symm.toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_inv_hom _

/-- {name}`leftDualIsoDual` preserves underlying linear functionals. -/
theorem dualEquiv_leftDualIsoDual_hom_apply (M : FiniteHopfModuleCat k H) (φ : leftDual hS M) :
    dualEquiv k H M ((leftDualIsoDual hS M).hom.hom.hom φ) = leftDualEquiv k H M hS φ := by
  rw [leftDualIsoDual_hom_hom]
  exact dualEquiv_leftDualEquivDual k H M hS φ

/-- The inverse of {name}`leftDualIsoDual` preserves underlying linear functionals. -/
theorem leftDualEquiv_leftDualIsoDual_inv_apply (M : FiniteHopfModuleCat k H) (φ : dual M) :
    leftDualEquiv k H M hS ((leftDualIsoDual hS M).inv.hom.hom φ) = dualEquiv k H M φ := by
  rw [leftDualIsoDual_inv_hom]
  exact leftDualEquiv_leftDualEquivDual_symm k H M hS φ

end LeftDualIsoDual

variable (k H) in
/-- The rigid structure on finite-dimensional modules over a cocommutative Hopf algebra: right duals
are $`S`-contragredients and left duals are $`S^{-1}`-contragredients, using bijectivity of the
involutive antipode. -/
abbrev cocommRigidCategory : RigidCategory (FiniteHopfModuleCat k H) :=
  rigidCategory HopfAlgebra.antipode_bijective_of_isCocomm

end Cocommutative

end TauCeti.FiniteHopfModuleCat
