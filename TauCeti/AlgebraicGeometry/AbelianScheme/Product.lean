/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of abelian schemes

For abelian schemes $`A` and $`B` over a scheme $`S`, the fibre product $`A \times_S B` with the
componentwise group law is again an abelian scheme
{forward}`TauCeti.AlgebraicGeometry.AbelianScheme.prod` of $`A` and $`B`: properness and smoothness
are stable under base change and composition, and geometric connectedness is stable under
composition of universally open morphisms. With its two projections it is the categorical product in
the category of abelian schemes over $`S`, whose terminal object is the identity abelian scheme
$`S`.

Products commute with base change: for $`f : T \longrightarrow S`, the canonical comparison
$`(A \times_S B)_T \longrightarrow A_T \times_T B_T` built from the pulled-back projections
preserves the group laws and is an isomorphism of abelian schemes
({forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.baseChangeProdIso)}`AbelianScheme.baseChangeProdIso`).
Relative dimensions add, $`g_{A \times_S B} = g_A + g_B`
({forward (full := TauCeti.AlgebraicGeometry.AbelianScheme.relativeDimension_prod)}`AbelianScheme.relativeDimension_prod`):
over the residue field of a point the two factors are smooth of constant relative dimension, and a
fibre product of smooth morphisms of relative dimensions $`m` and $`n` is smooth of relative
dimension $`m + n`. The product with the identity abelian scheme is canonically the other factor.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.prod`: the product $`A \times_S B`.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.prod.isLimit`: the product with its projections
  is a limit cone, so abelian schemes over $`S` have finite products.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.identityIsTerminal`: the identity abelian scheme
  is terminal.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.prodPointsAddEquiv`: the points of
  $`A \times_S B` are the pairs of points of $`A` and $`B`.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.pow`: the fibre power $`A^n`, with its
  projections {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.powProj`.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.baseChangeProdIso`:
  $`(A \times_S B)_T \cong A_T \times_T B_T`.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.relativeDimension_prod`: relative dimensions
  add.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.prodIdentityIso` and
  {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.identityProdIso`:
  $`A \times_S S \cong A \cong S \times_S A`, given by the projections to $`A`.

## References

* G. Faltings and C.-L. Chai, _Degeneration of abelian varieties_, Chapter I, §1.
* J. S. Milne, _Abelian varieties_ (2022 revision), §20.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

open scoped CategoryTheory.Obj

namespace TauCeti

namespace AlgebraicGeometry

namespace AbelianScheme

universe u

variable {S T : Scheme.{u}}

noncomputable section

/-- The *product* $`A \times_S B` of two abelian schemes over {lean}`S`: the fibre product of the
underlying schemes over {lean}`S`, with the componentwise group law.

Its structure morphism is the base change $`A \times_S B \longrightarrow A` of
$`B \longrightarrow S` followed by $`A \longrightarrow S`, a composite of proper smooth morphisms
with geometrically connected fibres.

It is reducible so that instance search sees the componentwise group law of
{lean}`A.toOver ⊗ B.toOver` on {lean}`(A.prod B).toOver`, which the projections and the pairing
need. -/
@[expose, reducible] def prod (A B : AbelianScheme S) : AbelianScheme S where
  toOver := A.toOver ⊗ B.toOver
  grpObj := inferInstance
  isProper := by
    rw [Over.tensorObj_hom]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance A.isProper
  smooth := by
    rw [Over.tensorObj_hom]
    exact MorphismProperty.comp_mem @Smooth _ _ inferInstance A.smooth
  geometricallyConnected := by
    rw [Over.tensorObj_hom]
    exact GeometricallyConnected.comp _ _

@[simp]
lemma prod_toOver (A B : AbelianScheme S) : (A.prod B).toOver = A.toOver ⊗ B.toOver :=
  (rfl)

/-- The underlying scheme of a product is the fibre product of the underlying schemes over
{lean}`S`. -/
lemma prod_toScheme (A B : AbelianScheme S) :
    (A.prod B).toScheme = pullback A.toOver.hom B.toOver.hom :=
  (rfl)

/-- If {lean}`A` and {lean}`B` are smooth of relative dimensions {lean}`m` and {lean}`n` over
{lean}`S`, their product is smooth of relative dimension $`m + n`. -/
instance smoothOfRelativeDimension_prod (A B : AbelianScheme S) (m n : ℕ)
    [SmoothOfRelativeDimension m A.toOver.hom] [SmoothOfRelativeDimension n B.toOver.hom] :
    SmoothOfRelativeDimension (m + n) (A.prod B).toOver.hom := by
  rw [prod_toOver, Over.tensorObj_hom, add_comm]
  infer_instance

namespace prod

/-- The first projection $`A \times_S B \longrightarrow A`, a homomorphism of abelian schemes. -/
def fst (A B : AbelianScheme S) : A.prod B ⟶ A :=
  homMk (CartesianMonoidalCategory.fst A.toOver B.toOver)
    (IsMonHom.one_hom (CartesianMonoidalCategory.fst A.toOver B.toOver))
    (IsMonHom.mul_hom (CartesianMonoidalCategory.fst A.toOver B.toOver))

/-- The second projection $`A \times_S B \longrightarrow B`, a homomorphism of abelian schemes. -/
def snd (A B : AbelianScheme S) : A.prod B ⟶ B :=
  homMk (CartesianMonoidalCategory.snd A.toOver B.toOver)
    (IsMonHom.one_hom (CartesianMonoidalCategory.snd A.toOver B.toOver))
    (IsMonHom.mul_hom (CartesianMonoidalCategory.snd A.toOver B.toOver))

/-- The homomorphism $`C \longrightarrow A \times_S B` with components {lean}`f` and {lean}`g`. -/
def lift {A B C : AbelianScheme S} (f : C ⟶ A) (g : C ⟶ B) : C ⟶ A.prod B :=
  homMk (CartesianMonoidalCategory.lift (toOverHom f) (toOverHom g))
    (IsMonHom.one_hom (CartesianMonoidalCategory.lift (toOverHom f) (toOverHom g)))
    (IsMonHom.mul_hom (CartesianMonoidalCategory.lift (toOverHom f) (toOverHom g)))

@[simp]
lemma toOverHom_fst (A B : AbelianScheme S) :
    toOverHom (fst A B) = CartesianMonoidalCategory.fst A.toOver B.toOver :=
  toOverHom_homMk _ _ _

@[simp]
lemma toOverHom_snd (A B : AbelianScheme S) :
    toOverHom (snd A B) = CartesianMonoidalCategory.snd A.toOver B.toOver :=
  toOverHom_homMk _ _ _

@[simp]
lemma toOverHom_lift {A B C : AbelianScheme S} (f : C ⟶ A) (g : C ⟶ B) :
    toOverHom (lift f g) = CartesianMonoidalCategory.lift (toOverHom f) (toOverHom g) :=
  toOverHom_homMk _ _ _

@[reassoc (attr := simp)]
lemma lift_fst {A B C : AbelianScheme S} (f : C ⟶ A) (g : C ⟶ B) : lift f g ≫ fst A B = f :=
  toOverHom_injective (by
    rw [toOverHom_comp, toOverHom_lift, toOverHom_fst, CartesianMonoidalCategory.lift_fst])

@[reassoc (attr := simp)]
lemma lift_snd {A B C : AbelianScheme S} (f : C ⟶ A) (g : C ⟶ B) : lift f g ≫ snd A B = g :=
  toOverHom_injective (by
    rw [toOverHom_comp, toOverHom_lift, toOverHom_snd, CartesianMonoidalCategory.lift_snd])

/-- Homomorphisms into a product are determined by their two components. -/
@[ext]
lemma hom_ext {A B C : AbelianScheme S} {f g : C ⟶ A.prod B}
    (hfst : f ≫ fst A B = g ≫ fst A B) (hsnd : f ≫ snd A B = g ≫ snd A B) : f = g := by
  apply toOverHom_injective
  apply CartesianMonoidalCategory.hom_ext
  · rw [← toOverHom_fst, ← toOverHom_comp, ← toOverHom_comp, hfst]
  · rw [← toOverHom_snd, ← toOverHom_comp, ← toOverHom_comp, hsnd]

/-- Precomposing a pairing composes each of its components. -/
@[reassoc, simp]
lemma comp_lift {A B C D : AbelianScheme S} (h : D ⟶ C) (f : C ⟶ A) (g : C ⟶ B) :
    h ≫ lift f g = lift (h ≫ f) (h ≫ g) := by
  apply hom_ext <;> simp

/-- Pairing the two projections of a homomorphism into a product recovers that homomorphism. -/
@[simp]
lemma lift_comp_fst_snd {A B C : AbelianScheme S} (f : C ⟶ A.prod B) :
    lift (f ≫ fst A B) (f ≫ snd A B) = f := by
  apply hom_ext <;> simp

/-- The product $`A \times_S B` with its two projections is a product in the category of abelian
schemes over {lean}`S`. -/
def isLimit (A B : AbelianScheme S) : IsLimit (BinaryFan.mk (fst A B) (snd A B)) :=
  BinaryFan.IsLimit.mk _ lift lift_fst lift_snd
    fun f g _ hfst hsnd ↦ hom_ext (by simpa using hfst) (by simpa using hsnd)

end prod

instance hasBinaryProduct (A B : AbelianScheme S) : HasBinaryProduct A B :=
  HasLimit.mk ⟨_, prod.isLimit A B⟩

instance hasBinaryProducts : HasBinaryProducts (AbelianScheme S) :=
  hasBinaryProducts_of_hasLimit_pair _

/-- The identity abelian scheme {lean}`S` is a terminal object: the unique homomorphism from $`A` is
its structure morphism. -/
def identityIsTerminal : IsTerminal (identity S) :=
  IsTerminal.ofUniqueHom (fun A ↦ homMk (toUnit A.toOver) (IsMonHom.one_hom (toUnit A.toOver))
    (IsMonHom.mul_hom (toUnit A.toOver))) fun _ _ ↦ toOverHom_injective (toUnit_unique _ _)

/-- An {lean}`S`-scheme has exactly one point in the identity abelian scheme {lean}`S`, its
structure morphism: the group of points of the identity abelian scheme is trivial. -/
instance subsingleton_hom_identity_toOver (T : Over S) :
    Subsingleton (T ⟶ (identity S).toOver) :=
  ⟨toUnit_unique (C := Over S)⟩

instance hasTerminal : HasTerminal (AbelianScheme S) :=
  identityIsTerminal.hasTerminal

instance hasFiniteProducts : HasFiniteProducts (AbelianScheme S) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-! ### Points of products -/

/-- The points of $`A \times_S B` with values in an {lean}`S`-scheme {lean}`T`, written additively,
are the pairs of points of {lean}`A` and {lean}`B`: a point goes to its two projections. -/
def prodPointsAddEquiv (A B : AbelianScheme S) (T : Over S) :
    Additive (T ⟶ (A.prod B).toOver) ≃+ Additive (T ⟶ A.toOver) × Additive (T ⟶ B.toOver) :=
  (homMulEquivToProd T A.toOver B.toOver).toAdditive.trans (AddEquiv.prodAdditive _ _)

/-- A point of $`A \times_S B` corresponds to its two projections. -/
@[simp]
lemma prodPointsAddEquiv_apply (A B : AbelianScheme S) (T : Over S)
    (x : Additive (T ⟶ (A.prod B).toOver)) :
    prodPointsAddEquiv A B T x =
      (.ofMul (x.toMul ≫ fst A.toOver B.toOver), .ofMul (x.toMul ≫ snd A.toOver B.toOver)) := by
  simp [prodPointsAddEquiv]

/-- A pair of points of {lean}`A` and {lean}`B` corresponds to the point of $`A \times_S B` that
they lift to. -/
@[simp]
lemma prodPointsAddEquiv_symm_apply (A B : AbelianScheme S) (T : Over S)
    (p : Additive (T ⟶ A.toOver) × Additive (T ⟶ B.toOver)) :
    (prodPointsAddEquiv A B T).symm p = .ofMul (lift p.1.toMul p.2.toMul) := by
  simp [prodPointsAddEquiv]

/-! ### Fibre powers -/

/-- The *$`n`-fold fibre power* $`A^n = A \times_S \cdots \times_S A` of an abelian scheme: the
identity abelian scheme {lean}`S` for $`n = 0`, and $`A \times_S A^n` for $`n + 1`. -/
-- Exposed so that `A.pow (n + 1)` unfolds to `A.prod (A.pow n)` in the statements about it.
@[expose] def pow (A : AbelianScheme S) : ℕ → AbelianScheme S
  | 0 => identity S
  | n + 1 => A.prod (A.pow n)

/-- The $`i`-th projection $`A^n \longrightarrow A` of the fibre power, a homomorphism of abelian
schemes: the first projection of $`A \times_S A^n` for $`i = 0`, and the second projection followed
by the $`j`-th projection of $`A^n` for $`i = j + 1`. -/
def powProj (A : AbelianScheme S) : {n : ℕ} → Fin n → (A.pow n ⟶ A)
  | n + 1, i => Fin.cases (motive := fun _ ↦ A.pow (n + 1) ⟶ A) (prod.fst A (A.pow n))
      (fun j ↦ prod.snd A (A.pow n) ≫ A.powProj j) i

@[simp]
lemma powProj_zero (A : AbelianScheme S) (n : ℕ) :
    A.powProj (0 : Fin (n + 1)) = prod.fst A (A.pow n) :=
  (rfl)

@[simp]
lemma powProj_succ (A : AbelianScheme S) {n : ℕ} (j : Fin n) :
    A.powProj j.succ = prod.snd A (A.pow n) ≫ A.powProj j :=
  (rfl)

/-- On underlying morphisms over {lean}`S`, the first projection of $`A^{n+1} = A \times_S A^n` is
the cartesian first projection. -/
lemma toOverHom_powProj_zero (A : AbelianScheme S) (n : ℕ) :
    toOverHom (A.powProj (0 : Fin (n + 1))) =
      CartesianMonoidalCategory.fst A.toOver (A.pow n).toOver := by
  rw [powProj_zero]
  exact prod.toOverHom_fst A (A.pow n)

/-- On underlying morphisms over {lean}`S`, the $`(j + 1)`-th projection of
$`A^{n+1} = A \times_S A^n` is the cartesian second projection followed by the {lean}`j`-th
projection of $`A^n`. -/
lemma toOverHom_powProj_succ (A : AbelianScheme S) {n : ℕ} (j : Fin n) :
    toOverHom (A.powProj j.succ) =
      CartesianMonoidalCategory.snd A.toOver (A.pow n).toOver ≫ toOverHom (A.powProj j) := by
  -- `A.pow (n + 1)` and `A.prod (A.pow n)` agree only after unfolding `pow`, so `toOverHom_comp`
  -- cannot be rewritten in the goal and is applied as a term.
  rw [powProj_succ]
  exact (toOverHom_comp _ _).trans
    (congrArg (· ≫ toOverHom (A.powProj j)) (prod.toOverHom_snd A (A.pow n)))

/-! ### Base change of products -/

/-- The comparison $`(A \times_S B)_T \longrightarrow A_T \times_T B_T` is the pairing of the images
of the two projections under the monoidal pullback functor, each of which preserves the group laws.
-/
private lemma isMonHom_prodComparison (f : T ⟶ S) (A B : AbelianScheme S) :
    IsMonHom (M := ((A.prod B).baseChange f).toOver)
      (N := ((A.baseChange f).prod (B.baseChange f)).toOver)
      (prodComparisonIso (Over.pullback f) A.toOver B.toOver).hom := by
  rw [prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison]
  -- The group laws of `(A.prod B).baseChange f` and of `(A.baseChange f).prod (B.baseChange f)`
  -- are by definition Mathlib's group laws on `(Over.pullback f).obj (A.toOver ⊗ B.toOver)` and
  -- on `(Over.pullback f).obj A.toOver ⊗ (Over.pullback f).obj B.toOver`.
  exact inferInstanceAs (IsMonHom (CartesianMonoidalCategory.lift
    ((Over.pullback f).map (CartesianMonoidalCategory.fst A.toOver B.toOver))
    ((Over.pullback f).map (CartesianMonoidalCategory.snd A.toOver B.toOver))))

/-- The comparison $`(A \times_S B)_T \longrightarrow A_T \times_T B_T` built from the pulled-back
projections is an isomorphism of abelian schemes over {lean}`T`. -/
def baseChangeProdIso (f : T ⟶ S) (A B : AbelianScheme S) :
    (A.prod B).baseChange f ≅ (A.baseChange f).prod (B.baseChange f) :=
  @isoMk _ _ _ (prodComparisonIso (Over.pullback f) A.toOver B.toOver)
    (isMonHom_prodComparison f A B)

@[simp]
lemma toOverHom_baseChangeProdIso_hom (f : T ⟶ S) (A B : AbelianScheme S) :
    toOverHom (baseChangeProdIso f A B).hom =
      CartesianMonoidalCategory.prodComparison (Over.pullback f) A.toOver B.toOver :=
  (@toOverHom_isoMk_hom _ _ _ _ (isMonHom_prodComparison f A B)).trans
    (prodComparisonIso_hom _ _ _)

/-- The first component of the base-change comparison is the base change of the first
projection. -/
@[reassoc (attr := simp)]
lemma baseChangeProdIso_hom_fst (f : T ⟶ S) (A B : AbelianScheme S) :
    (baseChangeProdIso f A B).hom ≫ prod.fst _ _ = (baseChangeFunctor f).map (prod.fst A B) :=
  toOverHom_injective (by
    refine Eq.trans ?_ (toOverHom_baseChangeFunctor_map f _).symm
    simp only [toOverHom_comp, toOverHom_baseChangeProdIso_hom, prod.toOverHom_fst]
    exact CartesianMonoidalCategory.prodComparison_fst (Over.pullback f) A.toOver B.toOver)

/-- The second component of the base-change comparison is the base change of the second
projection. -/
@[reassoc (attr := simp)]
lemma baseChangeProdIso_hom_snd (f : T ⟶ S) (A B : AbelianScheme S) :
    (baseChangeProdIso f A B).hom ≫ prod.snd _ _ = (baseChangeFunctor f).map (prod.snd A B) :=
  toOverHom_injective (by
    refine Eq.trans ?_ (toOverHom_baseChangeFunctor_map f _).symm
    simp only [toOverHom_comp, toOverHom_baseChangeProdIso_hom, prod.toOverHom_snd]
    exact CartesianMonoidalCategory.prodComparison_snd (Over.pullback f) A.toOver B.toOver)

/-! ### Relative dimension -/

/-- *Relative dimensions add*: the relative dimension of $`A \times_S B` at {lean}`s` is the sum of
the relative dimensions of {lean}`A` and {lean}`B` at {lean}`s`. -/
@[simp]
theorem relativeDimension_prod (A B : AbelianScheme S) (s : S) :
    (A.prod B).relativeDimension s = A.relativeDimension s + B.relativeDimension s := by
  -- Pass to the fibre over `s`, a base with one point, where the relative dimensions of the two
  -- factors are constant.
  let f := S.fromSpecResidueField s
  let p : Spec (S.residueField s) := IsLocalRing.closedPoint _
  have hp : f p = s := S.fromSpecResidueField_apply s p
  have := A.smoothOfRelativeDimension_baseChange_fromSpecResidueField s
  have := B.smoothOfRelativeDimension_baseChange_fromSpecResidueField s
  have key := ((smoothOfRelativeDimension_iff _ _).mp
    (smoothOfRelativeDimension_prod (A.baseChange f) (B.baseChange f) (A.relativeDimension s)
      (B.relativeDimension s))) p
  rwa [← relativeDimension_eq_of_iso (toOverFunctor.mapIso (baseChangeProdIso f A B)),
    relativeDimension_baseChange, hp] at key

/-! ### Products with the identity abelian scheme -/

/-- The product of {lean}`A` with the identity abelian scheme is canonically {lean}`A`, through the
first projection, since the identity abelian scheme is terminal ({name}`identityIsTerminal`). -/
def prodIdentityIso (A : AbelianScheme S) : A.prod (identity S) ≅ A :=
  BinaryFan.rightUnitor identityIsTerminal (prod.isLimit A (identity S))

/-- The isomorphism $`A \times_S S \cong A` is the first projection. -/
@[simp]
lemma prodIdentityIso_hom (A : AbelianScheme S) :
    (prodIdentityIso A).hom = prod.fst A (identity S) :=
  (rfl)

/-- On underlying schemes over {lean}`S`, the isomorphism $`A \times_S S \cong A` is the right
unitor of {lean}`Over S`, whose unit is {lean}`(identity S).toOver` ({name}`identity_toOver`). -/
lemma toOverHom_prodIdentityIso_hom (A : AbelianScheme S) :
    toOverHom (prodIdentityIso A).hom = (ρ_ A.toOver).hom := by
  rw [rightUnitor_hom]
  exact prod.toOverHom_fst A (identity S)

/-- The inverse of $`A \times_S S \cong A` is the section of the first projection. -/
@[reassoc (attr := simp)]
lemma prodIdentityIso_inv_fst (A : AbelianScheme S) :
    (prodIdentityIso A).inv ≫ prod.fst A (identity S) = 𝟙 A := by
  rw [← prodIdentityIso_hom, Iso.inv_hom_id]

/-- The product of the identity abelian scheme with {lean}`A` is canonically {lean}`A`, through the
second projection, since the identity abelian scheme is terminal ({name}`identityIsTerminal`). -/
def identityProdIso (A : AbelianScheme S) : (identity S).prod A ≅ A :=
  BinaryFan.leftUnitor identityIsTerminal (prod.isLimit (identity S) A)

/-- The isomorphism $`S \times_S A \cong A` is the second projection. -/
@[simp]
lemma identityProdIso_hom (A : AbelianScheme S) :
    (identityProdIso A).hom = prod.snd (identity S) A :=
  (rfl)

/-- On underlying schemes over {lean}`S`, the isomorphism $`S \times_S A \cong A` is the left unitor
of {lean}`Over S`, whose unit is {lean}`(identity S).toOver` ({name}`identity_toOver`). -/
lemma toOverHom_identityProdIso_hom (A : AbelianScheme S) :
    toOverHom (identityProdIso A).hom = (λ_ A.toOver).hom := by
  rw [leftUnitor_hom]
  exact prod.toOverHom_snd (identity S) A

/-- The inverse of $`S \times_S A \cong A` is the section of the second projection. -/
@[reassoc (attr := simp)]
lemma identityProdIso_inv_snd (A : AbelianScheme S) :
    (identityProdIso A).inv ≫ prod.snd (identity S) A = 𝟙 A := by
  rw [← identityProdIso_hom, Iso.inv_hom_id]

end

end AbelianScheme

end AlgebraicGeometry

end TauCeti
