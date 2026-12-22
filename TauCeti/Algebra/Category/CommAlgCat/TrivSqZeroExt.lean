/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.Algebra.DualNumber.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Trivial square-zero extensions in {name}`CommAlgCat`

For a commutative $`R`-algebra $`A` and an $`A`-module $`M` (with the compatible right action and
$`R`-module structure that make {forward_lean}`TrivSqZeroExt A M` a commutative $`R`-algebra), this
file packages the trivial square-zero extension $`A \oplus M` as an object of {name}`CommAlgCat`
over $`R`, together with the projection $`A \oplus M \to A`, the inclusion $`A \to A \oplus M` and
the morphism $`A \oplus M \to A \oplus N` induced by an $`A`-linear map $`M \to N`. For $`M = A` the
object is the dual numbers {forward_lean}`DualNumber A`.

## Main declarations

* {forward}`CommAlgCat.sqZeroExt` of $`A` and $`M`: the object $`A \oplus M`.
* {forward}`CommAlgCat.sqZeroExtFst`, {forward}`CommAlgCat.sqZeroExtInl`: the projection and the
  inclusion.
* {forward}`CommAlgCat.sqZeroExtMap`: functoriality in $`M`, with
  {forward (full := CommAlgCat.sqZeroExtMap_id)}`sqZeroExtMap_id` and
  {forward (full := CommAlgCat.sqZeroExtMap_comp)}`sqZeroExtMap_comp`.
* {forward}`CommAlgCat.sqZeroExtMapₛₗ`: functoriality in the pair $`(A, M)`, for an algebra map
  $`\varphi : A \longrightarrow A'` and a $`\varphi`-semilinear map from $`M` to $`M'`, semilinear
  with respect to the ring homomorphism ({name}`AlgHom.toRingHom`) underlying $`\varphi` (via
  {name}`AlgHom.trivSqZeroExtMapAlgHom`).
* {forward}`CommAlgCat.dualNumberBaseChange`, {forward}`CommAlgCat.dualNumber₂BaseChange`: the
  induced morphisms $`A[\varepsilon] \longrightarrow A'[\varepsilon]` and
  $`A[\varepsilon_1, \varepsilon_2] \longrightarrow A'[\varepsilon_1, \varepsilon_2]`, with their
  commutation with the projections, the fold map and multiplication of $`\varepsilon` by a scalar.
* {forward}`CommAlgCat.dualNumberFunctor`, {forward}`CommAlgCat.dualNumberFunctorFst`: the
  dual-number functor $`A \mapsto A[\varepsilon]` and its natural projection to the identity.
-/

public section

open CategoryTheory TrivSqZeroExt

namespace CommAlgCat

universe u

variable {R : Type u} [CommRing R]

variable (A : CommAlgCat.{u} R) (M N P : Type u)
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup P] [Module A P] [Module Aᵐᵒᵖ P] [IsCentralScalar A P] [Module R P]
  [IsScalarTower R A P] [IsScalarTower R Aᵐᵒᵖ P]

/-- The trivial square-zero extension $`A \oplus M` as an object of {lean}`CommAlgCat R`. -/
abbrev sqZeroExt : CommAlgCat.{u} R :=
  CommAlgCat.of R (TrivSqZeroExt A M)

/-- The projection $`A \oplus M \to A`, as a morphism of {lean}`CommAlgCat R`. -/
abbrev sqZeroExtFst : sqZeroExt A M ⟶ A :=
  CommAlgCat.ofHom (fstHom R A M)

/-- The inclusion $`A \to A \oplus M`, as a morphism of {lean}`CommAlgCat R`. -/
abbrev sqZeroExtInl : A ⟶ sqZeroExt A M :=
  CommAlgCat.ofHom (inlAlgHom R A M)

variable {A M N P}

/-- The morphism $`A \oplus M \to A \oplus N` induced by an {lean}`A`-linear map $`M \to N`. -/
abbrev sqZeroExtMap (f : M →ₗ[A] N) : sqZeroExt A M ⟶ sqZeroExt A N :=
  CommAlgCat.ofHom ((TrivSqZeroExt.map f).restrictScalars R)

/-- The identity of {lean}`M` induces the identity of $`A \oplus M`. -/
@[simp]
lemma sqZeroExtMap_id : sqZeroExtMap (LinearMap.id : M →ₗ[A] M) = 𝟙 _ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- {name}`sqZeroExtMap` is compatible with composition of linear maps. -/
@[simp]
lemma sqZeroExtMap_comp (f : M →ₗ[A] N) (g : N →ₗ[A] P) :
    sqZeroExtMap f ≫ sqZeroExtMap g = sqZeroExtMap (g ∘ₗ f) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- The morphism induced by a linear map lies over {lean}`A`. -/
@[simp]
lemma sqZeroExtMap_fst (f : M →ₗ[A] N) :
    sqZeroExtMap f ≫ sqZeroExtFst A N = sqZeroExtFst A M := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp

/-- The morphism induced by a linear map fixes the copy of {lean}`A`. -/
@[simp]
lemma sqZeroExtInl_map (f : M →ₗ[A] N) :
    sqZeroExtInl A M ≫ sqZeroExtMap f = sqZeroExtInl A N := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- The inclusion $`A \to A \oplus M` is a section of the projection. -/
@[simp]
lemma sqZeroExtInl_fst : sqZeroExtInl A M ≫ sqZeroExtFst A M = 𝟙 A := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ ?_)
  simp

/-- The zero map $`M \to N` induces $`A \oplus M \to A \to A \oplus N`. -/
lemma sqZeroExtMap_zero :
    sqZeroExtMap (0 : M →ₗ[A] N) = sqZeroExtFst A M ≫ sqZeroExtInl A N := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z ↦ TrivSqZeroExt.ext ?_ ?_) <;> simp


section MapSemilinear

variable {A A' A'' : CommAlgCat.{u} R} {M M' M'' N N' : Type u}
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module R M]
  [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [Module R N]
  [IsScalarTower R A N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup M'] [Module A' M'] [Module A'ᵐᵒᵖ M'] [IsCentralScalar A' M'] [Module R M']
  [IsScalarTower R A' M'] [IsScalarTower R A'ᵐᵒᵖ M']
  [AddCommGroup N'] [Module A' N'] [Module A'ᵐᵒᵖ N'] [IsCentralScalar A' N'] [Module R N']
  [IsScalarTower R A' N'] [IsScalarTower R A'ᵐᵒᵖ N']
  [AddCommGroup M''] [Module A'' M''] [Module A''ᵐᵒᵖ M''] [IsCentralScalar A'' M'']
  [Module R M''] [IsScalarTower R A'' M''] [IsScalarTower R A''ᵐᵒᵖ M'']

/-- The morphism $`A \oplus M \to A' \oplus M'`, $`(a, m) \mapsto (\varphi a, g m)`, induced by an
algebra map $`\varphi : A \longrightarrow A'` and a {lean}`φ`-semilinear map
{lean}`g : M →ₛₗ[φ.hom.toRingHom] M'`. -/
noncomputable def sqZeroExtMapₛₗ (φ : A ⟶ A') (g : M →ₛₗ[φ.hom.toRingHom] M') :
    sqZeroExt A M ⟶ sqZeroExt A' M' :=
  CommAlgCat.ofHom (φ.hom.trivSqZeroExtMapAlgHom g)

/-- The value of {name}`sqZeroExtMapₛₗ` on an element: $`(a, m) \mapsto (\varphi a, g m)`. -/
@[simp]
lemma sqZeroExtMapₛₗ_apply (φ : A ⟶ A') (g : M →ₛₗ[φ.hom.toRingHom] M') (z : sqZeroExt A M) :
    (sqZeroExtMapₛₗ φ g).hom z = inl (φ.hom (fst z)) + inr (g (snd z)) :=
  AlgHom.trivSqZeroExtMapAlgHom_apply φ.hom g z

/-- {lean}`sqZeroExtMapₛₗ φ g` lies over {lean}`φ`. -/
@[simp]
lemma sqZeroExtMapₛₗ_fst (φ : A ⟶ A') (g : M →ₛₗ[φ.hom.toRingHom] M') :
    sqZeroExtMapₛₗ φ g ≫ sqZeroExtFst A' M' = sqZeroExtFst A M ≫ φ :=
  CommAlgCat.hom_ext (AlgHom.fstHom_comp_trivSqZeroExtMapAlgHom φ.hom g)

/-- {lean}`sqZeroExtMapₛₗ φ g` restricts to {lean}`φ` on the copies of {lean}`A` and {lean}`A'`. -/
@[simp]
lemma sqZeroExtInl_mapₛₗ (φ : A ⟶ A') (g : M →ₛₗ[φ.hom.toRingHom] M') :
    sqZeroExtInl A M ≫ sqZeroExtMapₛₗ φ g = φ ≫ sqZeroExtInl A' M' :=
  CommAlgCat.hom_ext (AlgHom.trivSqZeroExtMapAlgHom_comp_inlAlgHom φ.hom g)

/-- {name}`sqZeroExtMapₛₗ` commutes with the morphisms induced by compatible linear maps. -/
lemma sqZeroExtMap_comp_mapₛₗ (φ : A ⟶ A') {f : M →ₗ[A] N} {f' : M' →ₗ[A'] N'}
    (g : M →ₛₗ[φ.hom.toRingHom] M') (g' : N →ₛₗ[φ.hom.toRingHom] N')
    (h : ∀ m, g' (f m) = f' (g m)) :
    sqZeroExtMap f ≫ sqZeroExtMapₛₗ φ g' =
      sqZeroExtMapₛₗ φ g ≫ sqZeroExtMap f' :=
  CommAlgCat.hom_ext <| AlgHom.ext fun z ↦ by
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, sqZeroExtMap, CommAlgCat.hom_ofHom]
    -- `sqZeroExtMapₛₗ_apply` is applied via `rw` because `(map f) z` has type `TrivSqZeroExt A N`
    -- rather than `sqZeroExt A N`.
    rw [sqZeroExtMapₛₗ_apply, sqZeroExtMapₛₗ_apply]
    ext
    · simp
    · simpa using h _

/-- {name}`sqZeroExtMapₛₗ` along the identities is the identity. -/
-- Uses the intended definitional equalities `(𝟙 A).hom = AlgHom.id R A` and `CommAlgCat.hom_ofHom`.
@[simp]
lemma sqZeroExtMapₛₗ_id :
    sqZeroExtMapₛₗ (𝟙 A) (LinearMap.id : M →ₗ[A] M) = 𝟙 _ :=
  CommAlgCat.hom_ext AlgHom.trivSqZeroExtMapAlgHom_id

/-- {name}`sqZeroExtMapₛₗ` is compatible with composition. -/
-- Uses the intended definitional equalities `(φ ≫ ψ).hom = ψ.hom.comp φ.hom` and
-- `CommAlgCat.hom_ofHom`.
@[simp]
lemma sqZeroExtMapₛₗ_comp (φ : A ⟶ A') (ψ : A' ⟶ A'') (g : M →ₛₗ[φ.hom.toRingHom] M')
    (g' : M' →ₛₗ[ψ.hom.toRingHom] M'') :
    sqZeroExtMapₛₗ φ g ≫ sqZeroExtMapₛₗ ψ g' = sqZeroExtMapₛₗ (φ ≫ ψ) (g'.comp g) :=
  CommAlgCat.hom_ext (AlgHom.trivSqZeroExtMapAlgHom_comp φ.hom ψ.hom g' g).symm

end MapSemilinear

section DualNumber

variable {A A' A'' : CommAlgCat.{u} R}

/-- The morphism $`A[\varepsilon] \longrightarrow A'[\varepsilon]`,
$`a + b\varepsilon \mapsto \varphi(a) + \varphi(b)\varepsilon`, induced by
$`\varphi : A \longrightarrow A'`: Tau Ceti's {name}`AlgHom.dualNumberMap` as a morphism of
{lean}`CommAlgCat R`. -/
noncomputable abbrev dualNumberBaseChange (φ : A ⟶ A') : sqZeroExt A A ⟶ sqZeroExt A' A' :=
  CommAlgCat.ofHom φ.hom.dualNumberMap

/-- {lean}`dualNumberBaseChange φ` is {name}`sqZeroExtMapₛₗ` along {lean}`φ` on both components. -/
lemma dualNumberBaseChange_eq_sqZeroExtMapₛₗ (φ : A ⟶ A') :
    dualNumberBaseChange φ = sqZeroExtMapₛₗ φ φ.hom.toRingHom.toSemilinearMap :=
  CommAlgCat.hom_ext (AlgHom.dualNumberMap_eq_trivSqZeroExtMapAlgHom φ.hom)

/-- The diagonal {lean}`φ`-semilinear map {lean}`A × A →ₛₗ[φ.hom.toRingHom] A' × A'` acting as
{lean}`φ` on both coordinates. -/
def dualNumber₂BaseChangeLinearMap (φ : A ⟶ A') :
    A × A →ₛₗ[φ.hom.toRingHom] A' × A' where
  toFun := Prod.map φ.hom φ.hom
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- {lean}`dualNumber₂BaseChangeLinearMap φ` applies {lean}`φ.hom` to each coordinate. -/
@[simp]
lemma dualNumber₂BaseChangeLinearMap_apply (φ : A ⟶ A') (m : A × A) :
    dualNumber₂BaseChangeLinearMap φ m = (φ.hom m.1, φ.hom m.2) :=
  (rfl)

/-- The morphism $`A[\varepsilon_1, \varepsilon_2] \longrightarrow A'[\varepsilon_1, \varepsilon_2]`
induced by $`\varphi : A \longrightarrow A'`. -/
noncomputable abbrev dualNumber₂BaseChange (φ : A ⟶ A') :
    sqZeroExt A (A × A) ⟶ sqZeroExt A' (A' × A') :=
  sqZeroExtMapₛₗ φ (dualNumber₂BaseChangeLinearMap φ)

/-- Base change of dual numbers along the identity is the identity. -/
@[simp]
lemma dualNumberBaseChange_id : dualNumberBaseChange (𝟙 A) = 𝟙 _ :=
  CommAlgCat.hom_ext AlgHom.dualNumberMap_id

/-- Base change of dual numbers is compatible with composition. -/
@[simp]
lemma dualNumberBaseChange_comp (φ : A ⟶ A') (ψ : A' ⟶ A'') :
    dualNumberBaseChange φ ≫ dualNumberBaseChange ψ = dualNumberBaseChange (φ ≫ ψ) :=
  CommAlgCat.hom_ext (AlgHom.dualNumberMap_comp φ.hom ψ.hom).symm

/-- Base change of dual numbers lies over {lean}`φ`. -/
@[simp]
lemma dualNumberBaseChange_fst (φ : A ⟶ A') :
    dualNumberBaseChange φ ≫ sqZeroExtFst A' A' = sqZeroExtFst A A ≫ φ := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ, sqZeroExtMapₛₗ_fst]

/-- Base change of dual numbers restricts to {lean}`φ` on the copies of {lean}`A` and {lean}`A'`. -/
@[simp]
lemma sqZeroExtInl_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtInl A A ≫ dualNumberBaseChange φ = φ ≫ sqZeroExtInl A' A' := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ, sqZeroExtInl_mapₛₗ]

/-- Base change of dual numbers commutes with multiplication of $`\varepsilon` by a scalar. -/
lemma sqZeroExtMap_smul_dualNumberBaseChange (φ : A ⟶ A') (c : A) :
    sqZeroExtMap (c • LinearMap.id : A →ₗ[A] A) ≫ dualNumberBaseChange φ =
      dualNumberBaseChange φ ≫ sqZeroExtMap (φ c • LinearMap.id : A' →ₗ[A'] A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ fun _ ↦ by
    -- `simp` does not reduce `RingHom.toSemilinearMap` or `dualNumber₂BaseChangeLinearMap`
    -- inside `LinearMap.comp`/coercions without explicit rewrites first.
    rw [RingHom.coe_toSemilinearMap]; simp

/-- Base change commutes with the first projection
$`A[\varepsilon_1, \varepsilon_2] \to A[\varepsilon]`. -/
lemma sqZeroExtMap_linearMapFst_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.fst A A A) ≫ dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫ sqZeroExtMap (LinearMap.fst A' A' A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ fun _ ↦ by
    rw [RingHom.coe_toSemilinearMap, dualNumber₂BaseChangeLinearMap_apply]; simp

/-- Base change commutes with the second projection
$`A[\varepsilon_1, \varepsilon_2] \to A[\varepsilon]`. -/
lemma sqZeroExtMap_linearMapSnd_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.snd A A A) ≫ dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫ sqZeroExtMap (LinearMap.snd A' A' A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ fun _ ↦ by
    rw [RingHom.coe_toSemilinearMap, dualNumber₂BaseChangeLinearMap_apply]; simp

/-- Base change commutes with the fold map $`A[\varepsilon_1, \varepsilon_2] \to A[\varepsilon]`,
$`\varepsilon_i \mapsto \varepsilon`. -/
lemma sqZeroExtMap_fold_dualNumberBaseChange (φ : A ⟶ A') :
    sqZeroExtMap (LinearMap.coprod LinearMap.id LinearMap.id : A × A →ₗ[A] A) ≫
        dualNumberBaseChange φ =
      dualNumber₂BaseChange φ ≫
        sqZeroExtMap (LinearMap.coprod LinearMap.id LinearMap.id : A' × A' →ₗ[A'] A') := by
  rw [dualNumberBaseChange_eq_sqZeroExtMapₛₗ]
  exact sqZeroExtMap_comp_mapₛₗ φ _ _ fun _ ↦ by
    rw [RingHom.coe_toSemilinearMap, dualNumber₂BaseChangeLinearMap_apply]; simp

variable (R) in
/-- The dual-number functor $`A \mapsto A[\varepsilon]` on commutative {lean}`R`-algebras. Exposed
so that its values are definitionally {lean}`fun A : CommAlgCat R => sqZeroExt A A` on objects and
{lean}`fun {A A' : CommAlgCat R} (φ : A ⟶ A') => dualNumberBaseChange φ` on morphisms. -/
@[expose, simps]
noncomputable def dualNumberFunctor : CommAlgCat.{u} R ⥤ CommAlgCat.{u} R where
  obj A := sqZeroExt A A
  map φ := dualNumberBaseChange φ
  map_id _ := dualNumberBaseChange_id
  map_comp φ ψ := (dualNumberBaseChange_comp φ ψ).symm

variable (R) in
/-- The projections $`\pi_A : A[\varepsilon] \to A`, natural in $`A`. -/
@[expose, simps]
noncomputable def dualNumberFunctorFst : dualNumberFunctor R ⟶ 𝟭 (CommAlgCat.{u} R) where
  app A := sqZeroExtFst A A
  naturality _ _ φ := dualNumberBaseChange_fst φ

end DualNumber

end CommAlgCat
