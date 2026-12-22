/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# Extension of scalars along a ring homomorphism of noncommutative rings, as a functor

For a ring homomorphism $`f` from $`R` to $`S` of possibly noncommutative rings, the balanced
extension of scalars $`P \mapsto S \otimes_R P` of {name}`TauCeti.BalancedExtension` is an additive
functor {name}`ModuleCat` $`R` ⥤ {name}`ModuleCat` $`S`, left adjoint to Mathlib's restriction of
scalars {name}`ModuleCat.restrictScalars` along $`f`. When $`R` and $`S` are commutative it is
therefore isomorphic to Mathlib's {name}`ModuleCat.extendScalars` along $`f`, by
$`s \otimes p \mapsto s \otimes_{\mathrm{t}} p`.

## Main definitions

* {forward}`TauCeti.BalancedExtension.functor` $`f`: the functor {name}`ModuleCat` $`R` ⥤
  {name}`ModuleCat` $`S`.
* {forward}`TauCeti.BalancedExtension.adjunction` $`f`: extension of scalars is left adjoint to
  restriction of scalars.
* {forward}`TauCeti.BalancedExtension.functorComp` $`f` $`g`: extension along $`g \circ f` is
  extension along $`f` followed by extension along $`g`.
* {forward}`TauCeti.BalancedExtension.functorCongr` $`h`: extension along equal ring homomorphisms.
* {forward}`TauCeti.BalancedExtension.extendScalarsIso` $`f`: for commutative rings, the
  identification with {name}`ModuleCat.extendScalars` along $`f`.
* {forward}`TauCeti.BalancedExtension.restrictScalarsTensorIso` $`f` $`Q` $`P`: for commutative
  rings, the projection formula $`Q \otimes_S (S \otimes_R P) \cong Q \otimes_R P` of $`R`-modules,
  with the scalars of the left side restricted along $`f`.

## Main results

* {forward}`TauCeti.BalancedExtension.functor_map_surjective`: along a surjective ring homomorphism,
  every $`S`-linear map $`S \otimes_R P \to S \otimes_R N` with $`P` projective is the extension of
  an $`R`-linear map $`P \to N`.

## References

* C. A. Weibel, _The K-book_, Chapter I, §2, pp. 7–8.
-/

public section

namespace TauCeti.BalancedExtension

open CategoryTheory

universe u u₁ u₂ v

section Ring

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)

/-- Extension of scalars $`P \mapsto S \otimes_R P` along a ring homomorphism {lean}`f : R →+* S`,
as a functor {lean}`ModuleCat R ⥤ ModuleCat S`. -/
-- Exposed so that elements of `(functor f).obj P` can be written as tensors in `S ⊗_R P`.
@[expose]
noncomputable def functor : ModuleCat.{v} R ⥤ ModuleCat.{max v u₂} S where
  obj P := ModuleCat.of S (BalancedExtension f P)
  map g := ModuleCat.ofHom (map f g.hom)
  map_id _ := ModuleCat.hom_ext map_id
  map_comp g g' := ModuleCat.hom_ext (map_comp g.hom g'.hom)

@[simp]
theorem functor_obj (P : ModuleCat.{v} R) :
    (functor f).obj P = ModuleCat.of S (BalancedExtension f P) := (rfl)

@[simp]
theorem functor_map_hom {P P' : ModuleCat.{v} R} (g : P ⟶ P') :
    ((functor f).map g).hom = map f g.hom := (rfl)

instance : (functor.{u₁, u₂, v} f).Additive where
  map_add {_ _ g g'} := ModuleCat.hom_ext (map_add g.hom g'.hom)

/-- Morphisms out of an extension of scalars are morphisms into a restriction of scalars: the
categorical form of {name}`TauCeti.BalancedExtension.liftEquiv`. -/
private noncomputable def adjunctionHomEquiv (M : ModuleCat.{max v u₂} R)
    (N : ModuleCat.{max v u₂} S) :
    (ModuleCat.of S (BalancedExtension f M) ⟶ N) ≃ (M ⟶ (ModuleCat.restrictScalars f).obj N) where
  toFun φ := ModuleCat.semilinearMapAddEquiv f M N (φ.hom.comp (includeRight f M))
  invFun ψ := ModuleCat.ofHom (lift ((ModuleCat.semilinearMapAddEquiv f M N).symm ψ))
  left_inv φ := ModuleCat.hom_ext (hom_ext fun p ↦ by
    simp [-ModuleCat.semilinearMapAddEquiv_apply])
  right_inv ψ := by
    ext p
    simp [-ModuleCat.semilinearMapAddEquiv_apply]

private theorem adjunctionHomEquiv_apply {M : ModuleCat.{max v u₂} R}
    {N : ModuleCat.{max v u₂} S} (φ : ModuleCat.of S (BalancedExtension f M) ⟶ N) (m : M) :
    adjunctionHomEquiv f M N φ m = φ (tmul f 1 m) :=
  congrArg φ.hom (includeRight_apply m)

private theorem adjunctionHomEquiv_symm_apply {M : ModuleCat.{max v u₂} R}
    {N : ModuleCat.{max v u₂} S} (ψ : M ⟶ (ModuleCat.restrictScalars f).obj N) (s : S) (m : M) :
    (adjunctionHomEquiv f M N).symm ψ (tmul f s m) = s • ψ m :=
  lift_tmul _ s m

/-- *The universal property of extension of scalars*, as an adjunction: extension of scalars
along {lean}`f` is left adjoint to restriction of scalars along {lean}`f`. -/
noncomputable def adjunction :
    functor.{u₁, u₂, max v u₂} f ⊣ ModuleCat.restrictScalars.{max v u₂} f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := adjunctionHomEquiv f
      homEquiv_naturality_left_symm g h := ModuleCat.hom_ext (hom_ext fun p ↦
        (adjunctionHomEquiv_symm_apply f (g ≫ h) 1 p).trans
          ((adjunctionHomEquiv_symm_apply f h 1 (g p)).symm.trans
            (congrArg _ (map_tmul g.hom 1 p).symm)))
      homEquiv_naturality_right g h := by
        ext p
        exact (adjunctionHomEquiv_apply f (g ≫ h) p).trans
          (congrArg h (adjunctionHomEquiv_apply f g p).symm) }

@[simp]
theorem adjunction_homEquiv_apply {M : ModuleCat.{max v u₂} R} {N : ModuleCat.{max v u₂} S}
    (φ : (functor f).obj M ⟶ N) (m : M) :
    (adjunction f).homEquiv M N φ m = φ (tmul f 1 m) :=
  adjunctionHomEquiv_apply f φ m

/-- The unit of the adjunction is $`m \mapsto 1 \otimes m`. Not {attr}`@[simp]`: its left-hand side
mentions the composite functor, which {tactic}`simp` unfolds. -/
theorem adjunction_unit_app_apply (M : ModuleCat.{max v u₂} R) (m : M) :
    (adjunction f).unit.app M m = tmul f 1 m :=
  adjunctionHomEquiv_apply f (𝟙 _) m

/-- The counit of the adjunction is $`s \otimes n \mapsto s \cdot n`. Not {attr}`@[simp]`: its
left-hand side mentions the composite functor, which {tactic}`simp` unfolds. The carrier of
$`\operatorname{restrictScalars}(f, N)` is {lean}`N` itself, but only {lean}`R` acts on it, so
{lean}`n` is read back in {lean}`N` to apply the {lean}`S`-action. -/
theorem adjunction_counit_app_tmul (N : ModuleCat.{max v u₂} S) (s : S)
    (n : (ModuleCat.restrictScalars f).obj N) :
    (adjunction f).counit.app N (tmul f s n) = s • (show N from n) :=
  adjunctionHomEquiv_symm_apply f (𝟙 _) s n

@[simp]
theorem adjunction_homEquiv_symm_apply_tmul {M : ModuleCat.{max v u₂} R}
    {N : ModuleCat.{max v u₂} S} (ψ : M ⟶ (ModuleCat.restrictScalars f).obj N) (s : S) (m : M) :
    ((adjunction f).homEquiv M N).symm ψ (tmul f s m) = s • ψ m := by
  rw [Adjunction.homEquiv_counit]
  exact (congrArg ((adjunction f).counit.app N) (map_tmul (f := f) ψ.hom s m)).trans
    (adjunction_counit_app_tmul f N s (ψ m))

/-- *Extension of scalars along a surjection is full on projective sources.* If {lean}`f` is
surjective and {lean}`P` is projective, every {lean}`S`-linear map
$`S \otimes_R P \to S \otimes_R N` is $`S \otimes_R g` for an {lean}`R`-linear map $`g : P \to N`.
Without surjectivity this fails: along $`\mathbb{Z} \to \mathbb{Q}`, multiplication by $`1/2` on
$`\mathbb{Q} \otimes_{\mathbb{Z}} \mathbb{Z} \cong \mathbb{Q}` is not
$`\mathbb{Q} \otimes_{\mathbb{Z}} g` for any $`g : \mathbb{Z} \to \mathbb{Z}`. -/
theorem functor_map_surjective (hf : Function.Surjective f) {P N : ModuleCat.{max v u₂} R}
    [Module.Projective R P] :
    Function.Surjective ((functor.{u₁, u₂, max v u₂} f).map :
      (P ⟶ N) → ((functor f).obj P ⟶ (functor f).obj N)) := by
  intro φ
  -- The adjoint `P → S ⊗_R N` of `φ` lifts along the unit `n ↦ 1 ⊗ n`, which is onto.
  obtain ⟨g, hg⟩ := Module.projective_lifting_property ((adjunction f).unit.app N).hom
    ((adjunction f).homEquiv P _ φ).hom fun x ↦
      (includeRight_surjective hf x).imp fun n hn ↦
        (adjunction_unit_app_apply f N n).trans ((includeRight_apply n).symm.trans hn)
  refine ⟨ModuleCat.ofHom g, ((adjunction f).homEquiv _ _).injective ?_⟩
  rw [Adjunction.homEquiv_unit, Adjunction.unit_naturality]
  exact ModuleCat.hom_ext hg

end Ring

section Congr

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S]

/-- Extension of scalars along equal ring homomorphisms gives isomorphic functors: the natural
isomorphism whose components are {name}`TauCeti.BalancedExtension.congrRingHom`,
$`s \otimes p \mapsto s \otimes p`. -/
noncomputable def functorCongr {f f' : R →+* S} (h : f = f') :
    functor.{u₁, u₂, v} f ≅ functor.{u₁, u₂, v} f' :=
  NatIso.ofComponents (fun P ↦ (congrRingHom (P := P) h).toModuleIso) fun φ ↦
    ModuleCat.hom_ext (congrRingHom_comp_map h (ModuleCat.Hom.hom φ))

@[simp]
theorem functorCongr_hom_app_tmul {f f' : R →+* S} (h : f = f') (P : ModuleCat.{v} R)
    (s : S) (p : P) :
    (functorCongr h).hom.app P (tmul f s p) = tmul f' s p :=
  congrRingHom_tmul h s p

@[simp]
theorem functorCongr_inv_app_tmul {f f' : R →+* S} (h : f = f') (P : ModuleCat.{v} R)
    (s : S) (p : P) :
    (functorCongr h).inv.app P (tmul f' s p) = tmul f s p :=
  (LinearEquiv.symm_apply_eq _).2 (congrRingHom_tmul h s p).symm

/-- The component of {lean}`TauCeti.BalancedExtension.functorCongr h` is
{name}`TauCeti.BalancedExtension.congrRingHom` $`h` on every element, not only on pure tensors. -/
theorem functorCongr_hom_app_apply {f f' : R →+* S} (h : f = f') (P : ModuleCat.{v} R)
    (x : BalancedExtension f P) :
    (functorCongr h).hom.app P x = congrRingHom h x :=
  (rfl)

/-- Extension of scalars along a ring homomorphism and itself: the identity. -/
@[simp]
theorem functorCongr_refl (f : R →+* S) :
    functorCongr.{u₁, u₂, v} (rfl : f = f) = Iso.refl _ :=
  Iso.ext (NatTrans.ext (funext fun P ↦ ModuleCat.hom_ext (hom_ext fun p ↦
    functorCongr_hom_app_tmul rfl P 1 p)))

end Congr

section Composition

variable {R S T : Type u₁} [Ring R] [Ring S] [Ring T]

variable (f : R →+* S) (g : S →+* T)

/-- *Extension of scalars along a composite*, as a natural isomorphism: extending along $`g \circ f`
is extending along {lean}`f` and then along {lean}`g`. Its component at $`P` is the inverse of
{name}`TauCeti.BalancedExtension.cancelBaseChange`, $`t \otimes p \mapsto t \otimes (1 \otimes p)`.
This is the form of Mathlib's {name}`ModuleCat.extendScalarsComp` for possibly noncommutative rings.
-/
noncomputable def functorComp :
    functor.{u₁, u₁, max v u₁} (g.comp f) ≅
      functor.{u₁, u₁, max v u₁} f ⋙ functor.{u₁, u₁, max v u₁} g :=
  (NatIso.ofComponents (fun P ↦ (cancelBaseChange f g (P := P)).toModuleIso) fun φ ↦
    ModuleCat.hom_ext (cancelBaseChange_comp_map f g (ModuleCat.Hom.hom φ))).symm

/-- The component of {name}`TauCeti.BalancedExtension.functorComp` sends $`t \otimes p` to
$`t \otimes (1 \otimes p)`. Not {attr}`@[simp]`: its left-hand side mentions the composite functor,
which {tactic}`simp` unfolds. -/
theorem functorComp_hom_app_tmul (P : ModuleCat.{max v u₁} R) (t : T) (p : P) :
    (functorComp f g).hom.app P (tmul (g.comp f) t p) = tmul g t (tmul f 1 p) :=
  cancelBaseChange_symm_tmul f g t p

/-- The inverse component of {name}`TauCeti.BalancedExtension.functorComp` sends
$`t \otimes (s \otimes p)` to $`(t \cdot g(s)) \otimes p`. Not {attr}`@[simp]`: its left-hand side
mentions the composite functor, which {tactic}`simp` unfolds. -/
theorem functorComp_inv_app_tmul (P : ModuleCat.{max v u₁} R) (t : T) (s : S) (p : P) :
    (functorComp f g).inv.app P (tmul g t (tmul f s p)) = tmul (g.comp f) (t * g s) p :=
  cancelBaseChange_tmul f g t s p

/-- The component of {name}`TauCeti.BalancedExtension.functorComp` is the inverse of
{name}`TauCeti.BalancedExtension.cancelBaseChange` on every element, not only on pure tensors. Not
{attr}`@[simp]`: its left-hand side mentions the composite functor, which {tactic}`simp` unfolds. -/
theorem functorComp_hom_app_apply (P : ModuleCat.{max v u₁} R)
    (x : BalancedExtension (g.comp f) P) :
    (functorComp f g).hom.app P x = (cancelBaseChange f g).symm x :=
  (rfl)

/-- The inverse component of {name}`TauCeti.BalancedExtension.functorComp` is
{name}`TauCeti.BalancedExtension.cancelBaseChange` on every element, not only on pure tensors. Not
{attr}`@[simp]`: its left-hand side mentions the composite functor, which {tactic}`simp` unfolds. -/
theorem functorComp_inv_app_apply (P : ModuleCat.{max v u₁} R)
    (x : BalancedExtension g (BalancedExtension f P)) :
    (functorComp f g).inv.app P x = cancelBaseChange f g x :=
  (rfl)

end Composition

section CommRing

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] (f : R →+* S)

open scoped ChangeOfRings

/-- For commutative rings, the balanced extension of scalars along {lean}`f` is Mathlib's extension
of scalars {lean}`ModuleCat.extendScalars f`, by $`s \otimes p \mapsto s \otimes_{\mathrm{t}} p`
({forward}`TauCeti.BalancedExtension.extendScalarsIso_hom_app_tmul`). -/
noncomputable def extendScalarsIso :
    functor.{u₁, u₂, max v u₂} f ≅ ModuleCat.extendScalars.{u₁, u₂, max v u₂} f :=
  (adjunction f).leftAdjointUniq (ModuleCat.extendRestrictScalarsAdj f)

@[simp]
theorem extendScalarsIso_hom_app_tmul (M : ModuleCat.{max v u₂} R) (s : S) (m : M) :
    (extendScalarsIso f).hom.app M (tmul f s m) = s ⊗ₜ[R,f] m := by
  -- Both adjunctions have unit `m ↦ 1 ⊗ m`, and the comparison of left adjoints respects units.
  have h : (extendScalarsIso f).hom.app M (tmul f 1 m) = (1 : S) ⊗ₜ[R,f] m := by
    have := congr($(Adjunction.unit_leftAdjointUniq_hom_app (adjunction f)
      (ModuleCat.extendRestrictScalarsAdj f) M) m)
    rw [ConcreteCategory.comp_apply, adjunction_unit_app_apply] at this
    exact this
  rw [tmul_eq_smul_one_tmul]
  refine (((extendScalarsIso f).hom.app M).hom.map_smul s (tmul f 1 m)).trans ?_
  refine (congrArg (s • ·) h).trans ?_
  exact (ModuleCat.ExtendScalars.smul_tmul (f := f) s 1 m).trans
    (congrArg (· ⊗ₜ[R,f] m) (mul_one s))

@[simp]
theorem extendScalarsIso_inv_app_tmul (M : ModuleCat.{max v u₂} R) (s : S) (m : M) :
    (extendScalarsIso f).inv.app M (s ⊗ₜ[R,f] m) = tmul f s m :=
  (congrArg _ (extendScalarsIso_hom_app_tmul f M s m).symm).trans
    (ModuleCat.inv_hom_apply ((extendScalarsIso f).app M) (tmul f s m))

end CommRing

section Monoidal

open MonoidalCategory

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- The {lean}`S`-linear equivalence $`Q \otimes_S (S \otimes_R P) \simeq Q \otimes_R P`,
$`q \otimes (s \otimes p) \mapsto s q \otimes p`, underlying
{forward}`TauCeti.BalancedExtension.restrictScalarsTensorIso`: identify $`S \otimes_R P` with
Mathlib's extension of scalars and cancel the base change. -/
private noncomputable def restrictScalarsTensorEquiv (Q : ModuleCat.{u} S) (P : ModuleCat.{u} R) :
    letI := f.toAlgebra
    letI : Module R Q := Module.compHom Q f
    haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
    TensorProduct S Q (BalancedExtension f P) ≃ₗ[S] TensorProduct R Q P :=
  letI := f.toAlgebra
  letI : Module R Q := Module.compHom Q f
  haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
  let e₁ : TensorProduct S Q (BalancedExtension f P) ≃ₗ[S]
      TensorProduct S Q (TensorProduct R S P) :=
    TensorProduct.congr (LinearEquiv.refl S Q) ((extendScalarsIso f).app P).toLinearEquiv
  e₁.trans (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S Q P)

private theorem restrictScalarsTensorEquiv_tmul (Q : ModuleCat.{u} S) (P : ModuleCat.{u} R)
    (q : Q) (s : S) (p : P) :
    letI := f.toAlgebra
    letI : Module R Q := Module.compHom Q f
    haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
    restrictScalarsTensorEquiv f Q P (q ⊗ₜ[S] tmul f s p) = (s • q) ⊗ₜ[R] p :=
  -- The instances of the statement.
  letI := f.toAlgebra
  letI : Module R Q := Module.compHom Q f
  haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
  -- The comparison with `ModuleCat.extendScalars` sends `tmul f s p` to `s ⊗ₜ p`, which
  -- `cancelBaseChange` sends to `s • q ⊗ₜ p`.
  (congrArg (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S Q P)
    ((TensorProduct.congr_tmul _ _ _ _).trans
      (congrArg (q ⊗ₜ[S] ·) (extendScalarsIso_hom_app_tmul f P s p)))).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R S S q p s)

/-- *The projection formula for modules.* For commutative rings, an {lean}`S`-module {lean}`Q` and
an {lean}`R`-module {lean}`P`, the {lean}`R`-module $`Q \otimes_S (S \otimes_R P)`, with scalars
restricted along {lean}`f`, is $`Q \otimes_R P`, by $`q \otimes (s \otimes p) \mapsto s q \otimes p`
({forward}`TauCeti.BalancedExtension.restrictScalarsTensorIso_hom_tmul`). -/
noncomputable def restrictScalarsTensorIso (Q : ModuleCat.{u} S)
    (P : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars f).obj (Q ⊗ (functor.{u, u, u} f).obj P) ≅
      (ModuleCat.restrictScalars f).obj Q ⊗ P :=
  letI := f.toAlgebra
  letI : Module R Q := Module.compHom Q f
  haveI : IsScalarTower R S Q := ⟨fun r s q ↦ mul_smul (f r) s q⟩
  -- The `S`-linear equivalence is `R`-linear for the restricted scalars, because `f r` acts on
  -- `Q ⊗_R P` as `r` does.
  let e := restrictScalarsTensorEquiv f Q P
  f.restrictScalarsIsoOfAddEquiv e.toAddEquiv fun r x ↦
    (e.map_smul (f r) x).trans (algebraMap_smul S r (e x))

@[simp]
theorem restrictScalarsTensorIso_hom_tmul (Q : ModuleCat.{u} S)
    (P : ModuleCat.{u} R) (q : Q) (s : S) (p : P) :
    (restrictScalarsTensorIso f Q P).hom
        (q ⊗ₜ[S] tmul f s p : TensorProduct S Q (BalancedExtension f P)) =
      ((s • q : Q) ⊗ₜ[R] p : TensorProduct R ((ModuleCat.restrictScalars f).obj Q) P) :=
  (RingHom.restrictScalarsIsoOfAddEquiv_hom_apply f _ _ _).trans
    (restrictScalarsTensorEquiv_tmul f Q P q s p)

@[simp]
theorem restrictScalarsTensorIso_inv_tmul (Q : ModuleCat.{u} S)
    (P : ModuleCat.{u} R) (q : Q) (p : P) :
    (restrictScalarsTensorIso f Q P).inv
        (q ⊗ₜ[R] p : TensorProduct R ((ModuleCat.restrictScalars f).obj Q) P) =
      (q ⊗ₜ[S] tmul f 1 p : TensorProduct S Q (BalancedExtension f P)) := by
  have h := restrictScalarsTensorIso_hom_tmul f Q P q 1 p
  rw [one_smul] at h
  rw [← h]
  exact ModuleCat.inv_hom_apply (restrictScalarsTensorIso f Q P) _

end Monoidal

end TauCeti.BalancedExtension
