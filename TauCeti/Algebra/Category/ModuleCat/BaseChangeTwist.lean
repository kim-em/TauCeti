/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Pseudofunctor
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of coefficient base change for twisting actions

Fix a commutative ring $`k`, a $`k`-algebra $`\Lambda` and a morphism $`f : R \longrightarrow S` of
commutative $`k`-algebras, and let a monoid $`H` act by ring automorphisms on
$`R \otimes_{k} \Lambda` and on $`S \otimes_{k} \Lambda`, through $`a_R` and $`a_S`. Twisting a
module by $`h : H` restricts its scalars along the inverse automorphism
({name}`MonoidHom.restrictScalarsMonoidalLeftAction`). Assume that

* $`\operatorname{aR}(h)` fixes the coefficients $`R` and $`\operatorname{aS}(h)` fixes the
  coefficients $`S`, and
* $`f \otimes id : R \otimes_{k} \Lambda \to S \otimes_{k} \Lambda` intertwines the actions:
  $`(f \otimes id)(\operatorname{aR}(h, x)) = \operatorname{aS}(h, (f \otimes id)(x))`.

Then base change along $`f` ({name}`CommAlgCat.moduleCatBaseChange` applied to $`\Lambda` and
$`f`), $`M \mapsto S \otimes_{R} M`, commutes with twisting. The first assumption makes the twist
$`T_h M` the same $`R`-module as $`M`, so that
$`S \otimes_{R} T_h M` and $`T_h (S \otimes_{R} M)` have the same underlying group
$`S \otimes_{R} M`; the second makes the identity of $`S \otimes_{R} M` linear over
$`S \otimes_{k} \Lambda` between them.

* {forward}`CommAlgCat.moduleCatBaseChangeLeftLinear`: base change along $`f` is left-linear
  (equivariant) for the twisting actions of $`H`, in the sense of Mathlib's
  {name (full := CategoryTheory.Functor.LeftLinear)}`Functor.LeftLinear`. Its lineators are the
  identity on tensors ({forward}`CommAlgCat.moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem` and
  {forward}`CommAlgCat.moduleCatBaseChangeLeftLinear_δₗ_hom_tmul`), and the axioms of a left-linear
  functor are the unit and product diagrams of the commuting isomorphisms
  $`T_h \ggg B_f \cong B_f \ggg T_h`, packaged by
  {name (scope := "TauCeti.CategoryTheory.Monoidal.Action.StrongTrans")}`CategoryTheory.Functor.commActionLeftIso`
  in {module -checked}`TauCeti.CategoryTheory.Monoidal.Action.StrongTrans`. Morphisms out of the
  twist of a base change are determined on tensors
  ({forward}`CommAlgCat.twist_moduleCatBaseChange_hom_ext`).
* {forward}`CommAlgCat.isLeftLinear_moduleCatBaseChangeId_hom` and
  {forward}`CommAlgCat.isLeftLinear_moduleCatBaseChangeComp_hom`: the unit comparison
  $`R \otimes_{R} M \cong M` and the composition comparison
  $`T \otimes_{R} M \cong T \otimes_{S} (S \otimes_{R} M)` of the base-change pseudofunctor
  {name}`CommAlgCat.moduleCatBaseChangePseudofunctor` are equivariant. So the commuting isomorphisms
  are compatible with the coherence of base change, not only with each base change separately. The
  intertwining hypotheses along $`\mathbb{1}_R` and along composites hold by
  {forward}`CommAlgCat.semiconj_tensorProductMap_id` and
  {forward}`CommAlgCat.semiconj_tensorProductMap_comp`.

The symmetry group may itself depend on the coefficients, as for the loop groups $`G(R((t)))`,
which map to $`G(S((t)))` along $`f`. One then applies these results with $`a_S` precomposed with
that monoid homomorphism, so that $`h` acts on base changes through its image.

## Implementation notes

A twisted module has the same underlying abelian group as the module. {name}`MonoidHom.twistElem`
views an element in a twist with the twisted type, so that the elementwise proofs of the coherence
diagrams rewrite type-correct terms. The lineators follow
{name}`RingHom.leftLinearRestrictScalars`, whose lineators are identities as well.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in _Algebraic Geometry and Number Theory_, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules over a varying commutative base, their base change and
  the loop group actions on them.
* Edward Frenkel, [Langlands Correspondence for Loop
  Groups](https://math.berkeley.edu/~frenkel/loop.pdf), §1.3: twisting categories of modules by
  automorphisms.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped TensorProduct ModuleCat.Algebra

universe w v u

namespace CommAlgCat

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]

variable {R S : CommAlgCat.{u} k} {H : Type*} [Monoid H]

section Twist

variable {aR : H →* RingAut (R ⊗[k] Λ)} {aS : H →* RingAut (S ⊗[k] Λ)} {f : R ⟶ S}
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hf : ∀ h x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x))

include hS hf in
private lemma symm_tmul (h : H) (s : S) (l : Λ) :
    (aS h).symm (s ⊗ₜ[k] l) = algebraMap S (S ⊗[k] Λ) s *
      Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) ((aR h).symm (1 ⊗ₜ[k] l)) := by
  have hs : (aS h).symm (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s :=
    (RingEquiv.symm_apply_eq _).2 (hS h s).symm
  have hl : (aS h).symm (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (1 ⊗ₜ[k] l)) =
      Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) ((aR h).symm (1 ⊗ₜ[k] l)) := by
    rw [RingEquiv.symm_apply_eq, ← hf, RingEquiv.apply_symm_apply]
  rw [← hs, ← hl, ← map_mul]
  simp

/-- The identity of $`S \otimes_{R} M`, from the base change of {lean}`M` to the base change of its
twist. -/
private noncomputable def twistAddEquiv (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    (moduleCatBaseChange Λ f).obj M ≃+ (moduleCatBaseChange Λ f).obj (c ⊙ₗ M) :=
  letI := f.hom.toRingHom.toAlgebra
  ((aR.twistLinearEquiv R hR c M).lTensor S).toAddEquiv

private lemma twistAddEquiv_tmul (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (m : M) :
    twistAddEquiv (f := f) hR c M (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ f s (aR.twistElem c m) :=
  letI := f.hom.toRingHom.toAlgebra
  -- Both sides are the raw tensor `s ⊗ m`, since `twistLinearEquiv` is the identity.
  (congrArg _ (moduleCatBaseChangeTmul_def Λ f s m)).trans <|
    (congrArg (s ⊗ₜ[R] ·) (aR.twistLinearEquiv_apply R hR c m)).trans
      (moduleCatBaseChangeTmul_def Λ f s (aR.twistElem c m)).symm

include hS hf in
private lemma twistAddEquiv_smul (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ)) (t : S ⊗[k] Λ)
    (x : (moduleCatBaseChange Λ f).obj M) :
    twistAddEquiv hR c M ((aS c.as).symm t • x) = t • twistAddEquiv hR c M x := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using moduleCatBaseChange_obj_inductionOn with
    | tmul s' m =>
      rw [symm_tmul hS hf, mul_smul, tensorProductMap_smul_moduleCatBaseChangeTmul,
        algebraMap_smul_moduleCatBaseChangeTmul, twistAddEquiv_tmul, twistAddEquiv_tmul,
        tmul_smul_moduleCatBaseChangeTmul, MonoidHom.smul_twistElem]
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | add t t' ht ht' => rw [map_add, add_smul, map_add, ht, ht', add_smul]

include hS hf in
/-- The identity of $`S \otimes_{R} M` intertwines the twist of the base change by {lean}`c` with
the base change of the twist by {lean}`c`. -/
private noncomputable def baseChangeTwistEquiv (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    ↑(c ⊙ₗ (moduleCatBaseChange Λ f).obj M : ModuleCat.{u} (S ⊗[k] Λ)) ≃ₗ[S ⊗[k] Λ]
      (moduleCatBaseChange Λ f).obj (c ⊙ₗ M) :=
  { twistAddEquiv hR c M with
    -- `t` acts on the twist of the base change as `(aS c)⁻¹ t` acts on the base change.
    map_smul' t x := twistAddEquiv_smul hR hS hf c M t x }

private lemma baseChangeTwistEquiv_twistElem (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    baseChangeTwistEquiv hR hS hf c M (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      moduleCatBaseChangeTmul Λ f s (aR.twistElem c m) :=
  twistAddEquiv_tmul hR c M s m

private lemma baseChangeTwistEquiv_symm_tmul (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    (baseChangeTwistEquiv hR hS hf c M).symm (moduleCatBaseChangeTmul Λ f s (aR.twistElem c m)) =
      aS.twistElem c (moduleCatBaseChangeTmul Λ f s m) :=
  (LinearEquiv.symm_apply_eq _).2 (baseChangeTwistEquiv_twistElem hR hS hf c M s m).symm

/-- A morphism out of the twist of a base change is determined by its values on the twisted
tensors $`s \otimes m`. -/
lemma twist_moduleCatBaseChange_hom_ext (c : Discrete H) {M : ModuleCat.{u} (R ⊗[k] Λ)}
    {P : ModuleCat.{u} (S ⊗[k] Λ)}
    {g₁ g₂ : letI := aS.restrictScalarsMonoidalLeftAction.{u}
      c ⊙ₗ (moduleCatBaseChange Λ f).obj M ⟶ P}
    (h : ∀ (s : S) (m : M), g₁.hom (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      g₂.hom (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m))) :
    g₁ = g₂ := by
  ext x
  obtain ⟨x, rfl⟩ := MonoidHom.exists_twistElem_eq aS c x
  induction x using moduleCatBaseChange_obj_inductionOn with
  | tmul s m => exact h s m
  | add x y hx hy => rw [MonoidHom.twistElem_add, map_add, map_add, hx, hy]

include hS hf in
/-- The comparison $`c \odot_{l} B(M) \cong B(c \odot_{l} M)` of {name}`baseChangeTwistEquiv` in
{name}`ModuleCat`. -/
private noncomputable def baseChangeTwistIso (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    c ⊙ₗ (moduleCatBaseChange Λ f).obj M ≅ (moduleCatBaseChange Λ f).obj (c ⊙ₗ M) :=
  (baseChangeTwistEquiv hR hS hf c M).toModuleIso

private lemma baseChangeTwistIso_hom_twistElem (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    (baseChangeTwistIso hR hS hf c M).hom.hom
        (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      moduleCatBaseChangeTmul Λ f s (aR.twistElem c m) :=
  baseChangeTwistEquiv_twistElem hR hS hf c M s m

private lemma baseChangeTwistIso_inv_tmul (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    (baseChangeTwistIso hR hS hf c M).inv.hom
        (moduleCatBaseChangeTmul Λ f s (aR.twistElem c m)) =
      aS.twistElem c (moduleCatBaseChangeTmul Λ f s m) :=
  baseChangeTwistEquiv_symm_tmul hR hS hf c M s m

include hS hf in
/-- Base change along {lean}`f` is equivariant for the twisting actions. -/
@[instance_reducible]
noncomputable def moduleCatBaseChangeLeftLinear :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    (moduleCatBaseChange Λ f).LeftLinear (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  { μₗ c M := (baseChangeTwistIso hR hS hf c M).hom
    δₗ c M := (baseChangeTwistIso hR hS hf c M).inv
    μₗ_naturality_left g M := by
      obtain rfl := Discrete.ext (Discrete.eq_of_hom g)
      simp [Subsingleton.elim g (𝟙 _)]
    μₗ_naturality_right c M M' φ := twist_moduleCatBaseChange_hom_ext c fun s m ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionHomRight_hom_twistElem,
        moduleCatBaseChange_map_hom_tmul, baseChangeTwistIso_hom_twistElem]
    μₗ_associativity c c' M := twist_moduleCatBaseChange_hom_ext (c ⊗ c') fun s m ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionAssocIso_hom_twistElem,
        MonoidHom.actionHomRight_hom_twistElem, moduleCatBaseChange_map_hom_tmul,
        baseChangeTwistIso_hom_twistElem]
    μₗ_unitality M := twist_moduleCatBaseChange_hom_ext (𝟙_ (Discrete H)) fun s m ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionUnitIso_hom_twistElem,
        moduleCatBaseChange_map_hom_tmul, baseChangeTwistIso_hom_twistElem]
    δₗ_naturality_left g M := by
      obtain rfl := Discrete.ext (Discrete.eq_of_hom g)
      simp [Subsingleton.elim g (𝟙 _)]
    δₗ_naturality_right c M M' φ := moduleCatBaseChange_hom_ext Λ f fun n ↦ by
      obtain ⟨m, rfl⟩ := MonoidHom.exists_twistElem_eq aR c n
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionHomRight_hom_twistElem,
        moduleCatBaseChange_map_hom_tmul, baseChangeTwistIso_inv_tmul]
    δₗ_associativity c c' M := moduleCatBaseChange_hom_ext Λ f fun n ↦ by
      obtain ⟨m, rfl⟩ := MonoidHom.exists_twistElem_eq aR (c ⊗ c') n
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionAssocIso_hom_twistElem,
        MonoidHom.actionHomRight_hom_twistElem, moduleCatBaseChange_map_hom_tmul,
        baseChangeTwistIso_inv_tmul]
    δₗ_unitality_inv M := moduleCatBaseChange_hom_ext Λ f fun m ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionUnitIso_inv_twistElem,
        moduleCatBaseChange_map_hom_tmul, baseChangeTwistIso_inv_tmul]
    μₗ_comp_δₗ c M := (baseChangeTwistIso hR hS hf c M).hom_inv_id
    δₗ_comp_μₗ c M := (baseChangeTwistIso hR hS hf c M).inv_hom_id }

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-- The lax lineators of {name}`CommAlgCat.moduleCatBaseChangeLeftLinear` are the identity on
tensors: $`s \otimes m` in the twist of $`S \otimes_{R} M` goes to $`s \otimes m` in the base change
of the twist of {lean}`M`. -/
@[simp]
lemma moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem (c : Discrete H)
    (M : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (m : M) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    (μₗ (moduleCatBaseChange Λ f) c M).hom (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      moduleCatBaseChangeTmul Λ f s (aR.twistElem c m) :=
  baseChangeTwistIso_hom_twistElem hR hS hf c M s m

/-- The oplax lineators of {name}`CommAlgCat.moduleCatBaseChangeLeftLinear` are the identity on
tensors: $`s \otimes m` in the base change of the twist of {lean}`M` goes to $`s \otimes m` in the
twist of $`S \otimes_{R} M`. -/
@[simp]
lemma moduleCatBaseChangeLeftLinear_δₗ_hom_tmul (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    (δₗ (moduleCatBaseChange Λ f) c M).hom (moduleCatBaseChangeTmul Λ f s (aR.twistElem c m)) =
      aS.twistElem c (moduleCatBaseChangeTmul Λ f s m) :=
  baseChangeTwistIso_inv_tmul hR hS hf c M s m

end Twist

section Comparison

variable {aR : H →* RingAut (R ⊗[k] Λ)}
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)

/-- The identity of {lean}`R` intertwines an action on $`R \otimes_{k} \Lambda` with itself. -/
lemma semiconj_tensorProductMap_id (h : H) :
    Function.Semiconj (Algebra.TensorProduct.map (𝟙 R : R ⟶ R).hom (AlgHom.id k Λ)) (aR h)
      (aR h) :=
  fun x ↦ by simp

/-- The unit comparison $`R \otimes_{R} M \cong M` along {lean}`𝟙 R`,
$`r \otimes m \mapsto r \cdot m`, is equivariant for the twisting action. -/
lemma isLeftLinear_moduleCatBaseChangeId_hom :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hR (semiconj_tensorProductMap_id · ·)
    NatTrans.IsLeftLinear (moduleCatBaseChangeId Λ R).hom (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hR hR (semiconj_tensorProductMap_id · ·)
  ⟨fun c M ↦ twist_moduleCatBaseChange_hom_ext c fun r m ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.LaxLeftLinear.id_μₗ,
      ModuleCat.hom_id, LinearMap.id_apply, MonoidHom.actionHomRight_hom_twistElem,
      moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem, moduleCatBaseChangeId_hom_app_hom_tmul,
      MonoidHom.twistElem_smul aR hR]⟩

variable {T : CommAlgCat.{u} k} {aS : H →* RingAut (S ⊗[k] Λ)} {aT : H →* RingAut (T ⊗[k] Λ)}
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hT : ∀ h t, aT h (algebraMap T (T ⊗[k] Λ) t) = algebraMap T (T ⊗[k] Λ) t)
  {f : R ⟶ S} {g : S ⟶ T}
  (hf : ∀ h x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x))
  (hg : ∀ h x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (aS h x) =
    aT h (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))

include hf hg in
/-- If {lean}`f` and {lean}`g` intertwine the actions, so does their composite {lean}`fg`. -/
lemma semiconj_tensorProductMap_comp {fg : R ⟶ T} (hfg : f ≫ g = fg) (h : H) :
    Function.Semiconj (Algebra.TensorProduct.map fg.hom (AlgHom.id k Λ)) (aR h) (aT h) :=
  fun x ↦ by rw [tensorProductMap_comp_apply Λ hfg, tensorProductMap_comp_apply Λ hfg, hf, hg]

/-- The composition comparison $`T \otimes_{R} M \cong T \otimes_{S} (S \otimes_{R} M)` along
$`f \gg g = fg`, $`t \otimes m \mapsto t \otimes (1 \otimes m)`, is equivariant for the twisting
actions. -/
lemma isLeftLinear_moduleCatBaseChangeComp_hom (fg : R ⟶ T) (hfg : f ≫ g = fg) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := aT.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    letI := moduleCatBaseChangeLeftLinear hS hT hg
    letI := moduleCatBaseChangeLeftLinear hR hT (semiconj_tensorProductMap_comp hf hg hfg · ·)
    NatTrans.IsLeftLinear (moduleCatBaseChangeComp Λ f g fg hfg).hom (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  letI := aT.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hR hS hf
  letI := moduleCatBaseChangeLeftLinear hS hT hg
  letI := moduleCatBaseChangeLeftLinear hR hT (semiconj_tensorProductMap_comp hf hg hfg · ·)
  ⟨fun c M ↦ twist_moduleCatBaseChange_hom_ext c fun t m ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.LaxLeftLinear.comp_μₗ]
    rw [moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem (f := fg) hR hT,
      moduleCatBaseChangeComp_hom_app_hom_tmul, MonoidHom.actionHomRight_hom_twistElem,
      moduleCatBaseChangeComp_hom_app_hom_tmul,
      moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem hS hT hg, moduleCatBaseChange_map_hom_tmul,
      moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem hR hS hf]⟩

end Comparison

end CommAlgCat
