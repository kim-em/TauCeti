/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
public import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import scripts.DocRoles

set_option doc.verso true

/-!
# Simultaneous moduli problems with a representable factor

Let $`\mathcal{P}` be a relatively representable moduli problem over $`\operatorname{Ell}/B`, with
representing schemes $`\mathcal{P}_{E/S}`, and let $`\mathcal{Q}` be a moduli problem represented by
an object $`U = (E_U/M)` of $`\operatorname{Ell}/B`. Then the simultaneous problem
$`(\mathcal{P}, \mathcal{Q})`, the product presheaf $`\mathcal{P} \otimes \mathcal{Q}`, is
representable: it is represented by the base change of $`E_U` to the representing scheme
$`\mathcal{P}_U = \mathcal{P}_{E_U/M}`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensorRepresentableBy)}`ModuliProblem.RelRepData.tensorRepresentableBy`).
The universal object carries the universal $`\mathcal{P}`-structure of $`\mathcal{P}_U`
({name (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.universal)}`ModuliProblem.RelRepData.universal`)
and the pull-back of the universal $`\mathcal{Q}`-structure of $`U`.

These are the formal steps in Katz and Mazur's passage from relative representability to
representability. For a rigidifying problem $`\delta` represented by an object over an affine base,
the simultaneous problem $`(\mathcal{P}, \delta)` is represented over $`\mathcal{P}_U`, which is
affine when $`\mathcal{P}` is affine over $`\operatorname{Ell}/B`. If moreover $`\mathcal{P}` is
rigid, then the scheme $`\mathbb{M}(\mathcal{P}, \delta, \delta)` representing
$`(\mathcal{P}, \delta, \delta)` maps by a monomorphism to
$`\mathbb{M}(\mathcal{P}, \delta) \times_B \mathbb{M}(\mathcal{P}, \delta)` through its two
projections
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.mono_pullback_lift)}`ModuliProblem.IsRigid.mono_pullback_lift`).
Thus $`\mathbb{M}(\mathcal{P}, \delta, \delta)` is a relation on $`\mathbb{M}(\mathcal{P}, \delta)`,
and Katz and Mazur represent $`\mathcal{P}` by the quotient of $`\mathbb{M}(\mathcal{P}, \delta)` by
this relation.

The proof uses that every arrow $`g : X \longrightarrow U` of $`\operatorname{Ell}/B` exhibits $`X`
as the base change of $`U` along the base morphism of $`g`
({name (full := TauCeti.AlgebraicGeometry.EllObj.isoBaseChange)}`EllObj.isoBaseChange`). Under this
identification a $`\mathcal{P}`-structure on $`X` is a morphism from the base of $`X` to
$`\mathcal{P}_U` over the base morphism of $`g`, and an arrow $`X \longrightarrow U_{\mathcal{P}_U}`
lifting $`g` is the same datum, since the projection $`U_{\mathcal{P}_U} \longrightarrow U` is
cartesian.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensorRepresentableBy`: the
  simultaneous problem $`\mathcal{P} \otimes \mathcal{Q}` is represented by the base change of $`U`
  to $`\mathcal{P}_U`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv`: the
  bijection of
  {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensorRepresentableBy)}`tensorRepresentableBy`
  pulls back the two universal level structures.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid.mono_pullback_lift`: for a rigid
  $`\mathcal{P}`, the projections forgetting $`\mathcal{Q}_2` and $`\mathcal{Q}_1` induce a
  monomorphism from the base of the object representing
  $`(\mathcal{P}, \mathcal{Q}_1, \mathcal{Q}_2)` to the fibre product over $`B` of the bases of the
  objects representing $`(\mathcal{P}, \mathcal{Q}_1)` and $`(\mathcal{P}, \mathcal{Q}_2)`.

## References

* N. M. Katz, B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 4, proof of Theorem 4.7.0.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {P Q : ModuliProblem B}

namespace RelRepData

variable (D : P.RelRepData)

variable {U : EllObj B} (R : Q.RepresentableBy U)

/-- The pair of level structures attached to an arrow $`f : X \longrightarrow U_{\mathcal{P}_U}`:
the pull-back of the universal $`\mathcal{P}`-structure, and the $`\mathcal{Q}`-structure
classifying the composite of {lean}`f` with the projection to {lean}`U`. -/
private noncomputable def tensorMap {X : EllObj B} (f : X ⟶ U.baseChangeFunctor.obj (D.rep U)) :
    (P ⊗ Q).obj (op X) :=
  (P.map f.op (D.universal U), R.homEquiv (f ≫ U.baseChangeFunctorHom (D.rep U)))

private theorem tensorMap_comp {X X' : EllObj B} (f : X ⟶ X')
    (g : X' ⟶ U.baseChangeFunctor.obj (D.rep U)) :
    D.tensorMap R (f ≫ g) = (P ⊗ Q).map f.op (D.tensorMap R g) := by
  rw [Functor.Monoidal.tensorObj_map_apply, tensorMap, tensorMap, Category.assoc, R.homEquiv_comp,
    op_comp, Functor.map_comp_apply]

/-- The morphism of bases of an arrow $`f : X \longrightarrow U_{\mathcal{P}_U}`, as a morphism to
$`\mathcal{P}_U` of schemes over {lean}`U.base`, where {lean}`X.base` lies over {lean}`U.base`
through the composite {lean}`g` of {lean}`f` with the projection to {lean}`U`. -/
private noncomputable def overHom {X : EllObj B} {g : X ⟶ U}
    (f : X ⟶ U.baseChangeFunctor.obj (D.rep U)) (hf : f ≫ U.baseChangeFunctorHom (D.rep U) = g) :
    Over.mk g.base ⟶ D.rep U :=
  Over.homMk f.base (by
    subst hf
    simp only [EllObj.comp_base, EllObj.baseChangeFunctorHom_base, Over.mk_hom]
    -- the two sides differ only in the source of `f.base`, which is `X.base` by definition
    rfl)

private theorem overHom_left {X : EllObj B} {g : X ⟶ U}
    (f : X ⟶ U.baseChangeFunctor.obj (D.rep U)) (hf : f ≫ U.baseChangeFunctorHom (D.rep U) = g) :
    (D.overHom f hf).left = f.base :=
  (rfl)

/-- An arrow $`f : X \longrightarrow U_{\mathcal{P}_U}` lifting $`g : X \longrightarrow U` is the
identification {lean}`EllObj.isoBaseChange g` of {lean}`X` with the base change of {lean}`U` along
{lean}`g.base`, followed by the base change of its morphism of bases. -/
private theorem eq_isoBaseChange_hom_comp {X : EllObj B} {g : X ⟶ U}
    (f : X ⟶ U.baseChangeFunctor.obj (D.rep U)) (hf : f ≫ U.baseChangeFunctorHom (D.rep U) = g) :
    f = (EllObj.isoBaseChange g).hom ≫ U.baseChangeFunctor.map (D.overHom f hf) :=
  EllObj.hom_ext_of_comp (U.baseChangeFunctorHom (D.rep U)) (by simp [hf])
    (by
      rw [EllObj.comp_base, EllObj.isoBaseChange_hom_base, EllObj.baseChangeFunctor_map_base,
        overHom_left]
      exact (Category.id_comp _).symm)

/-- Along the identification {lean}`EllObj.isoBaseChange g`, the pull-back of the universal
$`\mathcal{P}`-structure along a lift {lean}`f` of {lean}`g` is the $`\mathcal{P}`-structure
classified by the morphism of bases of {lean}`f`. -/
private theorem map_universal_eq {X : EllObj B} {g : X ⟶ U}
    (f : X ⟶ U.baseChangeFunctor.obj (D.rep U)) (hf : f ≫ U.baseChangeFunctorHom (D.rep U) = g) :
    P.map f.op (D.universal U) =
      P.map (EllObj.isoBaseChange g).hom.op ((D.representableBy U).homEquiv (D.overHom f hf)) := by
  conv_lhs => rw [D.eq_isoBaseChange_hom_comp f hf]
  rw [op_comp, Functor.map_comp_apply]
  rw [(D.representableBy U).homEquiv_eq, D.representableBy_homEquiv_id, ModuliProblem.fibre_map]
  -- The two sides differ only by definitional unfolding: the right side still writes
  -- `(D.overHom f hf).op.unop` for `D.overHom f hf`, and types its coercion to a function through
  -- `(P.fibre U).obj`, which is `P.obj ∘ U.baseChangeFunctor.op` by definition of `fibre`.
  rfl

private theorem tensorMap_injective {X : EllObj B} :
    Function.Injective (D.tensorMap R (X := X)) := by
  intro f f' h
  have h₁ : P.map f.op (D.universal U) = P.map f'.op (D.universal U) := congrArg Prod.fst h
  have h₂ : f ≫ U.baseChangeFunctorHom (D.rep U) = f' ≫ U.baseChangeFunctorHom (D.rep U) :=
    R.homEquiv.injective (congrArg Prod.snd h)
  refine EllObj.hom_ext_of_comp (U.baseChangeFunctorHom (D.rep U)) h₂ ?_
  rw [D.map_universal_eq f rfl, D.map_universal_eq f' h₂.symm] at h₁
  exact congrArg CommaMorphism.left ((D.representableBy U).homEquiv.injective
    ((P.mapIso (EllObj.isoBaseChange _).op).toEquiv.injective h₁))

private theorem tensorMap_surjective {X : EllObj B} :
    Function.Surjective (D.tensorMap R (X := X)) := by
  rintro ⟨α, β⟩
  obtain ⟨g, rfl⟩ := R.homEquiv.surjective β
  obtain ⟨k, hk⟩ := (D.representableBy U).homEquiv.surjective
    (P.map (EllObj.isoBaseChange g).inv.op α)
  have hg : ((EllObj.isoBaseChange g).hom ≫ U.baseChangeFunctor.map k) ≫
      U.baseChangeFunctorHom (D.rep U) = g := by
    simp
  have hk' : D.overHom _ hg = k := by
    ext
    rw [overHom_left, EllObj.comp_base, EllObj.isoBaseChange_hom_base,
      EllObj.baseChangeFunctor_map_base]
    exact Category.id_comp _
  refine ⟨(EllObj.isoBaseChange g).hom ≫ U.baseChangeFunctor.map k, ?_⟩
  rw [tensorMap, D.map_universal_eq _ hg, hk', hk, ← Functor.map_comp_apply, ← op_comp,
    Iso.hom_inv_id, op_id, Functor.map_id_apply, hg]

/-- *The simultaneous problem with a representable problem is representable.* If $`\mathcal{P}` is
relatively representable and $`\mathcal{Q}` is represented by an object $`U = (E_U/M)` of
$`\operatorname{Ell}/B`, then the simultaneous problem $`(\mathcal{P}, \mathcal{Q})`, the product
presheaf $`\mathcal{P} \otimes \mathcal{Q}`, is represented by the base change of $`E_U` to the
representing scheme $`\mathcal{P}_U` over $`M`. An arrow $`f : X \longrightarrow U_{\mathcal{P}_U}`
corresponds to the pair formed by the pull-back of the universal $`\mathcal{P}`-structure along $`f`
and the $`\mathcal{Q}`-structure classifying the composite of $`f` with the projection to {lean}`U`
({forward}`tensorRepresentableBy_homEquiv`). -/
noncomputable def tensorRepresentableBy :
    (P ⊗ Q).RepresentableBy (U.baseChangeFunctor.obj (D.rep U)) where
  homEquiv := Equiv.ofBijective (D.tensorMap R) ⟨D.tensorMap_injective R, D.tensorMap_surjective R⟩
  homEquiv_comp f g := D.tensorMap_comp R f g

/-- The bijection of {name}`tensorRepresentableBy` sends an arrow
$`f : X \longrightarrow U_{\mathcal{P}_U}` to the pull-back of the universal
$`\mathcal{P}`-structure along {lean}`f`, paired with the $`\mathcal{Q}`-structure classifying the
composite of {lean}`f` with the projection to {lean}`U`. -/
theorem tensorRepresentableBy_homEquiv {X : EllObj B}
    (f : X ⟶ U.baseChangeFunctor.obj (D.rep U)) :
    (D.tensorRepresentableBy R).homEquiv f =
      (P.map f.op (D.universal U), R.homEquiv (f ≫ U.baseChangeFunctorHom (D.rep U))) :=
  (rfl)

end RelRepData

/-! ### Rigidity and the two projections -/

section Rigid

variable {Q₁ Q₂ : ModuliProblem B} {V V₁ V₂ : EllObj B}
  {R : (P ⊗ (Q₁ ⊗ Q₂)).RepresentableBy V} {R₁ : (P ⊗ Q₁).RepresentableBy V₁}
  {R₂ : (P ⊗ Q₂).RepresentableBy V₂} {a₁ : V ⟶ V₁} {a₂ : V ⟶ V₂}

/-- The elementwise form of {forward}`IsRigid.mono_pullback_lift`: two morphisms {lean}`x` and
{lean}`y` of type {lean}`T ⟶ V.base` with the same composites with the morphisms of bases of
{lean}`a₁` and of {lean}`a₂` are equal. -/
private theorem IsRigid.eq_of_comp_base_eq (hP : P.IsRigid)
    (ha₁ : R₁.homEquiv a₁ = (P ◁ fst Q₁ Q₂).app (op V) (R.homEquiv (𝟙 V)))
    (ha₂ : R₂.homEquiv a₂ = (P ◁ snd Q₁ Q₂).app (op V) (R.homEquiv (𝟙 V)))
    {T : Scheme.{u}} {x y : T ⟶ V.base} (h₁ : x ≫ a₁.base = y ≫ a₁.base)
    (h₂ : x ≫ a₂.base = y ≫ a₂.base) : x = y := by
  -- Through `V₁` and `V₂`, the base changes `ex`, `ey` of `V` along `x` and `y` are identified
  -- over `T` by isomorphisms `σ₁`, `σ₂`, which both respect the `𝒫`-structures. Rigidity of `𝒫`
  -- forces `σ₁ = σ₂`; this common isomorphism respects all three level structures, so it carries
  -- `ey` to `ex`, and comparing morphisms of bases gives `x = y`.
  let ex := V.baseChangeFunctorHom (Over.mk x)
  let ey := V.baseChangeFunctorHom (Over.mk y)
  have hh {W : EllObj B} (a : V ⟶ W) (h : x ≫ a.base = y ≫ a.base) :
      𝟙 T ≫ (ey ≫ a).base = (ex ≫ a).base := by
    simp only [ex, ey, EllObj.comp_base, EllObj.baseChangeFunctorHom_base, Over.mk_hom]
    exact (Category.id_comp _).trans h.symm
  let σ₁ := EllObj.Hom.lift (ey ≫ a₁) (ex ≫ a₁) (𝟙 T) (hh a₁ h₁)
  let σ₂ := EllObj.Hom.lift (ey ≫ a₂) (ex ≫ a₂) (𝟙 T) (hh a₂ h₂)
  have hσ₁b : σ₁.base = 𝟙 T := EllObj.Hom.lift_base _ _ _ _
  have hσ₂b : σ₂.base = 𝟙 T := EllObj.Hom.lift_base _ _ _ _
  have hσ₁ : R₁.homEquiv (σ₁ ≫ ey ≫ a₁) = R₁.homEquiv (ex ≫ a₁) :=
    congrArg R₁.homEquiv (EllObj.Hom.lift_comp _ _ _ _)
  have hσ₂ : R₂.homEquiv (σ₂ ≫ ey ≫ a₂) = R₂.homEquiv (ex ≫ a₂) :=
    congrArg R₂.homEquiv (EllObj.Hom.lift_comp _ _ _ _)
  have hex := R.homEquiv_eq ex
  have hey := R.homEquiv_eq ey
  rw [R₁.homEquiv_comp, R₁.homEquiv_comp, R₁.homEquiv_comp, ha₁] at hσ₁
  rw [R₂.homEquiv_comp, R₂.homEquiv_comp, R₂.homEquiv_comp, ha₂] at hσ₂
  generalize R.homEquiv (𝟙 V) = ξ at hσ₁ hσ₂ hex hey
  obtain ⟨hp₁, hq₁⟩ := Prod.ext_iff.1 hσ₁
  obtain ⟨hp₂, hq₂⟩ := Prod.ext_iff.1 hσ₂
  simp only [Functor.Monoidal.tensorObj_map_apply_fst, Functor.Monoidal.tensorObj_map_apply_snd,
    Functor.Monoidal.whiskerLeft_app_apply_fst, Functor.Monoidal.whiskerLeft_app_apply_snd,
    Functor.Monoidal.fst_app_apply, Functor.Monoidal.snd_app_apply] at hp₁ hq₁ hp₂ hq₂
  -- `σ₁` and `σ₂` are isomorphisms over `T` with the same effect on the `𝒫`-structures
  have : IsIso σ₂ := (EllObj.isIso_iff_isIso_base _ _).2 (by rw [hσ₂b]; exact IsIso.id T)
  rw [hP.eq_of_base_eq_of_map_eq σ₁ σ₂ (hσ₁b.trans hσ₂b.symm) _ (hp₁.trans hp₂.symm)] at hq₁
  -- the common isomorphism carries the arrow `ey` to `ex`
  have hcomp : σ₂ ≫ ey = ex := by
    refine R.homEquiv.injective ?_
    rw [R.homEquiv_comp, hey, hex]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Functor.Monoidal.tensorObj_map_apply_fst, Functor.Monoidal.tensorObj_map_apply_snd]
    exacts [hp₂, hq₁, hq₂]
  have h := congrArg EllObj.Hom.base hcomp
  rw [EllObj.comp_base, hσ₂b] at h
  simp only [ex, ey, EllObj.baseChangeFunctorHom_base, Over.mk_hom] at h
  exact ((Category.id_comp y).symm.trans h).symm

/-- *Rigidity separates the two projections* (the monomorphism step in Katz and Mazur's proof of
Theorem 4.7.0). Let $`\mathcal{P}` be rigid, and let {lean}`V`, {lean}`V₁` and {lean}`V₂` represent
the simultaneous problems $`(\mathcal{P}, \mathcal{Q}_1, \mathcal{Q}_2)`,
$`(\mathcal{P}, \mathcal{Q}_1)` and $`(\mathcal{P}, \mathcal{Q}_2)`. Let
$`a_1 : V \longrightarrow V_1` and $`a_2 : V \longrightarrow V_2` be the arrows which forget
$`\mathcal{Q}_2`, respectively $`\mathcal{Q}_1`, that is, which classify the corresponding parts of
the universal level structure on {lean}`V`. Then the morphism of bases
{lean}`V.base ⟶ pullback V₁.structureMap V₂.structureMap`
which they induce is a monomorphism. For a rigidifying problem
$`\delta = \mathcal{Q}_1 = \mathcal{Q}_2`, this is the statement that
$`\mathbb{M}(\mathcal{P}, \delta, \delta) \longrightarrow \mathbb{M}(\mathcal{P}, \delta) \times_B \mathbb{M}(\mathcal{P}, \delta)`
is a monomorphism. -/
theorem IsRigid.mono_pullback_lift (hP : P.IsRigid)
    (ha₁ : R₁.homEquiv a₁ = (P ◁ fst Q₁ Q₂).app (op V) (R.homEquiv (𝟙 V)))
    (ha₂ : R₂.homEquiv a₂ = (P ◁ snd Q₁ Q₂).app (op V) (R.homEquiv (𝟙 V))) :
    Mono (pullback.lift a₁.base a₂.base (by simp) :
      V.base ⟶ pullback V₁.structureMap V₂.structureMap) :=
  ⟨fun x y h ↦ hP.eq_of_comp_base_eq ha₁ ha₂ (by simpa using h =≫ pullback.fst _ _)
    (by simpa using h =≫ pullback.snd _ _)⟩

end Rigid

end ModuliProblem

end TauCeti.AlgebraicGeometry
