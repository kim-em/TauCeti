/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.Truncated.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Witt vectors as functors on commutative rings, and Witt vectors of sheaves of rings

This file makes $`p`-typical Witt vectors $`A \mapsto W(A)` and Witt vectors of length $`n`,
$`A \mapsto W_n(A)`, into endofunctors of {name}`CommRingCat`, and shows that both preserve all
small limits ({name (full := CategoryTheory.Limits.PreservesLimitsOfSize)}`PreservesLimitsOfSize` at
universe levels $`w` and $`v` whenever {forward_lean}`UnivLE.{v, u}`, as for Mathlib's limits in
{name}`CommRingCat`). Since the Witt coordinates identify the underlying set of $`W(A)` naturally
with $`A^{\mathbb{N}}` (and that of $`W_n(A)` with $`A^n`), this follows from the fact that the
forgetful functor from {name}`CommRingCat` to types preserves and reflects limits.

Composing with a functor that preserves limits preserves sheaves, so for every sheaf of commutative
rings $`\mathcal{O}` on a site, $`U \mapsto W(\mathcal{O}(U))` and $`U \mapsto W_n(\mathcal{O}(U))`
are again sheaves of commutative rings (Mathlib's {name}`CategoryTheory.sheafCompose`). For the
structure sheaf of a scheme $`X` of characteristic $`p` these are the sheaves $`WO_X` and $`W_nO_X`
whose cohomology is the Witt vector cohomology of Serre.

The file also provides the natural operations between these functors: the Witt vector Frobenius
$`F : W \longrightarrow W`, the truncations $`W \longrightarrow W_n` and $`W_m \longrightarrow W_n`
for $`n \le m`, and the identification $`W_1 \cong 𝟭` by the zeroth coordinate. The functor $`W` is
the limit of the tower of the $`W_n`, and so, for every sheaf of rings $`\mathcal{O}`, the sheaf
$`W(\mathcal{O})` is the limit of the sheaves $`W_n(\mathcal{O})`.

## Main definitions and results

* {forward}`CommRingCat.wittVector`, {forward}`CommRingCat.truncatedWittVector`: the functors $`W`
  and $`W_n`, with
  {name (full := CategoryTheory.Limits.PreservesLimitsOfSize)}`PreservesLimitsOfSize` instances.
* {forward}`CommRingCat.wittVectorFrobenius`, {forward}`CommRingCat.wittVectorTruncate`,
  {forward}`CommRingCat.truncatedWittVectorTruncate`: Frobenius and the truncations, as natural
  transformations.
* {forward}`CommRingCat.truncatedWittVectorOneIso`: $`W_1 \cong 𝟭`.
* {forward}`CommRingCat.truncatedWittVectorTower`, {forward}`CommRingCat.wittVectorCone`,
  {forward}`CommRingCat.isLimitWittVectorCone`: $`W` is the limit of the tower
  $`\cdots \to W_2 \to W_1 \to W_0`.
* {forward}`CategoryTheory.Sheaf.wittVectorCone`,
  {forward}`CategoryTheory.Sheaf.isLimitWittVectorCone`: for a sheaf of commutative rings
  $`\mathcal{O}`, the sheaf $`W(\mathcal{O})` is the limit of the sheaves $`W_n(\mathcal{O})`.

## References

* J.-P. Serre, _Sur la topologie des variétés algébriques en caractéristique p_, Symposium
  internacional de topología algebraica (1958), 24–53, §2.
* P. Berthelot, S. Bloch and H. Esnault, _On Witt vector cohomology for singular varieties_,
  Compos. Math. 143 (2007), §2.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace CommRingCat

variable (p : ℕ) [Fact p.Prime]

-- The body is exposed so that the rings `(wittVector p).obj A` are seen to be `W(A)`.
/-- The functor $`A \mapsto W(A)` of {lean}`p`-typical Witt vectors. -/
@[expose, simps obj map]
noncomputable def wittVector : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := of (WittVector p A)
  map f := ofHom (WittVector.map f.hom)
  map_id A := by ext1; exact WittVector.map_id A
  map_comp f g := by ext1; exact WittVector.map_comp f.hom g.hom

-- The body is exposed so that the rings `(truncatedWittVector p n).obj A` are seen to be `Wₙ(A)`.
/-- The functor $`A \mapsto W_n(A)` of {lean}`p`-typical Witt vectors of length {lean}`n`. -/
@[expose, simps obj map]
noncomputable def truncatedWittVector (n : ℕ) : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := of (TruncatedWittVector p n A)
  map f := ofHom (TruncatedWittVector.map n f.hom)
  map_id _ := by ext1; exact TruncatedWittVector.map_id n
  map_comp f g := by ext1; exact TruncatedWittVector.map_comp n f.hom g.hom

/-- The Witt coordinates identify the underlying set of $`W(A)` naturally with $`\mathbb{N} \to A`.
-/
private noncomputable def wittVectorForgetIso :
    wittVector.{u} p ⋙ forget CommRingCat ≅
      forget CommRingCat ⋙ coyoneda.obj (op (ULift.{u} ℕ)) :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso (({
      toFun x n := x.coeff n.down
      invFun f := WittVector.mk p fun n ↦ f ⟨n⟩
      left_inv _ := rfl
      right_inv _ := rfl } : WittVector p A ≃ (ULift.{u} ℕ → A)).trans TypeCat.homEquiv.symm))
    fun f ↦ by
      ext x
      refine TypeCat.homEquiv.injective (funext fun n ↦ ?_)
      -- Both sides are the `n`-th Witt coordinate of `W(f) x`, written as functions.
      exact WittVector.map_coeff f.hom x n.down

/-- The Witt coordinates identify the underlying set of $`W_n(A)` naturally with
{forward_lean}`Fin n → A`. -/
private noncomputable def truncatedWittVectorForgetIso (n : ℕ) :
    truncatedWittVector.{u} p n ⋙ forget CommRingCat ≅
      forget CommRingCat ⋙ coyoneda.obj (op (ULift.{u} (Fin n))) :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso (({
      toFun x i := x.coeff i.down
      invFun f := TruncatedWittVector.mk p fun i ↦ f ⟨i⟩
      left_inv _ := rfl
      right_inv _ := rfl } : TruncatedWittVector p n A ≃ (ULift.{u} (Fin n) → A)).trans
        TypeCat.homEquiv.symm))
    fun f ↦ by
      ext x
      refine TypeCat.homEquiv.injective (funext fun i ↦ ?_)
      -- Both sides are the `i`-th Witt coordinate of `Wₙ(f) x`, written as functions.
      exact TruncatedWittVector.map_coeff n f.hom x i.down

/-- The Witt vector functor preserves limits: limits of commutative rings are computed on
underlying sets, where $`W(A)` is $`\mathbb{N} \to A`. -/
instance [UnivLE.{v, u}] : PreservesLimitsOfSize.{w, v} (wittVector.{u} p) where
  preservesLimitsOfShape {J} _ :=
    have : PreservesLimitsOfShape J (wittVector.{u} p ⋙ forget CommRingCat) :=
      preservesLimitsOfShape_of_natIso (wittVectorForgetIso p).symm
    have : ReflectsLimitsOfShape J (forget CommRingCat.{u}) :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget CommRingCat)

/-- The functor of Witt vectors of length {lean}`n` preserves limits: limits of commutative rings
are computed on underlying sets, where $`W_n(A)` is {forward_lean}`Fin n → A`. -/
instance (n : ℕ) [UnivLE.{v, u}] : PreservesLimitsOfSize.{w, v} (truncatedWittVector.{u} p n) where
  preservesLimitsOfShape {J} _ :=
    have : PreservesLimitsOfShape J (truncatedWittVector.{u} p n ⋙ forget CommRingCat) :=
      preservesLimitsOfShape_of_natIso (truncatedWittVectorForgetIso p n).symm
    have : ReflectsLimitsOfShape J (forget CommRingCat.{u}) :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget CommRingCat)

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The Witt vector Frobenius $`F : W(A) \to W(A)`, natural in $`A`. -/
@[expose, simps]
noncomputable def wittVectorFrobenius : wittVector.{u} p ⟶ wittVector p where
  app _ := ofHom WittVector.frobenius
  naturality _ _ f := by ext1; exact RingHom.ext fun x ↦ (WittVector.map_frobenius f.hom x).symm

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The truncation $`W(A) \to W_n(A)`, natural in $`A`. -/
@[expose, simps]
noncomputable def wittVectorTruncate (n : ℕ) : wittVector.{u} p ⟶ truncatedWittVector p n where
  app _ := ofHom (WittVector.truncate n)
  naturality _ _ f := by
    ext1; exact RingHom.ext fun x ↦ (TruncatedWittVector.map_wittVector_truncate n f.hom x).symm

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The truncation $`W_m(A) \to W_n(A)` for $`n \le m`, natural in $`A`. -/
@[expose, simps]
noncomputable def truncatedWittVectorTruncate {m n : ℕ} (h : n ≤ m) :
    truncatedWittVector.{u} p m ⟶ truncatedWittVector p n where
  app _ := ofHom (TruncatedWittVector.truncate h)
  naturality _ _ f := by
    ext1; exact RingHom.ext fun x ↦ (TruncatedWittVector.map_truncate h f.hom x).symm

/-- Witt vectors of length one are the identity functor: $`W_1(A) \cong A` by the zeroth Witt
coordinate. -/
noncomputable def truncatedWittVectorOneIso : truncatedWittVector.{u} p 1 ≅ 𝟭 CommRingCat :=
  NatIso.ofComponents (fun A ↦ (TruncatedWittVector.oneEquiv p A).toCommRingCatIso) fun f ↦ by
    ext (x : TruncatedWittVector p 1 _)
    -- The components have type `of (TruncatedWittVector p 1 A) ≅ of A`, which is only
    -- definitionally `(truncatedWittVector p 1).obj A ≅ (𝟭 _).obj A`, so the composites in the goal
    -- are not type-correct at reducible transparency and `hom_comp`/`truncatedWittVector_map`
    -- cannot rewrite them. We restate the goal as the equation of ring elements it unfolds to.
    change TruncatedWittVector.oneEquiv p _ (TruncatedWittVector.map 1 f.hom x) =
      f.hom (TruncatedWittVector.oneEquiv p _ x)
    simp only [TruncatedWittVector.oneEquiv_apply, TruncatedWittVector.map_coeff]

/-- The isomorphism $`W_1(A) \cong A` is the zeroth Witt coordinate. Not {attr}`@[simp]`: its
codomain is {lean}`(𝟭 CommRingCat).obj A`, which {tactic}`simp` rewrites in the type of the coercion
first. -/
theorem truncatedWittVectorOneIso_hom_app_apply (A : CommRingCat.{u})
    (x : TruncatedWittVector p 1 A) :
    (truncatedWittVectorOneIso p).hom.app A x = x.coeff 0 :=
  TruncatedWittVector.oneEquiv_apply x

/-- The inverse of the isomorphism $`W_1(A) \cong A` sends {lean}`a` to the Witt vector of length
one with zeroth coordinate {lean}`a`. Not {attr}`@[simp]`, for the same reason as
{name}`truncatedWittVectorOneIso_hom_app_apply`. -/
theorem truncatedWittVectorOneIso_inv_app_apply_coeff (A : CommRingCat.{u}) (a : A) :
    TruncatedWittVector.coeff (p := p) 0 ((truncatedWittVectorOneIso p).inv.app A a) = a :=
  TruncatedWittVector.oneEquiv_symm_apply_coeff a

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The tower $`\cdots \to W_2 \to W_1 \to W_0` of truncated Witt vector functors and truncations.
-/
@[expose, simps]
noncomputable def truncatedWittVectorTower : ℕᵒᵖ ⥤ CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj n := truncatedWittVector p n.unop
  map f := truncatedWittVectorTruncate p (leOfHom f.unop)
  map_id n := by
    ext A : 2
    exact hom_ext (TruncatedWittVector.truncate_refl (p := p) (A := A) _)
  map_comp f g := by
    ext A : 2
    exact hom_ext (TruncatedWittVector.truncate_comp (p := p) (R := A)
      (leOfHom g.unop) (leOfHom f.unop)).symm

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The functor $`W` with the truncations $`W \longrightarrow W_n`, as a cone over the tower of
truncated Witt vector functors. -/
@[expose, simps]
noncomputable def wittVectorCone : Cone (truncatedWittVectorTower.{u} p) where
  pt := wittVector p
  π :=
    { app n := wittVectorTruncate p n.unop
      naturality _ _ f := by
        ext A : 2
        exact hom_ext
          (TruncatedWittVector.truncate_comp_wittVector_truncate (p := p) (R := A)
            (leOfHom f.unop)).symm }

/-- The legs of a cone over the tower of truncated Witt vector rings of {lean}`A` are compatible
with truncation. -/
private theorem truncate_comp_π_app {A : CommRingCat.{u}}
    (s : Cone (truncatedWittVectorTower p ⋙ (evaluation _ _).obj A)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (TruncatedWittVector.truncate hk).comp (s.π.app (op k₂)).hom = (s.π.app (op k₁)).hom :=
  congr(($(s.w (homOfLE hk).op)).hom)

/-- $`W(A)` is the limit of the truncated Witt vector rings $`W_n(A)`. This is the universal
property {name}`WittVector.lift` of Witt vectors as an inverse limit. -/
noncomputable def isLimitMapConeEvaluationWittVectorCone (A : CommRingCat.{u}) :
    IsLimit (((evaluation _ _).obj A).mapCone (wittVectorCone p)) where
  lift s := ofHom (WittVector.lift _ fun _ _ ↦ truncate_comp_π_app p s)
  fac s n := hom_ext (WittVector.truncate_comp_lift (n := n.unop) fun _ _ ↦ truncate_comp_π_app p s)
  uniq s m hm := hom_ext (WittVector.lift_unique (fun _ _ ↦ truncate_comp_π_app p s) m.hom
    fun k ↦ congr(($(hm (op k))).hom)).symm

/-- The functor $`W` is the limit of the tower of truncated Witt vector functors $`W_n`. -/
noncomputable def isLimitWittVectorCone : IsLimit (wittVectorCone.{u} p) :=
  evaluationJointlyReflectsLimits _ (isLimitMapConeEvaluationWittVectorCone p)

end CommRingCat

namespace CategoryTheory.Sheaf

variable (p : ℕ) [Fact p.Prime] {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (CommRingCat.wittVector.{u} p)]
  [∀ n, J.HasSheafCompose (CommRingCat.truncatedWittVector.{u} p n)]

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it, and so are the
-- identifications of the tower for the structure sheaf of a scheme with the scheme-level sheaves.
/-- The tower $`\cdots \to W_2(\mathcal{O}) \to W_1(\mathcal{O}) \to W_0(\mathcal{O})` of sheaves of
truncated Witt vectors of a sheaf of commutative rings {lean}`𝒪`. -/
@[expose, simps]
noncomputable def truncatedWittVectorTower (𝒪 : Sheaf J CommRingCat.{u}) :
    ℕᵒᵖ ⥤ Sheaf J CommRingCat.{u} where
  obj n := (sheafCompose J (CommRingCat.truncatedWittVector p n.unop)).obj 𝒪
  map f := (sheafCompose_map J (CommRingCat.truncatedWittVectorTruncate p (leOfHom f.unop))).app 𝒪
  map_id n := by
    ext U : 3
    exact congr_app ((CommRingCat.truncatedWittVectorTower p).map_id n) (𝒪.obj.obj U)
  map_comp f g := by
    ext U : 3
    exact congr_app ((CommRingCat.truncatedWittVectorTower p).map_comp f g) (𝒪.obj.obj U)

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it, and so are the
-- identifications of the cone for the structure sheaf of a scheme with `WO_X` and its truncations.
/-- The sheaf $`W(\mathcal{O})` of Witt vectors of a sheaf of commutative rings {lean}`𝒪`, with its
truncations, as a cone over the tower of sheaves $`W_n(\mathcal{O})`. -/
@[expose, simps]
noncomputable def wittVectorCone (𝒪 : Sheaf J CommRingCat.{u}) :
    Cone (truncatedWittVectorTower p 𝒪) where
  pt := (sheafCompose J (CommRingCat.wittVector p)).obj 𝒪
  π :=
    { app n := (sheafCompose_map J (CommRingCat.wittVectorTruncate p n.unop)).app 𝒪
      naturality _ _ f := by
        ext U : 3
        simp only [Functor.const_obj_map]
        exact (congr_app ((CommRingCat.wittVectorCone p).w f) (𝒪.obj.obj U)).symm }

/-- The sheaf $`W(\mathcal{O})` of Witt vectors of a sheaf of commutative rings {lean}`𝒪` is the
limit of the sheaves $`W_n(\mathcal{O})` of truncated Witt vectors. -/
noncomputable def isLimitWittVectorCone (𝒪 : Sheaf J CommRingCat.{u}) :
    IsLimit (wittVectorCone p 𝒪) :=
  isLimitOfReflects (sheafToPresheaf J CommRingCat.{u}) <|
    evaluationJointlyReflectsLimits _ fun U ↦
      CommRingCat.isLimitMapConeEvaluationWittVectorCone p (𝒪.obj.obj U)

end CategoryTheory.Sheaf
