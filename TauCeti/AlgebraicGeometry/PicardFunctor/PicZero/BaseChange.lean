/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the degree-zero Picard functor

Let $`f : X \longrightarrow S` be a morphism of schemes and $`g : S' \longrightarrow S` a morphism
of bases, with base change $`f' : X' = S' \times_S X \longrightarrow S'`. The relative Picard
presheaf of $`f'` is the relative Picard presheaf of $`f` restricted to schemes over $`S'` along
{name}`CategoryTheory.Over.map` $`g`
({name}`TauCeti.AlgebraicGeometry.relativePicardPresheafBaseChangeIso`), by pullback along
$`T \times_S X \cong T \times_{S'} X'`. This file shows that the comparison preserves the degree of
a class on every field-valued fibre, and hence identifies the degree-zero parts.

For a point $`\xi : \operatorname{Spec} \Omega \longrightarrow T` of a scheme $`T` over $`S'`, the
fibres of $`X'_T` and of $`X_T` over $`\xi` are $`\operatorname{Spec} \Omega \times_{S'} X'` and
$`\operatorname{Spec} \Omega \times_S X`, which are isomorphic over $`\operatorname{Spec} \Omega`.
When $`f` is quasi-compact and separated, these fibres are quasi-compact and separated over
$`\Omega`, and the Euler-characteristic degree is invariant under this isomorphism
({name}`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso`). So the comparison
preserves the fibre degree
({forward (full := TauCeti.AlgebraicGeometry.relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app)}`relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app`),
and a class has degree zero on every geometric fibre of $`f'` exactly when its image has degree zero
on every geometric fibre of $`f`
({forward (full := TauCeti.AlgebraicGeometry.relativePicardPresheafBaseChangeIso_hom_app_mem_iff)}`relativePicardPresheafBaseChangeIso_hom_app_mem_iff`).

Base change along a geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} L` of a point
$`g : \operatorname{Spec} L \longrightarrow S` with values in a field only extends the ground field
of the fibre $`X_L = \operatorname{Spec} L \times_S X`. When $`X_L` is quasi-compact and
quasi-separated, this does not change the Euler-characteristic degree of a line bundle
({name}`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback`). So the fibre degree of a
class on $`X_L` at every geometric point is its degree over $`L`
({forward (full := TauCeti.AlgebraicGeometry.relativePicardFiberDegree_mk_eq_eulerDegree)}`relativePicardFiberDegree_mk_eq_eulerDegree`),
and the class has degree $`d` on every geometric fibre exactly when its degree over $`L` is $`d`
({forward (full := TauCeti.AlgebraicGeometry.forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq)}`forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq`).
Consequently, for $`f` quasi-compact and quasi-separated, the fibre degree of a section over any
scheme $`T` at a point $`\operatorname{Spec} \Omega \longrightarrow T` does not change when
$`\Omega` is enlarged
({forward (full := TauCeti.AlgebraicGeometry.relativePicardFiberDegree_comp)}`relativePicardFiberDegree_comp`),
so it is the fibre degree at the residue field of the image point
({forward (full := TauCeti.AlgebraicGeometry.relativePicardFiberDegree_eq_fromSpecResidueField)}`relativePicardFiberDegree_eq_fromSpecResidueField`):
it is a function on the points of $`T`, natural in $`T`
({forward (full := TauCeti.AlgebraicGeometry.relativePicardFiberDegree_fromSpecResidueField_map)}`relativePicardFiberDegree_fromSpecResidueField_map`).

For a smooth proper geometrically connected family of curves $`f`, its base change $`f'` is again
such a family, and the comparison restricts to a natural isomorphism of presheaves of
commutative groups
$`\operatorname{Pic}^0_{X'/S'} \cong \operatorname{Pic}^0_{X/S} \circ \operatorname{Over.map} g`
({forward (full := TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFunctorBaseChangeIso)}`relativePicardDegreeZeroFunctorBaseChangeIso`),
compatible with the inclusions into the relative Picard presheaves. As
{name}`CategoryTheory.Over.map` $`g` is left adjoint to {name}`CategoryTheory.Over.pullback` $`g`,
an $`S`-scheme $`P` representing $`\operatorname{Pic}^0_{X/S}` base changes to an $`S'`-scheme
$`P \times_S S'` representing $`\operatorname{Pic}^0_{X'/S'}`
({forward (full := TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFunctorBaseChangeRepresentableBy)}`relativePicardDegreeZeroFunctorBaseChangeRepresentableBy`).
For a curve over a field $`k` and a field extension $`K` of $`k`, this says that the base change to
$`K` of a $`k`-scheme representing $`\operatorname{Pic}^0` of the curve represents
$`\operatorname{Pic}^0` of the base-changed curve.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app`:
  the base change comparison of relative Picard presheaves preserves fibre degrees;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardPresheafBaseChangeIso_hom_app_mem_iff`: it
  preserves and reflects degree zero on every geometric fibre;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardFiberDegree_mk_eq_eulerDegree`,
  {forward}`TauCeti.AlgebraicGeometry.forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq`: at
  a point of $`\operatorname{Spec} L`, the fibre degree of a class on $`X_L` is its degree over
  $`L`;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardFiberDegree_comp`,
  {forward}`TauCeti.AlgebraicGeometry.relativePicardFiberDegree_eq_fromSpecResidueField`: the fibre
  degree at a field-valued point only depends on its image point;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardFiberDegree_fromSpecResidueField_map`: the fibre
  degree at the residue field of a point is natural in the scheme;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFunctorBaseChangeIso`:
  $`\operatorname{Pic}^0` of the base change of a family of curves is $`\operatorname{Pic}^0` of the
  family restricted along {name}`CategoryTheory.Over.map` $`g`;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFunctorBaseChangeIso_hom_comp_ι`: it
  is the restriction of
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativePicardPresheafBaseChangeIso`;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFunctorBaseChangeRepresentableBy`,
  {forward}`TauCeti.AlgebraicGeometry.isRepresentable_relativePicardDegreeZeroFunctor_baseChange`: a
  representing scheme of $`\operatorname{Pic}^0` base changes to a representing scheme.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Section 8.1.
* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Sections 9.2 and 9.5.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

section FiberDegree

variable [QuasiCompact f] [IsSeparated f]

/-- *The base change comparison preserves fibre degrees.* For $`f : X \longrightarrow S`
quasi-compact and separated, $`g : S' \longrightarrow S`, a scheme {lean}`T` over {lean}`S'` and a
point $`\xi : \operatorname{Spec} \Omega \longrightarrow T`, the degree on the fibre over {lean}`ξ`
of a section of $`T \mapsto \operatorname{Pic}(T \times_{S'} X') / \operatorname{Pic}(T)` is the
degree on the fibre over {lean}`ξ` of its image in
$`T \mapsto \operatorname{Pic}(T \times_S X) / \operatorname{Pic}(T)` under
{name}`relativePicardPresheafBaseChangeIso`. -/
-- Not `@[simp]`: `simp` rewrites the object `(Over.map g).op.obj T` by `Functor.op_obj`, after
-- which this left-hand side no longer matches.
theorem relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app
    {T : (Over S')ᵒᵖ} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ T.unop.left)
    (c : (relativePicardPresheaf (pullback.fst g f)).obj T) :
    relativePicardFiberDegree f (T := (Over.map g).op.obj T) ξ
        ((relativePicardPresheafBaseChangeIso f g).hom.app T c) =
      relativePicardFiberDegree (pullback.fst g f) ξ c := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [relativePicardPresheafBaseChangeIso_hom_app_mk, relativePicardFiberDegree_mk,
    relativePicardFiberDegree_mk]
  -- The two fibres `Spec Ω ×_S X` and `Spec Ω ×_{S'} X'` are isomorphic over `Spec Ω`.
  let e : pullback (ξ ≫ ((Over.map g).obj T.unop).hom) f ⟶
      pullback (ξ ≫ T.unop.hom) (pullback.fst g f) :=
    (pullback.congrHom (by simp) rfl).hom ≫
      (pullbackRightPullbackFstIso g f (ξ ≫ T.unop.hom)).inv
  have he₁ : e ≫ pullback.fst (ξ ≫ T.unop.hom) (pullback.fst g f) =
      pullback.fst (ξ ≫ ((Over.map g).obj T.unop).hom) f := by
    simp [e]
  -- The isomorphism is compatible with the maps from the fibres to `X_T` and `X'_T`.
  have he₂ : e ≫ pullback.map (ξ ≫ T.unop.hom) (pullback.fst g f) T.unop.hom (pullback.fst g f) ξ
        (𝟙 _) (𝟙 S') (by simp) (by simp) =
      pullback.map (ξ ≫ ((Over.map g).obj T.unop).hom) f ((Over.map g).obj T.unop).hom f ξ
          (𝟙 X) (𝟙 S) (by simp) (by simp) ≫
        (pullbackRightPullbackFstIso g f T.unop.hom).inv := by
    rw [Category.assoc]
    exact (fiberToBaseChange_comp_pullbackRightPullbackFstIso_inv f g ξ).symm
  let _ : (pullback (ξ ≫ ((Over.map g).obj T.unop).hom) f).Over (Spec (.of Ω)) :=
    ⟨pullback.fst _ _⟩
  let _ : (pullback (ξ ≫ T.unop.hom) (pullback.fst g f)).Over (Spec (.of Ω)) := ⟨pullback.fst _ _⟩
  -- The fibre of `X'` is quasi-compact and separated, as a base change of `f`.
  have : CompactSpace ↥(pullback (ξ ≫ T.unop.hom) (pullback.fst g f)) :=
    (quasiCompact_iff_compactSpace (pullback.fst (ξ ≫ T.unop.hom) (pullback.fst g f))).mp
      inferInstance
  have : QuasiSeparatedSpace ↥(pullback (ξ ≫ T.unop.hom) (pullback.fst g f)) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (ξ ≫ T.unop.hom) (pullback.fst g f))
  have h := LineBundleClass.eulerDegree_pullback_of_isIso (k := Ω) e he₁
    (LineBundleClass.pullback (pullback.map (ξ ≫ T.unop.hom) (pullback.fst g f) T.unop.hom
      (pullback.fst g f) ξ (𝟙 _) (𝟙 S') (by simp) (by simp)) a)
  rw [LineBundleClass.pullback_comp, he₂] at h
  rw [LineBundleClass.pullback_comp]
  exact h

/-- *The base change comparison preserves and reflects $`\operatorname{Pic}^0`.* For {lean}`f`
quasi-compact and separated, a section of
$`T \mapsto \operatorname{Pic}(T \times_{S'} X') / \operatorname{Pic}(T)` has degree zero on every
geometric fibre exactly when its image in
$`T \mapsto \operatorname{Pic}(T \times_S X) / \operatorname{Pic}(T)` under
{name}`relativePicardPresheafBaseChangeIso` does. -/
theorem relativePicardPresheafBaseChangeIso_hom_app_mem_iff
    {T : (Over S')ᵒᵖ} {c : (relativePicardPresheaf (pullback.fst g f)).obj T} :
    (relativePicardPresheafBaseChangeIso f g).hom.app T c ∈
        (relativePicardDegreeZeroSubfunctor f).obj ((Over.map g).op.obj T) ↔
      c ∈ (relativePicardDegreeZeroSubfunctor (pullback.fst g f)).obj T := by
  refine (mem_relativePicardDegreeZeroSubfunctor_obj_iff f).trans
    (Iff.trans ?_ (mem_relativePicardDegreeZeroSubfunctor_obj_iff _).symm)
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun ξ ↦ ?_
  exact Iff.of_eq (congrArg (· = 0)
    (relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app f g (T := T) ξ c))

end FiberDegree

section FieldPoint

/-- At the identity point of a field spectrum, the fibre degree is the Euler degree of
the line bundle on the fibre itself. No finiteness assumption on the fibre is needed. -/
theorem relativePicardFiberDegree_mk_id_eq_eulerDegree {K : Type u} [Field K]
    (g : Spec (.of K) ⟶ S) (a : LineBundleClass (pullback g f)) :
    relativePicardFiberDegree f (T := Opposite.op (Over.mk g)) (𝟙 _) (QuotientGroup.mk a) =
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      LineBundleClass.eulerDegree K a := by
  rw [relativePicardFiberDegree_mk]
  let γ : pullback (𝟙 (Spec (.of K)) ≫ g) f ⟶ pullback g f :=
    fiberToBaseChange f (T := Over.mk g) (𝟙 _)
  have : IsIso γ := by
    dsimp only [γ]
    rw [fiberToBaseChange_id]
    infer_instance
  let : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
  let : (pullback (𝟙 (Spec (.of K)) ≫ g) f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  have hγ : γ ≫ pullback.fst g f = pullback.fst (𝟙 (Spec (.of K)) ≫ g) f :=
    (fiberToBaseChange_fst f (T := Over.mk g) (𝟙 _)).trans (Category.comp_id _)
  exact LineBundleClass.eulerDegree_pullback_of_isIso (k := K) γ hγ a

/-- *At a field-valued point, the fibre degree is the degree on the fibre.* For a point
$`g : \operatorname{Spec} L \longrightarrow S` whose fibre $`X_L = \operatorname{Spec} L \times_S X`
is quasi-compact and quasi-separated, the degree of a line-bundle class on $`X_L` on the fibre over
any point $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} L` is its
Euler-characteristic degree {name}`LineBundleClass.eulerDegree` over {lean}`L`: extending the ground
field does not change it. -/
theorem relativePicardFiberDegree_mk_eq_eulerDegree {L : Type u} [Field L] (g : Spec (.of L) ⟶ S)
    [CompactSpace ↥(pullback g f)] [QuasiSeparatedSpace ↥(pullback g f)] {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ Spec (.of L)) (a : LineBundleClass (pullback g f)) :
    relativePicardFiberDegree f (T := Opposite.op (Over.mk g)) ξ (QuotientGroup.mk a) =
      letI : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
      LineBundleClass.eulerDegree L a := by
  let _ : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
  -- The fibre over `ξ`, written as in `relativePicardFiberDegree_mk`, is a scheme over `Ω`.
  let _ : (pullback (ξ ≫ (Opposite.op (Over.mk g)).unop.hom) f).Over (Spec (.of Ω)) :=
    ⟨pullback.fst _ _⟩
  -- Make `ξ` the morphism of spectra of a field extension `L → Ω`.
  let _ : Algebra L Ω := (Spec.preimage ξ).hom.toAlgebra
  have hξ : Spec.map (CommRingCat.ofHom (algebraMap L Ω)) = ξ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  -- The fibre over `ξ` is the base change of `X_L` along `ξ`.
  have hsnd : pullback.map (ξ ≫ g) f g f ξ (𝟙 X) (𝟙 S) (by simp) (by simp) ≫ pullback.snd g f =
      pullback.snd (ξ ≫ g) f := by
    simp
  have H : IsPullback (pullback.map (ξ ≫ g) f g f ξ (𝟙 X) (𝟙 S) (by simp) (by simp))
      (pullback.fst (ξ ≫ g) f) (pullback.fst g f)
      (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) := by
    rw [hξ]
    exact IsPullback.of_right (by rw [hsnd]; exact (IsPullback.of_hasPullback (ξ ≫ g) f).flip)
      (by simp) (IsPullback.of_hasPullback g f).flip
  exact (relativePicardFiberDegree_mk f (T := Opposite.op (Over.mk g)) ξ a).trans
    (LineBundleClass.eulerDegree_pullback H a)

/-- *Degree {lean}`d` on every geometric fibre over a field-valued point.* For a point
$`g : \operatorname{Spec} L \longrightarrow S` whose fibre $`X_L = \operatorname{Spec} L \times_S X`
is quasi-compact and quasi-separated, a line-bundle class on $`X_L` has degree {lean}`d` on the
fibre over every geometric point of $`\operatorname{Spec} L` exactly when its Euler-characteristic
degree {name}`LineBundleClass.eulerDegree` over {lean}`L` is {lean}`d`. The field {lean}`L` need not
be perfect or algebraically closed. -/
theorem forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq {L : Type u} [Field L]
    (g : Spec (.of L) ⟶ S) [CompactSpace ↥(pullback g f)] [QuasiSeparatedSpace ↥(pullback g f)]
    {d : ℤ} (a : LineBundleClass (pullback g f)) :
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ Spec (.of L)),
        relativePicardFiberDegree f (T := Opposite.op (Over.mk g)) ξ (QuotientGroup.mk a) = d) ↔
      letI : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
      LineBundleClass.eulerDegree L a = d :=
  ⟨fun h ↦ (relativePicardFiberDegree_mk_eq_eulerDegree f g _ a).symm.trans
    (h (AlgebraicClosure L) (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L))))),
    fun h _ _ _ ξ ↦ (relativePicardFiberDegree_mk_eq_eulerDegree f g ξ a).trans h⟩

variable [QuasiCompact f] [QuasiSeparated f]

/-- *The fibre degree is unchanged by extending the field of a point.* For {lean}`f` quasi-compact
and quasi-separated, a point $`\xi : \operatorname{Spec} K \longrightarrow T` with values in a field
and any morphism $`\psi : \operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} K`, the
degree of a section of $`T \mapsto \operatorname{Pic}(X_T) / \operatorname{Pic}(T)` on the fibre
over $`\psi \gg \xi` is its degree on the fibre over {lean}`ξ`. -/
@[simp]
theorem relativePicardFiberDegree_comp {T : (Over S)ᵒᵖ} {K Ω : Type u} [Field K] [Field Ω]
    (ψ : Spec (.of Ω) ⟶ Spec (.of K)) (ξ : Spec (.of K) ⟶ T.unop.left)
    (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f (ψ ≫ ξ) c = relativePicardFiberDegree f ξ c := by
  -- Both sides are fibre degrees of the restriction of `c` to the point `ξ`, viewed over `S`,
  -- which are its degree over `K`.
  let g : Over.mk (ξ ≫ T.unop.hom) ⟶ T.unop := Over.homMk ξ
  have : CompactSpace ↥(pullback (ξ ≫ T.unop.hom) f) :=
    (quasiCompact_iff_compactSpace (pullback.fst (ξ ≫ T.unop.hom) f)).mp inferInstance
  have : QuasiSeparatedSpace ↥(pullback (ξ ≫ T.unop.hom) f) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (ξ ≫ T.unop.hom) f)
  have h₁ := relativePicardFiberDegree_map f g.op ψ c
  have h₂ := relativePicardFiberDegree_map f g.op (𝟙 _) c
  rw [Category.id_comp] at h₂
  generalize (relativePicardPresheaf f).map g.op c = c' at h₁ h₂
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c'
  exact h₁.symm.trans
    (((relativePicardFiberDegree_mk_eq_eulerDegree f (ξ ≫ T.unop.hom) ψ a).trans
      (relativePicardFiberDegree_mk_eq_eulerDegree f (ξ ≫ T.unop.hom) (𝟙 _) a).symm).trans h₂)

/-- *The fibre degree only depends on the image point.* For {lean}`f` quasi-compact and
quasi-separated, the degree of a section of
$`T \mapsto \operatorname{Pic}(X_T) / \operatorname{Pic}(T)` on the fibre over a point
$`\xi : \operatorname{Spec} \Omega \longrightarrow T` with values in a field is its degree on the
fibre over the residue field of the image of {lean}`ξ`. -/
theorem relativePicardFiberDegree_eq_fromSpecResidueField {T : (Over S)ᵒᵖ} {Ω : Type u}
    [Field Ω] (ξ : Spec (.of Ω) ⟶ T.unop.left) (p : Spec (.of Ω))
    (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f ξ c =
      relativePicardFiberDegree f (T.unop.left.fromSpecResidueField (ξ p)) c := by
  have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω _ ξ
  rw [show p = IsLocalRing.closedPoint Ω from Subsingleton.elim _ _]
  calc relativePicardFiberDegree f ξ c
      = relativePicardFiberDegree f (Spec.map (T.unop.left.descResidueField
          (Scheme.stalkClosedPointTo ξ)) ≫ T.unop.left.fromSpecResidueField
            (ξ (IsLocalRing.closedPoint Ω))) c := by rw [h]
    _ = _ := relativePicardFiberDegree_comp f _ _ c

/-- *Naturality of the fibre degree at a point.* For {lean}`f` quasi-compact and quasi-separated, a
morphism $`\varphi : T \longrightarrow T'` in {lean}`(Over S)ᵒᵖ`, that is a morphism
{lean}`φ.unop : T' ⟶ T` of schemes over {lean}`S`, and a point {lean}`t` of {lean}`T'`, the fibre
degree at the residue field of {lean}`t` of the pullback to {lean}`T'` of a section over {lean}`T`
is the fibre degree of that section at the residue field of {lean}`φ.unop.left t`. -/
@[simp]
theorem relativePicardFiberDegree_fromSpecResidueField_map {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (t : T'.unop.left) (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f (T'.unop.left.fromSpecResidueField t)
        ((relativePicardPresheaf f).map φ c) =
      relativePicardFiberDegree f (T.unop.left.fromSpecResidueField (φ.unop.left t)) c := by
  obtain ⟨p⟩ : Nonempty (Spec (T'.unop.left.residueField t)) := inferInstance
  have hp : (T'.unop.left.fromSpecResidueField t ≫ φ.unop.left) p = φ.unop.left t := by simp
  calc _ = relativePicardFiberDegree f (T'.unop.left.fromSpecResidueField t ≫ φ.unop.left) c :=
        relativePicardFiberDegree_map f φ _ c
    _ = relativePicardFiberDegree f (T.unop.left.fromSpecResidueField
          ((T'.unop.left.fromSpecResidueField t ≫ φ.unop.left) p)) c :=
        relativePicardFiberDegree_eq_fromSpecResidueField f _ p c
    _ = _ := by rw [hp]

end FieldPoint

section Smooth

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- *Base change of the degree-zero Picard functor.* For a smooth proper geometrically connected
family of curves $`f : X \longrightarrow S` and $`g : S' \longrightarrow S`, the degree-zero Picard
functor $`\operatorname{Pic}^0_{X'/S'}` of the base change $`X' = S' \times_S X \longrightarrow S'`
is $`\operatorname{Pic}^0_{X/S}` restricted to schemes over {lean}`S'` along {lean}`Over.map g`. The
isomorphism is the restriction of {name}`relativePicardPresheafBaseChangeIso`, that is pullback
along $`T \times_S X \cong T \times_{S'} X'`
({forward}`relativePicardDegreeZeroFunctorBaseChangeIso_hom_comp_ι`).
-/
def relativePicardDegreeZeroFunctorBaseChangeIso :
    relativePicardDegreeZeroFunctor (pullback.fst g f) ≅
      (Over.map g).op ⋙ relativePicardDegreeZeroFunctor f where
  hom := relativePicardDegreeZeroFunctor.lift f (H := (Over.map g).op)
    (relativePicardDegreeZeroFunctorι (pullback.fst g f) ≫
      (relativePicardPresheafBaseChangeIso f g).hom) fun _ c ↦
        (relativePicardPresheafBaseChangeIso_hom_app_mem_iff f g).mpr
          (relativePicardDegreeZeroFunctorι_app_mem _ c)
  inv := relativePicardDegreeZeroFunctor.lift (pullback.fst g f) (H := 𝟭 _)
    (Functor.whiskerLeft (Over.map g).op (relativePicardDegreeZeroFunctorι f) ≫
      (relativePicardPresheafBaseChangeIso f g).inv) fun T c ↦
        (relativePicardPresheafBaseChangeIso_hom_app_mem_iff f g).mp <| by
          -- Membership is transported across the inverse of the full base change comparison.
          change (relativePicardPresheafBaseChangeIso f g).hom.app T
              ((relativePicardPresheafBaseChangeIso f g).inv.app T
                ((relativePicardDegreeZeroFunctorι f).app _ c)) ∈ _
          rw [Iso.inv_hom_id_app_apply]
          exact relativePicardDegreeZeroFunctorι_app_mem f c
  hom_inv_id := by
    ext1
    simp
  inv_hom_id := by
    ext1
    simp

/-- The base change isomorphism of $`\operatorname{Pic}^0` sends a section {lean}`c` of
$`\operatorname{Pic}^0_{X'/S'}` to the section of $`\operatorname{Pic}^0_{X/S}` whose underlying
relative Picard class is the image of {lean}`c` under {name}`relativePicardPresheafBaseChangeIso`.
-/
-- Not `@[simp]`: `simp` rewrites the functor composite in the implicit type arguments of the
-- left-hand side by `Functor.comp_obj`, so it is not in simp-normal form.
theorem relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app
    {T : (Over S')ᵒᵖ} (c : (relativePicardDegreeZeroFunctor (pullback.fst g f)).obj T) :
    (relativePicardDegreeZeroFunctorι f).app (.op ((Over.map g).obj T.unop))
        ((relativePicardDegreeZeroFunctorBaseChangeIso f g).hom.app T c) =
      (relativePicardPresheafBaseChangeIso f g).hom.app T
        ((relativePicardDegreeZeroFunctorι (pullback.fst g f)).app T c) :=
  relativePicardDegreeZeroFunctorι_app_lift_app f (H := (Over.map g).op) _ _ T c

/-- The inverse base change isomorphism of $`\operatorname{Pic}^0` sends a section {lean}`c` of
$`\operatorname{Pic}^0_{X/S}` over the {lean}`S`-scheme underlying {lean}`T` to the section of
$`\operatorname{Pic}^0_{X'/S'}` whose underlying relative Picard class is the image of {lean}`c`
under the inverse of {name}`relativePicardPresheafBaseChangeIso`. -/
-- Not `@[simp]`: `simp` rewrites the functor composite in the implicit type arguments of the
-- left-hand side by `Functor.comp_obj`, so it is not in simp-normal form.
theorem relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_inv_app
    {T : (Over S')ᵒᵖ}
    (c : ((Over.map g).op ⋙ relativePicardDegreeZeroFunctor f).obj T) :
    (relativePicardDegreeZeroFunctorι (pullback.fst g f)).app T
        ((relativePicardDegreeZeroFunctorBaseChangeIso f g).inv.app T c) =
      (relativePicardPresheafBaseChangeIso f g).inv.app T
        ((relativePicardDegreeZeroFunctorι f).app (.op ((Over.map g).obj T.unop)) c) :=
  relativePicardDegreeZeroFunctorι_app_lift_app (pullback.fst g f) (H := 𝟭 _) _ _ T c

/-- The base change isomorphism of $`\operatorname{Pic}^0` is the restriction of the base change
isomorphism of the relative Picard presheaves. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroFunctorBaseChangeIso_hom_comp_ι :
    (relativePicardDegreeZeroFunctorBaseChangeIso f g).hom ≫
        Functor.whiskerLeft (Over.map g).op (relativePicardDegreeZeroFunctorι f) =
      relativePicardDegreeZeroFunctorι (pullback.fst g f) ≫
        (relativePicardPresheafBaseChangeIso f g).hom :=
  relativePicardDegreeZeroFunctor.lift_comp_ι f (H := (Over.map g).op) _ _

/-- The inverse base change isomorphism of $`\operatorname{Pic}^0` is the restriction of the inverse
base change isomorphism of the relative Picard presheaves. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroFunctorBaseChangeIso_inv_comp_ι :
    (relativePicardDegreeZeroFunctorBaseChangeIso f g).inv ≫
        relativePicardDegreeZeroFunctorι (pullback.fst g f) =
      Functor.whiskerLeft (Over.map g).op (relativePicardDegreeZeroFunctorι f) ≫
        (relativePicardPresheafBaseChangeIso f g).inv :=
  relativePicardDegreeZeroFunctor.lift_comp_ι' (pullback.fst g f) _ _

/-- *A representing scheme of $`\operatorname{Pic}^0` base changes to a representing scheme.* For a
smooth proper geometrically connected family of curves $`f : X \longrightarrow S`, if the
{lean}`S`-scheme {lean}`P` represents $`\operatorname{Pic}^0_{X/S}`, then $`P_{S'} = P \times_S S'`
represents $`\operatorname{Pic}^0_{X'/S'}` of the base change
$`X' = S' \times_S X \longrightarrow S'`. -/
def relativePicardDegreeZeroFunctorBaseChangeRepresentableBy {P : Over S}
    (e : (relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat).RepresentableBy P) :
    (relativePicardDegreeZeroFunctor (pullback.fst g f) ⋙ forget CommGrpCat).RepresentableBy
      ((Over.pullback g).obj P) :=
  ((Over.mapPullbackAdj g).representableByComp e).ofIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (relativePicardDegreeZeroFunctorBaseChangeIso f g).symm _)

/-- If $`\operatorname{Pic}^0_{X/S}` of a smooth proper geometrically connected family of curves is
representable, so is $`\operatorname{Pic}^0` of its base change along any
$`g : S' \longrightarrow S`. -/
theorem isRepresentable_relativePicardDegreeZeroFunctor_baseChange
    [(relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat).IsRepresentable] :
    (relativePicardDegreeZeroFunctor (pullback.fst g f) ⋙ forget CommGrpCat).IsRepresentable :=
  (relativePicardDegreeZeroFunctorBaseChangeRepresentableBy f g
    (Functor.representableBy _)).isRepresentable

end Smooth

end

end TauCeti.AlgebraicGeometry
