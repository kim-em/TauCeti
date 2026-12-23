/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
public import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed
import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Sites.LocallyBijective
import scripts.DocRoles

set_option doc.verso true

/-!
# The points of the relative Picard sheaf over the base

For a morphism of schemes $`f : X \longrightarrow S`, the group $`\operatorname{Pic}_{X/S}(S)` of
sections of the relative Picard fppf sheaf over $`S` itself
({forward}`TauCeti.AlgebraicGeometry.picardSheafPoints`) receives a homomorphism from the Picard
group of $`X` ({forward}`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass`), sending a
line bundle to its class.

When $`S = \operatorname{Spec} k` and $`X` is a curve without a rational point, this homomorphism
need not be surjective: an element of $`\operatorname{Pic}_{X/k}(k)` is a line-bundle class given
only fppf-locally on $`\operatorname{Spec} k`, which need not come from a line bundle on $`X`. For
the pointless real conic, $`\operatorname{Pic}(X) = 2\mathbb{Z}` while
$`\operatorname{Pic}_{X/\mathbb{R}}(\mathbb{R}) = \mathbb{Z}`. When $`X` is a smooth proper
geometrically integral curve over $`k`, the elements of $`\operatorname{Pic}_{X/k}(k)` are the
$`k`-rational divisor classes of $`X` (Poonen–Stoll, Section 2); this file proves no such divisor
comparison.

The homomorphism is injective for an integral scheme universally closed and quasi-separated over a
field ({forward}`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_injective`), so
$`\operatorname{Pic}(X)` is a subgroup of the $`k`-points $`\operatorname{Pic}_{X/k}(k)` of the
relative Picard sheaf. An element of $`\operatorname{Pic}(X)` that vanishes in
$`\operatorname{Pic}_{X/k}(k)` is trivial on some fppf cover of $`\operatorname{Spec} k`, hence on
$`X_K` for a field $`K` over a point of the cover; and under these hypotheses, a line bundle that
becomes trivial after a field extension is trivial
({name}`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_injective`). The scheme need not be
smooth or geometrically integral, and no dimension bound or cohomological finiteness assumption is
needed.

A rational point removes the obstruction to surjectivity. If the fibre
$`X_k = \operatorname{Spec} k \times_S X` over a field-valued point
$`\operatorname{Spec} k \longrightarrow S` is integral, universally closed and quasi-separated over
$`k` and has a $`k`-rational point, then the $`k`-valued sections of the relative Picard sheaf are
exactly the line-bundle classes on $`X_k`
({forward}`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivOfSection`). Indeed the
rational point rigidifies line bundles on every base change of $`X_k`, so the relative Picard
presheaf of $`X_k \longrightarrow \operatorname{Spec} k` is already an fppf sheaf
({name}`TauCeti.AlgebraicGeometry.isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms`),
and the relative Picard sheaf of $`X_k` over $`k` is that of $`X` over $`S` restricted to schemes
over $`\operatorname{Spec} k`
({name}`TauCeti.AlgebraicGeometry.relativePicardFppfSheafBaseChangeIso`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.picardSheafPoints`: the group $`\operatorname{Pic}_{X/S}(S)`;
* {forward}`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass`: the homomorphism
  $`\operatorname{Pic}(X) \to \operatorname{Pic}_{X/S}(S)`;
* {forward}`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_injective`: it is
  injective for an integral scheme universally closed and quasi-separated over a field;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_injective`: more generally, at a
  field-valued point $`\operatorname{Spec} k \longrightarrow S` whose fibre is integral, universally
  closed and quasi-separated over $`k`, the map
  $`\operatorname{Pic}(X_k) / \operatorname{Pic}(\operatorname{Spec} k) \to \operatorname{Pic}_{X/S}(\operatorname{Spec} k)`
  is injective;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_bijective_of_section`: it is
  bijective when moreover the fibre has a $`k`-rational point;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivOfSection`: in that case
  $`\operatorname{Pic}_{X/S}(\operatorname{Spec} k)` is the Picard group $`\operatorname{Pic}(X_k)`
  of the fibre;
* {forward}`TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_bijective_of_isAlgClosed`: at a
  geometric point $`\operatorname{Spec} K \longrightarrow S`, with $`K` algebraically closed, this
  map is bijective for every $`f`, since every fppf cover of $`\operatorname{Spec} K` splits; so
  every section of $`\operatorname{Pic}_{X/S}` over $`\operatorname{Spec} K` is the class of a line
  bundle on the fibre
  ({forward}`TauCeti.AlgebraicGeometry.exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed`).

## References

* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
* B. Poonen, M. Stoll, _The Cassels–Tate pairing on polarized abelian varieties_, Ann. of Math.
  150 (1999), Section 2.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The group $`\operatorname{Pic}_{X/S}(S)` of sections over {lean}`S` of the relative Picard fppf
sheaf of $`f : X \longrightarrow S`. For $`S = \operatorname{Spec} k` these are the $`k`-points
$`\operatorname{Pic}_{X/k}(k)` of the relative Picard sheaf, which need not be classes of line
bundles on {lean}`X` when {lean}`X` has no rational point; for a smooth proper geometrically
integral curve over $`k` they are its $`k`-rational divisor classes. -/
-- Exposed so that the sections of the relative Picard sheaf over `S` are its elements.
@[expose]
def picardSheafPoints : AddCommGrpCat.{u + 1} :=
  (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S)))

/-- The points are the sections of the relative Picard fppf sheaf over the identity of the base. -/
lemma picardSheafPoints_eq :
    picardSheafPoints f = (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))) := rfl

/-- If a represented section of the relative Picard presheaf over {lean}`T` vanishes in the relative
Picard sheaf, then for every point {lean}`t` of {lean}`T` there are a field $`K` and a $`K`-point
$`\psi : \operatorname{Spec} K \longrightarrow T` through {lean}`t` over which its line-bundle class
becomes trivial on the fibre $`\operatorname{Spec} K \times_S X`. -/
theorem exists_pullback_eq_one_of_relativePicardToFppfSheaf_eq_zero {T : (Over S)ᵒᵖ}
    {a : LineBundleClass (pullback T.unop.hom f)}
    (ha : (relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a) = 0)
    (t : T.unop.left) :
    ∃ (K : Type u) (_ : Field K) (ψ : Spec (.of K) ⟶ T.unop.left),
      t ∈ Set.range ψ ∧ LineBundleClass.pullback
        ((Over.pullback f).map (Over.homMk ψ : Over.mk (ψ ≫ T.unop.hom) ⟶ T.unop)).left a = 1 := by
  -- The represented section vanishes on an fppf covering sieve of `T`.
  have hc := Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over S)
    (relativePicardToFppfSheaf f) (relativePicardAddPresheafMk f T a) 0 (by rwa [map_zero])
  rw [GrothendieckTopology.mem_over_iff] at hc
  -- Some member `g : U ⟶ T` of this fppf covering sieve has a point `u` over `t`; pass to the
  -- residue field of `u`.
  obtain ⟨U, g, hg, u, hu⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hc t
  let ψ : Spec (.of (U.residueField u)) ⟶ T.unop.left := U.fromSpecResidueField u ≫ g
  have hψ : (Sieve.overEquiv T.unop (Presheaf.equalizerSieve
      (relativePicardAddPresheafMk f T a) 0)) ψ :=
    Sieve.downward_closed _ hg _
  rw [Sieve.overEquiv_iff, Presheaf.equalizerSieve_apply, map_zero,
    relativePicardAddPresheaf_map_mk, relativePicardAddPresheafMk_eq_zero_iff] at hψ
  obtain ⟨p⟩ : Nonempty (Spec (U.residueField u)) := inferInstance
  have hψt : ψ p = t := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hu
  refine ⟨_, inferInstance, ψ, ⟨_, hψt⟩, ?_⟩
  -- Every line bundle on the spectrum of a field is trivial, so the class on the fibre is trivial.
  obtain ⟨b, hb⟩ := hψ
  rw [Subsingleton.elim (α := LineBundleClass (Spec (.of (U.residueField u)))) b 1, map_one] at hb
  exact hb.symm

/-- *Field-valued points of the relative Picard sheaf.* If
$`g : \operatorname{Spec} k \longrightarrow S` is a point of {lean}`S` with values in a field and
the fibre $`X_k = \operatorname{Spec} k \times_S X` is integral, universally closed and
quasi-separated over {lean}`k`, then the canonical map
$`\operatorname{Pic}(X_k) / \operatorname{Pic}(\operatorname{Spec} k) \to \operatorname{Pic}_{X/S}(\operatorname{Spec} k)`
is injective. -/
theorem relativePicardToFppfSheaf_app_injective {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)
    [IsIntegral (pullback g f)] [UniversallyClosed (pullback.fst g f)]
    [QuasiSeparated (pullback.fst g f)] :
    Function.Injective ((relativePicardToFppfSheaf f).app (op (Over.mk g))) := by
  rw [injective_iff_map_eq_zero ((relativePicardToFppfSheaf f).app (op (Over.mk g))).hom]
  intro x hx
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ x
  -- `a` becomes trivial on the fibre over some `K`-point of `Spec k`, a base change of `X_k`.
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstance
  obtain ⟨K, _, ψ, -, hψ⟩ := exists_pullback_eq_one_of_relativePicardToFppfSheaf_eq_zero f hx s
  have H := Over.isPullback_pullback_map_left f
    (Over.homMk ψ : Over.mk (ψ ≫ g) ⟶ Over.mk g)
  have ha : a = 1 := LineBundleClass.pullback_injective (X := pullback g f)
    (fX := pullback.fst g f) (T := Spec (.of K)) H (by rw [hψ, LineBundleClass.pullback_one])
  rw [ha, relativePicardAddPresheafMk_one]

section RationalPoint

variable {k : Type u} [Field k] (g : Spec (.of k) ⟶ S) [IsIntegral (pullback g f)]
  [UniversallyClosed (pullback.fst g f)] [QuasiSeparated (pullback.fst g f)]
  (σ : Spec (.of k) ⟶ pullback g f) (hσ : σ ≫ pullback.fst g f = 𝟙 _)

include hσ in
/-- *Field-valued points of the relative Picard sheaf, with a rational point.* If
$`g : \operatorname{Spec} k \longrightarrow S` is a point of {lean}`S` with values in a field whose
fibre $`X_k = \operatorname{Spec} k \times_S X` is integral, universally closed and quasi-separated
over {lean}`k` and has a {lean}`k`-rational point {lean}`σ`, then the canonical map
$`\operatorname{Pic}(X_k) / \operatorname{Pic}(\operatorname{Spec} k) \to \operatorname{Pic}_{X/S}(\operatorname{Spec} k)`
is bijective. Without the rational point it need not be surjective: for the pointless real conic,
$`\operatorname{Pic}(X) = 2\mathbb{Z}` while
$`\operatorname{Pic}_{X/\mathbb{R}}(\mathbb{R}) = \mathbb{Z}`. -/
theorem relativePicardToFppfSheaf_app_bijective_of_section :
    Function.Bijective ((relativePicardToFppfSheaf f).app (op (Over.mk g))) := by
  refine ⟨relativePicardToFppfSheaf_app_injective f g, ?_⟩
  -- Rigidified along `σ`, the relative Picard presheaf of `X_k ⟶ Spec k` is an fppf sheaf.
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms
    (pullback.fst g f) σ hσ (hasTrivialRigidifiedAutomorphisms_of_universallyClosed _ σ hσ)
  -- Its sections over `Spec k` map onto those of the relative Picard sheaf of `X` over `g`,
  -- through the base change of the relative Picard sheaves along `g`.
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativePicardToFppfSheaf_comp_baseChangeIso_hom f g) (op (Over.mk (𝟙 _))))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app] at h
  have hsurj : Function.Surjective ((relativePicardToFppfSheaf f).app
      ((Over.map g).op.obj (op (Over.mk (𝟙 _))))) := fun y ↦ by
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso
      ((relativePicardToFppfSheaf (pullback.fst g f)).app (op (Over.mk (𝟙 _))) ≫
        (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op (Over.mk (𝟙 _))))).2 y
    rw [ConcreteCategory.comp_apply, h] at hx
    exact ⟨_, hx⟩
  have e : (Over.map g).obj (Over.mk (𝟙 (Spec (.of k)))) = Over.mk g :=
    congrArg Over.mk (Category.id_comp g)
  rwa [Functor.op_obj, e] at hsurj

/-- *The relative Picard sheaf at a field-valued point with a rational point.* If
$`g : \operatorname{Spec} k \longrightarrow S` is a point of {lean}`S` with values in a field whose
fibre $`X_k = \operatorname{Spec} k \times_S X` is integral, universally closed and quasi-separated
over {lean}`k` and has a {lean}`k`-rational point {lean}`σ`, then the sections of the relative
Picard fppf sheaf of {lean}`X` over {lean}`g`, written multiplicatively, form the Picard group of
$`X_k`. The inverse sends a line-bundle class to its section
({forward}`relativePicardFppfSheafObjMulEquivOfSection_symm_apply`). -/
def relativePicardFppfSheafObjMulEquivOfSection :
    Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) ≃*
      LineBundleClass (pullback g f) :=
  have : Subsingleton (LineBundleClass (op (Over.mk g)).unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of k))))
  -- The sheafification map at `g`, read on `Pic(X_k) / Pic(Spec k)` written additively, is
  -- bijective; invert it and identify `Pic(X_k) / Pic(Spec k)` with `Pic(X_k)`.
  let e : Additive ((relativePicardPresheaf f).obj (op (Over.mk g))) ≃+
      (relativePicardFppfSheaf f).obj.obj (op (Over.mk g)) :=
    ((eqToIso (relativePicardAddPresheaf_eq f).symm).app _).addCommGroupIsoToAddEquiv.trans
      (AddEquiv.ofBijective ((relativePicardToFppfSheaf f).app (op (Over.mk g))).hom
        (relativePicardToFppfSheaf_app_bijective_of_section f g σ hσ))
  e.toMultiplicative.symm.trans ((MulEquiv.multiplicativeAdditive _).trans
    (relativePicardPresheafObjMulEquiv f (op (Over.mk g))))

/-- The inverse of {name}`relativePicardFppfSheafObjMulEquivOfSection` sends a line-bundle class on
$`X_k` to the image of the section it represents under the canonical map to the sheafification. -/
@[simp]
lemma relativePicardFppfSheafObjMulEquivOfSection_symm_apply (a : LineBundleClass (pullback g f)) :
    (relativePicardFppfSheafObjMulEquivOfSection f g σ hσ).symm a =
      Multiplicative.ofAdd ((relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) a)) := by
  have : Subsingleton (LineBundleClass (op (Over.mk g)).unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of k))))
  rw [relativePicardAddPresheafMk_eq]
  simp only [relativePicardFppfSheafObjMulEquivOfSection, MulEquiv.symm_trans_apply]
  rw [relativePicardPresheafObjMulEquiv_symm_apply]
  -- Both sides apply the same additive maps to the class of `a`.
  rfl

/-- {name}`relativePicardFppfSheafObjMulEquivOfSection` sends a section of the relative Picard sheaf
over {lean}`g` to a line-bundle class on $`X_k` whose image under the canonical map to the
sheafification is that section. -/
@[simp]
lemma relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection
    (s : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f
        (op (Over.mk g)) (relativePicardFppfSheafObjMulEquivOfSection f g σ hσ s)) = s.toAdd := by
  refine Multiplicative.ofAdd.injective ?_
  rw [← relativePicardFppfSheafObjMulEquivOfSection_symm_apply f g σ hσ, MulEquiv.symm_apply_apply,
    ofAdd_toAdd]

end RationalPoint

section GeometricPoint

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- *The relative Picard sheaf at a geometric point.* For a morphism
$`g : \operatorname{Spec} K \longrightarrow S` from the spectrum of an algebraically closed field,
the map
$`\operatorname{Pic}(X_K) / \operatorname{Pic}(\operatorname{Spec} K) \to \operatorname{Pic}_{X/S}(\operatorname{Spec} K)`
to the relative Picard fppf sheaf is bijective, since every fppf cover of $`\operatorname{Spec} K`
splits. -/
theorem relativePicardToFppfSheaf_app_bijective_of_isAlgClosed (g : Spec (.of K) ⟶ S) :
    Function.Bijective ((relativePicardToFppfSheaf f).app (op (Over.mk g))) := by
  have hg := Scheme.eq_top_of_mem_fppfTopology_over_of_isAlgClosed K g
  have := (Presheaf.isLocallySurjective_iff_whisker_forget (Scheme.fppfTopology.over S)
    (relativePicardToFppfSheaf f)).1 inferInstance
  exact ⟨Presheaf.injective_app_of_isLocallyInjective (Scheme.fppfTopology.over S)
      (Functor.whiskerRight (relativePicardToFppfSheaf f) (forget _)) hg,
    Presheaf.surjective_app_of_isLocallySurjective (Scheme.fppfTopology.over S)
      (Functor.whiskerRight (relativePicardToFppfSheaf f) (forget _)) hg⟩

/-- Over a geometric point $`g : \operatorname{Spec} K \longrightarrow S`, every section of the
relative Picard fppf sheaf is the class of a line bundle on the fibre
$`\operatorname{Spec} K \times_S X`. -/
theorem exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed (g : Spec (.of K) ⟶ S)
    (σ : (relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) :
    ∃ a : LineBundleClass (pullback g f),
      (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) a) = σ := by
  obtain ⟨c, rfl⟩ := (relativePicardToFppfSheaf_app_bijective_of_isAlgClosed f g).2 σ
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ c
  exact ⟨a, rfl⟩

end GeometricPoint

namespace picardSheafPoints

/-- The homomorphism $`\operatorname{Pic}(X) \to \operatorname{Pic}_{X/S}(S)` sending the class of a
line bundle on {lean}`X` to its section of the relative Picard sheaf. It is the image of the class
on $`X \cong S \times_S X` in $`\operatorname{Pic}(X) / \operatorname{Pic}(S)`, followed by the
canonical map to the sheafification. -/
def ofLineBundleClass : Additive (LineBundleClass X) →+ picardSheafPoints f :=
  ((relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))).hom.comp <|
    AddMonoidHom.mk'
      (fun a ↦ relativePicardAddPresheafMk f _
        (LineBundleClass.pullback (pullback.snd (𝟙 S) f) a.toMul))
      fun a b ↦ by rw [toMul_add, LineBundleClass.pullback_mul, relativePicardAddPresheafMk_mul]

/-- The section of the relative Picard sheaf attached to a line-bundle class on {lean}`X` is the
image of its pullback to $`S \times_S X` under the canonical map to the sheafification. -/
lemma ofLineBundleClass_apply (a : Additive (LineBundleClass X)) :
    ofLineBundleClass f a = (relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))
      (relativePicardAddPresheafMk f (op (Over.mk (𝟙 S)))
        (LineBundleClass.pullback (pullback.snd (𝟙 S) f) a.toMul)) :=
  (rfl)

/-- Line-bundle classes pulled back from the base vanish in the relative Picard sheaf. -/
@[simp]
lemma ofLineBundleClass_pullback (b : LineBundleClass S) :
    ofLineBundleClass f (Additive.ofMul (LineBundleClass.pullback f b)) = 0 := by
  rw [ofLineBundleClass_apply, toMul_ofMul, LineBundleClass.pullback_comp, ← pullback.condition,
    ← LineBundleClass.pullback_comp, LineBundleClass.pullback_id]
  exact (congrArg ((relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S))))
    (relativePicardAddPresheafMk_pullback_fst f (op (Over.mk (𝟙 S))) b)).trans (map_zero _)

/-- Restricting the section attached to a line bundle on {lean}`X` to {lean}`T` gives the class of
its pullback to $`X_T = T \times_S X`. -/
lemma map_ofLineBundleClass {T : (Over S)ᵒᵖ} (φ : op (Over.mk (𝟙 S)) ⟶ T)
    (a : Additive (LineBundleClass X)) :
    (relativePicardFppfSheaf f).obj.map φ (ofLineBundleClass f a) =
      (relativePicardToFppfSheaf f).app T
        (relativePicardAddPresheafMk f T
          (LineBundleClass.pullback (pullback.snd T.unop.hom f) a.toMul)) := by
  rw [ofLineBundleClass_apply, ← ConcreteCategory.comp_apply,
    ← (relativePicardToFppfSheaf f).naturality, ConcreteCategory.comp_apply,
    relativePicardAddPresheaf_map_mk, LineBundleClass.pullback_comp]
  simp only [Over.Hom.left, Over.pullback_map_left]
  apply congrArg ((relativePicardToFppfSheaf f).app T)
  apply congrArg (relativePicardAddPresheafMk f T)
  exact congrArg (LineBundleClass.pullback · a.toMul) (pullback.lift_snd _ _ _)

/-- If the class of a line bundle on {lean}`X` vanishes in $`\operatorname{Pic}_{X/S}(S)`, then for
every point of {lean}`S` there are a field $`K` and a $`K`-point
$`\psi : \operatorname{Spec} K \longrightarrow S` through it over which the line bundle becomes
trivial on the fibre $`\operatorname{Spec} K \times_S X`. -/
theorem exists_pullback_eq_one_of_ofLineBundleClass_eq_zero {a : LineBundleClass X}
    (ha : ofLineBundleClass f (Additive.ofMul a) = 0) (s : S) :
    ∃ (K : Type u) (_ : Field K) (ψ : Spec (.of K) ⟶ S),
      s ∈ Set.range ψ ∧ LineBundleClass.pullback (pullback.snd ψ f) a = 1 := by
  rw [ofLineBundleClass_apply, toMul_ofMul] at ha
  obtain ⟨K, _, (ψ : Spec (.of K) ⟶ S), hs, hψ⟩ :=
    exists_pullback_eq_one_of_relativePicardToFppfSheaf_eq_zero f ha s
  refine ⟨K, inferInstance, ψ, hs, ?_⟩
  have key : LineBundleClass.pullback (pullback.snd (ψ ≫ 𝟙 S) f) a = 1 := by
    rw [← hψ, LineBundleClass.pullback_comp]
    simp only [Over.Hom.left, Over.pullback_map_left]
    exact congrArg (LineBundleClass.pullback · a) (pullback.lift_snd _ _ _).symm
  rwa [Category.comp_id] at key

/-- *The Picard group embeds in the {lean}`k`-points of the relative Picard sheaf.* For an integral
scheme {lean}`X` universally closed and quasi-separated over a field {lean}`k` (for instance
proper), the homomorphism $`\operatorname{Pic}(X) \to \operatorname{Pic}_{X/k}(k)` is injective,
even without a rational point. No dimension bound or cohomological finiteness assumption is needed;
the map need not be surjective. -/
theorem ofLineBundleClass_injective {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsIntegral X] [UniversallyClosed f] [QuasiSeparated f] :
    Function.Injective (ofLineBundleClass f) := by
  rw [injective_iff_map_eq_zero, Additive.forall]
  intro a ha
  -- `a` becomes trivial on the fibre over some `K`-point of `Spec k`, a base change of `X`.
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstance
  obtain ⟨K, _, ψ, -, hψ⟩ := exists_pullback_eq_one_of_ofLineBundleClass_eq_zero _ ha s
  rw [ofMul_eq_zero]
  exact LineBundleClass.pullback_injective (IsPullback.of_hasPullback ψ f).flip
    (by rw [hψ, LineBundleClass.pullback_one])

end picardSheafPoints

end

end TauCeti.AlgebraicGeometry
