/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The connecting map of the mapping cocone of an epimorphism

Let $`0 \longrightarrow X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow 0` be a short
exact sequence $`S` of cochain complexes in an abelian category. The first map lifts to the mapping
cocone of the second, $`\ell : X_1 \longrightarrow \operatorname{mappingCocone}(S.g)`, and this
lift is a quasi-isomorphism
({name}`CochainComplex.mappingCocone.quasiIso_lift_of_shortExact`). This file proves that
$`\mathcal{l}` also carries the connecting map of the short exact sequence to the connecting map of
the cocone, with no sign.

The connecting map of the cocone $`\operatorname{mappingCocone}(\varphi)` of
$`\varphi : K \longrightarrow L` is the map on cohomology
$`H^n(L) \longrightarrow H^{n+1}(\operatorname{mappingCocone}(\varphi))` induced by the third
morphism $`L \longrightarrow \operatorname{mappingCocone}(\varphi)[1]` of the triangle
$`\operatorname{triangle}(\varphi)`. In components this morphism is the inclusion
$`\operatorname{inr}(\varphi)`, a cocycle of degree $`1`, so the connecting map sends the class of a
cocycle $`b` of $`L` to the class of $`\operatorname{inr}(b)`
({forward}`CochainComplex.mappingCocone.liftCycles_homologyπ_shiftMap_triangle_mor₃`).

For the short exact sequence, let $`b` be a cocycle of $`X_3`, $`b'` a lift of $`b` to $`X_2` and
$`a` the cocycle of $`X_1` with $`f(a) = d(b')`, where $`f` is the first map of $`S`, so that the
connecting map of $`S` sends $`[b]` to $`[a]`. In the cocone,
$`d(\operatorname{inl}(b')) = \operatorname{inl}(d(b')) - \operatorname{inr}(g(b')) = \ell(a) - \operatorname{inr}(b)`
({name}`CochainComplex.mappingCocone.inl_v_d`). Hence $`\mathcal{l} a` and $`\operatorname{inr}(b)`
are cohomologous, and

$`\ell_*(\delta_S [b]) = [\operatorname{inr}(b)]`

({forward}`CochainComplex.mappingCocone.δ_comp_homologyMap_lift`). In the relative coordinates
$`(a, b) \mapsto \operatorname{inl}(a) - \operatorname{inr}(b)` of
{name (scope := "TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Relative")}`CochainComplex.mappingCocone.relativeCoordinates`,
the cocycle $`\operatorname{inr}(b)` is $`(0, -b)`
({name (scope := "TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Relative")}`CochainComplex.mappingCocone.relativeCoordinates_inr_v`),
so its class is $`-[(0, b)]`. Hence for a surjection of complexes, such as the restriction of
cochains to a subspace, the lift identifies the connecting map of the sequence with the connecting
map $`\delta [b] = -[(0, b)]` of the relative complex. Equivalently, the long exact homology
sequence of the triangle {name}`CochainComplex.mappingCocone.triangle` of the map
{name}`CategoryTheory.ShortComplex.g` of $`S` in the homotopy category has connecting map the
connecting map of $`S` followed by $`\ell_*`
({forward}`CochainComplex.mappingCocone.homologySequenceδ_triangle`).

This is dual to Mathlib's {name}`CochainComplex.mappingCone.homologySequenceδ_triangleh`, which
compares the mapping cone of the monomorphism {name}`CategoryTheory.ShortComplex.f` of $`S` with
$`X_3`.

## Main results

* {forward}`CochainComplex.mappingCocone.liftCycles_homologyπ_shiftMap_triangle_mor₃`: the
  connecting map of the cocone sends $`[b]` to $`[\operatorname{inr}(b)]`.
* {forward}`CochainComplex.mappingCocone.liftCycles_homologyπ_δ_homologyMap_lift`,
  {forward}`CochainComplex.mappingCocone.δ_comp_homologyMap_lift`: the lift $`\mathcal{l}` carries
  the connecting map of $`S` to the connecting map of the cocone.
* {forward}`CochainComplex.mappingCocone.homologySequenceδ_triangle`: the same statement for the
  homology sequence of the triangle in the homotopy category.
* {forward}`CochainComplex.mappingCocone.moduleCat_homologyMap_lift_δ_homologyπ`: for complexes of
  modules, the same statement on the class of a cycle.

## References

* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in
  Mathematics 82, Springer, 1982, Chapter I, §6 (the relative de Rham complex as a mapping cocone
  and its connecting map).
-/

public section

open CategoryTheory Category Limits HomologicalComplex Preadditive

namespace CochainComplex.mappingCocone

open HomComplex

section Abelian

variable {C : Type*} [Category* C] [Abelian C]

/-- The connecting map of the mapping cocone, the map on cohomology induced by the third morphism of
{lean}`mappingCocone.triangle φ`, sends the class of a cocycle {lean}`x` of {lean}`L` to the class
of {lean}`x ≫ (inr φ).val.v n₀ n₁ h`. -/
@[reassoc]
lemma liftCycles_homologyπ_shiftMap_triangle_mor₃ {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    {A : C} (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) (x : A ⟶ L.X n₀) (hx : x ≫ L.d n₀ n₁ = 0) :
    L.liftCycles x n₁ (by simp [h]) hx ≫ L.homologyπ n₀ ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
          (triangle φ).mor₃ n₀ n₁ (by lia) =
      (mappingCocone φ).liftCycles (x ≫ (inr φ).val.v n₀ n₁ h) (n₁ + 1) (by simp)
          (comp_inr_v_d_eq_zero φ n₀ n₁ (n₁ + 1) h rfl x hx) ≫
        (mappingCocone φ).homologyπ n₁ := by
  dsimp [Functor.shiftMap, homologyFunctor_shift]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    (mappingCocone φ).liftCycles_shift_homologyπ_assoc _ _ _ _ n₁ (by lia) (n₁ + 1) (by simp),
    Iso.inv_hom_id_app]
  simp only [assoc, triangle_mor₃_f_shiftFunctorObjXIso_hom φ n₀ n₁ h]
  -- The identity is that of `((homologyFunctor C _ 0).shift n₁).obj _`, which is the homology
  -- of the cocone only up to unfolding `homologyFunctor_shift`.
  erw [comp_id]

variable {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)
include hS

/-- For a short exact sequence {lean}`S`, the lift {lean}`S.X₁ ⟶ mappingCocone S.g` of {lean}`S.f`
carries the connecting map of {lean}`S` to the connecting map of the cocone: the image of
$`\delta [x]` is the class of {lean}`x ≫ (inr S.g).val.v n₀ n₁ h`. -/
@[reassoc]
lemma liftCycles_homologyπ_δ_homologyMap_lift {A : C} (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (x : A ⟶ S.X₃.X n₀) (hx : x ≫ S.X₃.d n₀ n₁ = 0) :
    S.X₃.liftCycles x n₁ (by simp [h]) hx ≫ S.X₃.homologyπ n₀ ≫ hS.δ n₀ n₁ h ≫
        HomologicalComplex.homologyMap (lift S.g S.f 0 (by simp)) n₁ =
      (mappingCocone S.g).liftCycles (x ≫ (inr S.g).val.v n₀ n₁ h) (n₁ + 1) (by simp)
          (comp_inr_v_d_eq_zero S.g n₀ n₁ (n₁ + 1) h rfl x hx) ≫
        (mappingCocone S.g).homologyπ n₁ := by
  have hS₀ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS n₀
  have hS₁ := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS n₁
  have : Epi (S.g.f n₀) := hS₀.epi_g
  have : Mono (S.map (eval C (ComplexShape.up ℤ) n₁)).f := hS₁.mono_f
  -- Lift `x` to `x₂` in `S.X₂` after a refinement `π`, and write `d x₂ = S.f x₁`.
  obtain ⟨A', π, hπ, x₂, hx₂⟩ := surjective_up_to_refinements_of_epi (S.g.f n₀) x
  have hdx₂ : (x₂ ≫ S.X₂.d n₀ n₁) ≫ S.g.f n₁ = 0 := by
    rw [assoc, ← S.g.comm, ← reassoc_of% hx₂, hx, comp_zero]
  let x₁ : A' ⟶ S.X₁.X n₁ := hS₁.exact.lift (x₂ ≫ S.X₂.d n₀ n₁) hdx₂
  have hx₁ : x₁ ≫ S.f.f n₁ = x₂ ≫ S.X₂.d n₀ n₁ := hS₁.exact.lift_f _ hdx₂
  -- In the cocone, `ℓ x₁ = π ≫ x ≫ inr + d (inl x₂)`.
  have key : x₁ ≫ (lift S.g S.f 0 (by simp)).f n₁ =
      (π ≫ x) ≫ (inr S.g).val.v n₀ n₁ h +
        (x₂ ≫ (inl S.g).v n₀ n₀ (add_zero n₀)) ≫ (mappingCocone S.g).d n₀ n₁ := by
    apply ext_to S.g n₁ n₀ (by lia)
    · simp [inl_v_d S.g n₀ n₁ h, hx₁]
    · simp [inl_v_d S.g n₀ n₁ h, reassoc_of% hx₂]
  rw [← cancel_epi π, HomologicalComplex.comp_liftCycles_assoc,
    reassoc_of% (hS.δ_eq n₀ n₁ h (π ≫ x) _ x₂ hx₂.symm x₁ hx₁ (n₁ + 1) (by simp)),
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    HomologicalComplex.comp_liftCycles_assoc]
  -- The two cycles differ by the boundary of `inl x₂`.
  have hπx : (π ≫ x) ≫ S.X₃.d n₀ n₁ = 0 := by rw [assoc, hx, comp_zero]
  have hsplit : (mappingCocone S.g).liftCycles (x₁ ≫ (lift S.g S.f 0 (by simp)).f n₁) (n₁ + 1)
        (by simp) (by rw [key, add_comp, comp_inr_v_d_eq_zero S.g n₀ n₁ (n₁ + 1) h rfl _ hπx,
          zero_add, assoc, d_comp_d, comp_zero]) =
      (mappingCocone S.g).liftCycles ((π ≫ x) ≫ (inr S.g).val.v n₀ n₁ h) (n₁ + 1) (by simp)
          (comp_inr_v_d_eq_zero S.g n₀ n₁ (n₁ + 1) h rfl _ hπx) +
        (mappingCocone S.g).liftCycles
          ((x₂ ≫ (inl S.g).v n₀ n₀ (add_zero n₀)) ≫ (mappingCocone S.g).d n₀ n₁) (n₁ + 1)
          (by simp) (by rw [assoc, d_comp_d, comp_zero]) := by
    rw [← cancel_mono ((mappingCocone S.g).iCycles n₁)]
    simp only [add_comp, HomologicalComplex.liftCycles_i, key]
  rw [hsplit, add_comp, HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary _ _ _ _
    (x₂ ≫ (inl S.g).v n₀ n₀ (add_zero n₀)) rfl, add_zero]
  simp only [assoc]

/-- For a short exact sequence {lean}`S`, the lift {lean}`S.X₁ ⟶ mappingCocone S.g` of {lean}`S.f`
carries the connecting map of {lean}`S` to the connecting map of the cocone, the map on cohomology
induced by the third morphism of {lean}`mappingCocone.triangle S.g`. -/
theorem δ_comp_homologyMap_lift (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    hS.δ n₀ n₁ h ≫ HomologicalComplex.homologyMap (lift S.g S.f 0 (by simp)) n₁ =
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (triangle S.g).mor₃ n₀ n₁ (by lia) := by
  rw [← cancel_epi (S.X₃.homologyπ n₀)]
  have hid : 𝟙 (S.X₃.cycles n₀) =
      S.X₃.liftCycles (S.X₃.iCycles n₀) n₁ (by simp [h]) (by simp) := by
    rw [← cancel_mono (S.X₃.iCycles n₀), HomologicalComplex.liftCycles_i, id_comp]
  rw [← id_comp (S.X₃.homologyπ n₀), hid, assoc, assoc,
    liftCycles_homologyπ_δ_homologyMap_lift hS n₀ n₁ h,
    liftCycles_homologyπ_shiftMap_triangle_mor₃]

/-- The connecting map of the homology sequence of the triangle {lean}`mappingCocone.triangle S.g`
in the homotopy category is the connecting map of the short exact sequence {lean}`S` followed by the
lift {lean}`S.X₁ ⟶ mappingCocone S.g`. This is dual to Mathlib's
{name}`CochainComplex.mappingCone.homologySequenceδ_triangleh`. -/
lemma homologySequenceδ_triangle (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj (triangle S.g))
          n₀ n₁ h =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n₀).hom.app _ ≫
        hS.δ n₀ n₁ h ≫ HomologicalComplex.homologyMap (lift S.g S.f 0 (by simp)) n₁ ≫
          (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n₁).inv.app _ := by
  rw [homologySequenceδ_quotient_mapTriangle_obj, reassoc_of% δ_comp_homologyMap_lift hS n₀ n₁ h]
  -- The two sides differ only in writing `(triangle S.g).obj₃` and `.obj₁` for `S.X₃` and the
  -- mapping cocone, which `mappingCocone.triangle` unfolds to.
  rfl

end Abelian

section ModuleCat

universe v u

variable {R : Type u} [Ring R] {S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ)}
  (hS : S.ShortExact)
include hS

/-- For a short exact sequence {lean}`S` of cochain complexes of modules, the lift
{lean}`S.X₁ ⟶ mappingCocone S.g` of {lean}`S.f` carries the image under the connecting map of the
class of a cycle {lean}`z` of {lean}`S.X₃` to the class of
{lean}`(inr S.g).val.v n₀ n₁ h (S.X₃.iCycles n₀ z)`. This is
{name}`CochainComplex.mappingCocone.liftCycles_homologyπ_δ_homologyMap_lift` on elements. -/
lemma moduleCat_homologyMap_lift_δ_homologyπ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)
    (z : S.X₃.cycles n₀) :
    homologyMap (lift S.g S.f 0 (by simp)) n₁ (hS.δ n₀ n₁ h (S.X₃.homologyπ n₀ z)) =
      (mappingCocone S.g).homologyπ n₁ ((mappingCocone S.g).moduleCatCyclesMk
        ((inr S.g).val.v n₀ n₁ h (S.X₃.iCycles n₀ z)) (n₁ + 1) (by simp) (by
          rw [← ModuleCat.comp_apply, inr_v_d S.g n₀ n₁ (n₁ + 1) h rfl]
          simp [S.X₃.moduleCat_d_iCycles_apply])) := by
  -- Apply the morphism form to the inclusion `x` of the kernel of the differential, at `z`.
  let x : ModuleCat.of R (LinearMap.ker (S.X₃.d n₀ n₁).hom) ⟶ S.X₃.X n₀ :=
    ModuleCat.ofHom (LinearMap.ker (S.X₃.d n₀ n₁).hom).subtype
  have hx : x ≫ S.X₃.d n₀ n₁ = 0 := by
    ext w
    exact w.property
  have key := ConcreteCategory.congr_hom
    (liftCycles_homologyπ_δ_homologyMap_lift hS n₀ n₁ h x hx)
    ⟨S.X₃.iCycles n₀ z, LinearMap.mem_ker.mpr (S.X₃.moduleCat_d_iCycles_apply n₀ n₁ z)⟩
  simp only [ConcreteCategory.comp_apply] at key
  -- The cycles lifted from `x` and from `x ≫ inr` at `z` are `z` and the cycle `inr z`.
  rw [(S.X₃.moduleCat_iCycles_injective n₀ (by
      rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]; simp [x]) :
        S.X₃.liftCycles x n₁ _ hx _ = z)] at key
  refine key.trans (congrArg _ ((mappingCocone S.g).moduleCat_iCycles_injective n₁ ?_))
  rw [iCycles_moduleCatCyclesMk, ← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]
  simp [x]

end ModuleCat

end CochainComplex.mappingCocone
