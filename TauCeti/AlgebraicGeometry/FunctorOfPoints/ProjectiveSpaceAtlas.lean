/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart

import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.Ideal.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard atlas of projective space

Projective $`d`-space over a commutative ring $`k` ({name}`TauCeti.CommAlgCat.projSpace` applied to
$`k` and $`\operatorname{Fin}(d + 1)`) sends a $`k`-algebra $`A` to the unimodular vectors in
$`A^{d+1}` modulo $`A^x`. Its $`i`-th standard chart is the polynomial ring $`k[X_1, \ldots, X_d]`
with the point $`[X_1 : \ldots : 1 : \ldots : X_d]`, the $`1` in place $`i`: the map it gives from
$`h_{k[X]}` sends $`a \in A^d` to the point with coordinate $`1` in place $`i` and $`a` elsewhere.
This map is injective, and its image is the open locus where the $`i`-th coordinate is a unit. Every
point with values in a field has a unit coordinate, and two points $`[v]`, $`[w]` agree exactly
where the minors $`v_a w_b - w_a v_b` vanish, so the $`d + 1` standard charts form an atlas of
dimension $`d` ({name}`TauCeti.FunctorOfPoints.HasAtlas`).

## Main definitions and results

* {forward}`TauCeti.CommAlgCat.projSpace.presheaf` applied to $`k` and $`\iota`: projective space
  indexed by $`\iota` as a presheaf on the affine site of $`k`, with
  {forward (full := TauCeti.CommAlgCat.projSpace.presheaf_map_op)}`presheaf_map_op` and
  {forward (full := TauCeti.CommAlgCat.projSpace.inductionOn_presheaf)}`inductionOn_presheaf`.
* {forward}`TauCeti.CommAlgCat.projSpace.isSeparated`: projective space indexed by any $`\iota` is
  separated; the parallel for the functor on rings is
  {name (scope := "TauCeti.Algebra.Category.Ring.Projective.Space")}`TauCeti.projSpace.exists_ideal_map_eq_map_iff_le_ker`.
* {forward}`TauCeti.CommAlgCat.projSpace.affineChart` applied to $`k` and $`i`: the $`i`-th standard
  chart, an étale chart of dimension $`d`, with
  {forward (full := TauCeti.CommAlgCat.projSpace.affineChart_R)}`affineChart_R`,
  {forward (full := TauCeti.CommAlgCat.projSpace.affineChart_coord)}`affineChart_coord` and
  {forward (full := TauCeti.CommAlgCat.projSpace.affineChart_pt)}`affineChart_pt`; its locus is the
  locus where the $`i`-th coordinate is a unit
  ({forward}`TauCeti.CommAlgCat.projSpace.mem_locus_affineChart_obj_iff`).
* {forward}`TauCeti.CommAlgCat.projSpace.hasAtlas`: the standard charts form an atlas of dimension
  $`d`.

## References

* grh-lean, https://github.com/lsernau/grh-lean (revision [72fead1][grhlean-72fead1]), file
  [src/Lib/Cohomology/PointClass/ProjectiveSpace.lean][ProjectiveSpace] (declarations
  New.Variety.projSpace.affineChart, New.Variety.projSpace.hasAtlas); Apache 2.0, Copyright 2026
  Anthropic, PBC.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ProjectiveSpace]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/PointClass/ProjectiveSpace.lean
-/

public section

open CategoryTheory Opposite TauCeti.FunctorOfPoints

universe u v

namespace TauCeti.CommAlgCat.projSpace

variable (k : Type u) [CommRing k]

/-- Projective space indexed by {lean}`ι` over {lean}`k` as a presheaf on the affine site
{lean}`(CommAlgCat k)ᵒᵖ`. -/
abbrev presheaf (ι : Type v) : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (max v u) :=
  unopUnop _ ⋙ projSpace.{u} k ι

/-- The presheaf of projective space acts on morphisms as projective space does. -/
@[simp]
lemma presheaf_map_op {ι : Type v} {A : _root_.CommAlgCat.{u} k}
    {Y : (_root_.CommAlgCat.{u} k)ᵒᵖ} (φ : Y ⟶ op A) (x : (projSpace.{u} k ι).obj A) :
    (presheaf k ι).map φ.op x = (projSpace.{u} k ι).map φ.unop x :=
  rfl

/-- Induction principle for points of the presheaf of projective space, whose values are those of
projective space. -/
@[elab_as_elim]
theorem inductionOn_presheaf {ι : Type v} {A : _root_.CommAlgCat.{u} k}
    {motive : (presheaf k ι).obj (op (op A)) → Prop} (x : (presheaf k ι).obj (op (op A)))
    (h : ∀ (v : ι → A) (hv : Ideal.span (Set.range v) = ⊤), motive (mk v hv)) : motive x :=
  inductionOn x h

/-- *Projective space is separated.* Two points $`[v]` and $`[w]` agree after $`\varphi` exactly
when $`\varphi` kills the minors $`v_a w_b - w_a v_b`. -/
theorem isSeparated (ι : Type v) :
    (projSpace.{u} k ι).IsSeparated (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat) := by
  refine Functor.isSeparated_iff.2 fun A x y ↦ ?_
  induction x using inductionOn with | h v hv =>
  induction y using inductionOn with | h w hw =>
  refine ⟨⨆ (a) (b), Ideal.span {v a * w b - w a * v b}, fun B φ ↦ ?_⟩
  rw [map_mk, map_mk, mk_eq_mk_iff_forall_mul_eq_mul]
  simp [iSup_le_iff, Ideal.span_le, RingHom.mem_ker, sub_eq_zero]

variable {k} {d : ℕ}

/-- The points that come from the point $`[X_1 : \ldots : 1 : \ldots : X_d]` over the polynomial
ring are the affine points at {lean}`i`. -/
private lemma exists_map_affinePoint_X_eq_iff (i : Fin (d + 1)) {A : _root_.CommAlgCat.{u} k}
    (x : (projSpace.{u} k (Fin (d + 1))).obj A) :
    (∃ φ : _root_.CommAlgCat.of k (MvPolynomial (Fin d) k) ⟶ A,
      (projSpace.{u} k (Fin (d + 1))).map φ (affinePoint i MvPolynomial.X) = x) ↔
      ∃ a, affinePoint i a = x := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨_, (map_affinePoint φ i _).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨_root_.CommAlgCat.ofHom (MvPolynomial.aeval a), ?_⟩
    rw [map_affinePoint, affinePoint_inj]
    ext j
    simp

/-- The {lean}`i`-th standard chart of projective {lean}`d`-space: the polynomial ring
$`k[X_1, \ldots, X_d]` with the point that has coordinate $`1` in place {lean}`i` and the variables
elsewhere. -/
@[expose] noncomputable def affineChart (i : Fin (d + 1)) :
    EtaleChart (presheaf k (Fin (d + 1))) d where
  R := _root_.CommAlgCat.of k (MvPolynomial (Fin d) k)
  coord := MvPolynomial.X
  etale_aeval := by
    rw [MvPolynomial.aeval_X_left]
    exact RingHom.Etale.of_bijective Function.bijective_id
  pt := affinePoint i MvPolynomial.X
  isOpenImmersion := by
    refine ⟨fun X φ ψ h ↦ ?_, (isOpenSubfunctor_iff _).2 fun A x ↦ ?_⟩
    · -- `h` compares `(presheaf k _).map φ.op` and `(presheaf k _).map ψ.op` at the chart point,
      -- which are `(projSpace k _).map φ.unop` and `(projSpace k _).map ψ.unop` by definition.
      have h' : affinePoint i _ = affinePoint i _ :=
        (map_affinePoint φ.unop i _).symm.trans (h.trans (map_affinePoint ψ.unop i _))
      rw [affinePoint_inj] at h'
      exact Quiver.Hom.unop_inj (_root_.CommAlgCat.hom_ext
        (MvPolynomial.algHom_ext fun j ↦ congrFun h' j))
    · induction x using inductionOn_presheaf with | h v hv =>
      refine ⟨Ideal.span {v i}, fun B φ ↦ ?_⟩
      rw [presheaf_map_op, map_mk, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_eq_top]
      refine Iff.trans ?_ (exists_affinePoint_eq_mk_iff i (v := φ.hom ∘ v)
        (Ideal.span_range_comp_eq_top φ.hom.toRingHom hv))
      rw [← exists_map_affinePoint_X_eq_iff]
      -- Membership in the range of the chart's Yoneda map is, by definition, the existence of a
      -- `ψ` sending the chart point to the given point.
      exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.unop, hψ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ.op, hψ⟩⟩

/-- The algebra of the {lean}`i`-th standard chart is the polynomial ring in {lean}`d` variables. -/
@[simp]
lemma affineChart_R (i : Fin (d + 1)) :
    (affineChart (k := k) i).R = _root_.CommAlgCat.of k (MvPolynomial (Fin d) k) :=
  rfl

/-- The coordinates of the {lean}`i`-th standard chart are the variables. -/
@[simp]
lemma affineChart_coord (i : Fin (d + 1)) : (affineChart (k := k) i).coord = MvPolynomial.X :=
  rfl

/-- The point of the {lean}`i`-th standard chart has coordinate $`1` in place {lean}`i` and the
variables elsewhere. -/
@[simp]
lemma affineChart_pt (i : Fin (d + 1)) :
    (affineChart (k := k) i).pt = affinePoint i MvPolynomial.X :=
  rfl

/-- A point $`[v]` lies in the locus of the {lean}`i`-th standard chart exactly when its
{lean}`i`-th coordinate is a unit. -/
theorem mem_locus_affineChart_obj_iff (i : Fin (d + 1)) {A : _root_.CommAlgCat.{u} k}
    {v : Fin (d + 1) → A} (hv : Ideal.span (Set.range v) = ⊤) :
    mk v hv ∈ (affineChart i).locus.obj (op (op A)) ↔ IsUnit (v i) := by
  rw [EtaleChart.mem_locus_obj_iff, ← exists_affinePoint_eq_mk_iff i hv]
  simp only [presheaf_map_op, Quiver.Hom.unop_op, affineChart_pt]
  exact exists_map_affinePoint_X_eq_iff i _

variable (k d)

/-- *Projective space has an atlas.* The $`d + 1` standard charts form an atlas of dimension
{lean}`d` of projective {lean}`d`-space: every point with values in a field has a unit coordinate.
-/
theorem hasAtlas : HasAtlas (presheaf k (Fin (d + 1))) d where
  isSeparated := isSeparated k _
  exists_finite_charts := by
    refine ⟨Set.range affineChart, Set.finite_range _, fun K hK x ↦ ?_⟩
    let := hK.toField
    induction x using inductionOn_presheaf with | h v hv =>
    obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp
      (TauCeti.Module.isUnimodular_pi_iff_span_range_eq_top.mpr hv)
    exact ⟨affineChart i, ⟨i, rfl⟩, (mem_locus_affineChart_obj_iff i hv).2 hi⟩

end TauCeti.CommAlgCat.projSpace
