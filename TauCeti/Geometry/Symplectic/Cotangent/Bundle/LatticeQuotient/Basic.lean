/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Geometry.Manifold.Quotient.Descent
public import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Lagrangian.Fibration
public import TauCeti.Geometry.Symplectic.Manifold.Quotient
public import TauCeti.Topology.FiberBundle.Countable
public import TauCeti.Topology.FiberBundle.Separation
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Instances.ZMultiples
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient of a cotangent bundle by the lattice of a coframe

Let $`\alpha : \iota \to \operatorname{SmoothForm}(I, B, \mathbb{R}, 1)` be one-forms on a manifold
$`B` whose values form a basis of every cotangent space, that is, whose sections form a global frame
of $`T\cdot B` in the sense of Mathlib's {name}`IsLocalFrameOn` on {name}`Set.univ`. At each point
$`x` the integer combinations $`\sum_i k_i \, \alpha_i(x)` form a full lattice $`\Lambda_x` in
$`T^*_x B`, and the integer vectors $`k : \iota \to \mathbb{Z}` act on $`T\cdot B` by translating
each fibre by $`\sum_i k_i \, \alpha_i` ({forward}`TauCeti.CotangentBundle.latticeForm` applied to α
and k). This file constructs the quotient

$`T^*B/\Lambda` =
{forward_lean (ns := TauCeti.CotangentBundle)}`TauCeti.CotangentBundle.LatticeQuotient α hα`

and shows that its projection to $`B` is a proper submersion with compact connected fibres, which
are Lagrangian when the $`\alpha i` are closed.

* The translation action of {name}`Multiplicative` applied to $`\iota \to \mathbb{Z}` on $`T\cdot B`
  (on the type synonym {forward}`TauCeti.CotangentBundle.LatticeCover` applied to α and hα) is
  smooth and free, and it is properly discontinuous because the coordinates of a covector in the
  frame depend continuously on the covector and are shifted by $`k`. So when $`B` is a Hausdorff
  manifold modelled on a finite-dimensional space, $`T\cdot B/\Lambda` is a smooth manifold and the
  orbit map {forward}`TauCeti.CotangentBundle.LatticeQuotient.mk` is a local diffeomorphism.
* The bundle projection descends to a proper submersion
  {forward}`TauCeti.CotangentBundle.LatticeQuotient.proj` applied to hα, $`T\cdot B/\Lambda \to B`.
  Its fibre over $`x` is the image of the unit cube under
  $`c \mapsto [x, \sum_i c_i \, \alpha_i(x)]`, so it is compact and connected.
* If the forms $`\alpha i` are closed, every translation preserves the canonical symplectic form
  $`\omega = -d\lambda`
  ({name}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff`),
  so $`\omega` descends to a symplectic form on $`T\cdot B/\Lambda`
  ({forward}`TauCeti.CotangentBundle.LatticeQuotient.symplecticForm`). Since the fibres of
  $`T\cdot B \to B` are Lagrangian ({name}`TauCeti.CotangentBundle.isLagrangian_ker_mfderiv_proj`),
  so are the fibres of $`T\cdot B/\Lambda \to B`. The section $`x \mapsto [\beta x]` of
  $`T\cdot B/\Lambda` defined by a one-form $`\beta` is Lagrangian exactly when $`\beta` is closed;
  in particular the zero section descends to a Lagrangian section.

This is the canonical model of action-angle theory for a period lattice spanned by global closed
one-forms, such as the differentials of global action coordinates.

## Main definitions

* {forward}`TauCeti.CotangentBundle.latticeForm` applied to α and k: the integer combination
  $`\sum_i k_i \, \alpha_i`.
* {forward}`TauCeti.CotangentBundle.latticeTranslate` applied to α and k: the translation of the
  fibres of $`T\cdot B` by it.
* {forward}`TauCeti.CotangentBundle.coord` applied to hα: the coordinates of a covector in a frame
  $`\alpha` of one-forms over a set $`U`.
* {forward}`TauCeti.CotangentBundle.LatticeCover` applied to α and hα: the cotangent bundle, with
  the translation action of {name}`Multiplicative` applied to $`\iota \to \mathbb{Z}`.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient` applied to α and hα: its orbit space
  $`T\cdot B/\Lambda`.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.mk`,
  {forward}`TauCeti.CotangentBundle.LatticeQuotient.proj`: the quotient map
  $`T\cdot B \to T\cdot B/\Lambda` and the projection $`T\cdot B/\Lambda \to B`.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.lift`: the map out of $`T\cdot B/\Lambda`
  descended from a map on $`T\cdot B` invariant under the lattice translations.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.symplecticForm`: the descended symplectic form.

## Main results

* {forward}`TauCeti.CotangentBundle.mpullback_latticeTranslate_symplecticForm_apply`: a lattice
  translation preserves $`\omega` at the covectors over points where the $`\alpha i` are closed.
* {forward}`TauCeti.CotangentBundle.exists_mem_Icc_eq_latticeTranslate`: over the domain of a frame,
  every covector is a lattice translate of a covector with coordinates in the unit cube.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.mk_eq_mk_iff`: two covectors have the same class
  exactly when they differ by a lattice vector.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.isLocalDiffeomorph_mk`: the quotient map is a
  local diffeomorphism.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.isSubmersionOfComplement_proj`,
  {forward}`TauCeti.CotangentBundle.LatticeQuotient.isProperMap_proj`: the projection is a proper
  submersion.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.isCompact_proj_preimage_singleton`,
  {forward}`TauCeti.CotangentBundle.LatticeQuotient.isConnected_proj_preimage_singleton`: its fibres
  are compact and connected.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.mpullback_mk_symplecticForm`,
  {forward}`TauCeti.CotangentBundle.LatticeQuotient.isSymplectic_symplecticForm`: the descended form
  pulls back to $`\omega` and is symplectic.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.isLagrangian_ker_mfderiv_proj`: the fibres of
  the projection are Lagrangian.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.isLagrangianTorusFibration_proj`: the projection
  is a regular Lagrangian torus fibration.
* {forward}`TauCeti.CotangentBundle.LatticeQuotient.isLagrangianMap_mk_comp_section_iff`: the
  section defined by a one-form is Lagrangian exactly when the form is closed.

## References

* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706 (the period lattice $`\Lambda \subset T\cdot B` and the torus bundle $`T\cdot B/\Lambda`).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {ι : Type*} [Fintype ι]

/-! ### Integer combinations of one-forms -/

/-- The integer combination {lean}`∑ i, k i • α i` of a finite family of one-forms. Translating the
fibres of $`T\cdot B` by these forms is the action of the lattice spanned by the $`\alpha i`. -/
def latticeForm (α : ι → SmoothForm I B ℝ 1) (k : ι → ℤ) : SmoothForm I B ℝ 1 :=
  ∑ i, (k i : ℝ) • α i

/-- The covector of {lean}`latticeForm α k` at {lean}`x` is the integer combination of the covectors
of the $`\alpha i` at {lean}`x`. -/
@[simp]
theorem degreeOneEquiv_latticeForm_apply (α : ι → SmoothForm I B ℝ 1) (k : ι → ℤ) (x : B) :
    SmoothForm.degreeOneEquiv (latticeForm α k) x =
      ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) x := by
  simp only [latticeForm, map_sum, map_smul]
  rw [← ContMDiffSection.coeAddHom_apply, map_sum, Finset.sum_apply]
  simp

/-- The exterior derivative of an integer combination of one-forms is the same combination of
their exterior derivatives. -/
theorem mextDerivₗ_latticeForm (α : ι → SmoothForm I B ℝ 1) (k : ι → ℤ) :
    mextDerivₗ I 1 (latticeForm α k) = ∑ i, (k i : ℝ) • mextDerivₗ I 1 (α i) := by
  simp only [latticeForm, map_sum, map_smul]

/-- Integer combinations of closed one-forms are closed. -/
theorem isClosed_latticeForm {α : ι → SmoothForm I B ℝ 1} (hclosed : ∀ i, (α i).IsClosed)
    (k : ι → ℤ) : (latticeForm α k).IsClosed := by
  rw [latticeForm, SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (hclosed i), smul_zero]

variable {α : ι → SmoothForm I B ℝ 1}

/-- The map $`(x, c) \mapsto \sum_i c_i \, \alpha_i(x)` is smooth. -/
theorem contMDiff_sum_smul :
    ContMDiff (I.prod 𝓘(ℝ, ι → ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q : B × (ι → ℝ) ↦ (⟨q.1, ∑ i, q.2 i • SmoothForm.degreeOneEquiv (α i) q.1⟩ :
        CotangentBundle I B)) :=
  ContMDiff.sum_sectionAlong _ _ contMDiff_fst fun i _ ↦
    ContMDiff.smul_totalSpace (a := fun q : B × (ι → ℝ) ↦ q.2 i)
      (g := fun q : B × (ι → ℝ) ↦ (⟨q.1, SmoothForm.degreeOneEquiv (α i) q.1⟩ :
        CotangentBundle I B))
      ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).contMDiff.comp contMDiff_snd)
      ((SmoothForm.degreeOneEquiv (α i)).contMDiff.comp contMDiff_fst)

variable (α) in
/-- The translation of the fibres of $`T\cdot B` by the integer combination {lean}`latticeForm α k`
of the one-forms $`\alpha i`, as a diffeomorphism of $`T\cdot B`. -/
def latticeTranslate (k : ι → ℤ) :
    CotangentBundle I B ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ CotangentBundle I B :=
  vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (latticeForm α k))
    (SmoothForm.degreeOneEquiv (latticeForm α k)).contMDiff

variable (α) in
/-- The translation by {lean}`latticeForm α k` is the fibre translation by the covectors of this
one-form. -/
theorem latticeTranslate_def (k : ι → ℤ) :
    latticeTranslate α k =
      vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv (latticeForm α k))
        (SmoothForm.degreeOneEquiv (latticeForm α k)).contMDiff :=
  (rfl)

variable (α) in
/-- The translation by {lean}`latticeForm α k` sends a covector $`p` over $`x` to
$`p + \sum_i k_i \, \alpha_i(x)`. -/
theorem latticeTranslate_apply (k : ι → ℤ) (z : CotangentBundle I B) :
    latticeTranslate α k z =
      ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) z.proj⟩ := by
  rw [latticeTranslate, vectorBundleTranslateDiffeomorph_apply, degreeOneEquiv_latticeForm_apply]

/-- *Lattice translations preserve the canonical symplectic form where the frame is closed.* At a
covector over a point where the exterior derivatives of the one-forms $`\alpha i` vanish, the
translation by {lean}`latticeForm α k` pulls the canonical symplectic form $`\omega = -d\lambda`
back to itself.
-/
theorem mpullback_latticeTranslate_symplecticForm_apply {z : CotangentBundle I B}
    (hz : ∀ i, (mextDerivₗ I 1 (α i)).val z.proj = 0) (k : ι → ℤ) :
    (SmoothForm.mpullback _ (latticeTranslate α k).contMDiff (symplecticForm I B)).val z =
      (symplecticForm I B).val z := by
  rw [latticeTranslate_def]
  refine mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_apply_eq_self _ ?_
  have hz' (i : ι) : mextDeriv (α i).val z.proj = 0 := by simpa using hz i
  simpa [hz'] using congrArg (fun β : SmoothForm I B ℝ 2 ↦ β.val z.proj)
    (mextDerivₗ_latticeForm α k)

/-! ### Coordinates of covectors in a frame of one-forms -/

section Coord

variable {U : Set B}

omit [Fintype ι] in
/-- The coordinates $`c` of a covector $`p = \sum_i c_i \, \alpha_i(x)` in a frame {lean}`α` of
$`T\cdot B` over a set {lean}`U`. They are meaningful for covectors over points of {lean}`U`. -/
def coord (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) U)
    (z : CotangentBundle I B) : ι → ℝ :=
  fun i ↦ hα.coeff i z.proj z.snd

omit [Fintype ι] in
/-- The coordinate {lean}`i` of a covector is its coefficient {lean}`i` in the frame. -/
@[simp]
theorem coord_apply
    (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) U)
    (z : CotangentBundle I B) (i : ι) : coord hα z i = hα.coeff i z.proj z.snd :=
  (rfl)

omit [Fintype ι] in
/-- Over an open set carrying a frame, the coordinates of a covector in the frame depend
continuously on the covector. -/
theorem continuousOn_coord [FiniteDimensional ℝ E]
    (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) U)
    (hU : IsOpen U) : ContinuousOn (coord hα) (TotalSpace.proj ⁻¹' U) :=
  continuousOn_pi.mpr fun i ↦ hα.continuousOn_coeff_totalSpace hU i

omit [Fintype ι] in
/-- Over a point of the domain of the frame, two covectors with the same coordinates are equal. -/
theorem eq_of_coord_eq [Finite ι]
    (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) U)
    {x : B} (hx : x ∈ U) {u v : TangentSpace I x →L[ℝ] ℝ}
    (h : coord hα ⟨x, u⟩ = coord hα ⟨x, v⟩) : u = v :=
  hα.eq_of_coeff_eq (t := fun _ ↦ u) (t' := fun _ ↦ v) hx fun i ↦ by
    simpa only [coord_apply] using congrFun h i

/-- Over a point of the domain of the frame, translating by the lattice vector of {lean}`k` shifts
the coordinates by {lean}`k`. -/
theorem coord_add_sum
    (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) U)
    {x : B} (hx : x ∈ U) (p : TangentSpace I x →L[ℝ] ℝ) (k : ι → ℤ) :
    coord hα ⟨x, p + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) x⟩ =
      coord hα ⟨x, p⟩ + fun i ↦ (k i : ℝ) := by
  funext i
  simp only [coord, map_add, hα.coeff_sum_smul hx, Pi.add_apply]

/-- Over a point of the domain of the frame, every covector is the translate by an integer vector
of a covector whose coordinates lie in the unit cube: the fractional parts of its coordinates. -/
theorem exists_mem_Icc_eq_latticeTranslate
    (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) U)
    {z : CotangentBundle I B} (hz : z.proj ∈ U) :
    ∃ c ∈ Set.pi univ fun _ : ι ↦ Icc (0 : ℝ) 1, ∃ k : ι → ℤ,
      z = latticeTranslate α k ⟨z.proj, ∑ i, c i • SmoothForm.degreeOneEquiv (α i) z.proj⟩ := by
  obtain ⟨x, v⟩ := z
  set c : ι → ℝ := fun i ↦ Int.fract (coord hα ⟨x, v⟩ i)
  refine ⟨c, fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    fun i ↦ ⌊coord hα ⟨x, v⟩ i⌋, ?_⟩
  have hc : coord hα ⟨x, ∑ i, c i • SmoothForm.degreeOneEquiv (α i) x⟩ = c :=
    funext fun i ↦ (coord_apply _ _ i).trans (hα.coeff_sum_smul hz c i)
  rw [latticeTranslate_apply]
  refine TotalSpace.mk_inj.mpr (eq_of_coord_eq hα hz ?_)
  rw [coord_add_sum hα hz, hc]
  exact funext fun i ↦ (Int.fract_add_floor _).symm

end Coord

/-! ### The translation action of the lattice -/

variable (α) in
/-- The cotangent bundle of {lean}`B`, carrying the action of {lean}`Multiplicative (ι → ℤ)` by
which $`k` translates each fibre by $`\sum_i k_i \, \alpha_i`. Here the $`\alpha i` form a global
frame of $`T\cdot B`. It is a type synonym of {lean}`TauCeti.CotangentBundle I B`, with the same
topology and manifold structure, so that the cotangent bundle itself does not acquire an
{lean}`α`-dependent action. -/
@[expose] def LatticeCover
    (_hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) univ) :
    Type _ :=
  CotangentBundle I B

namespace LatticeCover

variable (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) univ)

instance : TopologicalSpace (LatticeCover α hα) :=
  inferInstanceAs (TopologicalSpace (CotangentBundle I B))

instance [T2Space B] : T2Space (LatticeCover α hα) :=
  inferInstanceAs (T2Space (CotangentBundle I B))

instance : ChartedSpace (ModelProd H (E →L[ℝ] ℝ)) (LatticeCover α hα) :=
  inferInstanceAs (ChartedSpace (ModelProd H (E →L[ℝ] ℝ)) (CotangentBundle I B))

instance : IsManifold (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (LatticeCover α hα) :=
  inferInstanceAs (IsManifold (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (CotangentBundle I B))

instance [FiniteDimensional ℝ E] : LocallyCompactSpace (LatticeCover α hα) :=
  Manifold.locallyCompact_of_finiteDimensional (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))

instance [FiniteDimensional ℝ E] [SecondCountableTopology B] :
    SecondCountableTopology (LatticeCover α hα) :=
  inferInstanceAs (SecondCountableTopology (CotangentBundle I B))

/-- The identification of the cotangent bundle with the cover. -/
def ofCotangent : CotangentBundle I B ≃ LatticeCover α hα := Equiv.refl _

/- `LatticeCover α hα` carries the manifold structure of the cotangent bundle, and `ofCotangent hα`
is the identity of the underlying type, so its regularity is that of the identity map. -/

omit [Fintype ι] in
/-- The identification of the cotangent bundle with the cover is smooth. -/
theorem contMDiff_ofCotangent :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (ofCotangent hα) :=
  contMDiff_id

omit [Fintype ι] in
/-- The identification of the cover with the cotangent bundle is smooth. -/
theorem contMDiff_ofCotangent_symm :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (ofCotangent hα).symm :=
  contMDiff_id

instance : SMul (Multiplicative (ι → ℤ)) (LatticeCover α hα) where
  smul k z := ofCotangent hα (latticeTranslate α k.toAdd ((ofCotangent hα).symm z))

/-- The integer vector {lean}`k` acts on the cover by the fibre translation by
{lean}`latticeForm α k`. -/
theorem smul_def (k : Multiplicative (ι → ℤ)) (z : LatticeCover α hα) :
    k • z = ofCotangent hα (latticeTranslate α k.toAdd ((ofCotangent hα).symm z)) :=
  (rfl)

/-- The integer vector {lean}`k` sends a covector $`p` over $`x` to
$`p + \sum_i k_i \, \alpha_i(x)`. -/
@[simp]
theorem smul_ofCotangent (k : Multiplicative (ι → ℤ)) (z : CotangentBundle I B) :
    k • ofCotangent hα z = ofCotangent hα
      ⟨z.proj, z.snd + ∑ i, (k.toAdd i : ℝ) • SmoothForm.degreeOneEquiv (α i) z.proj⟩ := by
  rw [smul_def, Equiv.symm_apply_apply, latticeTranslate_apply]

/-- {lean}`Multiplicative (ι → ℤ)` acts on the cover by translating each fibre by the integer
combinations of the $`\alpha i`. -/
instance : MulAction (Multiplicative (ι → ℤ)) (LatticeCover α hα) where
  one_smul z := by
    obtain ⟨z, rfl⟩ := (ofCotangent hα).surjective z
    simp
  mul_smul j k z := by
    obtain ⟨z, rfl⟩ := (ofCotangent hα).surjective z
    simp only [smul_ofCotangent, toAdd_mul, Pi.add_apply, Int.cast_add, add_smul,
      Finset.sum_add_distrib]
    congr 2
    abel

omit [Fintype ι] in
/-- The coordinates of a covector in a global frame depend continuously on the covector. -/
theorem continuous_coord [FiniteDimensional ℝ E] : Continuous (coord hα) :=
  continuousOn_univ.mp (by simpa using continuousOn_coord hα isOpen_univ)

/-- The action is properly discontinuous: only finitely many integer vectors translate a compact
set to meet another compact set. -/
instance [FiniteDimensional ℝ E] :
    ProperlyDiscontinuousSMul (Multiplicative (ι → ℤ)) (LatticeCover α hα) where
  finite_disjoint_inter_image {K L} hK hL := by
    set c : LatticeCover α hα → ι → ℝ := fun w ↦ coord hα ((ofCotangent hα).symm w)
    have hc : Continuous c := continuous_coord hα
    -- If `k • z ∈ L` for some `z ∈ K`, then `k` is the difference of the coordinates of a point
    -- of `L` and a point of `K`, which lies in a compact set.
    set C := (fun w : LatticeCover α hα × LatticeCover α hα ↦ c w.1 - c w.2) '' L ×ˢ K
    have hC : IsCompact C :=
      (hL.prod hK).image ((hc.comp continuous_fst).sub (hc.comp continuous_snd))
    have hfin : {k : ι → ℤ | (fun i ↦ (k i : ℝ)) ∈ C}.Finite := by
      refine (Set.Finite.pi (t := fun i ↦ {n : ℤ | (n : ℝ) ∈ (fun v : ι → ℝ ↦ v i) '' C})
        fun i ↦ ?_).subset fun k hk i _ ↦ ⟨_, hk, rfl⟩
      exact tendsto_cofinite_cocompact_iff.mp Int.tendsto_coe_cofinite _
        (hC.image (continuous_apply i))
    refine (hfin.preimage Multiplicative.toAdd.injective.injOn).subset fun k hk ↦ ?_
    obtain ⟨_, ⟨z, hz, rfl⟩, hkz⟩ := hk
    refine ⟨(k • z, z), ⟨hkz, hz⟩, ?_⟩
    obtain ⟨z, rfl⟩ := (ofCotangent hα).surjective z
    simp only [c, smul_ofCotangent, Equiv.symm_apply_apply]
    rw [coord_add_sum hα (mem_univ _)]
    simp

/-- The action is by homeomorphisms. -/
instance : ContinuousConstSMul (Multiplicative (ι → ℤ)) (LatticeCover α hα) where
  continuous_const_smul k := by
    simp_rw [smul_def]
    exact (latticeTranslate α k.toAdd).continuous

/-- The action is by smooth maps. -/
instance : ContMDiffConstSMul (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (Multiplicative (ι → ℤ))
    (LatticeCover α hα) where
  contMDiff_const_smul k := by
    simp_rw [smul_def]
    exact (latticeTranslate α k.toAdd).contMDiff

/-- The action is free, since the $`\alpha i` are linearly independent at every point. -/
instance : IsCancelSMul (Multiplicative (ι → ℤ)) (LatticeCover α hα) where
  left_cancel' k _ _ h := smul_left_cancel k h
  right_cancel' j k z h := by
    obtain ⟨z, rfl⟩ := (ofCotangent hα).surjective z
    simp only [smul_ofCotangent] at h
    have h' := TotalSpace.mk_inj.mp ((ofCotangent hα).injective h)
    simp only [add_right_inj] at h'
    have hlin := Fintype.linearIndependent_iff.mp (hα.linearIndependent (mem_univ z.proj))
      (fun i ↦ ((j.toAdd i : ℝ) - k.toAdd i)) (by simp [sub_smul, Finset.sum_sub_distrib, h'])
    apply Multiplicative.toAdd.injective
    funext i
    exact_mod_cast sub_eq_zero.mp (hlin i)

end LatticeCover

variable (α) in
/-- *The quotient $`T\cdot B/\Lambda`* of the cotangent bundle by the lattice $`\Lambda` spanned at
every point by a global frame $`\alpha i` of one-forms: the orbit space of the translation action of
{lean}`Multiplicative (ι → ℤ)` on $`T\cdot B`. It is a smooth manifold when {lean}`B` is a Hausdorff
manifold modelled on a finite-dimensional space. -/
abbrev LatticeQuotient
    (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) univ) :
    Type _ :=
  MulAction.orbitRel.Quotient (Multiplicative (ι → ℤ)) (LatticeCover α hα)

namespace LatticeQuotient

open LatticeCover

variable (hα : IsLocalFrameOn I (E →L[ℝ] ℝ) ∞ (fun i x ↦ SmoothForm.degreeOneEquiv (α i) x) univ)

/-! ### The quotient map and the projection -/

/-- The class in $`T\cdot B/\Lambda` of a covector. -/
def mk (z : CotangentBundle I B) : LatticeQuotient α hα := Quotient.mk _ (ofCotangent hα z)

/-- The class of a covector is its orbit, read in the cover. -/
theorem mk_def (z : CotangentBundle I B) : mk hα z = Quotient.mk _ (ofCotangent hα z) := (rfl)

/-- Every point of $`T\cdot B/\Lambda` is the class of a covector. -/
theorem mk_surjective : Function.Surjective (mk hα) := fun z ↦ by
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective z
  exact ⟨(ofCotangent hα).symm w, rfl⟩

/-- Two covectors have the same class in $`T\cdot B/\Lambda` exactly when they differ by a lattice
vector. -/
theorem mk_eq_mk_iff {z w : CotangentBundle I B} :
    mk hα z = mk hα w ↔ ∃ k : ι → ℤ,
      z = ⟨w.proj, w.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) w.proj⟩ := by
  rw [mk, mk, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [smul_ofCotangent] at hk
    exact ⟨k.toAdd, ((ofCotangent hα).injective hk).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, by rw [smul_ofCotangent]; rfl⟩

/-- Two covectors over the same point have the same class in $`T\cdot B/\Lambda` exactly when they
differ by an integer combination of the $`\alpha i` at that point. -/
theorem mk_mk_eq_mk_mk_iff {x : B} {p q : TangentSpace I x →L[ℝ] ℝ} :
    mk hα ⟨x, p⟩ = mk hα ⟨x, q⟩ ↔
      ∃ k : ι → ℤ, p = q + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) x := by
  rw [mk_eq_mk_iff]
  exact exists_congr fun _ ↦ TotalSpace.mk_inj

/-- The map $`T\cdot B/\Lambda \to X` descended from a map $`f : T\cdot B \to X` that is invariant
under the lattice translations $`\xi \mapsto \xi + \sum_i k_i \, \alpha_i`. -/
def lift {X : Sort*} (f : CotangentBundle I B → X)
    (hf : ∀ (z : CotangentBundle I B) (k : ι → ℤ),
      f ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) z.proj⟩ = f z) :
    LatticeQuotient α hα → X :=
  Quotient.lift (fun w ↦ f ((ofCotangent hα).symm w)) fun z w h ↦ by
    have hzw : mk hα ((ofCotangent hα).symm z) = mk hα ((ofCotangent hα).symm w) := by
      simpa only [mk_def, Equiv.apply_symm_apply] using Quotient.sound h
    obtain ⟨k, hk⟩ := (mk_eq_mk_iff hα).1 hzw
    rw [hk]
    exact hf _ k

/-- The descended map sends the class of a covector to the value of {lean}`f` at that covector. -/
@[simp]
theorem lift_mk {X : Sort*} (f : CotangentBundle I B → X)
    (hf : ∀ (z : CotangentBundle I B) (k : ι → ℤ),
      f ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) z.proj⟩ = f z)
    (z : CotangentBundle I B) : lift hα f hf (mk hα z) = f z :=
  congrArg f ((ofCotangent hα).symm_apply_apply z)

/-- The descended map lifts {lean}`f` through the quotient map. -/
theorem lift_comp_mk {X : Sort*} (f : CotangentBundle I B → X)
    (hf : ∀ (z : CotangentBundle I B) (k : ι → ℤ),
      f ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) z.proj⟩ = f z) :
    lift hα f hf ∘ mk hα = f :=
  funext (lift_mk hα f hf)

/-- A map out of $`T\cdot B/\Lambda` that lifts {lean}`f` is the descended map. -/
theorem lift_unique {X : Sort*} (f : CotangentBundle I B → X)
    (hf : ∀ (z : CotangentBundle I B) (k : ι → ℤ),
      f ⟨z.proj, z.snd + ∑ i, (k i : ℝ) • SmoothForm.degreeOneEquiv (α i) z.proj⟩ = f z)
    {g : LatticeQuotient α hα → X} (hg : g ∘ mk hα = f) : g = lift hα f hf :=
  funext fun y ↦ by
    obtain ⟨z, rfl⟩ := mk_surjective hα y
    rw [lift_mk]
    exact congrFun hg z

/-- The quotient map $`T\cdot B \to T\cdot B/\Lambda` is continuous. -/
theorem continuous_mk : Continuous (mk hα) := continuous_quot_mk

private theorem proj_smul (k : Multiplicative (ι → ℤ)) (z : LatticeCover α hα) :
    ((ofCotangent hα).symm (k • z)).proj = ((ofCotangent hα).symm z).proj := by
  obtain ⟨z, rfl⟩ := (ofCotangent hα).surjective z
  simp only [smul_ofCotangent, Equiv.symm_apply_apply]

/-- The projection $`T\cdot B/\Lambda \to B`, descended from the bundle projection
$`T\cdot B \to B`. -/
def proj : LatticeQuotient α hα → B :=
  MulAction.orbitRelQuotientLift (G := Multiplicative (ι → ℤ))
    (fun z ↦ ((ofCotangent hα).symm z).proj) (proj_smul hα)

/-- The class of a covector over $`x` lies over $`x`. -/
@[simp]
theorem proj_mk (z : CotangentBundle I B) : proj hα (mk hα z) = z.proj :=
  MulAction.orbitRelQuotientLift_mk (ofCotangent hα z)

/-- The projection $`T\cdot B/\Lambda \to B` lifts the bundle projection $`T\cdot B \to B`. -/
theorem proj_comp_mk : proj hα ∘ mk hα = TotalSpace.proj :=
  funext (proj_mk hα)

/-! ### The fibres of the projection -/

private theorem continuous_mk_sum_smul :
    Continuous fun q : B × (ι → ℝ) ↦
      mk hα ⟨q.1, ∑ i, q.2 i • SmoothForm.degreeOneEquiv (α i) q.1⟩ :=
  (continuous_mk hα).comp (contMDiff_sum_smul (α := α)).continuous

/-- Every class is represented by a covector whose coordinates in the frame lie in the unit
cube: the fractional parts of the coordinates of any representative. -/
theorem exists_mem_Icc_mk_eq (z : CotangentBundle I B) :
    ∃ c ∈ Set.pi univ fun _ : ι ↦ Icc (0 : ℝ) 1,
      mk hα ⟨z.proj, ∑ i, c i • SmoothForm.degreeOneEquiv (α i) z.proj⟩ = mk hα z := by
  obtain ⟨c, hc, k, hk⟩ := exists_mem_Icc_eq_latticeTranslate hα (mem_univ z.proj)
  exact ⟨c, hc, ((mk_eq_mk_iff hα).mpr ⟨k, hk.trans (latticeTranslate_apply α k _)⟩).symm⟩

/-- The fibre of $`T\cdot B/\Lambda` over {lean}`x` is the image of the unit cube under
$`c \mapsto [x, \sum_i c_i \, \alpha_i(x)]`. -/
theorem proj_preimage_singleton (x : B) :
    proj hα ⁻¹' {x} =
      (fun c : ι → ℝ ↦ mk hα ⟨x, ∑ i, c i • SmoothForm.degreeOneEquiv (α i) x⟩) ''
        Set.pi univ fun _ ↦ Icc 0 1 := by
  ext y
  obtain ⟨z, rfl⟩ := mk_surjective hα y
  simp only [mem_preimage, proj_mk, mem_singleton_iff, mem_image]
  constructor
  · rintro rfl
    exact exists_mem_Icc_mk_eq hα z
  · rintro ⟨c, -, hc⟩
    simpa using (congrArg (proj hα) hc).symm

/-- The fibres of $`T\cdot B/\Lambda \to B` are compact. -/
theorem isCompact_proj_preimage_singleton (x : B) : IsCompact (proj hα ⁻¹' {x}) := by
  rw [proj_preimage_singleton]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    ((continuous_mk_sum_smul hα).comp (Continuous.prodMk_right x))

/-- The fibres of $`T\cdot B/\Lambda \to B` are connected. -/
theorem isConnected_proj_preimage_singleton (x : B) : IsConnected (proj hα ⁻¹' {x}) := by
  rw [proj_preimage_singleton]
  exact (isConnected_univ_pi.mpr fun _ ↦ isConnected_Icc zero_le_one).image _
    ((continuous_mk_sum_smul hα).comp (Continuous.prodMk_right x)).continuousOn

/-! ### The manifold structure -/

section Manifold

variable [FiniteDimensional ℝ E] [T2Space B]

/-- The quotient map $`T\cdot B \to T\cdot B/\Lambda` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk :
    IsLocalDiffeomorph (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (mk hα) :=
  isLocalDiffeomorph_quotientMk (G := Multiplicative (ι → ℤ)) (M := LatticeCover α hα)
    (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (n := ∞)

/-- The quotient map $`T\cdot B \to T\cdot B/\Lambda` is smooth. -/
theorem contMDiff_mk :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (mk hα) :=
  (isLocalDiffeomorph_mk hα).contMDiff

/-- The projection $`T\cdot B/\Lambda \to B` is smooth. -/
theorem contMDiff_proj : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞ (proj hα) :=
  (contMDiff_orbitRelQuotientLift_iff (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) le_rfl).mpr
    (Bundle.contMDiff_proj (IB := I) (F := E →L[ℝ] ℝ) (fun x : B ↦ TangentSpace I x →L[ℝ] ℝ))

/-- The projection $`T\cdot B/\Lambda \to B` is a submersion, with the cotangent fibre as
complement. -/
theorem isSubmersionOfComplement_proj :
    Manifold.IsSubmersionOfComplement (E →L[ℝ] ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞ (proj hα) := by
  rw [← (isLocalDiffeomorph_mk hα).isSubmersionOfComplement_comp_iff (mk_surjective hα),
    proj_comp_mk]
  exact Bundle.isSubmersionOfComplement_proj (IB := I) (F := E →L[ℝ] ℝ)
    (V := fun x : B ↦ TangentSpace I x →L[ℝ] ℝ)

/-- The projection $`T\cdot B/\Lambda \to B` is proper: the preimage of a compact set $`K` is the
image of $`K` times the unit cube. -/
theorem isProperMap_proj : IsProperMap (proj hα) := by
  have : LocallyCompactSpace B := Manifold.locallyCompact_of_finiteDimensional I
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(contMDiff_proj hα).continuous, fun K hK ↦ ?_⟩
  have h : proj hα ⁻¹' K = (fun q : B × (ι → ℝ) ↦
      mk hα ⟨q.1, ∑ i, q.2 i • SmoothForm.degreeOneEquiv (α i) q.1⟩) ''
        K ×ˢ Set.pi univ fun _ ↦ Icc 0 1 := by
    ext y
    obtain ⟨z, rfl⟩ := mk_surjective hα y
    simp only [mem_preimage, proj_mk, mem_image, mem_prod, Prod.exists]
    constructor
    · intro hz
      obtain ⟨c, hc, hmk⟩ := exists_mem_Icc_mk_eq hα z
      exact ⟨z.proj, c, ⟨hz, hc⟩, hmk⟩
    · rintro ⟨x, c, ⟨hx, -⟩, hmk⟩
      have h := congrArg (proj hα) hmk
      rw [proj_mk, proj_mk] at h
      exact h ▸ hx
  rw [h]
  exact (hK.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image (continuous_mk_sum_smul hα)

/-! ### The symplectic form -/

/-- The canonical symplectic form of $`T\cdot B`, read on the cover. -/
private def coverForm : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (LatticeCover α hα) :=
  SmoothForm.mpullback (ofCotangent hα).symm (contMDiff_ofCotangent_symm hα)
    (CotangentBundle.symplecticForm I B)

omit [FiniteDimensional ℝ E] [T2Space B] in
private theorem mpullback_smul_coverForm (hclosed : ∀ i, (α i).IsClosed)
    (k : Multiplicative (ι → ℤ)) :
    SmoothForm.mpullback (k • ·) (contMDiff_const_smul k) (coverForm hα) = coverForm hα := by
  set T := vectorBundleTranslateDiffeomorph (IB := I) (F := E →L[ℝ] ℝ)
    (V := fun x : B ↦ TangentSpace I x →L[ℝ] ℝ) _
    (SmoothForm.degreeOneEquiv (latticeForm α k.toAdd)).contMDiff
  -- On the cover, the action of `k` is the fibre translation `T` by `latticeForm α k`, which is
  -- symplectic because `latticeForm α k` is closed.
  calc SmoothForm.mpullback (k • ·) (contMDiff_const_smul k) (coverForm hα)
      = SmoothForm.mpullback (T ∘ (ofCotangent hα).symm)
          (T.contMDiff.comp (contMDiff_ofCotangent_symm hα))
          (CotangentBundle.symplecticForm I B) :=
        SmoothForm.mpullback_mpullback _ (ofCotangent hα).symm _ (contMDiff_ofCotangent_symm hα) _
    _ = coverForm hα := by
      rw [← SmoothForm.mpullback_mpullback (ofCotangent hα).symm T (contMDiff_ofCotangent_symm hα)
        T.contMDiff, coverForm,
        (CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_symplecticForm_eq_self_iff
          _).mpr (isClosed_latticeForm hclosed k.toAdd)]

/-- *The symplectic form of $`T\cdot B/\Lambda`.* When the frame consists of closed one-forms, the
canonical symplectic form $`\omega = -d\lambda` of $`T\cdot B` is invariant under the lattice
translations and descends to $`T\cdot B/\Lambda`. -/
def symplecticForm (hclosed : ∀ i, (α i).IsClosed) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (LatticeQuotient α hα) :=
  SmoothForm.descend (coverForm hα) (mpullback_smul_coverForm hα hclosed)

/-- The symplectic form of $`T\cdot B/\Lambda` pulls back along the quotient map to the canonical
symplectic form of $`T\cdot B`. -/
theorem mpullback_mk_symplecticForm (hclosed : ∀ i, (α i).IsClosed) :
    SmoothForm.mpullback (mk hα) (contMDiff_mk hα) (symplecticForm hα hclosed) =
      CotangentBundle.symplecticForm I B := by
  calc SmoothForm.mpullback (mk hα) (contMDiff_mk hα) (symplecticForm hα hclosed)
      = SmoothForm.mpullback (ofCotangent hα) (contMDiff_ofCotangent hα)
          (SmoothForm.mpullback (Quotient.mk _) isLocalDiffeomorph_quotientMk.contMDiff
            (symplecticForm hα hclosed)) := (SmoothForm.mpullback_mpullback _ _ _ _ _).symm
    _ = SmoothForm.mpullback ((ofCotangent hα).symm ∘ ofCotangent hα)
          ((contMDiff_ofCotangent_symm hα).comp (contMDiff_ofCotangent hα))
          (CotangentBundle.symplecticForm I B) := by
      rw [symplecticForm, SmoothForm.mpullback_quotientMk_descend, coverForm,
        SmoothForm.mpullback_mpullback]
    _ = CotangentBundle.symplecticForm I B :=
      -- `ofCotangent hα` is the identity of the underlying type.
      LinearMap.congr_fun SmoothForm.mpullback_id _

/-- The descended form on $`T\cdot B/\Lambda` is symplectic. -/
theorem isSymplectic_symplecticForm (hclosed : ∀ i, (α i).IsClosed) :
    (symplecticForm hα hclosed).IsSymplectic := by
  rw [← (isLocalDiffeomorph_mk hα).isSymplectic_mpullback_iff (mk_surjective hα),
    mpullback_mk_symplecticForm]
  exact CotangentBundle.isSymplectic_symplecticForm

/-- *The fibres of $`T\cdot B/\Lambda \to B` are Lagrangian.* At every point the vertical tangent
space, the kernel of the differential of the projection, is a Lagrangian subspace for the descended
symplectic form. -/
theorem isLagrangian_ker_mfderiv_proj (hclosed : ∀ i, (α i).IsClosed) (y : LatticeQuotient α hα) :
    ((isSymplectic_symplecticForm hα hclosed).isNondegenerate.symplecticFormAt y).IsLagrangian
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (proj hα) y).ker := by
  obtain ⟨z, rfl⟩ := mk_surjective hα y
  exact isLagrangian_ker_mfderiv_of_isLocalDiffeomorph (isLocalDiffeomorph_mk hα)
    (isSymplectic_symplecticForm hα hclosed).isNondegenerate
    (mpullback_mk_symplecticForm hα hclosed) (contMDiff_proj hα) (proj_comp_mk hα) z

/-- *$`T\cdot B/\Lambda \to B` is a regular Lagrangian torus fibration* for the descended symplectic
form: a proper submersion with connected Lagrangian fibres. It is the model torus bundle of the
period lattice spanned by a closed coframe. -/
theorem isLagrangianTorusFibration_proj (hclosed : ∀ i, (α i).IsClosed) :
    (isSymplectic_symplecticForm hα hclosed).isNondegenerate.IsLagrangianTorusFibration I
      (proj hα) where
  isSubmersion := (isSubmersionOfComplement_proj hα).isSubmersion
  isLagrangian_ker_mfderiv := isLagrangian_ker_mfderiv_proj hα hclosed
  isProperMap := isProperMap_proj hα
  isConnected_preimage_singleton := isConnected_proj_preimage_singleton hα

/-! ### Lagrangian sections -/

/-- The section $`x \mapsto [\beta x]` of $`T\cdot B/\Lambda` defined by a one-form {lean}`β` pulls
the descended symplectic form back to $`-d\beta`. -/
theorem mpullback_mk_comp_section_symplecticForm (hclosed : ∀ i, (α i).IsClosed)
    (β : SmoothForm I B ℝ 1) :
    SmoothForm.mpullback
        (fun x ↦ mk hα (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv β x)))
        ((contMDiff_mk hα).comp (SmoothForm.degreeOneEquiv β).contMDiff)
        (symplecticForm hα hclosed) =
      -mextDerivₗ I 1 β :=
  mpullback_comp_section_eq_neg_mextDerivₗ (contMDiff_mk hα)
    (mpullback_mk_symplecticForm hα hclosed) β

/-- *Lagrangian sections.* The section $`x \mapsto [\beta x]` of $`T\cdot B/\Lambda` defined by a
one-form {lean}`β` is a Lagrangian map exactly when {lean}`β` is closed. In particular the zero
section of $`T\cdot B` descends to a Lagrangian section of $`T\cdot B/\Lambda`. -/
theorem isLagrangianMap_mk_comp_section_iff (hclosed : ∀ i, (α i).IsClosed)
    (β : SmoothForm I B ℝ 1) :
    (isSymplectic_symplecticForm hα hclosed).isNondegenerate.IsLagrangianMap I
        (fun x ↦ mk hα (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv β x))) ↔
      β.IsClosed :=
  isLagrangianMap_comp_section_iff (contMDiff_mk hα) _ (mpullback_mk_symplecticForm hα hclosed)
    (contMDiff_proj hα) (proj_comp_mk hα) β

end Manifold

end LatticeQuotient

end CotangentBundle

end TauCeti
