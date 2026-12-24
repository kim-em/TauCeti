/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Torus
public import TauCeti.Geometry.Manifold.Instances.AddCircle.LatticeQuotient
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Symplectic.Manifold.Quotient.Lattice
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the symplectic torus as the quotient of the plane by $`\mathbb{Z}^2`

A discrete group acting freely and properly discontinuously by symplectomorphisms on a symplectic
manifold has a symplectic orbit space: the form descends along the orbit projection, a local
diffeomorphism, and the descent is symplectic
({name}`TauCeti.SmoothTwoForm.isSymplectic_addDescend_iff`). This file runs that construction on its
basic example and checks the result.

The integer lattice $`\mathbb{Z}^2 \subseteq \mathbb{R}^2`, the $`\mathbb{Z}`-span of the standard
basis of $`\mathbb{R} \times \mathbb{R}` ({forward}`TauCeti.Examples.LatticeTorus.lattice`, whose
elements are the points $`(m, n)` with $`m, n \in \mathbb{Z}` by
{forward}`TauCeti.Examples.LatticeTorus.mem_lattice_iff`), acts on the plane by translations. It
preserves the area form $`dx \land dy`, the standard symplectic form
{name}`TauCeti.stdSymplecticForm` of $`\mathbb{R} \times \mathbb{R}`, as every translation preserves
a constant symplectic form. So the area form descends to a symplectic form $`\omega` on the orbit
space $`\mathbb{R}^2 / \mathbb{Z}^2` ({forward}`TauCeti.Examples.LatticeTorus.areaForm`,
{forward}`TauCeti.Examples.LatticeTorus.isSymplectic_areaForm`), an instance of the descent of
constant symplectic forms to quotients by discrete subgroups
({name}`Submodule.orbitRelQuotientSymplecticForm`).

* *The quotient is the torus $`T^2 = (\mathbb{R} / \mathbb{Z})^2`.* The map
  $`[x, y] \mapsto ([x], [y])` is a diffeomorphism from $`\mathbb{R}^2 / \mathbb{Z}^2` to
  {lean}`Fin 2 → AddCircle (1 : ℝ)` ({forward}`TauCeti.Examples.LatticeTorus.torusDiffeomorph`). It
  pulls the volume form $`dt_0 \land dt_1` of the torus ({name}`TauCeti.torusVolumeForm`) back to
  $`\omega` ({forward}`TauCeti.Examples.LatticeTorus.mpullback_torusDiffeomorph_torusVolumeForm`).
* *The descended form has area one.* The Liouville measure of $`\omega`, its symplectic area
  measure, gives the whole quotient mass $`1`
  ({forward}`TauCeti.Examples.LatticeTorus.liouvilleMeasure_areaForm_univ`). Under the
  diffeomorphism above it is the measure of $`dt_0 \land dt_1`, whose total mass is the product of
  the periods ({name}`TauCeti.measureReal_univ_torusVolumeForm`).

The freeness hypothesis cannot be dropped. The group
$`\mathbb{Z}^\times = \{\pm 1\} \cong \mathbb{Z}/2` acts on the plane by $`x \mapsto \pm x`, again
by symplectomorphisms, but $`-1` fixes the origin, so the action is not free
({forward}`TauCeti.Examples.LatticeTorus.not_isCancelSMul_units_int`) and the construction above
does not apply. Indeed the orbit projection is not even a local homeomorphism near the origin
({forward}`TauCeti.Examples.LatticeTorus.not_isLocalHomeomorph_quotientMk_units_int`), so the orbit
space carries no smooth structure in which the projection is a local diffeomorphism: it is a cone,
with the image of the origin as its vertex.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions) and
  Chapter 22 (symplectic manifolds).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.2 (symplectic manifolds) and Homework 1 (symplectic tori).
-/

public section

noncomputable section

open Module MeasureTheory Set Submodule
open scoped Manifold ContDiff Topology

namespace TauCeti.Examples.LatticeTorus

/-- The plane $`\mathbb{R} \times \mathbb{R}` has dimension $`2 \cdot 1`, so a symplectic surface
modelled on it has the Liouville measure $`|\omega^1 / 1!|`. -/
local instance : Fact (finrank ℝ (ℝ × ℝ) = 2 * 1) := ⟨by simp⟩

/-! ### The integer lattice and its quotient -/

/-- The integer lattice $`\mathbb{Z}^2 \subseteq \mathbb{R}^2`: the $`\mathbb{Z}`-span of the
standard basis of $`\mathbb{R} \times \mathbb{R}`. -/
abbrev lattice : Submodule ℤ (ℝ × ℝ) :=
  span ℤ (range (Basis.finTwoProd ℝ))

/-- The integer lattice consists of the points $`(m, n)` with integer coordinates. -/
theorem mem_lattice_iff {x : ℝ × ℝ} : x ∈ lattice ↔ ∃ m n : ℤ, x = ((m : ℝ), (n : ℝ)) := by
  rw [Basis.mem_span_iff_repr_mem]
  simp [Fin.forall_fin_two, Prod.ext_iff, eq_comm]

/-- The orbit space $`\mathbb{R}^2 / \mathbb{Z}^2` of the translation action of the integer lattice
on the plane. It is a smooth manifold modelled on $`\mathbb{R} \times \mathbb{R}`
({name}`AddAction.instIsManifoldQuotient`). -/
abbrev Torus : Type :=
  AddAction.orbitRel.Quotient lattice (ℝ × ℝ)

/-! ### The descended area form -/

/-- The symplectic form $`\omega` of the torus $`\mathbb{R}^2 / \mathbb{Z}^2`: the descent of the
area form $`dx \land dy` of the plane, the unique two-form on the quotient whose pullback to the
plane is $`dx \land dy` ({name}`Submodule.eq_orbitRelQuotientSymplecticForm_iff`). -/
def areaForm : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) Torus :=
  lattice.orbitRelQuotientSymplecticForm (stdSymplecticForm (V := ℝ))

/-- *The quotient of the plane by $`\mathbb{Z}^2` is a symplectic manifold*: the descended area form
is closed and nondegenerate. -/
theorem isSymplectic_areaForm : areaForm.IsSymplectic :=
  lattice.isSymplectic_orbitRelQuotientSymplecticForm _

/-! ### The quotient is the torus $`(\mathbb{R} / \mathbb{Z})^2` -/

/-- *The quotient of the plane by $`\mathbb{Z}^2` is the torus
$`T^2 = (\mathbb{R} / \mathbb{Z})^2`*: the map $`[x, y] \mapsto ([x], [y])` is a smooth
diffeomorphism from $`\mathbb{R}^2 / \mathbb{Z}^2` to {lean}`Fin 2 → AddCircle (1 : ℝ)`. These are
the circle coordinates of the standard basis
({name}`Module.Basis.orbitRelQuotientLatticeDiffeomorph`). -/
def torusDiffeomorph :
    Torus ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯
      (Fin 2 → AddCircle (1 : ℝ)) :=
  ((Basis.finTwoProd ℝ).restrictScalars ℤ).orbitRelQuotientLatticeDiffeomorph 1 ∞

/-- The diffeomorphism sends the class of $`(x, y)` to the pair of angles $`([x], [y])`. -/
theorem torusDiffeomorph_apply_mk (x : ℝ × ℝ) :
    torusDiffeomorph (Quotient.mk _ x) =
      ![(x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (1 : ℝ))] := by
  funext i
  fin_cases i <;> simp [torusDiffeomorph]

/-- The diffeomorphism has derivative $`v \mapsto (v_1, v_2)` at every point. -/
theorem mfderiv_torusDiffeomorph_mk (x v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) torusDiffeomorph
      (Quotient.mk _ x) v = ![v.1, v.2] := by
  funext i
  rw [torusDiffeomorph, Module.Basis.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk _ _ _ (by simp),
    Basis.ofZLatticeBasis_restrictScalars, one_mul]
  fin_cases i <;> simp

/-- *The descended form is the area form of the torus.* The diffeomorphism
$`\mathbb{R}^2 / \mathbb{Z}^2 \simeq (\mathbb{R} / \mathbb{Z})^2` pulls the volume form
$`dt_0 \land dt_1` of the torus back to the descent $`\omega` of $`dx \land dy`. -/
theorem mpullback_torusDiffeomorph_torusVolumeForm :
    SmoothForm.mpullback torusDiffeomorph torusDiffeomorph.contMDiff
      (torusVolumeForm fun _ : Fin 2 ↦ (1 : ℝ)) = areaForm := by
  rw [areaForm, eq_orbitRelQuotientSymplecticForm_iff]
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  -- The orbit projection has derivative the identity, so the composite of the projection and the
  -- diffeomorphism has derivative `u ↦ (u.1, u.2)`.
  have hd (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) torusDiffeomorph
        (Quotient.mk _ x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Quotient.mk (AddAction.orbitRel lattice (ℝ × ℝ))) x u) =
        ![u.1, u.2] := by
    rw [lattice.mfderiv_orbitRelQuotient_mk]
    exact mfderiv_torusDiffeomorph_mk x u
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hd, hd]
  -- Both sides are `v.1 w.2 - v.2 w.1`. The tangent vectors are points of `ℝ × ℝ` only up to
  -- unfolding `TangentSpace`, so the coordinate formulas are chained rather than rewritten.
  refine ((SmoothBundleForm.eval₂_apply _ _ _ _).trans
    (torusVolumeForm_fin_two_apply _ _ _ _)).trans (Eq.trans ?_
      ((SymplecticForm.fromTangentSpace_constSmooth_apply _ x v w).trans
        (stdSymplecticForm_real_apply _ _)).symm)
  change v.1 * w.2 - w.1 * v.2 = v.1 * w.2 - v.2 * w.1
  ring

/-- *The torus $`\mathbb{R}^2 / \mathbb{Z}^2` has symplectic area one.* The Liouville measure of the
descended form $`\omega` gives the whole quotient mass $`1`. -/
theorem liouvilleMeasure_areaForm_univ : areaForm.liouvilleMeasure 1 univ = 1 := by
  have : Fact (finrank ℝ (Fin 2 → ℝ) = 2) := ⟨finrank_fin_fun ℝ⟩
  have : Fact (finrank ℝ (ℝ × ℝ) = 2) := ⟨by simp⟩
  -- The diffeomorphism carries the measure of `ω`, the pullback of `dt₀ ∧ dt₁`, to the measure of
  -- `dt₀ ∧ dt₁`.
  have hmp := (torusDiffeomorph.toHomeomorph.measurePreserving_measure_mpullback
    (torusDiffeomorph.mdifferentiable (by simp))
    (torusVolumeForm fun _ : Fin 2 ↦ (1 : ℝ)).val).measure_preimage
    (s := univ) nullMeasurableSet_univ
  rw [preimage_univ] at hmp
  rw [SmoothTwoForm.liouvilleMeasure_one, ← mpullback_torusDiffeomorph_torusVolumeForm,
    SmoothForm.coe_mpullback]
  exact hmp.trans ((ENNReal.toReal_eq_one_iff _).1
    ((measureReal_univ_torusVolumeForm _).trans Finset.prod_const_one))

/-! ### A non-free action: the reflection through the origin -/

/-- *The action of $`\mathbb{Z}/2` by $`-1` is not free.* The group $`\mathbb{Z}^\times = \{\pm 1\}`
acts on the plane by $`x \mapsto \pm x`, and $`-1` fixes the origin, so the freeness hypothesis
{name}`IsCancelSMul` of the quotient construction fails. -/
theorem not_isCancelSMul_units_int : ¬ IsCancelSMul ℤˣ (ℝ × ℝ) := fun _ ↦
  absurd (IsCancelSMul.right_cancel' (G := ℤˣ) (-1) 1 (0 : ℝ × ℝ) (by simp)) (by decide)

/-- *The quotient of the plane by $`x \mapsto -x` is not locally the plane at the origin.* The orbit
projection for the action of $`\mathbb{Z}^\times = \{\pm 1\}` is not a local homeomorphism: every
neighbourhood of the origin contains a pair of distinct points $`x` and $`-x` with the same image.
So the orbit space carries no smooth structure in which the projection is a local diffeomorphism. -/
theorem not_isLocalHomeomorph_quotientMk_units_int :
    ¬ IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel ℤˣ (ℝ × ℝ))) := by
  intro h
  obtain ⟨U, hU, hinj⟩ := isLocallyInjective_iff_nhds.1 h.isLocallyInjective 0
  -- The points `(t, 0)` and `(-t, 0)` both lie in `U` for every small `t ≠ 0`.
  have hc : Filter.Tendsto (fun t : ℝ ↦ ((t, 0) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.prodMk continuous_const).tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  have hc' : Filter.Tendsto (fun t : ℝ ↦ ((-t, 0) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_neg.prodMk continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, hnt⟩, ht0⟩ :=
    (((hc.eventually hU).and (hc'.eventually hU)).and self_mem_nhdsWithin).exists
  have heq := hinj ht hnt (Quotient.sound ⟨-1, by simp⟩)
  have h1 : t = -t := congrArg Prod.fst heq
  exact ht0 (mem_singleton_iff.2 (by linarith))

end TauCeti.Examples.LatticeTorus
