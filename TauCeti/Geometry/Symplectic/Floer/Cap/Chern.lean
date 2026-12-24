/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Area
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import TauCeti.Topology.Homotopy.Extension.Cube
import TauCeti.Topology.VectorBundle.Complex.RectangleTrans
import TauCeti.Topology.VectorBundle.FiberCast
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern number of the sphere bounded by two caps

Let $`\gamma` be a loop in a space $`X` based at $`x`, and let $`u` and $`u'` be two caps of
$`\gamma`: maps of the unit square that run along $`\gamma` on the edge $`s = 0` and stay at $`x` on
the other three edges ($`s = 1`, the centre of the disc, and $`t = 0`, $`t = 1`, its seam). Gluing
$`u` run backwards to $`u'` along $`\gamma` gives a sphere, whose square is
{forward_lean (ns := TauCeti.Floer.IsSmoothBasedCap)}`rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'`:
$`u` run backwards for $`s \le 1/2` and $`u'` for $`s \ge 1/2`. For smooth based caps of a loop in a
manifold this sphere represents the class $`D' -_{v} D \in \pi_2(M, x)` by which the raw caps of
$`u'` and $`u` differ
({name}`TauCeti.Floer.IsSmoothBasedCap.homotopyClass_vsub_homotopyClass_toMul`).

This file computes the first Chern number of that sphere from frames over the two caps. Let $`E` be
a complex vector bundle over $`X`, and let $`\varphi` and $`\varphi'` be continuous frames of $`E`
along $`u` and $`u'` that are constant on the three edges at $`x`, so that they are frames over the
two discs. Along $`\gamma` they differ by a loop $`k` of automorphisms of the model fibre,
$`\varphi (0, t) = \varphi' (0, t) \circ k t`. Then the clutching number of the sphere is minus the
winding number of $`\det k`
({forward}`TauCeti.Floer.clutchingNumber_mul_two_pi_eq_of_rectangleTrans`): for every continuous
lift $`\theta` of $`t \mapsto \det(k(t)) / |\det(k(t))|` through {name}`Circle.exp`,

$`2\pi c_1(E)[u' \cup -u] = \theta 0 - \theta 1`.

The proof computes the clutching number with the frame of the sphere that is $`\varphi` on the half
$`s \le 1/2` and $`\varphi' \circ k` on the half $`s \ge 1/2`, continuous because the two agree
along $`\gamma`. Read in a trivialization near $`x`, its clutching function is constant on the
bottom, top and left edges of the square, where the frame is $`\varphi` or $`\varphi'` at $`x`, and
it is a constant times $`\det (k t)^{-1}` along the right edge, where the frame is
$`\varphi' \circ k t` at the centre of $`u'`.

For the tangent bundle $`(TM, J)` of a manifold with a fiberwise nondegenerate two-form $`\sigma`
and an almost complex structure $`J` tamed by $`\sigma`, this computes the first Chern number of the
sphere by which two smooth based caps of a loop differ
({forward}`TauCeti.Floer.IsSmoothBasedCap.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq`).
Real frames $`\chi`, $`\chi'` of $`TM` along the caps that are complex linear for $`J`
($`\chi(z)(i v) = J(\chi(z)(v))`) and constant on the three edges at the base point differ along
$`\gamma` by a loop $`k` of complex-linear automorphisms of the model $`G`, and
$`2\pi c_1(D' -_{v} D) = \theta(0) - \theta(1)` for every continuous lift $`\theta` of
$`\det_{\mathbb{C}} k / |\det_{\mathbb{C}} k|`. Such frames exist along every smooth based cap
({forward}`TauCeti.Floer.IsSmoothBasedCap.exists_frame_eq_on_edges`): any frame along the cap
becomes constant on the three edges after composing it with the change of frame read through a
retraction of the plane onto these edges. When $`J` is compatible with $`\sigma`, the same
normalization of a unitary frame gives frames over the cap which are moreover symplectic, hence
unitary for $`\sigma` and $`J`
({forward}`TauCeti.Floer.IsSmoothBasedCap.exists_unitary_frame_eq_on_edges`).

This is the topological half of the recapping law for the grading of capped orbits. The
Conley–Zehnder index of a capped orbit, read in a symplectic trivialization over the cap, changes by
twice the Maslov index of the change of trivialization
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder")}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_add_maslovIndex`).
For unitary frames over the two caps, the change of trivialization along the orbit is the loop
$`k^{-1}` of unitary maps, whose Maslov index is minus the winding of its complex determinant; the
recapping law that results is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.ConleyZehnder")}`TauCeti.Floer.IsSmoothBasedCap.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom`,
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Cap.ConleyZehnder`.

## Main results

* {forward}`TauCeti.Floer.clutchingNumber_mul_two_pi_eq_of_rectangleTrans`: the clutching number of
  the sphere glued from two caps is minus the winding of the change of frame along their common
  loop.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq`:
  the first Chern number of the sphere by which two smooth based caps differ, from complex frames
  over the caps.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.exists_frame_eq_on_edges`: complex frames of the tangent
  bundle along a smooth based cap, constant on the three edges at the base point, exist.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.exists_unitary_frame_eq_on_edges`: for a compatible
  almost complex structure, such frames can moreover be taken unitary.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a surface by clutching) and Section 12.1
  (the grading of capped periodic orbits and its change under recapping).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lecture 2 (trivializations over caps and the recapping law).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Topology.Homotopy Manifold ContDiff

namespace TauCeti.Floer

/-! ### The clutching number of a sphere glued from two caps -/

section Clutching

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

omit [FiniteDimensional ℂ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℂ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)] in
/-- On the boundary of the square, the frame of {name}`exists_frame_rectangleTrans` is {lean}`φ₀` on
the half $`s \le 1/2` and $`\varphi_0' \circ k` on the half $`s \ge 1/2`, when {lean}`φ` and
{lean}`φ'` are constant, equal to {lean}`φ₀` and {lean}`φ₀'`, on the edges $`s = 1`, $`t = 0`,
$`t = 1` of the unit square. -/
private theorem mk_frame_rectangleTrans_of_boundary {x : X} {u u' : ℝ × ℝ → X}
    {p : Ω^ (Fin 2) X x} {φ : ∀ z, F ≃L[ℂ] E (u z)} {φ' : ∀ z, F ≃L[ℂ] E (u' z)}
    {φ₀ φ₀' : F ≃L[ℂ] E x}
    (hφ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      TotalSpace.mk' F (u (s, t)) (φ (s, t) v) = TotalSpace.mk' F x (φ₀ v))
    (hφ₀' : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      TotalSpace.mk' F (u' (s, t)) (φ' (s, t) v) = TotalSpace.mk' F x (φ₀' v))
    {k : unitInterval → F ≃L[ℂ] F} {ψ : ∀ y, F ≃L[ℂ] E (p y)}
    (hψ : ∀ y v, TotalSpace.mk' F (p y) (ψ y v) =
        if (y 0 : ℝ) ≤ 1 / 2 then
          TotalSpace.mk' F (u (1 - Real.smoothTransition (3 * y 0), y 1))
            (φ (1 - Real.smoothTransition (3 * y 0), y 1) v)
        else TotalSpace.mk' F (u' (Real.smoothTransition (3 * y 0 - 2), y 1))
          (φ' (Real.smoothTransition (3 * y 0 - 2), y 1) (k (y 1) v))) :
    (∀ y, (y 0 : ℝ) ≤ 1 / 2 → ((y 0 : ℝ) = 0 ∨ (y 1 : ℝ) = 0 ∨ (y 1 : ℝ) = 1) → ∀ v,
      TotalSpace.mk' F (p y) (ψ y v) = TotalSpace.mk' F x (φ₀ v)) ∧
    (∀ y, ¬(y 0 : ℝ) ≤ 1 / 2 → ((y 0 : ℝ) = 1 ∨ (y 1 : ℝ) = 0 ∨ (y 1 : ℝ) = 1) → ∀ v,
      TotalSpace.mk' F (p y) (ψ y v) = TotalSpace.mk' F x (φ₀' (k (y 1) v))) := by
  refine ⟨fun y hy hy' v ↦ ?_, fun y hy hy' v ↦ ?_⟩
  · rw [hψ, ite_eq_left hy]
    refine hφ₀ _ _ ⟨by linarith [Real.smoothTransition.le_one (3 * (y 0 : ℝ))],
      by linarith [Real.smoothTransition.nonneg (3 * (y 0 : ℝ))]⟩ (y 1).property ?_ v
    rcases hy' with h | h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [hψ, ite_eq_right hy]
    refine hφ₀' _ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      (y 1).property ?_ _
    rcases hy' with h | h | h
    · exact Or.inl (by norm_num [h, Real.smoothTransition.one_of_one_le])
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- *The clutching number of a sphere glued from two caps.* Let {lean}`u` and {lean}`u'` be maps of
the plane that agree on the line $`s = 0`, and let {lean}`p` be the sphere at {lean}`x` whose square
is {lean}`rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'`, {lean}`u` run backwards followed by
{lean}`u'`. Let {lean}`φ` and {lean}`φ'` be continuous frames of {lean}`E` along {lean}`u` and
{lean}`u'` that are constant, equal to {lean}`φ₀` and {lean}`φ₀'`, on the three edges $`s = 1`,
$`t = 0` and $`t = 1` of the unit square, and let {lean}`k` be a family of automorphisms of
{lean}`F` with $`\varphi (0, t) = \varphi' (0, t) \circ k t` along the edge $`s = 0` (it is
automatically continuous, since {lean}`φ` and {lean}`φ'` are). Then for every continuous lift
{lean}`θ` of the normalized determinant of {lean}`k` through {name}`Circle.exp`, $`2\pi` times the
clutching number of {lean}`p` is {lean}`θ 0 - θ 1`. -/
theorem clutchingNumber_mul_two_pi_eq_of_rectangleTrans {x : X} {u u' : ℝ × ℝ → X}
    (hseam : ∀ t, u (0, t) = u' (0, t)) {p : Ω^ (Fin 2) X x}
    (hp : ∀ y, p y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))
    {φ : ∀ z, F ≃L[ℂ] E (u z)} {φ' : ∀ z, F ≃L[ℂ] E (u' z)}
    (hφ : Continuous fun q : (ℝ × ℝ) × F ↦ TotalSpace.mk' F (u q.1) (φ q.1 q.2))
    (hφ' : Continuous fun q : (ℝ × ℝ) × F ↦ TotalSpace.mk' F (u' q.1) (φ' q.1 q.2))
    {φ₀ φ₀' : F ≃L[ℂ] E x}
    (hφ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      TotalSpace.mk' F (u (s, t)) (φ (s, t) v) = TotalSpace.mk' F x (φ₀ v))
    (hφ₀' : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      TotalSpace.mk' F (u' (s, t)) (φ' (s, t) v) = TotalSpace.mk' F x (φ₀' v))
    {k : unitInterval → F ≃L[ℂ] F}
    (hφk : ∀ (t : unitInterval) v, TotalSpace.mk' F (u (0, t)) (φ (0, t) v) =
      TotalSpace.mk' F (u' (0, t)) (φ' (0, t) (k t v)))
    {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    (clutchingNumber F E p : ℝ) * (2 * Real.pi) = θ 0 - θ 1 := by
  have hγ : Continuous fun q : unitInterval × F ↦ (((0 : ℝ), (q.1 : ℝ)), q.2) := by fun_prop
  have hk := continuous_transition_of_totalSpaceMk'_eq (f := fun t : unitInterval ↦ u (0, t))
    (g := fun t : unitInterval ↦ u' (0, t)) (φ := fun t ↦ φ (0, t)) (ψ := fun t ↦ φ' (0, t))
    (hφ.comp hγ) (hφ'.comp hγ) hφk
  obtain ⟨ψ, hψc, hψ⟩ := exists_frame_rectangleTrans hseam hp hφ hφ' hk hφk
  obtain ⟨hleft, hright⟩ := mk_frame_rectangleTrans_of_boundary hφ₀ hφ₀' hψ
  set e := trivializationAt F E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  rw [clutchingNumber_eq_squareBoundaryDegree p e hx hψc]
  -- The values of the clutching function at the frames `φ₀` and `φ₀' ∘ k t` at `x`.
  set c := clutchingFunction (fun _ : Unit ↦ x) (fun _ ↦ φ₀) e ()
  set c' := (φ₀'.trans (e.continuousLinearEquivAt ℂ x hx)).normalizedDet⁻¹
  have hc' (t : unitInterval) :
      clutchingFunction (fun _ : Unit ↦ x) (fun _ ↦ (k t).trans φ₀') e () =
        c' * (k t).normalizedDet⁻¹ := by
    -- Composition of continuous linear equivalences is associative by definition.
    rw [clutchingFunction_of_mem (f := fun _ : Unit ↦ x) hx,
      show ((k t).trans φ₀').trans (e.continuousLinearEquivAt ℂ x hx) =
        (k t).trans (φ₀'.trans (e.continuousLinearEquivAt ℂ x hx)) from rfl,
      ContinuousLinearEquiv.normalizedDet_trans, mul_inv, mul_comm]
  -- On the right half of the boundary the clutching function is `c' * (det k)⁻¹`, and at the
  -- corners `t = 0`, `t = 1` of the edge `s = 0` this is `c`, as `φ₀ = φ₀' ∘ k t` there.
  have hR (y : Fin 2 → unitInterval) (hy : ¬(y 0 : ℝ) ≤ 1 / 2)
      (hy' : (y 0 : ℝ) = 1 ∨ (y 1 : ℝ) = 0 ∨ (y 1 : ℝ) = 1) :
      clutchingFunction p ψ e y = c' * (k (y 1)).normalizedDet⁻¹ :=
    (clutchingFunction_eq_of_mk_eq e fun v ↦ by
      rw [ContinuousLinearEquiv.trans_apply]
      exact hright y hy hy' v).trans (hc' _)
  have hcorner (t : unitInterval) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
      c' * (k t).normalizedDet⁻¹ = c := by
    rw [← hc']
    refine clutchingFunction_eq_of_mk_eq e fun v ↦ ?_
    rw [ContinuousLinearEquiv.trans_apply, ← hφ₀' 0 t ⟨le_rfl, zero_le_one⟩ t.property (Or.inr ht),
      ← hφk t v, hφ₀ 0 t ⟨le_rfl, zero_le_one⟩ t.property (Or.inr ht)]
  have hhor (s t : unitInterval) (ht : t = 0 ∨ t = 1) :
      clutchingFunction p ψ e ![s, t] = c := by
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · exact clutchingFunction_eq_of_mk_eq e
        (hleft _ (by simpa using hs) (Or.inr (by simpa using ht)))
    · rw [hR _ (by simpa using hs) (Or.inr (by simpa using ht))]
      exact hcorner _ (by simpa using ht)
  -- Along the right edge `θc' - θ` lifts `c' * (det k)⁻¹`.
  obtain ⟨θc', hθc'⟩ := Circle.exp_surjective c'
  rw [squareBoundaryDegree_mul_two_pi_eq_of_edges
    (continuousOn_clutchingFunction_boundary p hψc e hx) (fun s ↦ hhor s 0 (Or.inl rfl))
    (fun s ↦ hhor s 1 (Or.inr rfl))
    (fun t ↦ clutchingFunction_eq_of_mk_eq e (hleft _ (by norm_num) (Or.inl (by simp))))
    (fun t ↦ by simpa using hR ![1, t] (by norm_num) (Or.inl (by simp)))
    (continuous_const.sub hθ) (θ := fun t ↦ θc' - θ t)
    fun t ↦ by rw [Circle.exp_sub, hθc', hθk, div_eq_mul_inv]]
  ring

end Clutching

/-! ### The first Chern number of the sphere bounded by two smooth caps -/

section Symplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

variable [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M} {x : M} {γ : Ω M x}
  {u u' : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A smooth based cap is at the base point on the three edges $`s = 1`, $`t = 0`, $`t = 1` of the
unit square. -/
private theorem IsSmoothBasedCap.apply_eq_of_edge (hu : IsSmoothBasedCap I γ u) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s = 1 ∨ t = 0 ∨ t = 1) : u (s, t) = x := by
  rcases hst with rfl | rfl | rfl
  · simpa using hu.apply_one ⟨t, ht⟩
  · simpa using hu.apply_seam ⟨s, hs⟩
  · simpa using hu.apply_seam_one ⟨s, hs⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- A continuous real frame {lean}`χ` of the tangent bundle along a smooth based cap {lean}`u`,
complex linear for {lean}`J` and constant on the three edges $`s = 1`, $`t = 0`, $`t = 1` of the
unit square, gives a continuous complex frame of $`(TM, J)` along {lean}`u` that is constant on
these edges, where {lean}`u` is at the base point. -/
private theorem IsSmoothBasedCap.complexFrame_of_eq_on_edges (hu : IsSmoothBasedCap I γ u)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v, χ z (Complex.I • v) = J.toContMDiff 0 (u z) (χ z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v) :
    (Continuous fun q : (ℝ × ℝ) × G ↦
      TotalSpace.mk' G (u q.1) ((J.toContMDiff 0).complexFrame (χ q.1) (hχJ q.1) q.2)) ∧
    ∃ φ₀ : G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber x,
      ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
        TotalSpace.mk' G (u (s, t)) ((J.toContMDiff 0).complexFrame (χ (s, t)) (hχJ (s, t)) v) =
          TotalSpace.mk' G x (φ₀ v) := by
  have hx₀ : u (1, 0) = x := by simpa using hu.apply_one 0
  refine ⟨(J.toContMDiff 0).continuous_complexFrame hχ hχJ,
    ((J.toContMDiff 0).complexFrame (χ (1, 0)) (hχJ (1, 0))).trans (fiberCast hx₀),
    fun s t hs ht hst v ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply, mk_fiberCast]
  refine (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _ ?_
  rw [hχ₀ s t hs ht hst v]
  -- The tangent spaces are all the model space, so equal points carry the same vectors.
  exact TotalSpace.ext ((hu.apply_eq_of_edge hs ht hst).trans hx₀.symm) HEq.rfl

/-- *The first Chern number of the sphere bounded by two smooth caps.* Let {lean}`u` and {lean}`u'`
be smooth based caps of a loop {lean}`γ` at {lean}`x`, in a manifold with a fiberwise nondegenerate
two-form {lean}`σ` taming an almost complex structure {lean}`J`. Let {lean}`χ` and {lean}`χ'` be
real frames of the tangent bundle along {lean}`u` and {lean}`u'`, continuous into the tangent
bundle, complex linear for {lean}`J`, and constant on the three edges $`s = 1`, $`t = 0`, $`t = 1`
of the unit square, where the caps are at {lean}`x`. Along {lean}`γ` they differ by a family
{lean}`k` of complex-linear automorphisms of the model (necessarily a continuous loop),
$`\chi (0, t) = \chi' (0, t) \circ k t`. Then for every continuous lift {lean}`θ` of the normalized
complex determinant of {lean}`k` through {name}`Circle.exp`, $`2\pi` times the first Chern number of
the sphere $`D' -_{v} D` by which the raw caps of {lean}`u'` and {lean}`u` differ is
{lean}`θ 0 - θ 1`.
-/
theorem IsSmoothBasedCap.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq
    (h : σ.IsNondegenerate) (hJ : σ.Tames J) (hu : IsSmoothBasedCap I γ u)
    (hu' : IsSmoothBasedCap I γ u')
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)} {χ' : ∀ z, G ≃L[ℝ] TangentSpace I (u' z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχ' : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u' q.1, χ' q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v))
    (hχJ' : ∀ z v, χ' z (Complex.I • v) = J (u' z) (χ' z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    (hχ₀' : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ' (s, t) v = χ' (1, 0) v)
    {k : unitInterval → G ≃L[ℂ] G} (hχk : ∀ (t : unitInterval) v, χ (0, t) v = χ' (0, t) (k t v))
    {θ : unitInterval → ℝ} (hθ : Continuous θ) (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    (h.firstChernHom x (hu'.homotopyClass -ᵥ hu.homotopyClass) : ℝ) * (2 * Real.pi) =
      θ 0 - θ 1 := by
  obtain ⟨p, hp, hvsub⟩ := hu.exists_genLoop_homotopyClass_vsub_homotopyClass hu'
  rw [(congrArg (h.firstChernHom x) hvsub).trans (h.firstChernHom_apply_mk G hJ 0 p)]
  -- The complex frames of `(TM, J)` along the two caps.
  have hJ₀ {b : M} (w : TangentSpace I b) : J b w = J.toContMDiff 0 b w :=
    (J.toContMDiff_apply 0 b w).symm
  have hχJc (z : ℝ × ℝ) (v : G) := (hχJ z v).trans (hJ₀ _)
  have hχJc' (z : ℝ × ℝ) (v : G) := (hχJ' z v).trans (hJ₀ _)
  obtain ⟨hφ, φ₀, hφ₀⟩ := hu.complexFrame_of_eq_on_edges hχ hχJc hχ₀
  obtain ⟨hφ', φ₀', hφ₀'⟩ := hu'.complexFrame_of_eq_on_edges hχ' hχJc' hχ₀'
  have hseam := hu.apply_zero_eq_apply_zero hu'
  refine clutchingNumber_mul_two_pi_eq_of_rectangleTrans hseam hp
    (φ := fun z ↦ (J.toContMDiff 0).complexFrame (χ z) (hχJc z))
    (φ' := fun z ↦ (J.toContMDiff 0).complexFrame (χ' z) (hχJc' z)) hφ hφ' hφ₀ hφ₀' (k := k)
    (fun t v ↦ (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _ ?_) hθ hθk
  rw [hχk t v]
  exact TotalSpace.ext (hseam t) HEq.rfl

/-! ### Frames over a cap that are constant on its edges at the base point -/

/-- A retraction of the plane onto the three edges $`s = 1`, $`t = 0`, $`t = 1` of the unit square:
clamp to the square, then apply, in the coordinates $`(1 - s, t)`, a retraction of the cylinder
$`I \times I` onto $`\{0\} \times I \cup I \times \{0, 1\}` given by the homotopy extension property
of $`\{0, 1\}`. -/
private theorem exists_capEdgeRetraction :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, Continuous ρ ∧
      (∀ z, (ρ z).1 ∈ Icc (0 : ℝ) 1 ∧ (ρ z).2 ∈ Icc (0 : ℝ) 1 ∧
        ((ρ z).1 = 1 ∨ (ρ z).2 = 0 ∨ (ρ z).2 = 1)) ∧
      ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → (s = 1 ∨ t = 0 ∨ t = 1) →
        ρ (s, t) = (s, t) := by
  obtain ⟨r, hr, hr'⟩ := hasHomotopyExtensionProperty_zero_one.exists_retraction
  -- The point of the cylinder `I × I` with coordinates `(1 - s, t)` after clamping.
  let q : ℝ × ℝ → unitInterval × unitInterval := fun z ↦
    (unitInterval.symm (projIcc 0 1 zero_le_one z.1), projIcc 0 1 zero_le_one z.2)
  have hq : Continuous q := by
    fun_prop (disch := exact zero_le_one)
  refine ⟨fun z ↦ (1 - ((r (q z)).1 : ℝ), ((r (q z)).2 : ℝ)),
    by fun_prop, fun z ↦ ?_, fun s t hs ht hst ↦ ?_⟩
  · refine ⟨⟨by linarith [unitInterval.le_one (r (q z)).1],
      by linarith [unitInterval.nonneg (r (q z)).1]⟩, (r (q z)).2.property, ?_⟩
    obtain h | h | h : (r (q z)).1 = 0 ∨ (r (q z)).2 = 0 ∨ (r (q z)).2 = 1 :=
      mem_cylinderExtensionDomain_iff.1 (hr (q z))
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (by simp [h]))
  · have hqst : q (s, t) = (unitInterval.symm ⟨s, hs⟩, ⟨t, ht⟩) := by
      simp only [q, projIcc_of_mem _ hs, projIcc_of_mem _ ht]
    beta_reduce
    rw [hqst, hr' _ ?_]
    · simp
    rw [mem_cylinderExtensionDomain_iff]
    rcases hst with rfl | rfl | rfl
    · exact Or.inl (Subtype.ext (by simp))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

omit [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M]
  [SigmaCompactSpace M] in
/-- *Normalizing a frame over a cap on its edges.* Let {lean}`φ` be a continuous frame of the
tangent bundle along a smooth based cap {lean}`u`, complex linear for {lean}`J`. Composing it with
the change of frame $`A z = \varphi(\rho z)^{-1} \circ \varphi(1, 0)`, read through a retraction
$`\rho` of the plane onto the three edges $`s = 1`, $`t = 0`, $`t = 1` of the unit square, gives a
frame $`z \mapsto \varphi z \circ A z` which is still continuous and complex linear, and is constant
on these edges. Each $`A z` compares two values of {lean}`φ` at the base point:
$`\varphi y \circ A z = \varphi (1, 0)` for a point $`y` where {lean}`u` is at the base point. -/
private theorem IsSmoothBasedCap.exists_frame_eq_on_edges_of_frame (hu : IsSmoothBasedCap I γ u)
    {φ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hφ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, φ q.1 q.2⟩ : TangentBundle I M))
    (hφJ : ∀ z v, φ z (Complex.I • v) = J (u z) (φ z v)) :
    ∃ A : ℝ × ℝ → G ≃L[ℝ] G,
      Continuous (fun q : (ℝ × ℝ) × G ↦
        (⟨u q.1, (A q.1).trans (φ q.1) q.2⟩ : TangentBundle I M)) ∧
      (∀ z v, (A z).trans (φ z) (Complex.I • v) = J (u z) ((A z).trans (φ z) v)) ∧
      (∀ z, ∃ y, u y = u (1, 0) ∧ ∀ v, φ y (A z v) = φ (1, 0) v) ∧
      ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
        (A (s, t)).trans (φ (s, t)) v = (A (1, 0)).trans (φ (1, 0)) v := by
  obtain ⟨ρ, hρ, hρmem, hρeq⟩ := exists_capEdgeRetraction
  have hcorner : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hρx (z : ℝ × ℝ) : u (ρ z) = u (1, 0) := by
    obtain ⟨h₁, h₂, h₃⟩ := hρmem z
    exact (hu.apply_eq_of_edge h₁ h₂ h₃).trans
      (hu.apply_eq_of_edge hcorner.1 hcorner.2 (Or.inl rfl)).symm
  -- The change of frame from `φ` at the retraction of `z` back to `φ` at the corner `(1, 0)`.
  let A : ℝ × ℝ → G ≃L[ℝ] G := fun z ↦ (φ (1, 0)).trans (φ (ρ z)).symm
  -- `A z` composes frames at the points `(1, 0)` and `ρ z`, whose tangent spaces are equal only
  -- definitionally, so `ContinuousLinearEquiv.trans_apply` does not rewrite it.
  have hA_apply (z : ℝ × ℝ) (v : G) : A z v = (φ (ρ z)).symm (φ (1, 0) v) := rfl
  have hA : Continuous fun z ↦ (A z : G →L[ℝ] G) := by
    refine continuous_trans_symm_of_continuous_frame (f := u ∘ ρ) (φ := fun _ ↦ φ (1, 0))
      (ψ := fun z ↦ φ (ρ z)) ?_ (hφ.comp ((hρ.comp continuous_fst).prodMk continuous_snd))
    refine (hφ.comp ((continuous_const (y := ((1, 0) : ℝ × ℝ))).prodMk
      continuous_snd)).congr fun q ↦ ?_
    exact TotalSpace.ext (hρx q.1).symm HEq.rfl
  -- On the edges the retraction is the identity, so the frame is `φ (1, 0)`.
  have hfix {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s = 1 ∨ t = 0 ∨ t = 1) (w : G) : (A (s, t)).trans (φ (s, t)) w = φ (1, 0) w := by
    rw [ContinuousLinearEquiv.trans_apply, hA_apply, hρeq s t hs ht hst]
    exact (φ (s, t)).apply_symm_apply _
  refine ⟨A, hφ.comp (continuous_fst.prodMk ((hA.comp continuous_fst).clm_apply continuous_snd)),
    fun z v ↦ ?_, fun z ↦ ⟨ρ z, hρx z, fun v ↦ (φ (ρ z)).apply_symm_apply _⟩,
    fun s t hs ht hst v ↦ ?_⟩
  · -- `A z` is complex linear: both frames are complex linear for `J` at the same point `x`.
    have hJ (w : E) : J (u (1, 0)) w = J (u (ρ z)) w := by
      rw [hρx]
    have hAI : A z (Complex.I • v) = Complex.I • A z v :=
      SmoothAlmostComplexStructure.trans_symm_I_smul (x := u (ρ z))
        (fun w ↦ (hφJ (1, 0) w).trans (hJ _)) (hφJ (ρ z)) v
    rw [ContinuousLinearEquiv.trans_apply, hAI, hφJ]
    -- Both sides are `J (u z)` applied to `φ z (A z v)`.
    rfl
  · rw [hfix hs ht hst, hfix hcorner.1 hcorner.2 (Or.inl rfl)]

omit [T2Space M] [SigmaCompactSpace M] in
/-- *Frames over a cap.* Along every smooth based cap {lean}`u` of a loop at {lean}`x` there is a
real frame of the tangent bundle, continuous into the tangent bundle and complex linear for an
almost complex structure {lean}`J`, that is constant on the three edges $`s = 1`, $`t = 0`, $`t = 1`
of the unit square, where {lean}`u` is at {lean}`x`: a frame of the tangent bundle over the disc.
Such frames are the input of
{name}`TauCeti.Floer.IsSmoothBasedCap.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq`.
-/
theorem IsSmoothBasedCap.exists_frame_eq_on_edges (hu : IsSmoothBasedCap I γ u) :
    ∃ χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z),
      Continuous (fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ z v, χ z (Complex.I • v) = J (u z) (χ z v)) ∧
      ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
        χ (s, t) v = χ (1, 0) v := by
  obtain ⟨φ, hφ, hφJ⟩ :=
    (J.toContMDiff 0).exists_continuous_frame (G := G) hu.contMDiff.continuous
  obtain ⟨A, hc, hJ, -, hedge⟩ := hu.exists_frame_eq_on_edges_of_frame hφ fun z v ↦
    (hφJ z v).trans (SmoothAlmostComplexStructure.toContMDiff_apply J 0 _ _)
  exact ⟨fun z ↦ (A z).trans (φ z), hc, hJ, hedge⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- *Unitary frames over a cap.* Let {lean}`J` be an almost complex structure compatible with a
two-form {lean}`σ`, and {lean}`K` a complex inner product space of the right dimension. Along every
smooth based cap {lean}`u` of a loop at {lean}`x` there is a real frame
$`\chi z : K \simeq T_{u z} M`, continuous into the tangent bundle, complex linear for {lean}`J`,
carrying the symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` of
{lean}`K` to {lean}`σ`, and constant on the three edges $`s = 1`, $`t = 0`, $`t = 1` of the unit
square, where {lean}`u` is at {lean}`x`: a unitary trivialization of $`(TM, \sigma, J)` over the
disc. -/
theorem IsSmoothBasedCap.exists_unitary_frame_eq_on_edges {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [Fact (finrank ℝ E = 2 * finrank ℂ K)]
    (hJ : σ.Compatible J) (hu : IsSmoothBasedCap I γ u) :
    ∃ χ : ∀ z, K ≃L[ℝ] TangentSpace I (u z),
      Continuous (fun q : (ℝ × ℝ) × K ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ z v, χ z (Complex.I • v) = J (u z) (χ z v)) ∧
      (∀ z v w, σ.eval₂ (u z) (χ z v) (χ z w) = (inner ℂ v w).im) ∧
      ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
        χ (s, t) v = χ (1, 0) v := by
  obtain ⟨φ, hφ, hφJ, -, hφσ⟩ := hJ.exists_continuous_unitary_frame (G := K) hu.contMDiff.continuous
  obtain ⟨A, hc, hJA, hpull, hedge⟩ := hu.exists_frame_eq_on_edges_of_frame hφ hφJ
  refine ⟨fun z ↦ (A z).trans (φ z), hc, hJA, fun z v w ↦ ?_, hedge⟩
  -- `A z` compares two values of the unitary frame `φ` at the base point, so it is unitary.
  obtain ⟨y, hy, hyA⟩ := hpull z
  calc σ.eval₂ (u z) ((A z).trans (φ z) v) ((A z).trans (φ z) w)
      = (inner ℂ (A z v) (A z w)).im := hφσ z _ _
    _ = σ.eval₂ (u y) (φ y (A z v)) (φ y (A z w)) := (hφσ y _ _).symm
    _ = σ.eval₂ (u y) (φ (1, 0) v) (φ (1, 0) w) := by rw [hyA, hyA]
    _ = σ.eval₂ (u (1, 0)) (φ (1, 0) v) (φ (1, 0) w) := by rw [hy]
    _ = (inner ℂ v w).im := hφσ _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A frame over the unit square constant on its three edges $`s = 1`, $`t = 0`, $`t = 1`, such as
the frames over a cap of {name}`TauCeti.Floer.IsSmoothBasedCap.exists_unitary_frame_eq_on_edges`,
takes the same value at any two points of these edges. -/
theorem apply_eq_apply_of_eq_on_edges {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {χ : ∀ z, K ≃L[ℝ] TangentSpace I (u z)}
    (hχ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {s t s' t' : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hst : s = 1 ∨ t = 0 ∨ t = 1)
    (hs' : s' ∈ Icc 0 1) (ht' : t' ∈ Icc 0 1) (hst' : s' = 1 ∨ t' = 0 ∨ t' = 1) (v : K) :
    χ (s, t) v = χ (s', t') v :=
  (hχ s t hs ht hst v).trans (hχ s' t' hs' ht' hst' v).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A frame over the unit square constant on its three edges $`s = 1`, $`t = 0`, $`t = 1` takes the
same value at the two ends $`(0, 0)` and $`(0, 1)` of the edge $`s = 0`: along the loop of a cap,
frames over the cap restrict to periodic frames. -/
theorem apply_zero_eq_apply_one_of_eq_on_edges {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] {χ : ∀ z, K ≃L[ℝ] TangentSpace I (u z)}
    (hχ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v) (v : K) : χ (0, 0) v = χ (0, 1) v :=
  apply_eq_apply_of_eq_on_edges hχ unitInterval.zero_mem unitInterval.zero_mem
    (Or.inr (Or.inl rfl)) unitInterval.zero_mem unitInterval.one_mem (Or.inr (Or.inr rfl)) v

end Symplectic

end TauCeti.Floer
