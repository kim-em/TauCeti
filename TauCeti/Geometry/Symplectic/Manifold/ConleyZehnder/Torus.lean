/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder
public import TauCeti.Topology.VectorBundle.Complex.TorusClutching
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.Topology.VectorBundle.Complex.RectangleTrans
import scripts.DocRoles

set_option doc.verso true

/-!
# The Conley–Zehnder index through two cylinders and the torus they bound

Let $`(M, \sigma)` be a symplectic manifold, $`\gamma_0` a reference loop with a periodic symplectic
frame $`\varphi_0` of the tangent bundle along it, and $`\gamma` a loop, for instance a one-periodic
orbit of a Hamiltonian in the free homotopy class of $`\gamma_0`. A smooth cylinder $`u` from
$`\gamma` to $`\gamma_0` grades a continuous family $`\Phi` of linear symplectic maps along
$`\gamma`, such as the linearized flow along the orbit, by the Conley–Zehnder index of $`\Phi` read
in a frame of the cylinder extending $`\varphi_0`
({name}`TauCeti.IsSmoothCylinder.conleyZehnderIndex`). Two cylinders $`u` and $`u'` from $`\gamma`
to $`\gamma_0` glue, $`u` run backwards followed by $`u'`, to a map of the torus

{forward_lean (ns := TauCeti.IsSmoothCylinder)}`w = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'`,

which runs along $`\gamma_0` on the edges $`s = 0` and $`s = 1` of the unit square and along
$`\gamma` on its middle line $`s = 1/2`. This file proves the *cylinder-change law*
({forward}`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber`):

$`\operatorname{CZ}(\Phi; u') = \operatorname{CZ}(\Phi; u) - 2 c_1(w)`,

where $`c_1(w)` is the first Chern number of the tangent bundle on the torus $`w`, its clutching
number ({name}`TauCeti.torusClutchingNumber`) for any almost complex structure tamed by $`\sigma`.
So when the first Chern number vanishes on tori, the Chern half of symplectic atoroidality, the
index does not depend on the cylinder
({forward}`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_of_torusClutchingNumber_eq_zero`): for a
fixed reference frame, the grading of a one-periodic orbit through a cylinder to $`\gamma_0` is
independent of the cylinder.

The proof follows the recapping law for capped loops
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.ConleyZehnder")}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq_sub_two_mul_firstChernHom`),
with the sphere glued from two caps replaced by the torus glued from two cylinders.

* *Clutching* ({name}`TauCeti.torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans`, in
  {module}`TauCeti.Topology.VectorBundle.Complex.RectangleTrans`). Let $`\varphi` and $`\varphi'` be
  continuous frames of a complex vector bundle along $`u` and $`u'`, periodic on the loops of the
  cylinders and equal along $`\gamma_0`, which differ along $`\gamma` by a loop $`k` of
  automorphisms of the model, $`\varphi (0, t) = \varphi' (0, t) \circ k t`. They glue to a frame
  $`\Psi` over the square of $`w` with $`\Psi (1, t) = \Psi (0, t) \circ k t`, so the clutching
  number of $`w` is $`-\operatorname{wind}(\det k)`
  ({name}`TauCeti.torusClutchingNumber_mul_two_pi_eq_of_frame`).
* *Unitary frames.* For a compatible almost complex structure $`J`, the tangent bundle has a
  periodic unitary frame along $`\gamma_0`
  ({name}`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame_loop`), and every smooth
  cylinder has a unitary frame extending it
  ({forward}`TauCeti.IsSmoothCylinder.exists_unitary_isCylinderFrame`). Along $`\gamma` two such
  frames differ by a loop $`k` of unitary maps, and the index read in them changes by twice the
  winding of $`\det k`
  ({name}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_mul_two_pi_eq_of_complex`).
* *Reference frames.* Changing the reference frame shifts the indices through $`u` and $`u'` by the
  same amount ({name}`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_add_maslovIndex`), so the law
  for a unitary reference frame gives it for every reference frame.

## Main results

* {forward}`TauCeti.IsSmoothCylinder.exists_unitary_isCylinderFrame`: unitary frames of a cylinder
  extending a periodic unitary reference frame.
* {forward}`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber`: the
  cylinder-change law.
* {forward}`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_of_torusClutchingNumber_eq_zero`: under
  the Chern condition on tori the index does not depend on the cylinder.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lecture 2 (the Conley–Zehnder index in a trivialization along a
  periodic orbit and its change with the trivialization).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2 (the grading of noncontractible
  orbits through reference loops, which needs $`f^*(2c_1) = 0` on tori).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Topology.Homotopy Manifold ContDiff

namespace TauCeti

/-! ### Unitary frames of a cylinder -/

section Symplectic

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {γ γ₀ : ℝ → M} {u u' : ℝ × ℝ → M}

/-- *Unitary frames of a cylinder.* Let {lean}`J` be an almost complex structure compatible with
{lean}`σ`, {lean}`G` a complex inner product space of half the real dimension of {lean}`M`, and
{lean}`ψ₀` a unitary frame of the tangent bundle along the reference loop {lean}`γ₀`, complex linear
for {lean}`J`, carrying $`\operatorname{Im} \langle \cdot, \cdot \rangle` to {lean}`σ` and periodic,
{lean}`ψ₀ 0 = ψ₀ 1`. Then every smooth cylinder {lean}`u` from {lean}`γ` to {lean}`γ₀` carries a
frame along {lean}`u` on the whole plane, complex linear for {lean}`J` and carrying
$`\operatorname{Im} \langle \cdot, \cdot \rangle` to {lean}`σ`, whose restriction to the unit square
is a frame of the cylinder extending {lean}`ψ₀`. -/
theorem IsSmoothCylinder.exists_unitary_isCylinderFrame {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
    (hJ : σ.Compatible J) (hu : IsSmoothCylinder I γ γ₀ u)
    {ψ₀ : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ₀ t)}
    (hψ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t : unitInterval ↦ γ₀ t) ψ₀)
    (hψ₀₁ : ∀ v, ψ₀ 0 v = ψ₀ 1 v) (hψ₀J : ∀ t v, ψ₀ t (Complex.I • v) = J (γ₀ t) (ψ₀ t v)) :
    ∃ χ : ∀ z : ℝ × ℝ, G ≃L[ℝ] TangentSpace I (u z),
      IsSymplecticFrame σ (imInnerSymplecticForm G) u χ ∧
      IsCylinderFrame σ (imInnerSymplecticForm G) u ψ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))) ∧
      ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v) := by
  obtain ⟨Ψ, hΨc, hΨJ, -, hΨσ⟩ := hJ.exists_continuous_unitary_frame (G := G)
    hu.contMDiff.continuous
  have hΨ : IsSymplecticFrame σ (imInnerSymplecticForm G) u Ψ :=
    ⟨hΨc, fun z v w ↦ by rw [hΨσ, imInnerSymplecticForm_apply]⟩
  exact hu.exists_isCylinderFrame_of_isSymplecticFrame hΨ hψ₀ hψ₀₁ (j := (Complex.I • ·))
    (K := fun x ↦ J x) hΨJ hψ₀J

/-! ### The cylinder-change law -/

/-- *The torus clutching number from complex frames of two cylinders.* For smooth cylinders
{lean}`u` and {lean}`u'` from {lean}`γ` to {lean}`γ₀`, complex frames {lean}`χ` and {lean}`χ'` of
$`(TM, J)` along them, periodic on the loops of the cylinders and equal along {lean}`γ₀`, that
differ along {lean}`γ` by a loop {lean}`k` of complex automorphisms of the model, the torus
{lean}`w` glued from the two cylinders has $`2\pi` times its clutching number equal to minus the
winding of $`\det k`. -/
private theorem torusClutchingNumber_mul_two_pi_eq_of_complex_frames {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] (hu : IsSmoothCylinder I γ γ₀ u)
    (hu' : IsSmoothCylinder I γ γ₀ u') {w : C(Fin 2 → unitInterval, M)}
    (hw : ∀ y, w y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)} {χ' : ∀ z, G ≃L[ℝ] TangentSpace I (u' z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχ' : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u' q.1, χ' q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v))
    (hχJ' : ∀ z v, χ' z (Complex.I • v) = J (u' z) (χ' z v))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, χ (s, 1) v = χ (s, 0) v)
    (hper' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, χ' (s, 1) v = χ' (s, 0) v)
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, χ (1, t) v = χ' (1, t) v)
    {k : unitInterval → G ≃L[ℂ] G} (hχk : ∀ (t : unitInterval) v, χ (0, t) v = χ' (0, t) (k t v))
    {θ : unitInterval → ℝ} (hθ : Continuous θ) (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
    (torusClutchingNumber G (J.toContMDiff 0).toContinuousComplexStructure.Fiber w : ℝ) *
      (2 * Real.pi) = θ 0 - θ 1 := by
  have hJ₀ {b : M} (w : TangentSpace I b) : J b w = J.toContMDiff 0 b w :=
    (J.toContMDiff_apply 0 b w).symm
  have hχJc (z : ℝ × ℝ) (v : G) := (hχJ z v).trans (hJ₀ _)
  have hχJc' (z : ℝ × ℝ) (v : G) := (hχJ' z v).trans (hJ₀ _)
  -- The complex frames are `χ` and `χ'` followed by the identification of `TM` with the fibres of
  -- `(TM, J)`, so points of the total space are compared in the tangent bundle.
  set J₀ := J.toContMDiff 0
  refine torusClutchingNumber_mul_two_pi_eq_of_rectangleTrans
    (φ := fun z ↦ J₀.complexFrame (χ z) (hχJc z)) (φ' := fun z ↦ J₀.complexFrame (χ' z) (hχJc' z))
    (fun t ↦ (hu.apply_zero t).trans (hu'.apply_zero t).symm) hw
    (J₀.continuous_complexFrame hχ hχJc) (J₀.continuous_complexFrame hχ' hχJc')
    (fun s hs v ↦ J₀.mk_complexFrame_eq_mk_complexFrame _ _ ?_)
    (fun s hs v ↦ J₀.mk_complexFrame_eq_mk_complexFrame _ _ ?_)
    (fun t ht v ↦ J₀.mk_complexFrame_eq_mk_complexFrame _ _ ?_) (k := k)
    (fun t v ↦ J₀.mk_complexFrame_eq_mk_complexFrame _ _ ?_) hθ hθk
  · exact TotalSpace.ext (hu.periodic s hs) (heq_of_eq (hper s hs v))
  · exact TotalSpace.ext (hu'.periodic s hs) (heq_of_eq (hper' s hs v))
  · exact TotalSpace.ext ((hu.apply_one t ht).trans (hu'.apply_one t ht).symm)
      (heq_of_eq (hend t ht v))
  · exact TotalSpace.ext ((hu.apply_zero t).trans (hu'.apply_zero t).symm) (heq_of_eq (hχk t v))

/-- *The cylinder-change law for unitary frames.* Let {lean}`χ` and {lean}`χ'` be frames along
smooth cylinders {lean}`u` and {lean}`u'` from {lean}`γ` to {lean}`γ₀`, complex linear for an almost
complex structure {lean}`J` tamed by {lean}`σ` and carrying
$`\operatorname{Im} \langle \cdot, \cdot \rangle` to {lean}`σ`, whose restrictions to the unit
square are frames of the cylinders extending the same reference frame {lean}`ψ₀`. Then the
Conley–Zehnder index of {lean}`Φ` read in {lean}`χ'` along {lean}`γ` is its index read in {lean}`χ`
minus twice the torus clutching number of the torus glued from the two cylinders. -/
private theorem frameConleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] (hu : IsSmoothCylinder I γ γ₀ u)
    (hu' : IsSmoothCylinder I γ γ₀ u') {w : C(Fin 2 → unitInterval, M)}
    (hw : ∀ y, w y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))
    {ψ₀ : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ₀ t)}
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)} {χ' : ∀ z, G ≃L[ℝ] TangentSpace I (u' z)}
    (hχs : IsSymplecticFrame σ (imInnerSymplecticForm G) u χ)
    (hχs' : IsSymplecticFrame σ (imInnerSymplecticForm G) u' χ')
    (hχ : IsCylinderFrame σ (imInnerSymplecticForm G) u ψ₀ (fun p ↦ χ ((p.1 : ℝ), (p.2 : ℝ))))
    (hχ' : IsCylinderFrame σ (imInnerSymplecticForm G) u' ψ₀ (fun p ↦ χ' ((p.1 : ℝ), (p.2 : ℝ))))
    (hχJ : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v))
    (hχJ' : ∀ z v, χ' z (Complex.I • v) = J (u' z) (χ' z v))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ'.isSymplecticFrame_apply_zero hu') hΦ
        hΦσ =
      frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ.isSymplecticFrame_apply_zero hu) hΦ
        hΦσ - 2 * (torusClutchingNumber G (J.toContMDiff 0).toContinuousComplexStructure.Fiber w :
          ℝ) := by
  -- The restrictions of the frames to `γ`.
  let φ : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ t) := fun t ↦ χ (0, t)
  let φ' : ∀ t : unitInterval, G ≃L[ℝ] TangentSpace I (γ t) := fun t ↦ χ' (0, t)
  have hφ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t : unitInterval ↦ γ t) φ :=
    hχ.isSymplecticFrame_apply_zero hu
  have hφ' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t : unitInterval ↦ γ t) φ' :=
    hχ'.isSymplecticFrame_apply_zero hu'
  -- Along `γ` both frames are complex linear for `J`.
  have hφJ (t : unitInterval) (v : G) : φ t (Complex.I • v) = J (γ t) (φ t v) :=
    (hχJ (0, t) v).trans (J.apply_congr (hu.apply_zero t) _)
  have hφJ' (t : unitInterval) (v : G) : φ' t (Complex.I • v) = J (γ t) (φ' t v) :=
    (hχJ' (0, t) v).trans (J.apply_congr (hu'.apply_zero t) _)
  -- So they differ by complex-linear maps `k t`, with `φ(t) = φ'(t) ∘ k(t)`.
  obtain ⟨k, hk, hχk⟩ := J.exists_continuous_complex_frame_change hφ.continuous hφ'.continuous
    hφJ hφJ'
  -- A continuous lift `θ` of the normalized determinant of `k` computes the clutching number.
  obtain ⟨θ, hθ⟩ := Circle.exists_lift
    (⟨⟨fun t ↦ (k t).normalizedDet, hk.normalizedDet⟩, rfl, rfl⟩ : Path _ _)
  have hθk (t : unitInterval) : Circle.exp (θ t) = (k t).normalizedDet := hθ t
  have hc := torusClutchingNumber_mul_two_pi_eq_of_complex_frames hu hu' hw hχs.continuous
    hχs'.continuous hχJ hχJ' (fun s hs v ↦ hχ.periodic ⟨s, hs⟩ v)
    (fun s hs v ↦ hχ'.periodic ⟨s, hs⟩ v)
    (fun t ht v ↦ (hχ.apply_one ⟨t, ht⟩ v).trans (hχ'.apply_one ⟨t, ht⟩ v).symm) hχk
    θ.continuous hθk
  -- The change of frame along `γ` is a loop, and changes the index by twice the winding of
  -- `det k`.
  have hper := trans_symm_zero_eq_trans_symm_one (I := I) (γ := fun t : unitInterval ↦ γ t)
    (χ := φ) (χ' := φ') (fun v ↦ (hχ.periodic 0 v).symm) fun v ↦ (hχ'.periodic 0 v).symm
  have hm := frameConleyZehnderIndex_mul_two_pi_eq_of_complex hφ hφ' hper hχk θ.continuous hθk
    hΦ hΦσ
  refine mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
  linear_combination hm + 2 * hc

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The square glued from two smooth cylinders from {lean}`γ` to {lean}`γ₀`, {lean}`u` run backwards
followed by {lean}`u'`, is a map of the torus: it agrees on its left and right edges, where it runs
along {lean}`γ₀`, and on its top and bottom edges, since the loops of the cylinders close up. -/
private theorem IsSmoothCylinder.rectangleTrans_apply_eq (hu : IsSmoothCylinder I γ γ₀ u)
    (hu' : IsSmoothCylinder I γ γ₀ u') {w : C(Fin 2 → unitInterval, M)}
    (hw : ∀ y, w y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ))) :
    (∀ t, w ![1, t] = w ![0, t]) ∧ ∀ s, w ![s, 1] = w ![s, 0] := by
  have hcyl := hu.comp_prodMap_one_sub_trans hu'
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩ <;> rw [hw, hw] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Icc.coe_one, Icc.coe_zero]
  · rw [hcyl.apply_one t t.property, hcyl.apply_zero, hu.apply_one t t.property]
  · exact hcyl.periodic s s.property

variable [T2Space M] [SigmaCompactSpace M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀ t)}

/-- *The cylinder-change law for the Conley–Zehnder index.* Let {lean}`σ` be a fiberwise
nondegenerate two-form, {lean}`γ₀` a reference loop with a symplectic frame {lean}`φ₀` of the
tangent bundle along it, {lean}`φ₀ 0 = φ₀ 1`, and {lean}`u`, {lean}`u'` two smooth cylinders from a
loop {lean}`γ` to {lean}`γ₀`. Let {lean}`w` be the torus
{lean}`rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u'` glued from them, {lean}`u` run backwards
followed by {lean}`u'`. Then for every continuous family {lean}`Φ` of linear maps along {lean}`γ`
preserving {lean}`σ`, the Conley–Zehnder index of {lean}`Φ` through {lean}`u'` is its index through
{lean}`u` minus twice the first Chern number of the tangent bundle on {lean}`w`: its torus clutching
number for any almost complex structure {lean}`J` tamed by {lean}`σ` and any complex model fibre
{lean}`G`. -/
theorem IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber
    (h : σ.IsNondegenerate) (hu : IsSmoothCylinder I γ γ₀ u) (hu' : IsSmoothCylinder I γ γ₀ u')
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    (hJ : σ.Tames J) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] {w : C(Fin 2 → unitInterval, M)}
    (hw : ∀ y, w y = rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)))
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu'.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ = hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ -
      2 * (torusClutchingNumber G (J.toContMDiff 0).toContinuousComplexStructure.Fiber w : ℝ) := by
  let G₀ := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))
  have : Fact (finrank ℝ E = 2 * finrank ℂ G₀) := ⟨h.two_mul_finrank_euclideanSpace (γ₀ 0)⟩
  obtain ⟨J₀, hJ₀⟩ := h.exists_compatible
  -- A periodic unitary frame `ψ₀` along the reference loop, for the compatible structure `J₀`.
  have hγ₀ : Continuous fun t : unitInterval ↦ γ₀ t :=
    (hu.contMDiff.continuous.comp (by fun_prop : Continuous fun t : unitInterval ↦
      ((1 : ℝ), (t : ℝ)))).congr fun t ↦ hu.apply_one t t.property
  have hγ₀₁ : γ₀ (0 : unitInterval) = γ₀ (1 : unitInterval) := by
    rw [Icc.coe_zero, Icc.coe_one, ← hu.apply_one 0 ⟨le_rfl, zero_le_one⟩,
      ← hu.apply_one 1 ⟨zero_le_one, le_rfl⟩, hu.periodic 1 ⟨zero_le_one, le_rfl⟩]
  obtain ⟨ψ₀, hψ₀c, hψ₀J, -, hψ₀σ, hψ₀₁⟩ :=
    hJ₀.exists_continuous_unitary_frame_loop (G := G₀) hγ₀ hγ₀₁
  have hψ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G₀) (fun t : unitInterval ↦ γ₀ t) ψ₀ :=
    ⟨hψ₀c, fun t v w ↦ by rw [hψ₀σ, imInnerSymplecticForm_apply]⟩
  -- The law for unitary frames of the two cylinders extending `ψ₀`.
  obtain ⟨χ, hχs, hχ, hχJ⟩ := hu.exists_unitary_isCylinderFrame hJ₀ hψ₀ hψ₀₁ hψ₀J
  obtain ⟨χ', hχs', hχ', hχJ'⟩ := hu'.exists_unitary_isCylinderFrame hJ₀ hψ₀ hψ₀₁ hψ₀J
  have hlaw := frameConleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber hu hu' hw hχs hχs' hχ
    hχ' hχJ hχJ' hΦ hΦσ
  -- The torus clutching number does not depend on the tame structure or the model.
  obtain ⟨hR, hT⟩ := hu.rectangleTrans_apply_eq hu' hw
  rw [Tames.torusClutchingNumber_eq G G₀ hJ hJ₀.tames 0 0 w hR hT] at hlaw
  -- Change the reference frame to `ψ₀`, moved to the model `W` by a linear symplectomorphism.
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism ω₀ (imInnerSymplecticForm G₀)
    (((φ₀ 0).toLinearEquiv.finrank_eq).trans (ψ₀ 0).toLinearEquiv.finrank_eq.symm)
  have he' : ∀ v w, imInnerSymplecticForm G₀ (e.toContinuousLinearEquiv v)
      (e.toContinuousLinearEquiv w) = ω₀ v w := he.apply
  rw [hu'.conleyZehnderIndex_eq_add_maslovIndex h (hψ₀.trans _ he') (fun v ↦ hψ₀₁ _) hφ₀ hφ₀₁ hΦ
      hΦσ, hu.conleyZehnderIndex_eq_add_maslovIndex h (hψ₀.trans _ he') (fun v ↦ hψ₀₁ _) hφ₀ hφ₀₁
      hΦ hΦσ, hu'.conleyZehnderIndex_trans h hψ₀ hψ₀₁ _ he',
    hu.conleyZehnderIndex_trans h hψ₀ hψ₀₁ _ he', hu'.conleyZehnderIndex_eq h hψ₀ hψ₀₁ hχ',
    hu.conleyZehnderIndex_eq h hψ₀ hψ₀₁ hχ, hlaw]
  ring

/-- *Independence of the cylinder under the Chern condition on tori.* If the first Chern number of
the tangent bundle vanishes on every map of the torus, that is, the torus clutching number of
$`(TM, J)` vanishes for an almost complex structure {lean}`J` tamed by {lean}`σ`, then the
Conley–Zehnder index of a continuous family {lean}`Φ` of linear maps along {lean}`γ` preserving
{lean}`σ` is the same through every smooth cylinder from {lean}`γ` to the reference loop {lean}`γ₀`.
-/
theorem IsSmoothCylinder.conleyZehnderIndex_eq_of_torusClutchingNumber_eq_zero
    (h : σ.IsNondegenerate) (hu : IsSmoothCylinder I γ γ₀ u) (hu' : IsSmoothCylinder I γ γ₀ u')
    (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀ t) φ₀) (hφ₀₁ : ∀ v, φ₀ 0 v = φ₀ 1 v)
    (hJ : σ.Tames J) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)]
    (hc : ∀ w : C(Fin 2 → unitInterval, M),
      torusClutchingNumber G (J.toContMDiff 0).toContinuousComplexStructure.Fiber w = 0)
    {Φ : ∀ t : unitInterval, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ (t : unitInterval) u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu'.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ = hu.conleyZehnderIndex h hφ₀ hφ₀₁ hΦ hΦσ := by
  let w : C(Fin 2 → unitInterval, M) :=
    ⟨fun y ↦ rectangleTrans (u ∘ Prod.map (fun s ↦ 1 - s) id) u' ((y 0 : ℝ), (y 1 : ℝ)),
      ((hu.comp_prodMap_one_sub_trans hu').contMDiff.continuous.comp (by fun_prop))⟩
  rw [hu.conleyZehnderIndex_eq_sub_two_mul_torusClutchingNumber h hu' hφ₀ hφ₀₁ hJ G
    (w := w) (fun _ ↦ rfl) hΦ hΦσ, hc w, Int.cast_zero, mul_zero, sub_zero]

end Symplectic

end TauCeti
