/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Maslov
public import TauCeti.Geometry.Symplectic.Floer.Cap.Chern
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import TauCeti.Geometry.Symplectic.WittExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# The recapping law for the Conley–Zehnder index of a capped loop

Let $`\gamma` be a loop in a symplectic manifold $`(M, \sigma)` based at $`x`, for instance a
contractible one-periodic orbit of a Hamiltonian, and
$`\Phi(t) : T_{\gamma 0} M \simeq T_{\gamma t} M` a continuous family of linear maps preserving
$`\sigma`, such as the linearized flow along the orbit. The Conley–Zehnder index of $`\Phi` along
the capped loop $`(\gamma, u)` is read in a symplectic frame of the tangent bundle along $`\gamma`
that extends over the cap $`u` ({name}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`); it does not
depend on the frame over the cap ({name}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_comp_eq`).
This file proves how it changes when the cap is changed: for two smooth based caps $`u`, $`u'` of
$`\gamma`, whose raw caps differ by the sphere $`D' -_v D \in \pi_2(M, x)`,

$`\operatorname{CZ}(\Phi; \gamma, u') = \operatorname{CZ}(\Phi; \gamma, u) - 2 c_1(D' -_v D)`

({forward}`TauCeti.Floer.IsSmoothBasedCap.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom`),
with $`c_1` the first Chern number {name}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom` of an
almost complex structure tamed by $`\sigma`. Replacing the cap $`D` by $`D'` also lowers the capped
action by the area $`\sigma(D' -_v D)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.Action")}`TauCeti.Floer.RawCap.action_vadd`),
so the index moves with the action: this is the recapping law of the grading of capped Hamiltonian
Floer theory, which in the sign convention of {name}`TauCeti.SymplecticForm.conleyZehnderIndex` is
the index itself
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.Grading")}`TauCeti.Floer.SphericalCapClass.grading`).

The frames are taken complex linear for $`J` over the caps, constant on the three edges of the
square where the caps sit at the base point, and symplectic along $`\gamma`, where they are
therefore unitary. Such frames exist over every smooth based cap when $`J` is compatible with
$`\sigma` ({name}`TauCeti.Floer.IsSmoothBasedCap.exists_unitary_frame_eq_on_edges`), and their
restriction to the loop is a symplectic frame along it
({forward}`TauCeti.Floer.IsSmoothBasedCap.isSymplecticFrame_apply_zero`).

The proof combines three facts. Along $`\gamma` the two frames differ by a loop $`k` of unitary maps
of the model $`G`. The index read in the second frame is the index read in the first plus twice the
Maslov index of $`k^{-1}`
({name}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_add_maslovIndex`). The Maslov index of a
loop of unitary maps is minus the winding number of its complex determinant
({name}`TauCeti.SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq`), and the winding
number of the determinant of $`k` is minus the first Chern number of the sphere glued from the two
caps, by clutching
({name}`TauCeti.Floer.IsSmoothBasedCap.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq`).

## The index of a smooth cap

The index along a capped loop does not depend on the frame over the cap. Let $`\chi` and $`\chi'` be
symplectic frames of the tangent bundle along a smooth based cap $`u`, with any symplectic models,
both constant on the three edges $`s = 1`, $`t = 0`, $`t = 1` of the unit square. Their change of
frame is then defined on the whole square and is a loop on each segment $`s = \text{const}`, so it
is a homotopy through loops from the change of frame along $`\gamma` to a constant loop, which has
Maslov index zero ({name}`TauCeti.SymplecticForm.maslovIndex_eq_of_homotopy`). Hence the two frames
give the same index along $`\gamma`
({forward}`TauCeti.Floer.IsSmoothBasedCap.frameConleyZehnderIndex_loop_eq`). Consequently the
*Conley–Zehnder index of a smooth cap*,
{forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex`, is well defined for a fiberwise
nondegenerate two-form, as the index read in any such frame
({forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq`), and the recapping law holds for
it without reference to frames or to an almost complex structure
({forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq_sub_two_mul_firstChernHom`). When
$`\Phi` starts at the identity and ends at a map $`P` without the eigenvalue $`1`, as the linearized
flow along a nondegenerate periodic orbit, the index of a smooth cap is an integer
({forward}`TauCeti.Floer.IsSmoothBasedCap.exists_int_conleyZehnderIndex_eq`), with parity given by
$`\operatorname{sign} \det (1 - P)`
({forward}`TauCeti.Floer.IsSmoothBasedCap.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`). Its
descent to raw caps and cap classes is in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Cap.Grading`.

Reflecting the loop direction of a cap, $`(s, t) \mapsto u (s, -t)`, gives a smooth based cap of the
reversed loop ({name}`TauCeti.Floer.IsSmoothBasedCap.comp_prodMap_neg`). Along it the family
$`\Phi'(t) = \Phi(1 - t) \Phi(1)^{-1}`, the linearized flow of the reflected Hamiltonian
$`H^\vee_t = -H_{-t}` along the reflected orbit when $`\Phi` is that of $`H`, has the opposite index
({forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_comp_prodMap_neg`): read in the
reflected frame, it is the reflected path $`t \mapsto \Psi(1 - t) \Psi(1)^{-1}` of the path $`\Psi`
read along $`\gamma` ({name}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_of_apply_apply_eq`).
This is the index identity
$`\operatorname{CZ}(H^\vee, \text{reflected cap}) = -\operatorname{CZ}(H, \text{cap})` by which
capped Floer theories of $`H` and $`H\lor` are compared.

## Main definitions

* {forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex`: the Conley–Zehnder index of a capped
  loop with a smooth based cap.

## Main results

* {forward}`TauCeti.Floer.IsSmoothBasedCap.isSymplecticFrame_apply_zero`: a frame over a cap that is
  symplectic along the loop restricts to a symplectic frame along the loop.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom`:
  the recapping law for the Conley–Zehnder index of a capped loop.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.frameConleyZehnderIndex_loop_eq`: symplectic frames over
  a cap that are constant on its three other edges give the same index along the loop.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq`,
  {forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq_sub_two_mul_firstChernHom`: the
  index of a smooth cap in any such frame, and its recapping law.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_const`: along the constant cap of a
  loop that stays at its base point $`x`, the index is the index of $`\Phi` on the single tangent
  space $`T_x M`.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_comp_prodMap_neg`: along the reflected
  cap, a family $`\Phi'` with $`\Phi'(t) \Phi(1) = \Phi(1 - t)` has the opposite index; for
  linearized flows this is the reflection identity
  $`\operatorname{CZ}(H^\vee, \text{reflected cap}) = -\operatorname{CZ}(H, \text{cap})`.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.exists_int_conleyZehnderIndex_eq`: the index along a
  nondegenerate orbit is an integer.
* {forward}`TauCeti.Floer.IsSmoothBasedCap.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq`: its
  parity is the sign of $`\det (1 - P)` for the end value $`P` of $`\Phi`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a capped periodic orbit and
  its change under recapping).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Section 12.1 (the grading of capped periodic orbits) and Appendix C.1 (the first Chern number by
  clutching).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Topology.Homotopy Manifold ContDiff InnerProductSpace

namespace TauCeti.Floer

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {ω₀ : SymplecticForm W} {ω' : SymplecticForm W'}
  {x : M} {γ : Ω M x} {u u' : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] in
/-- *The restriction of a frame over a cap to the loop.* Let {lean}`χ` be a frame of the tangent
bundle along a smooth based cap {lean}`u` of a loop {lean}`γ`, continuous into the tangent bundle,
which carries the symplectic form {lean}`ω₀` of the model {lean}`W` to {lean}`σ` along the edge
$`s = 0`, where {lean}`u` runs along {lean}`γ`. Then $`t \mapsto \chi (0, t)` is a symplectic frame
along {lean}`γ`. -/
theorem IsSmoothBasedCap.isSymplecticFrame_apply_zero (hu : IsSmoothBasedCap I γ u)
    {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × W ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hσ : ∀ (t : unitInterval) v w, σ.eval₂ (u (0, t)) (χ (0, t) v) (χ (0, t) w) = ω₀ v w) :
    IsSymplecticFrame σ ω₀ γ fun t ↦ χ (0, t) := by
  refine ⟨(hχ.comp ((continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)).prodMk
    continuous_snd)).congr fun q ↦ TotalSpace.ext (hu.apply_zero q.1) HEq.rfl, fun t v w ↦ ?_⟩
  rw [← hσ t v w, hu.apply_zero t]

omit [FiniteDimensional ℝ E] in
/-- A symplectic frame of the tangent bundle along a smooth based cap {lean}`u` of {lean}`γ`
restricts, along the edge $`s = 0` where {lean}`u` runs along {lean}`γ`, to a symplectic frame along
{lean}`γ`. -/
theorem IsSmoothBasedCap.isSymplecticFrame_apply_zero_of_isSymplecticFrame
    (hu : IsSmoothBasedCap I γ u) {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ ω₀ u χ) : IsSymplecticFrame σ ω₀ γ fun t ↦ χ (0, t) :=
  hu.isSymplecticFrame_apply_zero hχ.continuous fun t ↦ hχ.apply_apply (0, t)

omit [FiniteDimensional ℝ E] in
/-- A frame along {lean}`f`, continuous into the tangent bundle, which carries
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` on {lean}`G` to {lean}`σ` is a
symplectic frame with model $`(G, \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}})`. -/
private theorem isSymplecticFrame_imInnerSymplecticForm {Y : Type*} [TopologicalSpace Y]
    {f : Y → M} {χ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hχ : Continuous fun q : Y × G ↦ (⟨f q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hσ : ∀ y v w, σ.eval₂ (f y) (χ y v) (χ y w) = (⟪v, w⟫_ℂ).im) :
    IsSymplecticFrame σ (imInnerSymplecticForm G) f χ :=
  ⟨hχ, fun y v w ↦ by rw [hσ, imInnerSymplecticForm_apply]⟩

variable [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M]
  [SigmaCompactSpace M] {J : SmoothAlmostComplexStructure I M}

/-- *The recapping law, for frames along the loop.* The statement of
{forward}`TauCeti.Floer.IsSmoothBasedCap.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom`, for
symplectic frames {lean}`φ`, {lean}`φ'` along {lean}`γ` which agree with the frames {lean}`χ`,
{lean}`χ'` over the caps along the edge $`s = 0`. -/
private theorem IsSmoothBasedCap.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom_aux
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
    {φ φ' : ∀ t, G ≃L[ℝ] TangentSpace I (γ t)}
    (hφ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ φ)
    (hφ' : IsSymplecticFrame σ (imInnerSymplecticForm G) γ φ')
    (hφχ : ∀ t v, φ t v = χ (0, t) v) (hφχ' : ∀ t v, φ' t v = χ' (0, t) v)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex (imInnerSymplecticForm G) hφ' hΦ hΦσ =
      frameConleyZehnderIndex (imInnerSymplecticForm G) hφ hΦ hΦσ -
        2 * (h.firstChernHom x (hu'.homotopyClass -ᵥ hu.homotopyClass) : ℝ) := by
  -- Along the loop both frames are complex linear for `J`.
  have hφJ (t : unitInterval) (v : G) : φ t (Complex.I • v) = J (γ t) (φ t v) := by
    rw [hφχ, hφχ]
    exact J.apply_I_smul_of_eq (hu.apply_zero t).symm (hχJ (0, t)) v
  have hφJ' (t : unitInterval) (v : G) : φ' t (Complex.I • v) = J (γ t) (φ' t v) := by
    rw [hφχ', hφχ']
    exact J.apply_I_smul_of_eq (hu'.apply_zero t).symm (hχJ' (0, t)) v
  -- So they differ by complex-linear maps `k t`, with `φ(t) = φ'(t) ∘ k(t)`.
  obtain ⟨k, hk, hφk⟩ := J.exists_continuous_complex_frame_change hφ.continuous hφ'.continuous
    hφJ hφJ'
  have hχk (t : unitInterval) (v : G) : χ (0, t) v = χ' (0, t) (k t v) := by
    rw [← hφχ, ← hφχ', hφk]
  -- A continuous lift `θ` of the normalized determinant of `k` computes the first Chern number.
  obtain ⟨θ, hθ⟩ := Circle.exists_lift
    (⟨⟨fun t ↦ (k t).normalizedDet, hk.normalizedDet⟩, rfl, rfl⟩ : Path _ _)
  -- Applying the path built from `t ↦ (k t).normalizedDet` unfolds definitionally to that
  -- function, so `hθ` says that `θ` lifts the normalized determinant itself.
  have hθk (t : unitInterval) : Circle.exp (θ t) = (k t).normalizedDet := hθ t
  have hc := hu.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq h hJ hu' hχ hχ' hχJ
    hχJ' hχ₀ hχ₀' hχk θ.continuous hθk
  -- The change of frame along the loop is a loop, since both frames are constant on the edges
  -- `t = 0` and `t = 1` of the caps; it changes the index by twice the winding of `det k`.
  have hper := trans_symm_zero_eq_trans_symm_one
    (fun v ↦ (hφχ 0 v).trans ((apply_zero_eq_apply_one_of_eq_on_edges hχ₀ v).trans (hφχ 1 v).symm))
    fun v ↦ (hφχ' 0 v).trans
      ((apply_zero_eq_apply_one_of_eq_on_edges hχ₀' v).trans (hφχ' 1 v).symm)
  have hm := frameConleyZehnderIndex_mul_two_pi_eq_of_complex hφ hφ' hper hφk θ.continuous hθk hΦ
    hΦσ
  refine mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
  linear_combination hm + 2 * hc

/-- *The recapping law for the Conley–Zehnder index.* Let {lean}`u` and {lean}`u'` be smooth based
caps of a loop {lean}`γ` at {lean}`x`, in a manifold with a fiberwise nondegenerate two-form
{lean}`σ` taming an almost complex structure {lean}`J`. Let {lean}`χ` and {lean}`χ'` be real frames
of the tangent bundle along {lean}`u` and {lean}`u'` with model a complex inner product space
{lean}`G`, continuous into the tangent bundle, complex linear for {lean}`J`, constant on the three
edges $`s = 1`, $`t = 0`, $`t = 1` of the unit square where the caps are at {lean}`x`, and carrying
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` to {lean}`σ` along the loop. Then for
every continuous family {lean}`Φ` of linear maps along {lean}`γ` preserving {lean}`σ`, the
Conley–Zehnder index of {lean}`Φ` read in {lean}`χ'` is its index read in {lean}`χ` minus twice the
first Chern number of the sphere $`D' -_v D` by which the raw caps of {lean}`u'` and {lean}`u`
differ. -/
theorem IsSmoothBasedCap.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom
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
    (hσ : ∀ (t : unitInterval) v w,
      σ.eval₂ (u (0, t)) (χ (0, t) v) (χ (0, t) w) = imInnerSymplecticForm G v w)
    (hσ' : ∀ (t : unitInterval) v w,
      σ.eval₂ (u' (0, t)) (χ' (0, t) v) (χ' (0, t) w) = imInnerSymplecticForm G v w)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex (imInnerSymplecticForm G) (hu'.isSymplecticFrame_apply_zero hχ' hσ')
        hΦ hΦσ =
      frameConleyZehnderIndex (imInnerSymplecticForm G) (hu.isSymplecticFrame_apply_zero hχ hσ)
        hΦ hΦσ - 2 * (h.firstChernHom x (hu'.homotopyClass -ᵥ hu.homotopyClass) : ℝ) :=
  hu.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom_aux h hJ hu' hχ hχ' hχJ hχJ' hχ₀ hχ₀'
    _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hΦ hΦσ

/-! ### The Conley–Zehnder index of a smooth based cap -/

section SmoothCap

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']

omit [T2Space M] [SigmaCompactSpace M] in
/-- Two symplectic frames with the same model along a map {lean}`u` of the plane, both constant on
the three edges $`s = 1`, $`t = 0`, $`t = 1` of the unit square, give the same Conley–Zehnder index
along {lean}`γ`, read in frames {lean}`φ`, {lean}`φ'` along {lean}`γ` that agree with them on the
edge $`s = 0`: their change of frame along {lean}`γ` is contracted through loops over the square. -/
private theorem frameConleyZehnderIndex_eq_of_eq_on_edges_aux
    {χ χ' : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ ω₀ u χ) (hχ' : IsSymplecticFrame σ ω₀ u χ')
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    (hχ₀' : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ' (s, t) v = χ' (1, 0) v)
    {φ φ' : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)} (hφ : IsSymplecticFrame σ ω₀ γ φ)
    (hφ' : IsSymplecticFrame σ ω₀ γ φ') (hφχ : ∀ t v, φ t v = χ (0, t) v)
    (hφχ' : ∀ t v, φ' t v = χ' (0, t) v)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ hφ' hΦ hΦσ = frameConleyZehnderIndex ω₀ hφ hΦ hΦσ := by
  -- On the edges both frames take their value at the corner `(1, 0)`.
  have hedge (s t : unitInterval) (hst : (s : ℝ) = 1 ∨ (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
      (χ' ((s : ℝ), (t : ℝ))).trans (χ ((s : ℝ), (t : ℝ))).symm =
        (χ' (1, 0)).trans (χ (1, 0)).symm := by
    ext v
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
      hχ₀' _ _ s.property t.property hst]
    apply (χ ((s : ℝ), (t : ℝ))).injective
    -- The tangent spaces at `u (s, t)` and `u (1, 0)` are both the model space, so the inverses
    -- are cancelled by explicit terms rather than `rw`.
    exact ((χ _).apply_symm_apply _).trans
      ((hχ₀ _ _ s.property t.property hst _).trans ((χ (1, 0)).apply_symm_apply _)).symm
  -- The change of frame over the square is a loop on every segment `s = const` and is constant
  -- along the edge `s = 1`.
  have hsq : Continuous fun p : unitInterval × unitInterval ↦ ((p.1 : ℝ), (p.2 : ℝ)) := by
    fun_prop
  exact frameConleyZehnderIndex_eq_of_square hφ hφ' (hχ.comp hsq) (hχ'.comp hsq) hφχ hφχ'
    (fun s ↦ (hedge s 0 (Or.inr (Or.inl rfl))).trans (hedge s 1 (Or.inr (Or.inr rfl))).symm)
    (fun t ↦ (hedge 1 t (Or.inl rfl)).trans (hedge 1 0 (Or.inl rfl)).symm) hΦ hΦσ

omit [T2Space M] [SigmaCompactSpace M] in
/-- *The index over a cap does not depend on the frame.* Let {lean}`χ` and {lean}`χ'` be symplectic
frames of the tangent bundle along a smooth based cap {lean}`u` of {lean}`γ`, with any two
symplectic models $`(W, \omega_0)` and $`(W', \omega')`, each constant on the three edges $`s = 1`,
$`t = 0`, $`t = 1` of the unit square, where {lean}`u` is at the base point. Then for every
continuous family {lean}`Φ` of linear maps along {lean}`γ` preserving {lean}`σ`, the Conley–Zehnder
indices of {lean}`Φ` read in the restrictions of {lean}`χ` and {lean}`χ'` to {lean}`γ` agree. -/
theorem IsSmoothBasedCap.frameConleyZehnderIndex_loop_eq (hu : IsSmoothBasedCap I γ u)
    {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {χ' : ∀ z, W' ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ ω₀ u χ) (hχ' : IsSymplecticFrame σ ω' u χ')
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    (hχ₀' : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ' (s, t) v = χ' (1, 0) v)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω' (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ') hΦ
        hΦσ =
      frameConleyZehnderIndex ω₀ (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ) hΦ
        hΦσ := by
  -- Move the model of `χ'` to `(W, ω₀)` by a linear symplectomorphism `e : W ≃ W'`.
  have hdim : finrank ℝ W = finrank ℝ W' :=
    ((χ (0, 0)).toLinearEquiv.finrank_eq).trans (χ' (0, 0)).toLinearEquiv.finrank_eq.symm
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism ω₀ ω' hdim
  have he' : ∀ v w, ω' (e.toContinuousLinearEquiv v) (e.toContinuousLinearEquiv w) = ω₀ v w :=
    he.apply
  rw [← frameConleyZehnderIndex_trans (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ')
    e.toContinuousLinearEquiv he']
  have hχ'' := hχ'.trans e.toContinuousLinearEquiv he'
  exact frameConleyZehnderIndex_eq_of_eq_on_edges_aux hχ hχ'' hχ₀
    (fun s t hs ht hst v ↦ hχ₀' s t hs ht hst (e v))
    (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ)
    (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ'') (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hΦ
    hΦσ

omit [T2Space M] [SigmaCompactSpace M] in
/-- For {lean}`σ` compatible with {lean}`J`, there is a unitary frame over a smooth based cap,
complex linear for {lean}`J` and constant on the three edges $`s = 1`, $`t = 0`, $`t = 1` of the
unit square ({name}`TauCeti.Floer.IsSmoothBasedCap.exists_unitary_frame_eq_on_edges`), read as a
symplectic frame with model $`(G, \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}})`. -/
theorem IsSmoothBasedCap.exists_unitary_isSymplecticFrame_eq_on_edges (hJ : σ.Compatible J)
    (hu : IsSmoothBasedCap I γ u) :
    ∃ χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z),
      IsSymplecticFrame σ (imInnerSymplecticForm G) u χ ∧
      (∀ z v, χ z (Complex.I • v) = J (u z) (χ z v)) ∧
      ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
        χ (s, t) v = χ (1, 0) v := by
  obtain ⟨χ, hχ, hχJ, hσ, hχ₀⟩ := hu.exists_unitary_frame_eq_on_edges (K := G) hJ
  exact ⟨χ, isSymplecticFrame_imInnerSymplecticForm hχ hσ, hχJ, hχ₀⟩

/-- Along every smooth based cap {lean}`u` of a loop at {lean}`x`, for a fiberwise nondegenerate
two-form {lean}`σ`, there is a symplectic frame of the tangent bundle with model
$`(G, \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}})`, for any complex inner product
space {lean}`G` of the right dimension, that is constant on the three edges $`s = 1`, $`t = 0`,
$`t = 1` of the unit square: a unitary frame for an almost complex structure compatible with
{lean}`σ` ({name}`TauCeti.Floer.IsSmoothBasedCap.exists_unitary_frame_eq_on_edges`). -/
private theorem IsSmoothBasedCap.exists_isSymplecticFrame_eq_on_edges (h : σ.IsNondegenerate)
    (hu : IsSmoothBasedCap I γ u) :
    ∃ χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z), IsSymplecticFrame σ (imInnerSymplecticForm G) u χ ∧
      ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
        χ (s, t) v = χ (1, 0) v :=
  (hu.exists_unitary_isSymplecticFrame_eq_on_edges h.exists_compatible.choose_spec).imp
    fun _ h ↦ ⟨h.1, h.2.2⟩

/-- The *Conley–Zehnder index of a capped loop with a smooth cap.* For a smooth based cap {lean}`u`
of a loop {lean}`γ` in a manifold with a fiberwise nondegenerate two-form {lean}`σ`, and a
continuous family {lean}`Φ` of linear maps along {lean}`γ` preserving {lean}`σ`, such as the
linearized flow along a periodic orbit, this is the Conley–Zehnder index of {lean}`Φ` read in a
symplectic frame along {lean}`γ` that extends over {lean}`u` and is constant on the three edges
$`s = 1`, $`t = 0`, $`t = 1` of the unit square. It does not depend on that frame
({forward}`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq`). -/
def IsSmoothBasedCap.conleyZehnderIndex (h : σ.IsNondegenerate) (hu : IsSmoothBasedCap I γ u)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) : ℝ :=
  -- The frame is read with model `ℂⁿ`, `2 n = dim M`.
  haveI : Fact _ := ⟨h.two_mul_finrank_euclideanSpace x⟩
  frameConleyZehnderIndex _
    (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame (hu.exists_isSymplecticFrame_eq_on_edges
      (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h).choose_spec.1) hΦ hΦσ

/-- *The index of a smooth cap in any frame.* The Conley–Zehnder index of a capped loop with a
smooth based cap {lean}`u` is the Conley–Zehnder index of {lean}`Φ` read in any symplectic frame
along {lean}`u`, with any symplectic model $`(W, \omega_0)`, that is constant on the three edges
$`s = 1`, $`t = 0`, $`t = 1` of the unit square, restricted to {lean}`γ`. -/
theorem IsSmoothBasedCap.conleyZehnderIndex_eq (h : σ.IsNondegenerate)
    (hu : IsSmoothBasedCap I γ u) {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ ω₀ u χ)
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu.conleyZehnderIndex h hΦ hΦσ =
      frameConleyZehnderIndex ω₀ (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ) hΦ
        hΦσ :=
  have : Fact _ := ⟨h.two_mul_finrank_euclideanSpace x⟩
  have hχ' := (hu.exists_isSymplecticFrame_eq_on_edges
    (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h).choose_spec
  hu.frameConleyZehnderIndex_loop_eq hχ hχ'.1 hχ₀ hχ'.2 hΦ hΦσ

/-- *The index of a constant cap.* Let $`u` be the constant cap of a loop {lean}`γ` that stays at
its base point {lean}`x`, such as the loop of a constant periodic orbit. Along it the tangent bundle
is framed by the identity of $`T_x M`, so the Conley–Zehnder index of {lean}`Φ` along $`(\gamma, u)`
is the Conley–Zehnder index of the path $`t \mapsto \Phi(t)` of linear symplectic maps of the single
symplectic vector space $`(T_x M, \sigma_x)`, read on the model space {lean}`E` of $`T_x M` as any
path {lean}`Ψ` with $`\Psi(t) = \Phi(t)`. -/
theorem IsSmoothBasedCap.conleyZehnderIndex_const (h : σ.IsNondegenerate)
    (hu : IsSmoothBasedCap I γ fun _ ↦ x)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) {A B : E →L[ℝ] E}
    (Ψ : Path A B)
    (hΨ : ∀ t v w, h.symplecticFormAt x (Ψ t v) (Ψ t w) = h.symplecticFormAt x v w)
    (hΨΦ : ∀ t v, Ψ t v = Φ t v) :
    hu.conleyZehnderIndex h hΦ hΦσ =
      SymplecticForm.conleyZehnderIndex (V := E) (h.symplecticFormAt x) Ψ hΨ := by
  -- The identity of `T_x M` is a symplectic frame along the constant cap, constant on its edges.
  have hχ : IsSymplecticFrame σ (W := E) (h.symplecticFormAt x) (fun _ : ℝ × ℝ ↦ x)
      fun _ ↦ ContinuousLinearEquiv.refl ℝ E :=
    ⟨(FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x).comp continuous_snd,
      fun _ v w ↦ (h.symplecticFormAt_apply x v w).symm⟩
  -- Read in the identity frame, the path is `Φ` itself. The model `E` and `T_x M` are the same
  -- type only up to unfolding `TangentSpace`, so the steps are composed as terms.
  exact (hu.conleyZehnderIndex_eq h hχ (fun _ _ _ _ _ _ ↦ rfl) hΦ hΦσ).trans
    ((frameConleyZehnderIndex_def _ _ _).trans
      (SymplecticForm.conleyZehnderIndex_congr _ _ _ _ fun t ↦
        ContinuousLinearMap.ext fun v ↦ (framePath_apply _ _ t v).trans (hΨΦ t v).symm))

/-- *The recapping law for smooth caps.* For two smooth based caps {lean}`u` and {lean}`u'` of a
loop {lean}`γ`, the Conley–Zehnder index of {lean}`Φ` along $`(\gamma, u')` is its index along
$`(\gamma, u)` minus twice the first Chern number of the sphere $`D' -_v D` by which their raw caps
differ. -/
theorem IsSmoothBasedCap.conleyZehnderIndex_eq_sub_two_mul_firstChernHom (h : σ.IsNondegenerate)
    (hu : IsSmoothBasedCap I γ u) (hu' : IsSmoothBasedCap I γ u')
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    hu'.conleyZehnderIndex h hΦ hΦσ =
      hu.conleyZehnderIndex h hΦ hΦσ -
        2 * (h.firstChernHom x (hu'.homotopyClass -ᵥ hu.homotopyClass) : ℝ) := by
  let G₀ := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))
  have : Fact (finrank ℝ E = 2 * finrank ℂ G₀) := ⟨h.two_mul_finrank_euclideanSpace x⟩
  -- Read both indices in unitary frames over the caps for one compatible almost complex structure.
  have hJ := h.exists_compatible.choose_spec
  obtain ⟨χ, hχ, hχJ, hχ₀⟩ := hu.exists_unitary_isSymplecticFrame_eq_on_edges (G := G₀) hJ
  obtain ⟨χ', hχ', hχJ', hχ₀'⟩ := hu'.exists_unitary_isSymplecticFrame_eq_on_edges (G := G₀) hJ
  rw [hu.conleyZehnderIndex_eq h hχ hχ₀, hu'.conleyZehnderIndex_eq h hχ' hχ₀']
  exact hu.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom h hJ.tames hu' hχ.continuous
    hχ'.continuous hχJ hχJ' hχ₀ hχ₀' (fun t ↦ hχ.apply_apply (0, t))
    (fun t ↦ hχ'.apply_apply (0, t)) hΦ hΦσ

/-- *The reflection identity for capped loops.* Let {lean}`u` be a smooth based cap of a loop
{lean}`γ`, and {lean}`Φ` a family of linear maps along {lean}`γ` preserving {lean}`σ` which starts
at the identity, such as the linearized flow of a Hamiltonian {lean}`H` along a one-periodic orbit.
The reflected cap $`(s, t) \mapsto u (s, -t)` caps the reversed loop {lean}`γ.symm`,
$`t \mapsto \gamma (1 - t)` ({name}`TauCeti.Floer.IsSmoothBasedCap.comp_prodMap_neg`). Along it, a
family {lean}`Φ'` with $`\Phi'(t) \circ \Phi(1) = \Phi(1 - t)`, that is
$`\Phi'(t) = \Phi(1 - t) \Phi(1)^{-1}`, such as the linearized flow of the reflected Hamiltonian
$`H^\vee_t = -H_{-t}` along the reflected orbit $`t \mapsto \gamma (-t)`, has the opposite
Conley–Zehnder index:
$`\operatorname{CZ}(H^\vee, \text{reflected cap}) = -\operatorname{CZ}(H, \text{cap})`. -/
theorem IsSmoothBasedCap.conleyZehnderIndex_comp_prodMap_neg (h : σ.IsNondegenerate)
    (hu : IsSmoothBasedCap I γ u) {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    {Φ' : ∀ t, TangentSpace I (γ.symm 0) ≃L[ℝ] TangentSpace I (γ.symm t)}
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ.symm 0) ↦
      (⟨γ.symm q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ.symm t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ.symm 0) u v)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) :
    hu.comp_prodMap_neg.conleyZehnderIndex h hΦ' hΦ'σ = -hu.conleyZehnderIndex h hΦ hΦσ := by
  have : Fact _ := ⟨h.two_mul_finrank_euclideanSpace x⟩
  obtain ⟨χ, hχ, hχ₀⟩ := hu.exists_isSymplecticFrame_eq_on_edges
    (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h
  -- Over the reflected cap, which is `u (s, 1 - t)` at `(s, t)`, use the frame `χ (s, 1 - t)`.
  have hχ' : IsSymplecticFrame σ (imInnerSymplecticForm _) (u ∘ Prod.map id Neg.neg)
      fun z ↦ χ (z.1, 1 - z.2) := by
    refine ⟨(hχ.continuous.comp ((continuous_fst.prodMk
      (continuous_const.sub continuous_snd)).prodMap continuous_id)).congr fun q ↦
        TotalSpace.ext (hu.apply_neg q.1.1 q.1.2).symm HEq.rfl, fun z v w ↦ ?_⟩
    rw [Function.comp_apply, Prod.map_apply, id_eq, hu.apply_neg]
    exact hχ.apply_apply _ v w
  -- It is constant on the three edges `s = 1`, `t = 0`, `t = 1`, as `χ` is.
  have hχ'₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, 1 - t) v = χ (1, 1 - 0) v := fun s t hs ht hst v ↦
    (hχ₀ s (1 - t) hs ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (by rcases hst with h | h | h <;> simp [h]) v).trans
      (hχ₀ 1 (1 - 0) ⟨zero_le_one, le_rfl⟩ (by norm_num) (Or.inl rfl) v).symm
  rw [hu.conleyZehnderIndex_eq h hχ hχ₀, hu.comp_prodMap_neg.conleyZehnderIndex_eq h hχ' hχ'₀]
  exact frameConleyZehnderIndex_comp_symm (hu.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ)
    hΦ hΦσ hΦ₀ hΦ' hΦ'σ hΦ'Φ

/-- *The index of a smooth cap of a nondegenerate orbit is an integer.* If the family {lean}`Φ`
starts at the identity and its endpoint $`\Phi(1)` fixes no nonzero vector, as the linearized flow
along a nondegenerate periodic orbit does, the Conley–Zehnder index of {lean}`Φ` along the capped
loop $`(\gamma, u)` is an integer. -/
theorem IsSmoothBasedCap.exists_int_conleyZehnderIndex_eq (h : σ.IsNondegenerate)
    (hu : IsSmoothBasedCap I γ u) {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) : ∃ k : ℤ, hu.conleyZehnderIndex h hΦ hΦσ = k := by
  have : Fact _ := ⟨h.two_mul_finrank_euclideanSpace x⟩
  obtain ⟨χ, hχ, hχ₀⟩ := hu.exists_isSymplecticFrame_eq_on_edges
    (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h
  -- A frame over the cap that is constant on its three other edges is periodic along `γ`.
  rw [hu.conleyZehnderIndex_eq h hχ hχ₀]
  exact exists_int_frameConleyZehnderIndex_eq _
    (apply_zero_eq_apply_one_of_eq_on_edges hχ₀) hΦ hΦσ hΦ₀ hΦ₁

/-- *The parity of the index of a smooth cap.* Let {lean}`u` be a smooth based cap of a loop
{lean}`γ` in a manifold of dimension $`2 n` with a fiberwise nondegenerate two-form {lean}`σ`, and
let {lean}`Φ` be a continuous family of linear maps along {lean}`γ` preserving {lean}`σ`, starting
at the identity, whose end value is an endomorphism {lean}`P` of $`T_{\gamma 0} M` without the
eigenvalue $`1`, such as the linearized flow along a nondegenerate periodic orbit. Then the
Conley–Zehnder index of {lean}`Φ` along the capped loop $`(\gamma, u)` is an integer $`k` with
$`(-1)^{n - k} = \operatorname{sign} \det (1 - P)`. -/
theorem IsSmoothBasedCap.exists_int_conleyZehnderIndex_eq_and_negOnePow_eq
    (h : σ.IsNondegenerate) (hu : IsSmoothBasedCap I γ u)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    {P : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)} (hP : ∀ v, Φ 1 v = P v)
    (hPdet : LinearMap.det (1 - P) ≠ 0) :
    ∃ k : ℤ, hu.conleyZehnderIndex h hΦ hΦσ = k ∧
      ((((finrank ℝ E / 2 : ℕ) : ℤ) - k).negOnePow : ℤ) =
        SignType.sign (LinearMap.det (1 - P)) := by
  have : Fact _ := ⟨h.two_mul_finrank_euclideanSpace x⟩
  obtain ⟨χ, hχ, hχ₀⟩ := hu.exists_isSymplecticFrame_eq_on_edges
    (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) h
  -- A frame over the cap that is constant on its three other edges is periodic along `γ`.
  rw [hu.conleyZehnderIndex_eq h hχ hχ₀]
  exact exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq _
    (apply_zero_eq_apply_one_of_eq_on_edges hχ₀) hΦ hΦσ hΦ₀ hP hPdet

end SmoothCap

end TauCeti.Floer
