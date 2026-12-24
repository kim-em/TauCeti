/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Chern
public import TauCeti.Topology.VectorBundle.Complex.CylinderClutching
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.LoopFrame
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern number of a capped cylinder

Let $`w` be a smooth based homotopy from a loop $`\gamma_1` to a loop $`\gamma_2` at $`x` in a
manifold $`M` ({name}`TauCeti.Floer.IsSmoothBasedHomotopy`): a cylinder from $`\gamma_1` at $`s = 0`
to $`\gamma_2` at $`s = 1` whose seam $`t = 0` stays at $`x`, such as a Floer cylinder, a
continuation cylinder, or a pair of pants read as a cylinder from its output to the concatenation of
its inputs. Let $`u_1` and $`u_2` be smooth based caps of $`\gamma_1` and $`\gamma_2`. Gluing $`u_2`
to $`w` gives the raw cap $`w \gg u_2` of $`\gamma_1`, and the class of the cylinder relative to the
two caps is the sphere $`(w \gg u_2) -_v u_1 \in \pi_2(M, x)` by which it differs from $`u_1`. Let
$`J` be an almost complex structure tamed by a fiberwise nondegenerate two-form $`\sigma`, and let
$`\chi_1`, $`\chi_2` be frames of the complex vector bundle $`(TM, J)` over the two caps: real
frames, complex linear for $`J`, constant on the three edges of the unit square where the caps are
at $`x`. This file proves

$`c_1((w \gg u_2) -_v u_1) = c_1^{\chi}(w)`

({forward}`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber`):
the first Chern number of the class of the capped cylinder is the relative first Chern number
{name}`TauCeti.cylinderClutchingNumber` of $`(TM, J)` along the cylinder, relative to the frames
along its two ends which extend over the caps. This is the clutching identity through which the term
$`2 c_1(A)` of the index formula for Floer cylinders and pairs of pants on a manifold arises: the
index computed in frames along the ends is read in frames which extend over the caps, and the
relative first Chern number of the cylinder relative to those frames is the Chern number of the
class of the capped cylinder. For a cylinder from $`\gamma` to the constant loop, glued to the
constant cap, this is the first Chern number of the sphere bounded by two caps of $`\gamma` of
{module}`TauCeti.Geometry.Symplectic.Floer.Cap.Chern`.

*Pairs of pants.* A smooth pair of pants with output $`\gamma_0` and inputs $`\gamma_1`, $`\gamma_2`
is a smooth based homotopy $`w` from $`\gamma_0` to the collared concatenation of $`\gamma_1` and
$`\gamma_2` ({module}`TauCeti.Geometry.Symplectic.Floer.Cap.Area`). For smooth based caps $`u_0`,
$`u_1`, $`u_2` of the three loops, with frames $`\chi_0`, $`\chi_1`, $`\chi_2` over them as above,
where the frames over the two input caps agree at the base point, write $`D_i` for the raw cap
({name (full := TauCeti.Floer.IsSmoothBasedHomotopy.homotopyClass)}`homotopyClass`) of $`u_i`, for
$`i = 0, 1, 2`, and $`P` for the class of the pair of pants. The raw cap
$`\operatorname{pantsGlue}(P, D_1, D_2)` of $`\gamma_0` glued from $`D_1` and $`D_2` along $`P`
satisfies

$`c_1(\operatorname{pantsGlue}(P, D_1, D_2) -_v D_0) = c_1^{\chi}(w)`

({forward}`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber`),
relative to the restriction of $`\chi_0` along the output and to the frame along the collared
concatenation that runs through the restrictions of $`\chi_1` and $`\chi_2` along the inputs. This
is the statement for a cylinder, applied to the cap of the collared concatenation obtained by
placing $`u_1` and $`u_2` side by side ({name}`TauCeti.Floer.IsSmoothBasedCap.loopwiseTrans`), with
the frame over it that runs through $`\chi_1` and $`\chi_2`. When the frames are moreover unitary,
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.RelativeChern")}`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq`
shows that
$`2 c_1^{\chi}(w) + \operatorname{CZ}^{\chi}(\Phi_1) + \operatorname{CZ}^{\chi}(\Phi_2) - \operatorname{CZ}^{\chi}(\Phi_0)`
does not depend on the frames along the ends, and the identity above reads the term
$`2 c_1^{\chi}(w)`, in frames which extend over the caps, as
$`2 c_1(\operatorname{pantsGlue}(P, D_1, D_2) -_v D_0)`, a statement about raw caps.

*The proof for a cylinder.* The glued cap
{forward_lean (ns := TauCeti.Floer.IsSmoothBasedCap)}`W = rectangleTrans w u₂` of $`\gamma_1` is a
smooth based cap ({name}`TauCeti.Floer.IsSmoothBasedHomotopy.rectangleTrans`) whose raw cap is
$`w \gg u_2`; choose a frame $`\chi` over it, constant on its edges
({name}`TauCeti.Floer.IsSmoothBasedCap.exists_frame_eq_on_edges`). Along $`\gamma_1`, where $`W` is
at $`s = 0`, the frame $`\chi_1` is $`\chi \circ k`, and along $`\gamma_2`, where $`W` is at
$`s = 1/2`, the frame $`\chi_2` is $`\chi \circ k_2`, for loops $`k`, $`k_2` of complex
automorphisms of the model.

* By clutching the sphere glued from $`u_1` and $`W`, $`2\pi c_1((w \gg u_2) -_v u_1)` is minus the
  angle swept by $`\det k`
  ({name}`TauCeti.Floer.IsSmoothBasedCap.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq`).
* The left half of the square of $`W` is the cylinder $`w` reparametrized along $`s`, and over it
  $`\chi` is a frame over the whole cylinder. So $`2\pi c_1^{\chi}(w)` is the angle swept by
  $`\det k_2` minus the angle swept by $`\det k`
  ({name}`TauCeti.cylinderClutchingNumber_mul_two_pi_eq_of_continuous`,
  {name}`TauCeti.cylinderClutchingNumber_reparam`).
* The right half of the square of $`W` is $`u_2` reparametrized along $`s`, and over it both $`\chi`
  and $`\chi_2` are frames over the whole cylinder, constant at its end $`s = 1`, the centre of
  $`u_2`. So the determinant of $`k_2` sweeps no angle.

## Main results

* {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber`:
  the first Chern number of the class of a capped cylinder is its relative first Chern number
  relative to frames along its ends which extend over the caps.
* {forward}`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber`:
  the same for a capped pair of pants, with the raw cap of the output glued from the input caps.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the relative first Chern number by clutching) and Section 12.1 (the grading of
  capped periodic orbits).
* C. Wendl, _Lectures on Symplectic Field Theory_, arXiv:1612.01009 (the relative first Chern number
  $`c_1^{\tau}` relative to asymptotic trivializations and the Riemann–Roch formula for punctured
  surfaces).
-/

public section

noncomputable section

open Bundle Set Module CategoryTheory
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] in
/-- Values of a frame along a map {lean}`u` at equal points agree in the model space {lean}`E`.

Here and below, a frame {lean}`χ z` of $`T_{u z} M` is read as a frame of $`T_b M` at a point $`b`
equal to {lean}`u z` (in
{name (full := TauCeti.ContMDiffAlmostComplexStructure.complexFrame)}`complexFrame` with its point
given explicitly, and in {lean}`TotalSpace.ext _ HEq.rfl`) by the definitional equality of both
tangent spaces with {lean}`E`, as in
{name}`TauCeti.ContMDiffAlmostComplexStructure.apply_I_smul_of_eq`. -/
private theorem frame_apply_congr {Z : Type*} {u : Z → M} (χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z))
    {z z' : Z} (hz : z = z') (v : G) : (χ z v : E) = χ z' v := by
  subst hz
  rfl

variable [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M} {x : M} {γ γ₁ γ₂ : Ω M x}
  {u w u₁ u₂ : ℝ × ℝ → M}

omit [T2Space M] [SigmaCompactSpace M] in
/-- Real frames along the loop of a smooth based cap which agree with a frame over the cap,
constant on its edges at the base point, give a frame of $`(TM, J)` along the loop. -/
private theorem IsSmoothBasedCap.isLoopFrame_complexFrame (hu : IsSmoothBasedCap I γ u)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {f : unitInterval → M} (hf : ∀ t, f t = u (0, t))
    {ρ : ∀ t, G ≃L[ℝ] TangentSpace I (f t)}
    (hρJ : ∀ t v, ρ t (Complex.I • v) = J.toContMDiff 0 (f t) (ρ t v))
    (hρ : ∀ t v, ρ t v = χ (0, t) v) :
    IsLoopFrame f fun t ↦ (J.toContMDiff 0).complexFrame (ρ t) (hρJ t) := by
  refine (J.toContMDiff 0).isLoopFrame_complexFrame ?_ ((hχ.comp (by fun_prop :
    Continuous fun q : unitInterval × G ↦ (((0 : ℝ), (q.1 : ℝ)), q.2))).congr
      fun q ↦ TotalSpace.ext (hf q.1).symm (heq_of_eq (hρ q.1 q.2).symm)) hρJ fun v ↦ ?_
  · rw [hf, hf]
    simpa using (hu.apply_seam_one 0).trans (hu.apply_seam 0).symm
  · rw [hρ, hρ]
    exact apply_zero_eq_apply_one_of_eq_on_edges hχ₀ v

omit [T2Space M] [SigmaCompactSpace M] in
/-- A frame {lean}`χ` over a smooth based cap, constant on its edges, read along a strip
$`g : I^2 \to \mathbb{R} \times \mathbb{R}` of the cap which keeps the coordinate $`t` and stays in
$`0 \le s \le 1`, takes the same values in the total space of $`(TM, J)` on the top and bottom edges
of the square. -/
private theorem IsSmoothBasedCap.mk_complexFrame_top_eq_bottom (hu : IsSmoothBasedCap I γ u)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
    (hχJ : ∀ z v, χ z (Complex.I • v) = J.toContMDiff 0 (u z) (χ z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {g : (Fin 2 → unitInterval) → ℝ × ℝ} (hg₁ : ∀ y, (g y).1 ∈ Icc (0 : ℝ) 1)
    (hg₂ : ∀ y, (g y).2 = y 1) {f : (Fin 2 → unitInterval) → M} (hf : ∀ y, f y = u (g y))
    (s : unitInterval) (v : G) :
    TotalSpace.mk' G (f ![s, 1]) ((J.toContMDiff 0).complexFrame (b := f ![s, 1])
        (χ (g ![s, 1])) ((J.toContMDiff 0).apply_I_smul_of_eq (hf _) (hχJ _)) v) =
      TotalSpace.mk' G (f ![s, 0]) ((J.toContMDiff 0).complexFrame (b := f ![s, 0])
        (χ (g ![s, 0])) ((J.toContMDiff 0).apply_I_smul_of_eq (hf _) (hχJ _)) v) := by
  have hg (i : unitInterval) : g ![s, i] = ((g ![s, i]).1, (i : ℝ)) :=
    Prod.ext rfl (by simpa using hg₂ ![s, i])
  refine (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
    (TotalSpace.ext ?_ (heq_of_eq ?_))
  · rw [hf, hf, hg 1, hg 0]
    simpa using (hu.apply_seam_one ⟨_, hg₁ _⟩).trans (hu.apply_seam ⟨_, hg₁ _⟩).symm
  · exact (frame_apply_congr χ (hg 1) v).trans ((apply_eq_apply_of_eq_on_edges hχ₀
      (s := (g ![s, 1]).1) (s' := (g ![s, 0]).1) (t := ((1 : unitInterval) : ℝ))
      (t' := ((0 : unitInterval) : ℝ)) (hg₁ _) (by simp) (by simp) (hg₁ _) (by simp) (by simp)
      v).trans
        (frame_apply_congr χ (hg 0) v).symm)

/-- The first Chern number of the sphere bounded by two smooth caps, from frames over them which
differ along the loop by complex automorphisms $`k(t)`: $`2\pi` times it is minus the angle swept by
the determinant of {lean}`k`. -/
private theorem IsSmoothBasedCap.firstChernHom_mul_two_pi_eq_neg_sweptAngle
    (h : σ.IsNondegenerate) (hJ : σ.Tames J) (hu : IsSmoothBasedCap I γ u)
    (hu' : IsSmoothBasedCap I γ u₁)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)} {χ' : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχ' : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₁ q.1, χ' q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v))
    (hχJ' : ∀ z v, χ' z (Complex.I • v) = J (u₁ z) (χ' z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    (hχ₀' : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ' (s, t) v = χ' (1, 0) v)
    {k : unitInterval → G ≃L[ℂ] G} (hk : Continuous fun t ↦ (k t : G →L[ℂ] G))
    (hχk : ∀ (t : unitInterval) v, χ (0, t) v = χ' (0, t) (k t v)) :
    (h.firstChernHom x (hu'.homotopyClass -ᵥ hu.homotopyClass) : ℝ) * (2 * Real.pi) =
      -Circle.sweptAngle fun t ↦ (k t).normalizedDet := by
  obtain ⟨θ, hθ, hθk, hsw⟩ := Circle.exists_sweptAngle_eq_sub hk.normalizedDet
  rw [hu.firstChernHom_homotopyClass_vsub_homotopyClass_mul_two_pi_eq h hJ hu' hχ hχ' hχJ hχJ'
    hχ₀ hχ₀' hχk hθ hθk, hsw]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The left half of the square of the cap glued from a smooth based homotopy {lean}`w` and a smooth
based cap {lean}`u₂` reparametrizes {lean}`w` along $`s`. -/
private theorem IsSmoothBasedHomotopy.exists_rectangleTrans_left
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₂ : IsSmoothBasedCap I γ₂ u₂) :
    ∃ φ : C(unitInterval, unitInterval), φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ y : Fin 2 → unitInterval,
      _root_.TauCeti.rectangleTrans w u₂ ((y 0 : ℝ) / 2, y 1) = w (φ (y 0), y 1) :=
  ⟨⟨fun s ↦ ⟨Real.smoothTransition (3 * ((s : ℝ) / 2)), Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩,
      (Real.smoothTransition.continuous.comp (by fun_prop)).subtype_mk _⟩,
    Subtype.ext (by simp), Subtype.ext (by
      simpa using Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3 * 2⁻¹)),
    fun y ↦ rectangleTrans_eq_left (hw.apply_one_eq_apply_zero hu₂)
      (by simp only; linarith [(y 0).property.2])⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The right half of the square of the cap glued from a smooth based homotopy {lean}`w` and a
smooth based cap {lean}`u₂` reparametrizes {lean}`u₂` along a strip $`g` which keeps the coordinate
$`t`, stays in $`0 \le s \le 1`, and runs from $`s = 0` to $`s = 1`. -/
private theorem IsSmoothBasedHomotopy.exists_rectangleTrans_right
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₂ : IsSmoothBasedCap I γ₂ u₂) :
    ∃ g : (Fin 2 → unitInterval) → ℝ × ℝ, Continuous g ∧ (∀ y, (g y).1 ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, (g y).2 = y 1) ∧ (∀ t, g ![0, t] = (0, (t : ℝ))) ∧ (∀ t, g ![1, t] = (1, (t : ℝ))) ∧
      ∀ y, _root_.TauCeti.rectangleTrans w u₂ (((y 0 : ℝ) + 1) / 2, y 1) = u₂ (g y) :=
  ⟨fun y ↦ (Real.smoothTransition (3 * (((y 0 : ℝ) + 1) / 2) - 2), y 1),
    (Real.smoothTransition.continuous.comp (by fun_prop)).prodMk (by fun_prop),
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun _ ↦ rfl,
    fun _ ↦ by norm_num [Real.smoothTransition.zero_of_nonpos], fun _ ↦ by norm_num,
    fun y ↦ rectangleTrans_eq_right (hw.apply_one_eq_apply_zero hu₂)
      (by simp only; linarith [(y 0).property.1])⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- *The left half of a capped cylinder.* Let $`W` be the cap glued from a smooth based homotopy
{lean}`w` from {lean}`γ₁` to {lean}`γ₂` and a smooth based cap {lean}`u₂` of {lean}`γ₂`, with a
frame {lean}`χ` over it constant on its edges. Let {lean}`ρ₀`, {lean}`ρ₁` be frames along the ends
of the cylinder {lean}`c` of {lean}`w`, which differ from {lean}`χ` by complex automorphisms $`k(t)`
along {lean}`γ₁` and $`k_2 t` along {lean}`γ₂`. Then $`2\pi` times the relative first Chern number
of {lean}`c` relative to {lean}`ρ₀` and {lean}`ρ₁` is the angle swept by the determinant of
{lean}`k₂` minus that swept by the determinant of {lean}`k`. On the left half of the square of $`W`,
which reparametrizes {lean}`w`, the frame {lean}`χ` is a frame over the whole cylinder. -/
private theorem IsSmoothBasedHomotopy.cylinderClutchingNumber_mul_two_pi_eq
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (_root_.TauCeti.rectangleTrans w u₂ z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦
      (⟨_root_.TauCeti.rectangleTrans w u₂ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v,
      χ z (Complex.I • v) = J.toContMDiff 0 (_root_.TauCeti.rectangleTrans w u₂ z) (χ z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {c : C(Fin 2 → unitInterval, M)} (hc : ∀ y, c y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (c ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (c ![1, t]) (ρ₁ t v))
    (hτ₀ : IsLoopFrame (fun t ↦ c ![0, t])
      fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
    (hτ₁ : IsLoopFrame (fun t ↦ c ![1, t])
      fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t))
    {k k₂ : unitInterval → G ≃L[ℂ] G} (hρ₀k : ∀ t v, ρ₀ t v = χ (0, t) (k t v))
    (hρ₁k : ∀ t v, ρ₁ t v = χ (1 / 2, t) (k₂ t v)) :
    (cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) : ℝ) * (2 * Real.pi) =
      Circle.sweptAngle (fun t ↦ (k₂ t).normalizedDet) -
        Circle.sweptAngle fun t ↦ (k t).normalizedDet := by
  have hW : IsSmoothBasedCap I γ₁ (_root_.TauCeti.rectangleTrans w u₂) := hw.rectangleTrans hu₂
  -- The left half `L` of the square of the cap reparametrizes the cylinder `c`.
  obtain ⟨φL, hφL₀, hφL₁, hφL⟩ := hw.exists_rectangleTrans_left hu₂
  let L : C(Fin 2 → unitInterval, M) :=
    ⟨fun y ↦ _root_.TauCeti.rectangleTrans w u₂ ((y 0 : ℝ) / 2, y 1),
      hW.contMDiff.continuous.comp (by fun_prop)⟩
  have hL (y : Fin 2 → unitInterval) : L y = c ![φL (y 0), y 1] := by
    rw [hc]
    exact (hφL y).trans (by simp)
  have hL₀ (t : unitInterval) : L ![0, t] = c ![0, t] := by
    simpa [hφL₀] using hL ![0, t]
  have hL₁ (t : unitInterval) : L ![1, t] = c ![1, t] := by simpa [hφL₁] using hL ![1, t]
  -- The end frames read along `L`, and the frame `χ` over `L`.
  let τL₀ : ∀ t, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (L ![0, t]) :=
    fun t ↦ (J.toContMDiff 0).complexFrame (b := L ![0, t]) (ρ₀ t)
      ((J.toContMDiff 0).apply_I_smul_of_eq (hL₀ t) (hρ₀J t))
  let τL₁ : ∀ t, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (L ![1, t]) :=
    fun t ↦ (J.toContMDiff 0).complexFrame (b := L ![1, t]) (ρ₁ t)
      ((J.toContMDiff 0).apply_I_smul_of_eq (hL₁ t) (hρ₁J t))
  have hτL₀ (t : unitInterval) (v : G) : TotalSpace.mk' G (L ![0, t]) (τL₀ t v) =
      TotalSpace.mk' G (c ![0, t]) ((J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t) v) :=
    (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _ (TotalSpace.ext (hL₀ t) HEq.rfl)
  have hτL₁ (t : unitInterval) (v : G) : TotalSpace.mk' G (L ![1, t]) (τL₁ t v) =
      TotalSpace.mk' G (c ![1, t]) ((J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t) v) :=
    (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _ (TotalSpace.ext (hL₁ t) HEq.rfl)
  let ΦL : ∀ y, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (L y) :=
    fun y ↦ (J.toContMDiff 0).complexFrame (b := L y) (χ ((y 0 : ℝ) / 2, y 1))
      ((J.toContMDiff 0).apply_I_smul_of_eq rfl (hχJ _))
  have hTL := cylinderClutchingNumber_mul_two_pi_eq_of_continuous (Φ := ΦL)
    ((J.toContMDiff 0).continuous_complexFrame_comp hχ hχJ
      (g := fun y : Fin 2 → unitInterval ↦ ((y 0 : ℝ) / 2, y 1)) (by fun_prop) (f := L)
      fun _ ↦ rfl)
    (hW.mk_complexFrame_top_eq_bottom hχJ hχ₀ (g := fun y ↦ ((y 0 : ℝ) / 2, y 1))
      (fun y ↦ ⟨by linarith [(y 0).property.1], by linarith [(y 0).property.2]⟩) (fun _ ↦ rfl)
      (f := L) fun _ ↦ rfl)
    (hτ₀.of_totalSpaceMk'_eq hτL₀) (hτ₁.of_totalSpaceMk'_eq hτL₁)
  -- Along the ends of `L`, the end frames read in `χ` are `k` and `k₂`.
  have hk₀ (t : unitInterval) : (τL₀ t).trans (ΦL ![0, t]).symm = k t :=
    (J.toContMDiff 0).complexFrame_trans_complexFrame_symm _ _ fun v ↦
      (hρ₀k t v).trans (frame_apply_congr χ (by simp) _)
  have hk₂ (t : unitInterval) : (τL₁ t).trans (ΦL ![1, t]).symm = k₂ t :=
    (J.toContMDiff 0).complexFrame_trans_complexFrame_symm _ _ fun v ↦
      (hρ₁k t v).trans (frame_apply_congr χ (by simp) _)
  have hcT (s : unitInterval) : c ![s, 1] = c ![s, 0] := by
    rw [hc, hc]
    simpa using (hw.apply_seam_one s).trans (hw.apply_seam s).symm
  rw [← cylinderClutchingNumber_reparam φL hφL₀ hφL₁ hL hcT hτ₀ hτ₁ hτL₀ hτL₁, hTL]
  simp only [hk₀, hk₂]

omit [T2Space M] [SigmaCompactSpace M] in
/-- *The right half of a capped cylinder.* Let $`W` be the cap glued from a smooth based homotopy
{lean}`w` from {lean}`γ₁` to {lean}`γ₂` and a smooth based cap {lean}`u₂` of {lean}`γ₂`, with a
frame {lean}`χ` over it constant on its edges, and let {lean}`χ₂` be a frame over {lean}`u₂`
constant on its edges. Along {lean}`γ₂`, where $`W` is at $`s = 1/2`, they differ by complex
automorphisms $`k_2 t`, and the determinant of {lean}`k₂` sweeps no angle: on the right half of the
square of $`W`, which reparametrizes {lean}`u₂`, both are frames over the whole cylinder, and at its
end $`s = 1` both are constant. -/
private theorem IsSmoothBasedHomotopy.sweptAngle_eq_zero
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ : ∀ z, G ≃L[ℝ] TangentSpace I (_root_.TauCeti.rectangleTrans w u₂ z)}
    (hχ : Continuous fun q : (ℝ × ℝ) × G ↦
      (⟨_root_.TauCeti.rectangleTrans w u₂ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχJ : ∀ z v,
      χ z (Complex.I • v) = J.toContMDiff 0 (_root_.TauCeti.rectangleTrans w u₂ z) (χ z v))
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₂ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₂ q.1, χ₂ q.1 q.2⟩ : TangentBundle I M))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J.toContMDiff 0 (u₂ z) (χ₂ z v))
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    {k₂ : unitInterval → G ≃L[ℂ] G}
    (hk₂ : ∀ (t : unitInterval) v, χ₂ (0, t) v = χ (1 / 2, t) (k₂ t v)) :
    Circle.sweptAngle (fun t ↦ (k₂ t).normalizedDet) = 0 := by
  have hW : IsSmoothBasedCap I γ₁ (_root_.TauCeti.rectangleTrans w u₂) := hw.rectangleTrans hu₂
  -- The right half `R` of the square of the cap reparametrizes `u₂`.
  obtain ⟨gR, hgRc, hgR, hgR₂, hgR₀, hgR₁, hR⟩ := hw.exists_rectangleTrans_right hu₂
  let R : C(Fin 2 → unitInterval, M) :=
    ⟨fun y ↦ _root_.TauCeti.rectangleTrans w u₂ (((y 0 : ℝ) + 1) / 2, y 1),
      hW.contMDiff.continuous.comp (by fun_prop)⟩
  -- The frames `χ` and `χ₂` over `R`.
  let ΦR : ∀ y, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (R y) :=
    fun y ↦ (J.toContMDiff 0).complexFrame (b := R y) (χ (((y 0 : ℝ) + 1) / 2, y 1))
      ((J.toContMDiff 0).apply_I_smul_of_eq rfl (hχJ _))
  let ΨR : ∀ y, G ≃L[ℂ] (J.toContMDiff 0).toContinuousComplexStructure.Fiber (R y) :=
    fun y ↦ (J.toContMDiff 0).complexFrame (b := R y) (χ₂ (gR y))
      ((J.toContMDiff 0).apply_I_smul_of_eq (hR y) (hχ₂J _))
  have hΨR := (J.toContMDiff 0).continuous_complexFrame_comp hχ₂ hχ₂J (f := R) hgRc hR
  have hΨRT := hu₂.mk_complexFrame_top_eq_bottom hχ₂J hχ₂₀ hgR hgR₂ (f := R) hR
  have hΨR' : IsCylinderBoundaryFrame R ΨR := ⟨hΨR.continuousOn, hΨRT⟩
  have hTR := cylinderClutchingNumber_mul_two_pi_eq_of_continuous (Φ := ΦR)
    ((J.toContMDiff 0).continuous_complexFrame_comp hχ hχJ
      (g := fun y : Fin 2 → unitInterval ↦ (((y 0 : ℝ) + 1) / 2, y 1)) (by fun_prop) (f := R)
      fun _ ↦ rfl)
    (hW.mk_complexFrame_top_eq_bottom hχJ hχ₀ (g := fun y ↦ (((y 0 : ℝ) + 1) / 2, y 1))
      (fun y ↦ ⟨by linarith [(y 0).property.1], by linarith [(y 0).property.2]⟩) (fun _ ↦ rfl)
      (f := R) fun _ ↦ rfl)
    hΨR'.isLoopFrame_left hΨR'.isLoopFrame_right
  rw [cylinderClutchingNumber_eq_zero_of_continuous hΨR hΨRT (fun _ ↦ rfl) fun _ ↦ rfl] at hTR
  -- At the end `s = 1`, the centre of `u₂`, both frames are constant.
  have hconst (t : unitInterval) : (ΨR ![1, t]).trans (ΦR ![1, t]).symm =
      (ΨR ![1, 0]).trans (ΦR ![1, 0]).symm := by
    have hW1 (i : unitInterval) :
        ((((![1, i] 0 : unitInterval) : ℝ) + 1) / 2, ((![1, i] 1 : unitInterval) : ℝ)) =
          ((1 : ℝ), (i : ℝ)) := by norm_num
    have hR1 (i : unitInterval) : R ![1, i] = x :=
      (hR _).trans (by simpa [hgR₁] using hu₂.apply_one i)
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine frame_trans_symm_eq_of_totalSpaceMk'_eq
      (fun v ↦ (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
        (TotalSpace.ext ((hR1 t).trans (hR1 0).symm) (heq_of_eq ?_)))
      fun v ↦ (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
        (TotalSpace.ext ((hR1 t).trans (hR1 0).symm) (heq_of_eq ?_))
    · exact (frame_apply_congr χ₂ (hgR₁ t) v).trans ((apply_eq_apply_of_eq_on_edges hχ₂₀
        h1 t.property (Or.inl rfl) h1 (0 : unitInterval).property (Or.inl rfl) v).trans
          (frame_apply_congr χ₂ (hgR₁ 0) v).symm)
    · exact (frame_apply_congr χ (hW1 t) v).trans ((apply_eq_apply_of_eq_on_edges hχ₀
        h1 t.property (Or.inl rfl) h1 (0 : unitInterval).property (Or.inl rfl) v).trans
          (frame_apply_congr χ (hW1 0) v).symm)
  -- At the end `s = 0`, along `γ₂`, the transition is `k₂`.
  have hk (t : unitInterval) : (ΨR ![0, t]).trans (ΦR ![0, t]).symm = k₂ t :=
    (J.toContMDiff 0).complexFrame_trans_complexFrame_symm _ _ fun v ↦
      (frame_apply_congr χ₂ (hgR₀ t) v).trans ((hk₂ t v).trans
          (frame_apply_congr χ (z := (1 / 2, t))
            (z' := ((((![0, t] 0 : unitInterval) : ℝ) + 1) / 2, ((![0, t] 1 : unitInterval) : ℝ)))
            (by norm_num) _))
  simpa [hconst, hk] using hTR

/-- *The first Chern number of a capped cylinder.* Let {lean}`w` be a smooth based homotopy from a
loop {lean}`γ₁` to a loop {lean}`γ₂` at {lean}`x`, a cylinder whose seam stays at {lean}`x`, and let
{lean}`u₁` and {lean}`u₂` be smooth based caps of {lean}`γ₁` and {lean}`γ₂`, in a manifold with a
fiberwise nondegenerate two-form {lean}`σ` taming an almost complex structure {lean}`J`. Let
{lean}`χ₁` and {lean}`χ₂` be real frames of the tangent bundle along the caps, continuous into the
tangent bundle, complex linear for {lean}`J`, and constant on the three edges $`s = 1`, $`t = 0`,
$`t = 1` of the unit square, where the caps are at the base point, and let {lean}`ρ₀`, {lean}`ρ₁` be
their restrictions to the two ends of the cylinder {lean}`c` of {lean}`w`. Then the first Chern
number of the sphere by which the raw cap $`w \gg u_2` of {lean}`γ₁`, the cap {lean}`u₂` glued to
the cylinder, differs from {lean}`u₁` is the relative first Chern number of $`(TM, J)` along the
cylinder relative to the end frames {lean}`ρ₀` and {lean}`ρ₁`, which extend over the caps. -/
theorem IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber
    (h : σ.IsNondegenerate) (hJ : σ.Tames J) (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)} {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₁ q.1, χ₁ q.1 q.2⟩ : TangentBundle I M))
    (hχ₂ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₂ q.1, χ₂ q.1 q.2⟩ : TangentBundle I M))
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    {c : C(Fin 2 → unitInterval, M)} (hc : ∀ y, c y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (c ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (c ![1, t]) (ρ₁ t v))
    (hρ₀ : ∀ t v, ρ₀ t v = χ₁ (0, t) v) (hρ₁ : ∀ t v, ρ₁ t v = χ₂ (0, t) v) :
    h.firstChernHom x ((hw.homotopyClass ≫ hu₂.homotopyClass) -ᵥ hu₁.homotopyClass) =
      cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) := by
  -- The cap `W` of `γ₁` glued from `w` and `u₂`, with a frame `χ` over it.
  have hW : IsSmoothBasedCap I γ₁ (_root_.TauCeti.rectangleTrans w u₂) := hw.rectangleTrans hu₂
  rw [← hw.homotopyClass_rectangleTrans hu₂]
  obtain ⟨χ, hχ, hχJ, hχ₀⟩ := hW.exists_frame_eq_on_edges (G := G) (J := J)
  -- Along `γ₁`, where `W` is at `s = 0`, the frames over `u₁` and `W` differ by `k`; along `γ₂`,
  -- where `W` is at `s = 1/2`, the frames over `u₂` and `W` differ by `k₂`.
  have hW₁ (t : ℝ) : _root_.TauCeti.rectangleTrans w u₂ (0, t) = u₁ (0, t) :=
    hW.apply_zero_eq_apply_zero hu₁ t
  have hW₂ (t : ℝ) : _root_.TauCeti.rectangleTrans w u₂ (1 / 2, t) = u₂ (0, t) := by
    rw [rectangleTrans_eq_right (hw.apply_one_eq_apply_zero hu₂) (by norm_num)]
    norm_num [Real.smoothTransition.zero_of_nonpos]
  have hγ (s : ℝ) : Continuous fun q : unitInterval × G ↦ ((s, (q.1 : ℝ)), q.2) := by fun_prop
  obtain ⟨k, hk, hχk⟩ := J.exists_continuous_complex_frame_change
    (f := fun t : unitInterval ↦ u₁ (0, t)) (φ := fun t ↦ χ₁ (0, t)) (φ' := fun t ↦ χ (0, t))
    (hχ₁.comp (hγ 0)) ((hχ.comp (hγ 0)).congr fun q ↦ TotalSpace.ext (hW₁ q.1) HEq.rfl)
    (fun t v ↦ hχ₁J (0, t) v) fun t v ↦ by
      rw [← hW₁]
      exact hχJ (0, t) v
  obtain ⟨k₂, -, hχk₂⟩ := J.exists_continuous_complex_frame_change
    (f := fun t : unitInterval ↦ u₂ (0, t)) (φ := fun t ↦ χ₂ (0, t)) (φ' := fun t ↦ χ (1 / 2, t))
    (hχ₂.comp (hγ 0)) ((hχ.comp (hγ (1 / 2))).congr fun q ↦ TotalSpace.ext (hW₂ q.1) HEq.rfl)
    (fun t v ↦ hχ₂J (0, t) v) fun t v ↦ by
      rw [← hW₂]
      exact hχJ (1 / 2, t) v
  have hc₀ (t : unitInterval) : c ![0, t] = u₁ (0, t) := by
    rw [hc]
    simpa using (hw.apply_zero t).trans (hu₁.apply_zero t).symm
  have hc₁ (t : unitInterval) : c ![1, t] = u₂ (0, t) := by
    rw [hc]
    simpa using hw.apply_one_eq_apply_zero hu₂ t
  -- The frames over `W` and `u₂` are complex linear for `J` read at regularity `0`.
  have hJ₀ {u : ℝ × ℝ → M} {χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)}
      (h : ∀ z v, χ z (Complex.I • v) = J (u z) (χ z v)) (z : ℝ × ℝ) (v : G) :
      χ z (Complex.I • v) = J.toContMDiff 0 (u z) (χ z v) :=
    (h z v).trans (J.toContMDiff_apply 0 _ _).symm
  have key := hw.cylinderClutchingNumber_mul_two_pi_eq hu₂ hχ (hJ₀ hχJ) hχ₀ hc hρ₀J hρ₁J
    (hu₁.isLoopFrame_complexFrame hχ₁ hχ₁₀ hc₀ hρ₀J hρ₀)
    (hu₂.isLoopFrame_complexFrame hχ₂ hχ₂₀ hc₁ hρ₁J hρ₁)
    (fun t v ↦ (hρ₀ t v).trans (hχk t v)) fun t v ↦ (hρ₁ t v).trans (hχk₂ t v)
  rw [hw.sweptAngle_eq_zero hu₂ hχ (hJ₀ hχJ) hχ₀ hχ₂ (hJ₀ hχ₂J) hχ₂₀ hχk₂, zero_sub,
    ← hu₁.firstChernHom_mul_two_pi_eq_neg_sweptAngle h hJ hW hχ₁ hχ hχ₁J hχJ hχ₁₀ hχ₀ hk hχk]
    at key
  exact_mod_cast (mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) key).symm

/-! ### Pairs of pants -/

/-- A map of the square paired with a frame along it, both read along {name}`Real.smoothTransition`
in the first coordinate, as smooth based caps are when they are placed side by side
({name}`TauCeti.Floer.IsSmoothBasedCap.loopwiseTrans`). -/
private def framePair (u : ℝ × ℝ → M) (χ : ∀ z, G ≃L[ℝ] TangentSpace I (u z)) (z : ℝ × ℝ) :
    M × (G ≃L[ℝ] E) :=
  (u (Real.smoothTransition z.1, z.2), χ (Real.smoothTransition z.1, z.2))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The first components of the frame pairs of two caps placed side by side run along the caps
placed side by side. -/
private theorem loopwiseTrans_framePair_fst {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)} (z : ℝ × ℝ) :
    (TauCeti.loopwiseTrans (framePair u₁ χ₁) (framePair u₂ χ₂) z).1 =
      TauCeti.loopwiseTrans (u₁ ∘ Prod.map Real.smoothTransition id)
        (u₂ ∘ Prod.map Real.smoothTransition id) z :=
  apply_loopwiseTrans Prod.fst _ _ z

/-- The frame over two smooth based caps placed side by side that runs through frames over the
two caps ({name}`TauCeti.Floer.framePair`). -/
private def loopwiseFrame (u₁ u₂ : ℝ × ℝ → M) (χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z))
    (χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)) (z : ℝ × ℝ) :
    G ≃L[ℝ] TangentSpace I (TauCeti.loopwiseTrans (u₁ ∘ Prod.map Real.smoothTransition id)
      (u₂ ∘ Prod.map Real.smoothTransition id) z) :=
  (TauCeti.loopwiseTrans (framePair u₁ χ₁) (framePair u₂ χ₂) z).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The smooth based caps {lean}`u₁` and {lean}`u₂` meet along the seams of their frame pairs, at
the base point, and so do frames over them that are constant on their edges with the same value
there. -/
private theorem framePair_seam (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)} {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v) (s : ℝ) (v : G) :
    (⟨(framePair u₁ χ₁ (s, 1)).1, (framePair u₁ χ₁ (s, 1)).2 v⟩ : TangentBundle I M) =
      ⟨(framePair u₂ χ₂ (s, 0)).1, (framePair u₂ χ₂ (s, 0)).2 v⟩ ∧
    (⟨(framePair u₂ χ₂ (s, 1)).1, (framePair u₂ χ₂ (s, 1)).2 v⟩ : TangentBundle I M) =
      ⟨(framePair u₁ χ₁ (s, 0)).1, (framePair u₁ χ₁ (s, 0)).2 v⟩ := by
  have hβ : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hseam {γ : Ω M x} {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I γ u) :
      u (Real.smoothTransition s, 0) = x ∧ u (Real.smoothTransition s, 1) = x := by
    simpa [unitInterval.coe_smoothTransition] using
      And.intro (hu.apply_seam (unitInterval.smoothTransition s))
        (hu.apply_seam_one (unitInterval.smoothTransition s))
  refine ⟨TotalSpace.ext ((hseam hu₁).2.trans (hseam hu₂).1.symm) (heq_of_eq ?_),
    TotalSpace.ext ((hseam hu₂).2.trans (hseam hu₁).1.symm) (heq_of_eq ?_)⟩
  · exact (hχ₁₀ _ 1 hβ h11 (Or.inr (Or.inr rfl)) v).trans <| (hχ₁₂ v).trans
      (hχ₂₀ _ 0 hβ h01 (Or.inr (Or.inl rfl)) v).symm
  · exact (hχ₂₀ _ 1 hβ h11 (Or.inr (Or.inr rfl)) v).trans <| (hχ₁₂ v).symm.trans
      (hχ₁₀ _ 0 hβ h01 (Or.inr (Or.inl rfl)) v).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [T2Space M] [SigmaCompactSpace M] in
/-- The frame over two smooth based caps placed side by side is continuous into the tangent
bundle. -/
private theorem continuous_loopwiseFrame (hu₁ : IsSmoothBasedCap I γ₁ u₁)
    (hu₂ : IsSmoothBasedCap I γ₂ u₂) {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₁ q.1, χ₁ q.1 q.2⟩ : TangentBundle I M))
    (hχ₂ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₂ q.1, χ₂ q.1 q.2⟩ : TangentBundle I M))
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v) :
    Continuous fun q : (ℝ × ℝ) × G ↦
      (⟨TauCeti.loopwiseTrans (u₁ ∘ Prod.map Real.smoothTransition id)
        (u₂ ∘ Prod.map Real.smoothTransition id) q.1, loopwiseFrame u₁ u₂ χ₁ χ₂ q.1 q.2⟩ :
        TangentBundle I M) := by
  have hβ : Continuous fun q : G × (ℝ × ℝ) ↦ ((Real.smoothTransition q.2.1, q.2.2), q.1) := by
    fun_prop
  -- It is the loopwise concatenation of the frames over the two caps, read in the tangent bundle.
  have hcont := continuous_loopwiseTrans
    (u₁ := fun (v : G) z ↦ (⟨(framePair u₁ χ₁ z).1, (framePair u₁ χ₁ z).2 v⟩ : TangentBundle I M))
    (u₂ := fun (v : G) z ↦ (⟨(framePair u₂ χ₂ z).1, (framePair u₂ χ₂ z).2 v⟩ : TangentBundle I M))
    (hχ₁.comp hβ) (hχ₂.comp hβ)
    (fun v s ↦ (framePair_seam hu₁ hu₂ hχ₁₀ hχ₂₀ hχ₁₂ s v).1)
    (fun v s ↦ (framePair_seam hu₁ hu₂ hχ₁₀ hχ₂₀ hχ₁₂ s v).2)
  refine (hcont.comp (continuous_snd.prodMk continuous_fst)).congr fun q ↦
    (apply_loopwiseTrans (fun p : M × (G ≃L[ℝ] E) ↦ (⟨p.1, p.2 q.2⟩ : TangentBundle I M))
      (framePair u₁ χ₁) (framePair u₂ χ₂) q.1).symm.trans ?_
  exact TotalSpace.ext (loopwiseTrans_framePair_fst q.1) HEq.rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [T2Space M] [SigmaCompactSpace M] in
/-- The frame over two smooth based caps placed side by side is complex linear for {lean}`J` if the
frames over the caps are. -/
private theorem loopwiseFrame_apply_I_smul {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v)) (z : ℝ × ℝ) (v : G) :
    loopwiseFrame u₁ u₂ χ₁ χ₂ z (Complex.I • v) =
      J (TauCeti.loopwiseTrans (u₁ ∘ Prod.map Real.smoothTransition id)
        (u₂ ∘ Prod.map Real.smoothTransition id) z) (loopwiseFrame u₁ u₂ χ₁ χ₂ z v) := by
  obtain ⟨s, t⟩ := z
  have hmem : TauCeti.loopwiseTrans (framePair u₁ χ₁) (framePair u₂ χ₂) (s, t) ∈
      {p : M × (G ≃L[ℝ] E) | ∀ v, p.2 (Complex.I • v) = J p.1 (p.2 v)} :=
    loopwiseTrans_mem (fun _ _ v ↦ hχ₁J _ v) (fun _ _ v ↦ hχ₂J _ v)
  rw [← loopwiseTrans_framePair_fst (χ₁ := χ₁) (χ₂ := χ₂)]
  exact hmem v

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- Along the edges $`t = 0` and $`t = 1`, the frame over two caps placed side by side is the frame
over the first cap at $`t = 0`. -/
private theorem loopwiseFrame_apply_of_snd_eq {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)} {s t : ℝ} (ht : t = 0 ∨ t = 1) (v : G) :
    loopwiseFrame u₁ u₂ χ₁ χ₂ (s, t) v = χ₁ (Real.smoothTransition s, 0) v := by
  have h₀ : TauCeti.loopwiseTrans (framePair u₁ χ₁) (framePair u₂ χ₂) (s, 0) =
      framePair u₁ χ₁ (s, 0) := by
    rw [loopwiseTrans_of_le _ _ le_rfl (by norm_num), mul_zero, zero_sub,
      Real.smoothTransition.zero_of_nonpos (by norm_num)]
  rcases ht with rfl | rfl
  · exact congrArg (fun p : M × (G ≃L[ℝ] E) ↦ p.2 v) h₀
  · have h₁ := (loopwiseTrans_apply_add_one (framePair u₁ χ₁) (framePair u₂ χ₂) s 0).trans h₀
    rw [zero_add] at h₁
    exact congrArg (fun p : M × (G ≃L[ℝ] E) ↦ p.2 v) h₁

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- The frame over two caps placed side by side is constant on the three edges $`s = 1`, $`t = 0`,
$`t = 1` of the unit square if the frames over the caps are, with the same value. -/
private theorem loopwiseFrame_eq_on_edges {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v) :
    ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      loopwiseFrame u₁ u₂ χ₁ χ₂ (s, t) v = loopwiseFrame u₁ u₂ χ₁ χ₂ (1, 0) v := by
  have hβ (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- Every value on these edges is the value `χ₁ (1, 0)` of the frames at the centres of the caps.
  have hedge (s : ℝ) {t : ℝ} (ht : t = 0 ∨ t = 1) (v : G) :
      loopwiseFrame u₁ u₂ χ₁ χ₂ (s, t) v = χ₁ (1, 0) v :=
    (loopwiseFrame_apply_of_snd_eq ht v).trans (hχ₁₀ _ 0 (hβ s) h01 (Or.inr (Or.inl rfl)) v)
  intro s t _ ht hst v
  rw [hedge 1 (Or.inl rfl)]
  rcases hst with rfl | rfl | rfl
  · have hmem : TauCeti.loopwiseTrans (framePair u₁ χ₁) (framePair u₂ χ₂) (1, t) ∈
        {p : M × (G ≃L[ℝ] E) | ∀ v, p.2 v = χ₁ (1, 0) v} :=
      loopwiseTrans_mem
        (fun r hr v ↦ (frame_apply_congr χ₁ (z := (Real.smoothTransition 1, r)) (z' := (1, r))
          (by rw [Real.smoothTransition.one]) v).trans (hχ₁₀ 1 r h11 hr (Or.inl rfl) v))
        (fun r hr v ↦ (frame_apply_congr χ₂ (z := (Real.smoothTransition 1, r)) (z' := (1, r))
          (by rw [Real.smoothTransition.one]) v).trans
            ((hχ₂₀ 1 r h11 hr (Or.inl rfl) v).trans (hχ₁₂ v).symm))
    exact hmem v
  · exact hedge s (Or.inl rfl) v
  · exact hedge s (Or.inr rfl) v

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] [T2Space M] [SigmaCompactSpace M] in
/-- Along the edge $`s = 0`, the frame over two caps placed side by side is the loopwise
concatenation of the frames over the caps along their edges $`s = 0`. -/
private theorem loopwiseFrame_zero {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)} (t : ℝ) :
    (loopwiseFrame u₁ u₂ χ₁ χ₂ (0, t) : G ≃L[ℝ] E) =
      TauCeti.loopwiseTrans (M := G ≃L[ℝ] E) (fun z ↦ χ₁ z) (fun z ↦ χ₂ z) (0, t) := by
  refine (apply_loopwiseTrans Prod.snd (framePair u₁ χ₁) (framePair u₂ χ₂) (0, t)).trans ?_
  -- Both frame pairs read their frames at `Real.smoothTransition 0 = 0`.
  exact loopwiseTrans_congr
    (fun r _ ↦ @congrArg ℝ (G ≃L[ℝ] E) _ _ (fun a ↦ χ₁ (a, r)) Real.smoothTransition.zero)
    (fun r _ ↦ @congrArg ℝ (G ≃L[ℝ] E) _ _ (fun a ↦ χ₂ (a, r)) Real.smoothTransition.zero)

/-- *The first Chern number of a capped pair of pants.* Let {lean}`w` be a smooth pair of pants with
output {lean}`γ₀` and inputs {lean}`γ₁`, {lean}`γ₂` at {lean}`x`: a smooth based homotopy from
{lean}`γ₀` to the collared concatenation of {lean}`γ₁` and {lean}`γ₂`, whose class as a pair of
pants $`\gamma_0 \longrightarrow \gamma_1 \cdot \gamma_2` is
{lean}`hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)`. Let {lean}`u₀`, {lean}`u₁`,
{lean}`u₂` be smooth based caps of the three loops, in a manifold with a fiberwise nondegenerate
two-form {lean}`σ` taming an almost complex structure {lean}`J`, and let {lean}`χ₀`, {lean}`χ₁`,
{lean}`χ₂` be real frames of the tangent bundle along the caps, continuous into the tangent bundle,
complex linear for {lean}`J`, and constant on the three edges $`s = 1`, $`t = 0`, $`t = 1` of the
unit square, where the caps are at the base point. Suppose that the frames over the two input caps
agree there. Let {lean}`ρ₀` be the restriction of {lean}`χ₀` to the output end of the cylinder
{lean}`c` of {lean}`w`, and {lean}`ρ₁` the frame along its input end, the collared concatenation of
{lean}`γ₁` and {lean}`γ₂`, that runs through the restrictions of {lean}`χ₁` and {lean}`χ₂` to the
two inputs. Then the first Chern number of the sphere by which the raw cap of {lean}`γ₀` glued from
the input caps along the pair of pants ({name}`TauCeti.Floer.RawCap.pantsGlue`) differs from
{lean}`u₀` is the relative first Chern number of $`(TM, J)` along the pair of pants relative to the
frames {lean}`ρ₀` and {lean}`ρ₁`, which extend over the caps. -/
theorem IsSmoothBasedHomotopy.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber
    (h : σ.IsNondegenerate) (hJ : σ.Tames J) {γ₀ : Ω M x} {u₀ : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w) (hu₀ : IsSmoothBasedCap I γ₀ u₀)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂)
    {χ₀ : ∀ z, G ≃L[ℝ] TangentSpace I (u₀ z)} {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₀ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₀ q.1, χ₀ q.1 q.2⟩ : TangentBundle I M))
    (hχ₁ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₁ q.1, χ₁ q.1 q.2⟩ : TangentBundle I M))
    (hχ₂ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₂ q.1, χ₂ q.1 q.2⟩ : TangentBundle I M))
    (hχ₀J : ∀ z v, χ₀ z (Complex.I • v) = J (u₀ z) (χ₀ z v))
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₀₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₀ (s, t) v = χ₀ (1, 0) v)
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v)
    {c : C(Fin 2 → unitInterval, M)} (hc : ∀ y, c y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (c ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (c ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (c ![1, t]) (ρ₁ t v))
    (hρ₀ : ∀ t v, ρ₀ t v = χ₀ (0, t) v)
    (hρ₁ : ∀ t v, ρ₁ t v = TauCeti.loopwiseTrans (M := G ≃L[ℝ] E) (fun z ↦ χ₁ z)
      (fun z ↦ χ₂ z) (0, t) v) :
    h.firstChernHom x (RawCap.pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂))
        hu₁.homotopyClass hu₂.homotopyClass -ᵥ hu₀.homotopyClass) =
      cylinderClutchingNumber c (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) := by
  -- The input caps placed side by side are a smooth based cap `v` of the collared concatenation,
  -- whose raw cap is the raw cap glued from theirs, with a frame over it built from `χ₁`, `χ₂`.
  have hv := hu₁.loopwiseTrans hu₂
  have hglue : RawCap.pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂))
      hu₁.homotopyClass hu₂.homotopyClass = hw.homotopyClass ≫ hv.homotopyClass := by
    rw [← RawCap.comp_pantsGlue, RawCap.pantsGlue_def,
      IsSmoothBasedCap.homotopyClass_loopwiseTrans hu₁ hu₂]
  rw [hglue]
  exact hw.firstChernHom_comp_vsub_eq_cylinderClutchingNumber h hJ hu₀ hv hχ₀
    (continuous_loopwiseFrame hu₁ hu₂ hχ₁ hχ₂ hχ₁₀ hχ₂₀ hχ₁₂) hχ₀J
    (loopwiseFrame_apply_I_smul hχ₁J hχ₂J) hχ₀₀ (loopwiseFrame_eq_on_edges hχ₁₀ hχ₂₀ hχ₁₂) hc
    hρ₀J hρ₁J hρ₀ fun t v ↦
      (hρ₁ t v).trans (DFunLike.congr_fun (loopwiseFrame_zero (χ₁ := χ₁) (χ₂ := χ₂) t).symm v)

end TauCeti.Floer
