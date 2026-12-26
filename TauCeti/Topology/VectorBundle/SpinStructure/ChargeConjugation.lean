/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.Associated.Equiv
import TauCeti.Topology.VectorBundle.Associated.Extension
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Charge conjugation of $`\operatorname{Spin}^c` structures

Charge conjugation of $`\operatorname{Spin}^c(n)` is the involutive automorphism
$`\chi : [g, z] \mapsto [g, z^{-1}]` ({name}`CliffordAlgebra.spinCGroup.chargeConj`). It covers the
identity rotation and inverts the determinant character. The *charge conjugate*
$`\operatorname{chargeConj}(s)` of a $`\operatorname{Spin}^c` structure $`s` with principal bundle
$`P` ({forward}`TauCeti.SpinCStructure.chargeConj`) is the extension of $`s` along $`\chi`: its
principal bundle is $`P \times_{\chi} \operatorname{Spin}^c(n)`, and the frame of $`[p, 1]` is the
frame of $`p` ({forward}`TauCeti.SpinCStructure.toFrame_chargeConj_inl`). So
{forward}`TauCeti.SpinCStructure.chargeConj` of $`s` is a $`\operatorname{Spin}^c` structure on the
same oriented bundle, with transition functions $`\chi \circ g_{\alpha}\beta`.

*The determinant line.* The determinant line of $`\operatorname{chargeConj}(s)` is the complex
conjugate of that of $`s`. Since
$`\operatorname{conj}(\det(\chi(g), w)) = \det(g, \operatorname{conj}(w))` on the determinant model
$`\mathbb{C}`, the map $`[[p, h], w] \mapsto [p, \operatorname{conj}(\det(h, w))]` is a well-defined
fibrewise conjugate-linear isomorphism $`L(\operatorname{chargeConj}(s)) \simeq L(s)`
({forward}`TauCeti.SpinCStructure.determinantLineChargeConjEquiv`), continuous on total spaces.
Consequently

$`c_1(\operatorname{chargeConj}(s)) = -c_1(s)`

({forward}`TauCeti.SpinCStructure.firstChernClass_chargeConj`), with integral coefficients, torsion
included.

*Functoriality and involutivity.* Equivalences of $`\operatorname{Spin}^c` structures induce
equivalences of their charge conjugates ({forward}`TauCeti.OrthonormalFrameLift.Equiv.chargeConj`).
Since $`\chi \circ \chi = id`, charge conjugation is involutive:
$`[[p, h], k] \mapsto p \cdot \chi(h) k` is an equivalence
$`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s`
({forward}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv`).

*Relation to twisting.* Twisting a $`\operatorname{Spin}^c` structure by a principal $`U(1)`-bundle
is
{name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic")}`TauCeti.SpinCStructure.twist`.
Since $`\chi x = x [1, (\det x)^{-1}]`
({name}`CliffordAlgebra.spinCGroup.chargeConj_eq_mul_ofCircle_inv_det`),
{forward}`TauCeti.SpinCStructure.chargeConj` of $`s` is equivalent to the twist of $`s` by the
inverse determinant bundle $`P \times_{\det^{-1}} U(1)`, and the charge conjugate of $`s \otimes E`
to $`s \otimes (L^{-1} \otimes E^{-1})`, with $`L^{-1} \otimes E^{-1}` realised either as a circle
bundle built from $`P` and the circle bundle of $`E` or as the tensor product
$`(P \times_{\det^{-1}} U(1)) \otimes E^{-1}`. Moreover charge conjugation turns a twist by $`L`
into a twist by an inverse $`L'` of $`L`,
$`\operatorname{chargeConj}(\operatorname{twist}(s, L)) \simeq \operatorname{twist}(\operatorname{chargeConj}(s), L')`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.ChargeConjugation")}`TauCeti.SpinCStructure.chargeConjTwistEquiv`).
These equivalences are in
{module -checked}`TauCeti.Topology.VectorBundle.SpinStructure.Twist.ChargeConjugation`. On a
symplectic four-manifold the second gives
$`\operatorname{conj}(s_{\omega} \otimes E) \simeq s_{\omega} \otimes (K \otimes E^{-1})`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.ChargeConjugation")}`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`),
using the identification $`L^{-1} \simeq K` of the inverse determinant bundle of $`s_{\omega}` with
the canonical bundle
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.ChargeConjugation")}`TauCeti.OrthonormalFrameBundle.inverseDeterminantBundleEquivCanonicalBundle`).
The Hermitian lines of the twisting circle bundles are identified in that file
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.ChargeConjugation")}`TauCeti.SpinCStructure.chargeConjTwistLineEquiv`).
The identity $`c_1(\operatorname{chargeConj}(s)) = -c_1(s)` is the corresponding statement about
determinant classes.

*The half-spinor bundles.* In rank four, let $`j : W \simeq W'` be a conjugate-linear isometric
equivalence of model Hermitian Clifford modules commuting with Clifford multiplication, such as the
quaternionic structure of the spinors. It intertwines the half-spin representation of $`g` with that
of $`\chi g` ({name}`Orientation.HalfSpinModel.conjEquiv_smul`), so
$`[p, \psi] \mapsto [[p, 1], j \psi]` is a well-defined fibrewise conjugate-linear isometric
isomorphism $`W^{\varepsilon}(s) \simeq {W'}^{\varepsilon'}(\operatorname{chargeConj}(s))`,
$`\varepsilon' = \operatorname{conj}(\varepsilon)`, from the half-spinors of $`s` to those of its
charge conjugate ({forward}`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv`). This is charge
conjugation of spinors $`\psi \mapsto j \psi`. It is continuous on total spaces and commutes with
Clifford multiplication, because the frames $`p` of $`s` and $`[p, 1]` of
$`\operatorname{chargeConj}(s)` give the same frame of $`E`
({forward}`TauCeti.SpinCStructure.frameAt_chargeConj_inl`).

*Involutivity on bundles.* The equivalence
$`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s` identifies the associated
bundles of the two structures
({name}`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`). Read through it,
conjugating determinant lines twice is the identity
({forward}`TauCeti.SpinCStructure.determinantLineChargeConjEquiv_determinantLineChargeConjEquiv`),
and charge conjugating spinors by $`j` and then by $`j'` is $`[p, \psi] \mapsto [p, j'(j(\psi))]`
({forward}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_mk`).
For the quaternionic structure $`j^2 = -1`, so charge conjugation of spinors is involutive only
modulo the central gauge transformation $`-1`
({forward}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_eq_neg`).

## Main definitions

* {forward}`TauCeti.SpinCStructure.chargeConj`: the charge conjugate of a $`\operatorname{Spin}^c`
  structure.
* {forward}`TauCeti.SpinCStructure.determinantLineChargeConjEquiv`: the fibrewise conjugate-linear
  isomorphism $`L(\operatorname{chargeConj}(s)) \simeq L(s)`.
* {forward}`TauCeti.OrthonormalFrameLift.Equiv.chargeConj`: equivalences of charge conjugates.
* {forward}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv`:
  $`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s`.
* {forward}`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv`: charge conjugation of spinors,
  the fibrewise conjugate-linear isometric isomorphism
  $`W^{\varepsilon}(s)_x \simeq {W'}^{\varepsilon'}(\operatorname{chargeConj}(s))_x`.

## Main results

* {forward}`TauCeti.SpinCStructure.toFrame_chargeConj_inl`,
  {forward}`TauCeti.SpinCStructure.frameAt_chargeConj_inl`: the frame of $`[p, 1]` is the frame of
  $`p`.
* {forward}`TauCeti.SpinCStructure.determinantLineChargeConjEquiv_mk`: the formula
  $`[[p, h], w] \mapsto [p, \operatorname{conj}(\det(h, w))]`.
* {forward}`TauCeti.SpinCStructure.continuous_determinantLineChargeConjEquiv`: it is continuous on
  total spaces.
* {forward}`TauCeti.SpinCStructure.firstChernClass_chargeConj`:
  $`c_1(\operatorname{chargeConj}(s)) = -c_1(s)`.
* {forward}`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv_mk`,
  {forward}`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv_symm_mk`: the formulas
  $`[p, \psi] \mapsto [[p, 1], j \psi]` and $`[[p, h], \varphi] \mapsto [p, j^{-1}(h(\varphi))]`.
* {forward}`TauCeti.SpinCStructure.continuous_halfSpinorBundleChargeConjEquiv`,
  {forward}`TauCeti.SpinCStructure.continuous_halfSpinorBundleChargeConjEquiv_symm`: charge
  conjugation of spinors and its inverse are continuous on total spaces.
* {forward}`TauCeti.SpinCStructure.cliffordMul_halfSpinorBundleChargeConjEquiv`:
  $`c(v) (j \psi) = j (c(v) \psi)`.
* {forward}`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv_associatedContinuousLinearEquiv`:
  charge conjugation of spinors is natural in equivalences $`\varphi : s \simeq t` of
  $`\operatorname{Spin}^c` structures.
* {forward}`TauCeti.SpinCStructure.determinantLineChargeConjEquiv_determinantLineChargeConjEquiv`:
  conjugating determinant lines twice is the identification induced by
  $`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s`.
* {forward}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_mk`:
  charge conjugating spinors twice is $`[p, \psi] \mapsto [p, j'(j(\psi))]`.
* {forward}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_eq_neg`:
  if $`j' \circ j = -1`, charge conjugating spinors twice is $`\psi \mapsto -\psi`.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle MulOpposite CliffordAlgebra TauCeti.PrincipalBundle

namespace TauCeti

variable {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)
local notation "SpinC" => spinCGroup (realCliffordForm n 0) hQ

/-- The rotation homomorphism `Spinᶜ(n) → SO(n) ⊆ GL(ℝⁿ)`, along which `Spinᶜ` structures lift the
orthonormal frame bundle. -/
local notation "πᶜ" => MonoidHom.comp
  (Subgroup.subtype (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)))
  (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) hQ)

/-- Charge conjugation of `Spinᶜ(n)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm n 0) hQ)

/-- Charge conjugation is continuous (`CliffordAlgebra.spinCGroup.continuous_chargeConj`). -/
local notation "hχ" => spinCGroup.continuous_chargeConj (realCliffordForm n 0) hQ

/-- Charge conjugation covers the identity rotation, `πᶜ ∘ χ = πᶜ`
(`CliffordAlgebra.spinCGroup.subtype_comp_toSpecialOrthogonal_comp_chargeConj`): the
compatibility hypothesis of `TauCeti.OrthonormalFrameLift.extendSpinC` for `χ`. -/
local notation "hπχ" =>
  spinCGroup.subtype_comp_toSpecialOrthogonal_comp_chargeConj (realCliffordForm n 0) hQ

section Structure

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

namespace SpinCStructure

/-- The *charge conjugate* of a $`\operatorname{Spin}^c` structure {lean}`s` with principal bundle
$`P`: the extension of {lean}`s` along charge conjugation $`\chi : [g, z] \mapsto [g, z^{-1}]` of
$`\operatorname{Spin}^c(n)` ({name}`CliffordAlgebra.spinCGroup.chargeConj`). Its principal bundle is
$`P \times_{\chi} \operatorname{Spin}^c(n)`, and the frame of $`[p, 1]` is the frame of $`p`
({forward}`TauCeti.SpinCStructure.toFrame_chargeConj_inl`). Its determinant line is the conjugate of
that of {lean}`s`, so $`c_1(\operatorname{chargeConj}(s)) = -c_1(s)`
({forward}`TauCeti.SpinCStructure.firstChernClass_chargeConj`). Its body is exposed so that the
fibre {lean}`s.chargeConj.P` at $`x` unfolds to $`P \times_{\chi} \operatorname{Spin}^c(n)`
downstream. -/
@[expose]
def chargeConj (s : SpinCStructure F V n) : SpinCStructure F V n :=
  s.extendSpinC χ hχ hπχ

/-- *The frame of $`[p, 1]`* in the charge conjugate of a $`\operatorname{Spin}^c` structure is the
frame of {lean}`p`. -/
@[simp]
theorem toFrame_chargeConj_inl (s : SpinCStructure F V n) (x : X) (p : s.P x) :
    s.chargeConj.toFrame ⟨x, Extend.inl χ hχ p⟩ = s.toFrame ⟨x, p⟩ :=
  s.toFrame_extendSpinC_inl χ hχ hπχ x p

/-- *The frame of $`[p, 1]`* in the charge conjugate of a $`\operatorname{Spin}^c` structure is the
frame of {lean}`p`, as a frame of the fibre. -/
@[simp]
theorem frameAt_chargeConj_inl (s : SpinCStructure F V n) {x : X} (p : s.P x) :
    s.chargeConj.frameAt (Extend.inl χ hχ p) = s.frameAt p :=
  s.frameAt_extend_inl χ hχ hπχ spinCGroup.norm_toLp_toSpecialOrthogonal_apply
    spinCGroup.continuous_toSpecialOrthogonal_apply p

/-- *The frame of $`[p, h]`* in the charge conjugate of a $`\operatorname{Spin}^c` structure is the
frame of {lean}`p` composed with the rotation of {lean}`h`. -/
theorem toFrame_chargeConj_mk (s : SpinCStructure F V n) (x : X) (p : s.P x)
    (h : spinCGroup (realCliffordForm n 0) hQ) (v : Fin n → ℝ) :
    TotalSpace.mk' F (s.chargeConj.toFrame ⟨x, Extend.mk χ hχ p h⟩).proj
        ((s.chargeConj.toFrame ⟨x, Extend.mk χ hχ p h⟩).frame (WithLp.toLp 2 v)) =
      TotalSpace.mk' F (s.toFrame ⟨x, p⟩).proj
        ((s.toFrame ⟨x, p⟩).frame (WithLp.toLp 2 (πᶜ h v))) :=
  s.toFrame_extend_mk χ hχ hπχ spinCGroup.norm_toLp_toSpecialOrthogonal_apply
    spinCGroup.continuous_toSpecialOrthogonal_apply x p h v

end SpinCStructure

/-! ### Functoriality and involutivity -/

namespace OrthonormalFrameLift

/-- *Charge conjugation is functorial*: an equivalence $`s \simeq t` of $`\operatorname{Spin}^c`
structures induces an equivalence of their charge conjugates, by $`[p, h] \mapsto [\varphi p, h]`.
-/
def Equiv.chargeConj {s t : SpinCStructure F V n} (φ : s.Equiv t) :
    s.chargeConj.Equiv t.chargeConj :=
  φ.extend χ hχ hπχ spinCGroup.norm_toLp_toSpecialOrthogonal_apply
    spinCGroup.continuous_toSpecialOrthogonal_apply

@[simp]
theorem Equiv.chargeConj_toEquiv_mk {s t : SpinCStructure F V n} (φ : s.Equiv t) (x : X)
    (p : s.P x) (h : spinCGroup (realCliffordForm n 0) hQ) :
    φ.chargeConj.toEquiv x (Extend.mk χ hχ p h) = Extend.mk χ hχ (φ.toEquiv x p) h :=
  φ.extend_toEquiv_mk χ hχ hπχ spinCGroup.norm_toLp_toSpecialOrthogonal_apply
    spinCGroup.continuous_toSpecialOrthogonal_apply x p h

end OrthonormalFrameLift

namespace SpinCStructure

/-- *Charge conjugation is involutive*:
$`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s`, by
$`[[p, h], k] \mapsto p \cdot \chi(h) k`. Extending along $`\chi` twice is extending along
$`\chi \circ \chi` ({name}`TauCeti.OrthonormalFrameLift.extendCompEquiv`), and
$`\chi \circ \chi = id`. -/
def chargeConjChargeConjEquiv (s : SpinCStructure F V n) : s.chargeConj.chargeConj.Equiv s :=
  (s.extendCompEquiv χ hχ hπχ spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply χ hχ hπχ
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply).symm.trans
    (s.extendSpinCEquivOfEquivariant (MonoidHom.comp χ χ)
      (by rw [spinCGroup.chargeConj_comp_chargeConj]; exact continuous_id)
      (by rw [spinCGroup.chargeConj_comp_chargeConj, MonoidHom.comp_id]) s (fun _ p ↦ p)
      (fun _ p g ↦ by rw [spinCGroup.chargeConj_comp_chargeConj, MonoidHom.id_apply]) continuous_id
      fun _ _ ↦ rfl)

@[simp]
theorem chargeConjChargeConjEquiv_toEquiv_mk (s : SpinCStructure F V n) (x : X) (p : s.P x)
    (h k : spinCGroup (realCliffordForm n 0) hQ) :
    (chargeConjChargeConjEquiv s).toEquiv x (Extend.mk χ hχ (Extend.mk χ hχ p h) k) =
      op (spinCGroup.chargeConj _ hQ h * k) • p := by
  simp only [chargeConjChargeConjEquiv, OrthonormalFrameLift.Equiv.trans_toEquiv]
  -- `[[p, h], k]` is the image of `[p, χ(h) k]` under `extendCompEquiv`.
  exact (Equiv.trans_apply _ _ _).trans <| (congrArg _ (s.extendCompEquiv_symm_toEquiv_mk_mk χ hχ
    hπχ spinCGroup.norm_toLp_toSpecialOrthogonal_apply
    spinCGroup.continuous_toSpecialOrthogonal_apply χ hχ hπχ
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply
    spinCGroup.continuous_toSpecialOrthogonal_apply x p h k)).trans <|
    OrthonormalFrameLift.extendSpinCEquivOfEquivariant_toEquiv_mk (x := x) (p := p) ..

end SpinCStructure

end Structure

/-! ### The determinant line -/

section DeterminantLine

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

namespace SpinCStructure

/-- Conjugation of the determinant model is $`\chi`-equivariant:
$`\operatorname{conj}(\det(g, w)) = \det(\chi(g), \operatorname{conj}(w))`, from
{name}`DeterminantModel.conj_chargeConj_smul` and $`\chi \circ \chi = id`. -/
private theorem conj_smul (g : SpinC) (w : DeterminantModel n) :
    DeterminantModel.conj (g • w) = χ g • DeterminantModel.conj w := by
  simpa only [MonoidHom.coe_ofClass, spinCGroup.chargeConj_chargeConj] using
    DeterminantModel.conj_chargeConj_smul (χ g) w

/-- *The determinant line of the charge conjugate is the conjugate line*: the fibrewise
conjugate-linear isomorphism $`L(\operatorname{chargeConj}(s))_x \simeq L(s)_x`,
$`[[p, h], w] \mapsto [p, \operatorname{conj}(\det(h, w))]`
({forward}`TauCeti.SpinCStructure.determinantLineChargeConjEquiv_mk`). It is the inverse of the
associated map of the $`\chi`-equivariant conjugation of the determinant model
({name}`TauCeti.PrincipalBundle.Extend.associatedEquivOfEquivariant`), and continuous on total
spaces ({forward}`TauCeti.SpinCStructure.continuous_determinantLineChargeConjEquiv`). -/
def determinantLineChargeConjEquiv (s : SpinCStructure F V n) (x : X) :
    s.chargeConj.determinantLine x ≃L⋆[ℂ] s.determinantLine x :=
  (Extend.associatedEquivOfEquivariant χ hχ (P := s.P) DeterminantModel.conj conj_smul x).symm

/-- *The comparison of determinant lines in a frame*:
$`[[p, h], w] \mapsto [p, \operatorname{conj}(\det(h, w))]`. -/
@[simp]
theorem determinantLineChargeConjEquiv_mk (s : SpinCStructure F V n) {x : X} (p : s.P x)
    (h : SpinC) (w : DeterminantModel n) :
    s.determinantLineChargeConjEquiv x
        (AssociatedBundle.mk (P := Extend s.P χ hχ) SpinC (Extend.mk χ hχ p h) w) =
      AssociatedBundle.mk SpinC p (DeterminantModel.toComplex.symm
        (starRingEnd ℂ ((spinCGroup.det _ hQ h : ℂ) * DeterminantModel.toComplex w))) := by
  -- Conjugation of the determinant model is an involution.
  have hconj (y : DeterminantModel n) : DeterminantModel.conj.symm y = DeterminantModel.conj y :=
    (ContinuousLinearEquiv.symm_apply_eq _).2 (DeterminantModel.toComplex.injective (by simp))
  have hs := Extend.associatedEquivOfEquivariant_symm_mk χ hχ DeterminantModel.conj conj_smul p h w
  rw [hconj] at hs
  rw [← DeterminantModel.toComplex_smul, ← DeterminantModel.toComplex_conj,
    LinearIsometryEquiv.symm_apply_apply]
  exact hs

/-- *The comparison of determinant lines at $`[p, 1]`*:
$`[[p, 1], w] \mapsto [p, \operatorname{conj}(w)]`. -/
@[simp]
theorem determinantLineChargeConjEquiv_inl (s : SpinCStructure F V n) {x : X} (p : s.P x)
    (w : DeterminantModel n) :
    s.determinantLineChargeConjEquiv x
        (AssociatedBundle.mk (P := Extend s.P χ hχ) SpinC (Extend.inl χ hχ p) w) =
      AssociatedBundle.mk SpinC p
        (DeterminantModel.toComplex.symm (starRingEnd ℂ (DeterminantModel.toComplex w))) := by
  rw [Extend.inl_def, determinantLineChargeConjEquiv_mk, map_one, Circle.coe_one, one_mul]

/-- *The comparison of determinant lines is continuous* on total spaces. -/
theorem continuous_determinantLineChargeConjEquiv (s : SpinCStructure F V n) :
    Continuous fun v : TotalSpace (DeterminantModel n) s.chargeConj.determinantLine ↦
      TotalSpace.mk' (DeterminantModel n) v.proj
        (s.determinantLineChargeConjEquiv v.proj v.snd) :=
  Extend.continuous_associatedEquivOfEquivariant_symm χ hχ DeterminantModel.conj conj_smul

/-- The equivalence $`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s` sends
$`[[p, 1], 1]` to {lean}`p`. -/
@[simp]
theorem chargeConjChargeConjEquiv_toEquiv_inl_inl (s : SpinCStructure F V n) (x : X)
    (p : s.P x) :
    (chargeConjChargeConjEquiv s).toEquiv x (Extend.inl χ hχ (Extend.inl χ hχ p)) = p := by
  rw [Extend.inl_def, Extend.inl_def, chargeConjChargeConjEquiv_toEquiv_mk, map_one, mul_one,
    op_one, one_smul]

/-- *Charge conjugation of determinant lines is involutive*: conjugating twice,
$`L(\operatorname{chargeConj}(\operatorname{chargeConj}(s))) \simeq L(\operatorname{chargeConj}(s)) \simeq L(s)`,
is the identification of determinant lines induced by the equivalence
$`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s`
({name}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv`). In frames both send $`[[[p, 1], 1], w]`
to $`[p, w]`, since $`\operatorname{conj}(\operatorname{conj}(w)) = w`. -/
theorem determinantLineChargeConjEquiv_determinantLineChargeConjEquiv (s : SpinCStructure F V n)
    (x : X) (z : s.chargeConj.chargeConj.determinantLine x) :
    s.determinantLineChargeConjEquiv x (s.chargeConj.determinantLineChargeConjEquiv x z) =
      s.chargeConjChargeConjEquiv.associatedContinuousLinearEquiv ℂ (DeterminantModel n) x z := by
  -- Read `z` in the frame `[[p₀, 1], 1]`.
  set p₀ := Classical.arbitrary (s.P x)
  obtain ⟨w, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) (F := DeterminantModel n)
    (P := s.chargeConj.chargeConj.P) (Extend.inl χ hχ (Extend.inl χ hχ p₀))).2 z
  -- `s.chargeConj.chargeConj.P` unfolds to the double extension, on which the frame formulas are
  -- stated.
  refine ((congrArg (s.determinantLineChargeConjEquiv x)
    (s.chargeConj.determinantLineChargeConjEquiv_inl (Extend.inl χ hχ p₀) w)).trans
      ((s.determinantLineChargeConjEquiv_inl p₀ _).trans ?_)).trans
    (PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk _ _ w).symm
  rw [chargeConjChargeConjEquiv_toEquiv_inl_inl, LinearIsometryEquiv.apply_symm_apply,
    Complex.conj_conj, LinearIsometryEquiv.symm_apply_apply]

end SpinCStructure

end DeterminantLine

/-! ### The first Chern class -/

section FirstChernClass

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

namespace SpinCStructure

/-- *The first Chern class of the charge conjugate is the negative*:
$`c_1(\operatorname{chargeConj}(s)) = -c_1(s)` in $`H^2(X; \mathbb{Z})`, since the determinant line
of {lean}`s.chargeConj` is the complex conjugate of that of {lean}`s`
({name}`TauCeti.SpinCStructure.determinantLineChargeConjEquiv`). -/
@[simp]
theorem firstChernClass_chargeConj (s : SpinCStructure F V n) :
    s.chargeConj.firstChernClass = -s.firstChernClass := by
  rw [firstChernClass_def, firstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_neg_of_finrank_eq_one_of_conjugateFiberwise
    (DeterminantModel.finrank_eq_one n) (DeterminantModel.finrank_eq_one n)
    (continuous_determinantLineChargeConjEquiv s)

end SpinCStructure

end FirstChernClass

/-! ### The half-spinor bundles -/

section HalfSpinor

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC₄" => spinCGroup (realCliffordForm 4 0) hpos

/-- Charge conjugation of `Spinᶜ(4)` as a homomorphism. -/
local notation "χ₄" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm 4 0) hpos)

/-- Charge conjugation of `Spinᶜ(4)` is continuous. -/
local notation "hχ₄" => spinCGroup.continuous_chargeConj (realCliffordForm 4 0) hpos

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQV : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v))
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) {ε ε' : ℂ}
  (hε : starRingEnd ℂ ε = ε')

namespace SpinCStructure

omit [Fact (Module.finrank ℝ V = 4)] in
/-- *The vector frame of $`[p, 1]`* in the charge conjugate of a $`\operatorname{Spin}^c` structure
of rank four is the vector frame $`\kappa_p` of {lean}`p`. -/
@[simp]
theorem vectorFrame_chargeConj_inl (s : SpinCStructure F E 4) {x : X} (p : s.P x) :
    s.chargeConj.vectorFrame b (Extend.inl χ₄ hχ₄ p) = s.vectorFrame b p :=
  vectorFrame_eq_of_frameAt_eq (frameAt_chargeConj_inl s p)

/-- *Charge conjugation of spinors* $`\psi \mapsto j \psi`: the fibrewise conjugate-linear isometric
isomorphism $`W^{\varepsilon}(s)_x \simeq {W'}^{\varepsilon'}(\operatorname{chargeConj}(s))_x` from
the half-spinors of a $`\operatorname{Spin}^c` structure of rank four to those of its charge
conjugate, induced by a conjugate-linear isometric equivalence $`j : W \simeq W'` of the model
Hermitian Clifford modules commuting with Clifford multiplication, such as the quaternionic
structure of the spinors, with $`\varepsilon' = \operatorname{conj}(\varepsilon)`. In frames it is
$`[p, \psi] \mapsto [[p, 1], j \psi]`
({forward}`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv_mk`), which is well defined
because $`j (g \cdot \psi) = \chi(g) \cdot j \psi` for charge conjugation $`\chi` of
$`\operatorname{Spin}^c(4)` ({name}`Orientation.HalfSpinModel.conjEquiv_smul`): it is the associated
map of the $`\chi`-equivariant model map {lean}`j`
({name}`TauCeti.PrincipalBundle.Extend.associatedEquivOfEquivariant`). It is continuous on total
spaces ({forward}`TauCeti.SpinCStructure.continuous_halfSpinorBundleChargeConjEquiv`) and commutes
with Clifford multiplication
({forward}`TauCeti.SpinCStructure.cliffordMul_halfSpinorBundleChargeConjEquiv`).
-/
def halfSpinorBundleChargeConjEquiv (s : SpinCStructure F E 4) (x : X) :
    s.halfSpinorBundle o hQV b ρ hρ ε x ≃ₗᵢ⋆[ℂ]
      s.chargeConj.halfSpinorBundle o hQV b ρ' hρ' ε' x where
  toLinearEquiv := (Extend.associatedEquivOfEquivariant χ₄ hχ₄
    (Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε).toContinuousLinearEquiv
    (Orientation.HalfSpinModel.conjEquiv_smul hρ hρ' j hj hε) x).toLinearEquiv
  norm_map' ψ := by
    obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
    refine (congrArg Norm.norm (Extend.associatedEquivOfEquivariant_mk χ₄ hχ₄ _
      (Orientation.HalfSpinModel.conjEquiv_smul hρ hρ' j hj hε) p ψ)).trans ?_
    -- Both classes have the norm of their model vectors, which `j` preserves.
    exact (AssociatedBundle.norm_mk _ _).trans
      (((Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε).norm_map ψ).trans
        (AssociatedBundle.norm_mk p ψ).symm)

/-- *Charge conjugation of spinors in a frame*: $`[p, \psi] \mapsto [[p, 1], j \psi]` for every
point {lean}`p` of the principal bundle over {lean}`x`. -/
@[simp]
theorem halfSpinorBundleChargeConjEquiv_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (ψ : o.HalfSpinModel hQV b ρ hρ ε) :
    s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε x (AssociatedBundle.mk SpinC₄ p ψ) =
      AssociatedBundle.mk (P := s.chargeConj.P) SpinC₄ (Extend.inl χ₄ hχ₄ p)
        (Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε ψ) :=
  -- By definition, `halfSpinorBundleChargeConjEquiv` applies the associated map of `j`.
  Extend.associatedEquivOfEquivariant_mk χ₄ hχ₄ _
    (Orientation.HalfSpinModel.conjEquiv_smul hρ hρ' j hj hε) p ψ

/-- *The inverse of charge conjugation of spinors in a frame*:
$`[[p, h], \varphi] \mapsto [p, j^{-1}(h(\varphi))]` for every point $`[p, h]` of the principal
bundle of the charge conjugate over {lean}`x`. -/
@[simp]
theorem halfSpinorBundleChargeConjEquiv_symm_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (h : SpinC₄) (φ : o.HalfSpinModel hQV b ρ' hρ' ε') :
    (s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε x).symm
        (AssociatedBundle.mk (P := s.chargeConj.P) SpinC₄ (Extend.mk χ₄ hχ₄ p h) φ) =
      AssociatedBundle.mk SpinC₄ p
        ((Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε).symm (h • φ)) :=
  -- By definition, the inverse is the inverse of the associated map of `j`.
  Extend.associatedEquivOfEquivariant_symm_mk χ₄ hχ₄ _
    (Orientation.HalfSpinModel.conjEquiv_smul hρ hρ' j hj hε) p h φ

/-- *The inverse of charge conjugation of spinors at $`[p, 1]`*:
$`[[p, 1], \psi] \mapsto [p, j^{-1} \psi]`. -/
@[simp]
theorem halfSpinorBundleChargeConjEquiv_symm_mk_inl (s : SpinCStructure F E 4) {x : X}
    (p : s.P x) (ψ : o.HalfSpinModel hQV b ρ' hρ' ε') :
    (s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε x).symm
        (AssociatedBundle.mk (P := s.chargeConj.P) SpinC₄ (Extend.inl χ₄ hχ₄ p) ψ) =
      AssociatedBundle.mk SpinC₄ p
        ((Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε).symm ψ) := by
  rw [Extend.inl_def, halfSpinorBundleChargeConjEquiv_symm_mk, one_smul]

/-- *Charge conjugation of spinors is continuous* on total spaces. -/
theorem continuous_halfSpinorBundleChargeConjEquiv (s : SpinCStructure F E 4) :
    Continuous fun v : TotalSpace (o.HalfSpinModel hQV b ρ hρ ε)
        (s.halfSpinorBundle o hQV b ρ hρ ε) ↦
      TotalSpace.mk' (o.HalfSpinModel hQV b ρ' hρ' ε') v.proj
        (s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε v.proj v.snd) :=
  Extend.continuous_associatedEquivOfEquivariant χ₄ hχ₄ _
    (Orientation.HalfSpinModel.conjEquiv_smul hρ hρ' j hj hε)

/-- *The inverse of charge conjugation of spinors is continuous* on total spaces. -/
theorem continuous_halfSpinorBundleChargeConjEquiv_symm (s : SpinCStructure F E 4) :
    Continuous fun v : TotalSpace (o.HalfSpinModel hQV b ρ' hρ' ε')
        (s.chargeConj.halfSpinorBundle o hQV b ρ' hρ' ε') ↦
      TotalSpace.mk' (o.HalfSpinModel hQV b ρ hρ ε) v.proj
        ((s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε v.proj).symm v.snd) :=
  Extend.continuous_associatedEquivOfEquivariant_symm χ₄ hχ₄ _
    (Orientation.HalfSpinModel.conjEquiv_smul hρ hρ' j hj hε)

/-- *Charge conjugation of spinors commutes with Clifford multiplication*:
$`c(v) (j \psi) = j (c(v) \psi)` for $`c(v) : W^{\varepsilon}(s)_x \to W^{-\varepsilon}(s)_x` and
$`c(v) : {W'}^{\varepsilon'}(\operatorname{chargeConj}(s))_x \to {W'}^{-\varepsilon'}(\operatorname{chargeConj}(s))_x`.
-/
theorem cliffordMul_halfSpinorBundleChargeConjEquiv (s : SpinCStructure F E 4) {δ δ' : ℂ}
    (hδ : δ = -ε) (hδ' : δ' = -ε') {x : X} (v : E x) (ψ : s.halfSpinorBundle o hQV b ρ hρ ε x) :
    s.chargeConj.cliffordMul o hQV b ρ' hρ' hδ' x v
        (s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε x ψ) =
      s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj (by rw [hδ, hδ', map_neg, hε]) x
        (s.cliffordMul o hQV b ρ hρ hδ x v ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [halfSpinorBundleChargeConjEquiv_mk, cliffordMul_mk, halfSpinorBundleChargeConjEquiv_mk]
  -- `rw` does not unfold `chargeConj`, so the point `[p, 1]` of `s.chargeConj.P x` is explicit.
  rw [s.chargeConj.cliffordMul_mk hδ' (Extend.inl χ₄ hχ₄ p), vectorFrame_chargeConj_inl,
    Orientation.HalfSpinModel.cliffordMul_conjEquiv]

/-- *Charge conjugation of spinors is natural*: for an equivalence $`\varphi : s \simeq t` of
$`\operatorname{Spin}^c` structures of rank four, charge conjugating the image of a spinor under
{lean}`φ` gives the image of its charge conjugate under the induced equivalence of charge conjugates
({name}`TauCeti.OrthonormalFrameLift.Equiv.chargeConj`). In frames both send $`[p, \psi]` to
$`[[\varphi p, 1], j \psi]`. -/
theorem halfSpinorBundleChargeConjEquiv_associatedContinuousLinearEquiv
    {s t : SpinCStructure F E 4} (φ : s.Equiv t) {x : X}
    (ψ : s.halfSpinorBundle o hQV b ρ hρ ε x) :
    t.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε x
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQV b ρ hρ ε) x ψ) =
      φ.chargeConj.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQV b ρ' hρ' ε') x
        (s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε x ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk, halfSpinorBundleChargeConjEquiv_mk,
    halfSpinorBundleChargeConjEquiv_mk]
  refine Eq.symm ((PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk _ _ _).trans
    (congrArg (AssociatedBundle.mk SpinC₄ · _) ?_))
  -- The point `[φ p, 1]` is the image of `[p, 1]` under the induced equivalence.
  rw [Extend.inl_def, Extend.inl_def, OrthonormalFrameLift.Equiv.chargeConj_toEquiv_mk]

section Involution

variable {W'' : Type*} [NormedAddCommGroup W''] [InnerProductSpace ℂ W''] [FiniteDimensional ℂ W'']
  {ρ'' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W''}
  (hρ'' : ∀ v, LinearMap.adjoint (ρ'' (ι Q v)) = -ρ'' (ι Q v))
  (j' : W' ≃ₗᵢ⋆[ℂ] W'') (hj' : ∀ v w, j' (ρ' (ι Q v) w) = ρ'' (ι Q v) (j' w)) {ε'' : ℂ}
  (hε' : starRingEnd ℂ ε' = ε'')

/-- *Charge conjugating spinors twice, in a frame.* Charge conjugation by {lean}`j` followed by
charge conjugation by {lean}`j'`,
$`W^{\varepsilon}(s) \simeq {W'}^{\varepsilon'}(\operatorname{chargeConj}(s)) \simeq {W''}^{\varepsilon''}(\operatorname{chargeConj}(\operatorname{chargeConj}(s)))`,
read in {lean}`s` through the equivalence
$`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s`
({name}`TauCeti.SpinCStructure.chargeConjChargeConjEquiv`), is
$`[p, \psi] \mapsto [p, j'(j(\psi))]`. -/
theorem chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_mk (s : SpinCStructure F E 4)
    {x : X} (p : s.P x) (ψ : o.HalfSpinModel hQV b ρ hρ ε) :
    s.chargeConjChargeConjEquiv.associatedContinuousLinearEquiv ℂ
        (o.HalfSpinModel hQV b ρ'' hρ'' ε'') x
        (s.chargeConj.halfSpinorBundleChargeConjEquiv o hQV b hρ' hρ'' j' hj' hε' x
          (s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε x
            (AssociatedBundle.mk SpinC₄ p ψ))) =
      AssociatedBundle.mk SpinC₄ p (Orientation.HalfSpinModel.conjEquiv hρ' hρ'' j' hj' hε'
        (Orientation.HalfSpinModel.conjEquiv hρ hρ' j hj hε ψ)) := by
  rw [halfSpinorBundleChargeConjEquiv_mk,
    s.chargeConj.halfSpinorBundleChargeConjEquiv_mk o hQV b hρ' hρ'' j' hj' hε'
      (Extend.inl χ₄ hχ₄ p)]
  exact (PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk _ _ _).trans
    (congrArg (AssociatedBundle.mk SpinC₄ · _) (s.chargeConjChargeConjEquiv_toEquiv_inl_inl x p))

/-- *Charge conjugation of spinors is involutive modulo the central gauge group.* If
$`j' \circ j = -1`, as for the quaternionic structure {lean}`j` of the spinors, where $`j' = j` and
$`j^2 = -1`, then charge conjugating twice,
$`W^{\varepsilon}(s) \simeq {W'}^{\varepsilon'}(\operatorname{chargeConj}(s)) \simeq W^{\varepsilon}(\operatorname{chargeConj}(\operatorname{chargeConj}(s)))`,
read in {lean}`s` through $`\operatorname{chargeConj}(\operatorname{chargeConj}(s)) \simeq s`, is
$`\psi \mapsto -\psi`. This is the action of the central gauge transformation $`-1 = [1, -1]` of
$`\operatorname{Spin}^c(4)` ({name}`TauCeti.SpinCStructure.mk_ofCircle_smul_halfSpinorBundle`). -/
theorem chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_eq_neg
    (s : SpinCStructure F E 4) (j' : W' ≃ₗᵢ⋆[ℂ] W)
    (hj' : ∀ v w, j' (ρ' (ι Q v) w) = ρ (ι Q v) (j' w)) (hε' : starRingEnd ℂ ε' = ε)
    (hjj : ∀ w, j' (j w) = -w) {x : X} (ψ : s.halfSpinorBundle o hQV b ρ hρ ε x) :
    s.chargeConjChargeConjEquiv.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQV b ρ hρ ε) x
        (s.chargeConj.halfSpinorBundleChargeConjEquiv o hQV b hρ' hρ j' hj' hε' x
          (s.halfSpinorBundleChargeConjEquiv o hQV b hρ hρ' j hj hε x ψ)) = -ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [chargeConjChargeConjEquiv_halfSpinorBundleChargeConjEquiv_mk,
    Orientation.HalfSpinModel.conjEquiv_conjEquiv hρ hρ' j hj hε j' hj' hε' hjj,
    AssociatedBundle.mk_neg]

end Involution

end SpinCStructure

end HalfSpinor

end TauCeti
