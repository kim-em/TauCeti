/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.MulSign
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist.Free
public import TauCeti.Topology.VectorBundle.SpinStructure.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a Spin structure by a principal $`\mathbb{Z}/2`-bundle

Let $`s` be a Spin structure of rank $`n \ge 1` on a real vector bundle $`V` with fibre inner
products, with principal $`\operatorname{Spin}(n)`-bundle $`P`, and let $`L` be a principal
$`\mathbb{Z}/2`-bundle (a double cover) over the same base, where
$`\mathbb{Z}/2 = \operatorname{Multiplicative}(\operatorname{ZMod}(2))` is the kernel $`\{1, -1\}`
of $`\operatorname{Spin}(n) \to \operatorname{SO}(n)`. The *twist* $`\operatorname{twist}(s, L)`
({forward}`TauCeti.SpinStructure.twist`) is the Spin structure with principal bundle

$`P \otimes L = (P \times_X L) \times_\mu \operatorname{Spin}(n)`,

the twist of lifts of the orthonormal frame bundle ({name}`TauCeti.OrthonormalFrameLift.twist`)
along the multiplication by the central signs
$`\mu : \operatorname{Spin}(n) \times \mathbb{Z}/2 \to \operatorname{Spin}(n)`,
$`(g, \varepsilon) \mapsto g \varepsilon` ({name}`CliffordAlgebra.realCliffordSpinMulSign`): the
extension of structure group of the fibre product $`P \times_X L` along $`\mu`. Equivalently,
$`P \otimes L` is the quotient of $`P \times_X L` by $`\mathbb{Z}/2` acting by
$`(p, l) \cdot \varepsilon = (p \varepsilon, l \varepsilon)`; in terms of transition functions, it
multiplies the transition functions of $`P` by the $`\pm1`-valued transition functions of $`L` (this
description is not formalized here). The construction follows the twist of $`\operatorname{Spin}^c`
structures by principal $`U(1)`-bundles
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic")}`TauCeti.SpinCStructure.twist`),
with the central circle replaced by the central signs; both are instances of the general twist.

Since the signs act trivially on frames, the frame of $`[(p, l), a]` is the frame of $`p` composed
with the rotation of $`a` ({name}`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`). In particular the
twist induces the same orientation of $`V` as $`s`
({forward}`TauCeti.SpinStructure.orientation_twist`). Twisting is functorial in $`s` and $`L`
({name}`TauCeti.OrthonormalFrameLift.twistEquiv`) and commutes with pullback
({name}`TauCeti.OrthonormalFrameLift.twistPullbackEquiv`); twisting by the trivial double cover does
nothing ({forward}`TauCeti.SpinStructure.twistTrivialEquiv`). Twisting is an involution: twisting
twice by the same double cover gives back $`s` ({forward}`TauCeti.SpinStructure.twistTwistEquiv`),
by $`[([(p, l), a], l'), b] \mapsto p \cdot a \varepsilon b`, where $`\varepsilon` is the sign with
$`l' = l \cdot \varepsilon`. This last fact uses that every sign squares to one.

This is the action of the double covers of the base on the Spin structures inducing a fixed
orientation of $`V`. The stabilizer of every class is the class of the trivial double cover: the
twist $`\operatorname{twist}(s, L)` is equivalent to $`s` exactly when $`L` has a global
trivialization ({forward}`TauCeti.SpinStructure.nonempty_twist_equiv_self_iff`), because the kernel
of $`\operatorname{Spin}(n) \to \operatorname{SO}(n)` is exactly $`\{\pm 1\}`. When the fibre norms
are continuous, on the classes of Spin structures inducing a fixed orientation the action is
moreover transitive
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive")}`TauCeti.SpinStructure.exists_twist_equiv_iff_fiberOrientation_eq`,
in {module -checked}`TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive`). On paracompact
Hausdorff bases the double covers are classified by $`H^1(X; \mathbb{Z}/2)`; that classification is
not proved here.

## Main definitions

* {forward}`TauCeti.SpinStructure.twist`: the twist of a Spin structure by a principal
  $`\mathbb{Z}/2`-bundle.
* {forward}`TauCeti.SpinStructure.twistTrivialEquiv`: the twist by the trivial double cover is
  equivalent to the Spin structure.
* {forward}`TauCeti.SpinStructure.twistTwistEquiv`: twisting twice by the same double cover is
  equivalent to the Spin structure.

## Main results

* {forward}`TauCeti.SpinStructure.fiberOrientation_twist`,
  {forward}`TauCeti.SpinStructure.orientation_twist`: the twist induces the orientation induced by
  $`s`.
* {forward}`TauCeti.SpinStructure.twistTwistEquiv_toEquiv_inl`: the formula of the untwisting
  equivalence.
* {forward}`TauCeti.SpinStructure.nonempty_twist_equiv_self_iff`: $`\operatorname{twist}(s, L)` is
  equivalent to $`s` exactly when $`L` is trivial.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Chapter II,
  §1, Theorem 1.7.
* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_, 3rd ed., World Scientific, 2020,
  Remark 12.2.28.
-/

public section

open Bundle MulOpposite CliffordAlgebra TauCeti.PrincipalBundle

namespace TauCeti

namespace SpinStructure

open OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {V : X → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V] {n : ℕ} [NeZero n]
  (L : X → Type) [TopologicalSpace (TotalSpace (Multiplicative (ZMod 2)) L)]
  [∀ x, TopologicalSpace (L x)] [FiberBundle (Multiplicative (ZMod 2)) L]
  [∀ x, MulAction (Multiplicative (ZMod 2))ᵐᵒᵖ (L x)] [PrincipalBundle (Multiplicative (ZMod 2)) L]

/-- The cyclic group of order two, the kernel `{1, -1}` of `Spin(n) → SO(n)`. -/
local notation "C₂" => Multiplicative (ZMod 2)

/-- The vector action of `Spin(n)` preserves the Euclidean norm of `ℝⁿ`. -/
local notation "hn" => fun g v ↦
  CliffordAlgebra.norm_toLp_specialOrthogonalGroup_realCliffordForm_apply n
    (spinToSpecialOrthogonal (realCliffordForm n 0) g) v

/-- The vector action of `Spin(n)` on a fixed vector is continuous in the group element. -/
local notation "hc" => fun v ↦ Continuous.comp
  (CliffordAlgebra.continuous_specialOrthogonalGroup_realCliffordForm_apply n v)
  (continuous_spinToSpecialOrthogonal_pi (realCliffordForm n 0))

/-- The *twist of a Spin structure by a principal $`\mathbb{Z}/2`-bundle* {lean}`L`: the Spin
structure with principal bundle $`(P \times_X L) \times_\mu \operatorname{Spin}(n)`, the twist of
lifts ({name}`TauCeti.OrthonormalFrameLift.twist`) along multiplication by the central signs
$`\mu : (g, \varepsilon) \mapsto g \varepsilon`. The frame of $`[(p, l), a]` is the frame of $`p`
composed with the rotation of $`a` ({name}`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`). It is
reducible, so that the general API of {name}`TauCeti.OrthonormalFrameLift.twist` applies to it. -/
noncomputable abbrev twist (s : SpinStructure F V n) : SpinStructure F V n :=
  OrthonormalFrameLift.twist s L (realCliffordSpinMulSign n) (continuous_realCliffordSpinMulSign n)
    (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign n) hn hc

variable {L} (s : SpinStructure F V n)

/-- *Twisting preserves the orientation of the fibres*: the twist of {lean}`s` by {lean}`L` induces
on each fibre the orientation induced by {lean}`s`. -/
@[simp]
theorem fiberOrientation_twist (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    (s.twist L).fiberOrientation o x = s.fiberOrientation o x :=
  OrthonormalFrameLift.fiberOrientation_twist s _ _ _ _ _ det_spinToSpecialOrthogonal_pos o x

/-- *Twisting preserves the orientation*: the twist of {lean}`s` by {lean}`L` induces the
orientation of {lean}`V` induced by {lean}`s`. -/
@[simp]
theorem orientation_twist (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) :
    (s.twist L).orientation o = s.orientation o := by
  ext x
  rw [orientation_apply, orientation_apply, fiberOrientation_twist]

/-- *Twisting by the trivial double cover changes nothing*: the twist of a Spin structure {lean}`s`
by the trivial principal $`\mathbb{Z}/2`-bundle is equivalent to {lean}`s`, by
$`[(p, \varepsilon), a] \mapsto p \cdot \varepsilon a`
({name}`TauCeti.OrthonormalFrameLift.twistTrivialEquiv_toEquiv_mk`). -/
noncomputable abbrev twistTrivialEquiv : (s.twist (Bundle.Trivial X C₂)).Equiv s :=
  OrthonormalFrameLift.twistTrivialEquiv s (realCliffordSpinMulSign n)
    (continuous_realCliffordSpinMulSign n)
    (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign n) hn hc
    (realCliffordSpinMulSign_comp_inl n)

variable (L) in
/-- *Twisting a Spin structure fixes it only by a trivial double cover*: the twist of a Spin
structure {lean}`s` by a principal $`\mathbb{Z}/2`-bundle {lean}`L` is equivalent to {lean}`s`
exactly when {lean}`L` is trivial, that is, has a global trivialization. -/
theorem nonempty_twist_equiv_self_iff :
    Nonempty ((s.twist L).Equiv s) ↔ Nonempty (GlobalTrivialization C₂ L) := by
  refine OrthonormalFrameLift.nonempty_twist_equiv_self_iff s L (realCliffordSpinMulSign n)
    (continuous_realCliffordSpinMulSign n)
    (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign n) hn hc
    (realCliffordSpinMulSign_comp_inl n) (fun g hg ↦ ?_)
    (isClosedEmbedding_realCliffordSpinMulSign_comp_inr n).isEmbedding
  exact (range_realCliffordSpinMulSign_comp_inr_eq_ker n).ge hg

/-! ### Twisting twice -/

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V] in
/-- The point $`p \cdot \varepsilon` of {name}`P`, for $`((p, l), l')` in
$`(P \times_X L) \times_X L` and $`\varepsilon` the sign with $`l' = l \cdot \varepsilon`. It is the
untwisting map of {forward}`TauCeti.SpinStructure.twistTwistEquiv` on representatives. -/
private noncomputable def untwist (x : X)
    (z : ((s.fiberProd C₂ L).fiberProd C₂ L).P x) : s.P x :=
  op ((realCliffordSpinDoubleCoverZero n).inl (division C₂ z.fst.snd z.snd)) • z.fst.fst

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V] in
private theorem untwist_smul (x : X) (z : ((s.fiberProd C₂ L).fiberProd C₂ L).P x)
    (g : (realCliffordSpinGroupZero n × C₂) × C₂) :
    untwist s x (op g • z) =
      op ((realCliffordSpinMulSign n).comp ((realCliffordSpinMulSign n).prodMap
        (MonoidHom.id C₂)) g) • untwist s x z := by
  obtain ⟨⟨a, ε⟩, ε'⟩ := g
  -- In `ℤ/2` every element is its own inverse.
  have inv_mul_mul_eq : ∀ ε d ε' : C₂, ε⁻¹ * d * ε' = d * (ε * ε') := by decide
  have key (d : C₂) : a * (realCliffordSpinDoubleCoverZero n).inl (ε⁻¹ * d * ε') =
      (realCliffordSpinDoubleCoverZero n).inl d *
        realCliffordSpinMulSign n (realCliffordSpinMulSign n (a, ε), ε') := by
    -- Both sides are `a d ε ε'`, since the sign `d` commutes with `a`.
    rw [inv_mul_mul_eq]
    simp only [realCliffordSpinMulSign_apply, map_mul, ← mul_assoc,
      (realCliffordSpinDoubleCoverZero_inl_commute n d a).eq]
  simp only [untwist, OrthonormalFrameLift.fiberProd_fst_smul,
    OrthonormalFrameLift.fiberProd_snd_smul, unop_op, division_smul_left, division_smul_right,
    smul_smul, ← op_mul]
  exact congrArg (fun g ↦ op g • _) (key _)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V] in
private theorem continuous_untwist :
    Continuous fun z : TotalSpace ((realCliffordSpinGroupZero n × C₂) × C₂)
        ((s.fiberProd C₂ L).fiberProd C₂ L).P ↦
      (⟨z.proj, untwist s z.proj z.snd⟩ : TotalSpace (realCliffordSpinGroupZero n) s.P) := by
  refine Continuous.totalSpaceMk_smul (G := realCliffordSpinGroupZero n)
    (f := fun z : TotalSpace ((realCliffordSpinGroupZero n × C₂) × C₂)
      ((s.fiberProd C₂ L).fiberProd C₂ L).P ↦ z.proj)
    (p := fun z ↦ z.snd.fst.fst)
    (FiberProd.continuous_totalSpaceMk_fst.comp FiberProd.continuous_totalSpaceMk_fst) ?_
  exact (continuous_of_discreteTopology (f := ⇑(realCliffordSpinDoubleCoverZero n).inl)).comp
    (Continuous.division
      (FiberProd.continuous_totalSpaceMk_snd.comp FiberProd.continuous_totalSpaceMk_fst)
      FiberProd.continuous_totalSpaceMk_snd)

/-- *Twisting twice by the same double cover gives back the Spin structure*:
{lean}`((s.twist L).twist L).Equiv s`, by $`[([(p, l), a], l'), b] \mapsto p \cdot a \varepsilon b`,
where $`\varepsilon` is the sign with $`l' = l \cdot \varepsilon`
({forward}`TauCeti.SpinStructure.twistTwistEquiv_toEquiv_inl`). It holds because every sign squares
to one. -/
noncomputable def twistTwistEquiv : ((s.twist L).twist L).Equiv s :=
  s.twistTwistEquivOfEquivariant (realCliffordSpinMulSign n)
    (continuous_realCliffordSpinMulSign n)
    (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign n) hn hc s (untwist s)
    (untwist_smul s) (continuous_untwist s)
    (fun x _ ↦ s.toFrame_smul_of_map_eq_one (by simp) x _)

/-- The untwisting equivalence {lean}`((s.twist L).twist L).Equiv s` sends $`[([(p, l), 1], l'), 1]`
to $`p \cdot \varepsilon`, where $`\varepsilon` is the sign with $`l' = l \cdot \varepsilon`. -/
@[simp]
theorem twistTwistEquiv_toEquiv_inl (x : X) (p : s.P x) (l l' : L x) :
    (s.twistTwistEquiv (L := L)).toEquiv x
        (Extend.inl (realCliffordSpinMulSign n) (continuous_realCliffordSpinMulSign n)
          (P := ((s.twist L).fiberProd C₂ L).P)
          (FiberProd.mk (Extend.inl (realCliffordSpinMulSign n)
            (continuous_realCliffordSpinMulSign n) (P := (s.fiberProd C₂ L).P)
            (FiberProd.mk p l)) l')) =
      op ((realCliffordSpinDoubleCoverZero n).inl (division C₂ l l')) • p :=
  twistTwistEquivOfEquivariant_toEquiv_inl ..

end SpinStructure

end TauCeti
