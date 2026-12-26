/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist.Free
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist.Tensor
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a $`\mathrm{Spin}^c` structure by a principal $`U(1)`-bundle

Let $`s` be a $`\mathrm{Spin}^c` structure of rank $`n \ge 1` on a real vector bundle $`V` with
fibre inner products, with principal $`\mathrm{Spin}^c(n)`-bundle $`P`, and let $`L` be a principal
$`U(1)`-bundle over the same base. The *twist* {forward}`TauCeti.SpinCStructure.twist` of $`s` by
$`L` ({forward}`TauCeti.SpinCStructure.twist`) is the $`\mathrm{Spin}^c` structure with principal
bundle

$`P \otimes L = (P \times_X L) \times_\mu \mathrm{Spin}^c(n)`,

the twist of lifts of the orthonormal frame bundle ({name}`TauCeti.OrthonormalFrameLift.twist`)
along the multiplication by the central circle
$`\mu : \mathrm{Spin}^c(n) \times U(1) \to \mathrm{Spin}^c(n)`, $`([s, z], w) \mapsto [s, z w]`
({name}`CliffordAlgebra.spinCGroup.mulCircle`): the extension of structure group of the fibre
product $`P \times_X L` along $`\mu`. Since the central circle acts trivially on frames, the frame
of $`[(p, l), a]` is the frame of $`p` composed with the rotation of $`a`
({name}`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`). Equivalently, $`P \otimes L` is the
quotient of $`P \times_X L` by the circle acting by
$`(p, l) \cdot w = (p \cdot [1, w], l \cdot w^{-1})`.

The general twist provides the rest of the API: twisting is functorial in $`s` and in $`L`
({name}`TauCeti.OrthonormalFrameLift.twistEquiv`), so the equivalence class of
$`\operatorname{twist}(s, L)` depends only on the equivalence class of $`s` and the isomorphism
class of $`L`, and it commutes with pullback
({name}`TauCeti.OrthonormalFrameLift.twistPullbackEquiv`). Twisting by the trivial bundle changes
nothing ({forward}`TauCeti.SpinCStructure.twistTrivialEquiv`):
$`[(p, w), a] \mapsto p \cdot [1, w] a`. Twisting by $`L` and then by $`L'` is twisting by the
tensor product $`L \otimes L'` ({name}`TauCeti.PrincipalBundle.Tensor`)
({forward}`TauCeti.SpinCStructure.twistTwistTensorEquiv`).

This is the action of the isomorphism classes of complex line bundles on the equivalence classes of
$`\mathrm{Spin}^c` structures. The stabilizer of every class is the class of the trivial bundle: the
twist {forward}`TauCeti.SpinCStructure.twist` of $`s` by $`L` is equivalent to $`s` exactly when
$`L` has a global trivialization ({forward}`TauCeti.SpinCStructure.nonempty_twist_equiv_self_iff`),
because the kernel of the rotation homomorphism $`\mathrm{Spin}^c(n) \to \mathrm{SO}(n)` is exactly
the central circle. Twisting preserves the orientation induced by $`s`
({forward}`TauCeti.SpinCStructure.fiberOrientation_twist`), and, when the fibre norms are
continuous, on the classes of $`\mathrm{Spin}^c` structures inducing a fixed orientation the action
is moreover transitive
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive")}`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`,
in {module -checked}`TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive`). The
identification of the isomorphism classes of complex line bundles with Čech $`H^2(X; \mathbb{Z})`
for paracompact Hausdorff bases, and with singular $`H^2(X; \mathbb{Z})` for CW complexes, is not
proved here. Writing $`E` for the Hermitian line associated to $`L`, the determinant line of
$`\operatorname{twist}(s, L)` is that of $`s` tensored with $`E \otimes E`, and each half-spinor
bundle is that of $`s` tensored with $`E`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor")}`TauCeti.SpinCStructure.determinantLineTwistEquiv`,
{name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor")}`TauCeti.SpinCStructure.halfSpinorBundleTwistEquiv`,
in {module -checked}`TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor`).

## Main definitions

* {forward}`TauCeti.SpinCStructure.twist`: the twist of a $`\mathrm{Spin}^c` structure by a
  principal $`U(1)`-bundle.
* {forward}`TauCeti.SpinCStructure.twistTrivialEquiv`: the twist by the trivial bundle is equivalent
  to the $`\mathrm{Spin}^c` structure.
* {forward}`TauCeti.SpinCStructure.twistTwistTensorEquiv`:
  $`\operatorname{twist}(\operatorname{twist}(s, L), L') \simeq \operatorname{twist}(s, L \otimes L')`.

## Main results

* {forward}`TauCeti.SpinCStructure.nonempty_twist_equiv_self_iff`:
  $`\operatorname{twist}(s, L) \simeq s` exactly when $`L` is trivial.
* {forward}`TauCeti.SpinCStructure.fiberOrientation_twist`: twisting preserves the induced
  orientation.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* D. A. Salamon, _Spin Geometry and Seiberg–Witten Invariants_, 1999, §5.2.
-/

public section

open Bundle MulOpposite CliffordAlgebra TauCeti.PrincipalBundle

namespace TauCeti

namespace SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {V : X → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V] {n : ℕ} [NeZero n]
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The *twist of a $`\mathrm{Spin}^c` structure by a principal $`U(1)`-bundle* {lean}`L`: the
$`\mathrm{Spin}^c` structure with principal bundle $`(P \times_X L) \times_\mu \mathrm{Spin}^c(n)`,
the twist of lifts ({name}`TauCeti.OrthonormalFrameLift.twist`) along multiplication by the central
circle $`\mu : ([s, z], w) \mapsto [s, z w]`. The frame of $`[(p, l), a]` is the frame of $`p`
composed with the rotation of $`a` ({name}`TauCeti.OrthonormalFrameLift.toFrame_twist_mk`). It is
reducible, so that the general API of {name}`TauCeti.OrthonormalFrameLift.twist` applies to it. -/
noncomputable abbrev twist (s : SpinCStructure F V n) : SpinCStructure F V n :=
  OrthonormalFrameLift.twist s L (spinCGroup.mulCircle _ hQ) (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply

variable {L} (s : SpinCStructure F V n)

/-- *Twisting preserves the induced orientation*: the twist of a $`\mathrm{Spin}^c` structure by a
principal $`U(1)`-bundle induces the same orientation of every fibre. -/
@[simp]
theorem fiberOrientation_twist (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    (s.twist L).fiberOrientation o x = s.fiberOrientation o x :=
  OrthonormalFrameLift.fiberOrientation_twist s _ _ _ _ _ det_toSpecialOrthogonal_pos o x

/-- *Twisting by the trivial bundle changes nothing*: the twist of a $`\mathrm{Spin}^c` structure
{lean}`s` by the trivial principal $`U(1)`-bundle is equivalent to {lean}`s`, by
$`[(p, w), a] \mapsto p \cdot [1, w] a`
({name}`TauCeti.OrthonormalFrameLift.twistTrivialEquiv_toEquiv_mk`). -/
noncomputable abbrev twistTrivialEquiv : (s.twist (Bundle.Trivial X Circle)).Equiv s :=
  OrthonormalFrameLift.twistTrivialEquiv s (spinCGroup.mulCircle _ hQ)
    (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    (spinCGroup.mulCircle_comp_inl _ _)

variable (L) in
/-- *Twisting a $`\mathrm{Spin}^c` structure fixes it only by a trivial line*: the twist of a
$`\mathrm{Spin}^c` structure {lean}`s` by a principal $`U(1)`-bundle {lean}`L` is equivalent to
{lean}`s` exactly when {lean}`L` is trivial, that is, has a global trivialization. This holds
because the kernel of the rotation homomorphism $`\mathrm{Spin}^c(n) \to \mathrm{SO}(n)` is exactly
the central circle ({name}`CliffordAlgebra.spinCGroup.mem_ker_toSpecialOrthogonal_iff`); it is the
case $`\mu` = {name}`CliffordAlgebra.spinCGroup.mulCircle` of
{name}`TauCeti.OrthonormalFrameLift.nonempty_twist_equiv_self_iff`. So twisting by a nontrivial line
changes the $`\mathrm{Spin}^c` structure, also when the line has a torsion first Chern class. -/
theorem nonempty_twist_equiv_self_iff :
    Nonempty ((s.twist L).Equiv s) ↔ Nonempty (GlobalTrivialization Circle L) := by
  have hι : (fun w : Circle ↦ spinCGroup.mulCircle _ hQ (1, w)) = spinCGroup.ofCircle _ hQ :=
    funext fun w ↦ by rw [spinCGroup.mulCircle_apply, one_mul]
  refine OrthonormalFrameLift.nonempty_twist_equiv_self_iff s L (spinCGroup.mulCircle _ hQ)
    (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    (spinCGroup.mulCircle_comp_inl _ _) (fun g hg ↦ ?_) ?_
  · obtain ⟨w, rfl⟩ := (spinCGroup.mem_ker_toSpecialOrthogonal_iff _ hQ
      (nondegenerate_realCliffordForm n 0) g).1 (OneMemClass.coe_eq_one.1 hg)
    exact ⟨w, congrFun hι w⟩
  · rw [hι]
    exact ((spinCGroup.continuous_ofCircle _ hQ).isClosedEmbedding
      (spinCGroup.ofCircle_injective _ hQ)).isEmbedding

variable (L) in
/-- *Twisting twice is twisting by the tensor product*: for principal $`U(1)`-bundles {lean}`L` and
{lean}`L'`,
$`\operatorname{twist}(\operatorname{twist}(s, L), L') \simeq \operatorname{twist}(s, L \otimes L')`,
by $`[([(p, l), 1], l'), 1] \mapsto [(p, [(l, l'), 1]), 1]`
({name}`TauCeti.OrthonormalFrameLift.twistTwistTensorEquiv_toEquiv_inl`). -/
noncomputable abbrev twistTwistTensorEquiv (L' : X → Type)
    [TopologicalSpace (TotalSpace Circle L')] [∀ x, TopologicalSpace (L' x)]
    [FiberBundle Circle L'] [∀ x, MulAction Circleᵐᵒᵖ (L' x)] [PrincipalBundle Circle L'] :
    ((s.twist L).twist L').Equiv (s.twist (Tensor Circle L L')) :=
  OrthonormalFrameLift.twistTwistTensorEquiv s L L' (spinCGroup.mulCircle _ hQ)
    (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    -- the central circle acts: `(a [1, z]) [1, w] = a [1, z w]`
    (fun a z w ↦ by simp only [spinCGroup.mulCircle_apply, map_mul, mul_assoc])

end SpinCStructure

end TauCeti
