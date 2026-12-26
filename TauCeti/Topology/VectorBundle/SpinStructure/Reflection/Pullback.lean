/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.SpinStructure.Reflection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientation reversal of $`\mathrm{Spin}^c` structures commutes with pullback

For a $`\mathrm{Spin}^c` structure $`s` on a real vector bundle $`V \to X` with fibre inner
products, a continuous map $`g : Y \to X` and an orthogonal transformation $`f` of $`\mathbb{R}^n`,
precomposing with $`f` commutes with pulling back along $`g`:
$`\operatorname{precompIsometry}(g^* s, f) \simeq g^* \operatorname{precompIsometry}(s, f)`
({forward}`TauCeti.SpinCStructure.precompIsometryPullbackEquiv`). Both principal bundles are, over
$`y \in Y`, the extension $`P_{g(y)} \times_\sigma \mathrm{Spin}^c(n)`; the equivalence is the
identity $`[p, h] \mapsto [p, h]`, obtained from the universal property of the extension
({name}`TauCeti.OrthonormalFrameLift.extendSpinCEquivOfEquivariant`) applied to $`p \mapsto [p, 1]`,
which preserves frames ({forward}`TauCeti.SpinCStructure.toFrame_pullback_precompIsometry_inl`). In
particular orientation reversal commutes with pullback
({forward}`TauCeti.SpinCStructure.reversePullbackEquiv`).

## Main definitions

* {forward}`TauCeti.SpinCStructure.precompIsometryPullbackEquiv`:
  $`\operatorname{precompIsometry}(g^* s, f) \simeq g^* \operatorname{precompIsometry}(s, f)`.
* {forward}`TauCeti.SpinCStructure.reversePullbackEquiv`:
  $`\operatorname{reverse}(g^* s) \simeq g^* \operatorname{reverse}(s)`.

## Main results

* {forward}`TauCeti.SpinCStructure.toFrame_pullback_precompIsometry_inl`: the frame of $`[p, 1]` in
  $`g^* \operatorname{precompIsometry}(s, f)` is the frame of $`p` in $`g^* s` precomposed with
  $`f`.
* {forward}`TauCeti.SpinCStructure.precompIsometryPullbackEquiv_toEquiv_mk`,
  {forward}`TauCeti.SpinCStructure.reversePullbackEquiv_toEquiv_mk`: the equivalences send $`[p, h]`
  to $`[p, h]`, and in particular $`[p, 1]` to $`[p, 1]`; see
  {forward}`TauCeti.SpinCStructure.precompIsometryPullbackEquiv_toEquiv_inl` and
  {forward}`TauCeti.SpinCStructure.reversePullbackEquiv_toEquiv_inl`.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle MulOpposite CliffordAlgebra TauCeti.PrincipalBundle

namespace TauCeti

namespace SpinCStructure

open OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ} [NeZero n]
  {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- *The frame of $`[p, 1]`* in the pullback of the precomposition of a $`\mathrm{Spin}^c` structure
{lean}`s` with {lean}`f` is the frame of {lean}`p` in the pullback of {lean}`s`, precomposed with
{lean}`f`.
-/
theorem toFrame_pullback_precompIsometry_inl (g : K)
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (s : SpinCStructure F V n) (y : Y) (p : s.P (g y)) :
    ((s.precompIsometry f).pullback g).toFrame
        ⟨y, Extend.inl (precompIsometryHom f) (continuous_precompIsometryHom f) p⟩ =
      (precompIsometryLift f (s.pullback g)).toFrame ⟨y, p⟩ := by
  obtain ⟨φ, hφ⟩ := s.exists_toFrame_eq_mk ⟨g y, p⟩
  have hs : (s.pullback g).toFrame ⟨y, p⟩ = ⟨y, φ⟩ := s.toFrame_pullback_mk g y p hφ
  have ht : (s.precompIsometry f).toFrame ⟨g y, Extend.inl (precompIsometryHom f)
      (continuous_precompIsometryHom f) p⟩ =
        ⟨g y, (realCliffordIsometryEquivEuclidean f).trans φ⟩ :=
    (toFrame_precompIsometry_inl f s (g y) p).trans (by rw [hφ])
  rw [(s.precompIsometry f).toFrame_pullback_mk g y _ ht]
  -- `rw [hs]` does not see `hs` in the frame given by `toFrame_precomp`, whose fibre
  -- instances are unfolded differently, so `hs` is transported along the precomposition.
  exact ((toFrame_precomp _ _ _ _ _).trans (congrArg
    (fun q : OrthonormalFrameBundle ℝ F ((g : Y → X) *ᵖ V) (EuclideanSpace ℝ (Fin n)) ↦
      (⟨q.proj, (realCliffordIsometryEquivEuclidean f).trans q.frame⟩ :
        OrthonormalFrameBundle ℝ F ((g : Y → X) *ᵖ V) (EuclideanSpace ℝ (Fin n)))) hs)).symm

/-- *Precomposition commutes with pullback*: for a continuous map $`g : Y \to X`,
$`\operatorname{precompIsometry}(g^* s, f) \simeq g^* \operatorname{precompIsometry}(s, f)`. Over
$`y`, both principal bundles are $`P_{g(y)} \times_\sigma \mathrm{Spin}^c(n)`, and the equivalence
is $`[p, h] \mapsto [p, h]`. -/
def precompIsometryPullbackEquiv (g : K)
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (s : SpinCStructure F V n) :
    (SpinCStructure.precompIsometry f (s.pullback g)).Equiv ((s.precompIsometry f).pullback g) :=
  (precompIsometryLift f (s.pullback g)).extendSpinCEquivOfEquivariant (precompIsometryHom f)
    (continuous_precompIsometryHom f) rfl ((s.precompIsometry f).pullback g)
    (fun _ (p : s.P _) ↦ Extend.inl (precompIsometryHom f) (continuous_precompIsometryHom f) p)
    (fun _ (p : s.P _) h ↦ Extend.inl_smul _ _ p h)
    (Pullback.continuous_fiberwise
      (Extend.continuous_inl s.P (precompIsometryHom f) (continuous_precompIsometryHom f))
      (g : Y → X))
    (toFrame_pullback_precompIsometry_inl g f s)

/-- The equivalence
$`\operatorname{precompIsometry}(g^* s, f) \simeq g^* \operatorname{precompIsometry}(s, f)` sends
$`[p, h]` to $`[p, h]`. -/
theorem precompIsometryPullbackEquiv_toEquiv_mk (g : K)
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (s : SpinCStructure F V n) (y : Y) (p : s.P (g y))
    (h : spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) :
    (precompIsometryPullbackEquiv g f s).toEquiv y
        (Extend.mk (P := (g : Y → X) *ᵖ s.P) (precompIsometryHom f)
          (continuous_precompIsometryHom f) p h) =
      Extend.mk (P := s.P) (precompIsometryHom f) (continuous_precompIsometryHom f) p h := by
  unfold precompIsometryPullbackEquiv
  exact (extendSpinCEquivOfEquivariant_toEquiv_mk ..).trans (Extend.smul_inl _ _ p h)

/-- The equivalence
$`\operatorname{precompIsometry}(g^* s, f) \simeq g^* \operatorname{precompIsometry}(s, f)` sends
$`[p, 1]` to $`[p, 1]`. -/
theorem precompIsometryPullbackEquiv_toEquiv_inl (g : K)
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (s : SpinCStructure F V n) (y : Y) (p : s.P (g y)) :
    (precompIsometryPullbackEquiv g f s).toEquiv y
        (Extend.inl (P := (g : Y → X) *ᵖ s.P) (precompIsometryHom f)
          (continuous_precompIsometryHom f) p) =
      Extend.inl (P := s.P) (precompIsometryHom f) (continuous_precompIsometryHom f) p := by
  unfold precompIsometryPullbackEquiv
  apply extendSpinCEquivOfEquivariant_toEquiv_inl

/-- *Orientation reversal commutes with pullback*: for a continuous map $`g : Y \to X`,
$`\operatorname{reverse}(g^* s) \simeq g^* \operatorname{reverse}(s)`. -/
def reversePullbackEquiv (g : K) (s : SpinCStructure F V n) :
    (SpinCStructure.reverse (s.pullback g)).Equiv (s.reverse.pullback g) :=
  precompIsometryPullbackEquiv g _ s

/-- The equivalence $`\operatorname{reverse}(g^* s) \simeq g^* \operatorname{reverse}(s)` sends
$`[p, h]` to $`[p, h]`. -/
theorem reversePullbackEquiv_toEquiv_mk (g : K) (s : SpinCStructure F V n) (y : Y)
    (p : s.P (g y)) (h : spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) :
    (reversePullbackEquiv g s).toEquiv y
        (Extend.mk (P := (g : Y → X) *ᵖ s.P) (precompIsometryHom (realCliffordCoordReflection 0))
          (continuous_precompIsometryHom _) p h) =
      Extend.mk (P := s.P) (precompIsometryHom (realCliffordCoordReflection 0))
        (continuous_precompIsometryHom _) p h :=
  precompIsometryPullbackEquiv_toEquiv_mk g _ s y p h

/-- The equivalence $`\operatorname{reverse}(g^* s) \simeq g^* \operatorname{reverse}(s)` sends
$`[p, 1]` to $`[p, 1]`. -/
theorem reversePullbackEquiv_toEquiv_inl (g : K) (s : SpinCStructure F V n) (y : Y)
    (p : s.P (g y)) :
    (reversePullbackEquiv g s).toEquiv y
        (Extend.inl (P := (g : Y → X) *ᵖ s.P) (precompIsometryHom (realCliffordCoordReflection 0))
          (continuous_precompIsometryHom _) p) =
      Extend.inl (P := s.P) (precompIsometryHom (realCliffordCoordReflection 0))
        (continuous_precompIsometryHom _) p :=
  precompIsometryPullbackEquiv_toEquiv_inl g _ s y p

end SpinCStructure

end TauCeti
