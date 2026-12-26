/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Reflection
public import TauCeti.Topology.Algebra.CliffordAlgebra.RealForm
public import TauCeti.Topology.VectorBundle.Orientation.OrthonormalFrame
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientation reversal of $`\operatorname{Spin}^c` structures

A $`\operatorname{Spin}^c` structure $`s` on a real vector bundle $`E` with fibre inner products
({name}`TauCeti.SpinCStructure`) chooses an orientation of $`E`: the frames of its points are
positive for it. This file constructs, from an orthogonal transformation $`f` of $`\mathbb{R}^n`,
the $`\operatorname{Spin}^c` structure {forward}`TauCeti.SpinCStructure.precompIsometry` of $`s` and
$`f` whose frames are those of $`s` precomposed with $`f`; when $`f` reverses orientation, it is a
$`\operatorname{Spin}^c` structure for the opposite orientation of $`E`. Choosing for $`f` the
reflection {name}`TauCeti.realCliffordCoordReflection` applied to $`0` in the first coordinate
hyperplane defines the _orientation reversal_ {forward}`TauCeti.SpinCStructure.reverse` of $`s`.

The construction has two steps.

1. *Changing the model frame.* For a lift $`s` of the orthonormal frame bundle along a monoid
   homomorphism $`\rho` from $`G` to $`GL(\mathbb{R}^n)` ({name}`TauCeti.OrthonormalFrameLift`) and
   a linear isometry $`r` of $`\mathbb{R}^n`, the frames $`\varphi \circ r` of the points of $`s`
   form a lift along $`\rho'` whenever $`\rho g \circ r = r \circ \rho' g` for all $`g`
   ({name}`TauCeti.OrthonormalFrameLift.precomp`); its principal bundle is that of $`s`. For
   $`r = f` (read on {forward_lean}`EuclideanSpace ℝ (Fin n)` through
   {name}`TauCeti.realCliffordIsometryEquivEuclidean`) and $`\rho` the rotation homomorphism of
   $`\operatorname{Spin}^c(n)`, take $`\rho' = \rho \circ \sigma`, where
   $`\sigma : \operatorname{Spin}^c(n) \to \operatorname{Spin}^c(n)`,
   $`[g, z] \mapsto [f^{-1} g, z]`, is the automorphism induced by the quadratic isometry $`f^{-1}`
   ({name}`QuadraticMap.Isometry.spinCGroupMap`): its rotation is $`f^{-1} \pi(g) f`. This gives the
   lift {forward}`TauCeti.SpinCStructure.precompIsometryLift`.
2. *Extending along $`\sigma`.* The resulting lift along $`\rho \circ \sigma` is extended along
   $`\sigma` to a lift along $`\rho` ({name}`TauCeti.OrthonormalFrameLift.extendSpinC`), whose
   principal bundle is $`P \times_\sigma \operatorname{Spin}^c(n)`.

The frame of $`[p, 1]` in {forward}`TauCeti.SpinCStructure.precompIsometry` of $`s` and $`f` is the
frame of $`p` precomposed with $`f` ({forward}`TauCeti.SpinCStructure.toFrame_precompIsometry_inl`).
Consequently {forward}`TauCeti.SpinCStructure.precompIsometry` of $`s` and $`f` transports a model
orientation $`o` to the orientation that $`s` transports $`f(o)` to
({forward}`TauCeti.SpinCStructure.toOrientationCover_toFrame_precompIsometry_inl`), and when
$`\det f < 0` this is the orientation that $`s` transports $`-o` to
({forward}`TauCeti.SpinCStructure.toOrientationCover_toFrame_precompIsometry_inl_of_det_neg`,
{forward}`TauCeti.SpinCStructure.toOrientationCover_toFrame_reverse_inl`).

The extension of structure group is only available for principal bundles in the universe of the
structure group, so
{forward (full := TauCeti.SpinCStructure.precompIsometry)}`SpinCStructure.precompIsometry` and
{forward (full := TauCeti.SpinCStructure.reverse)}`SpinCStructure.reverse` are stated for bundles
with fibres in {lean}`Type`, as for {name}`TauCeti.OrthonormalFrameLift.extendSpinC`.

## Main definitions

* {forward}`TauCeti.SpinCStructure.precompIsometry`: the $`\operatorname{Spin}^c` structure whose
  frames are those of a $`\operatorname{Spin}^c` structure precomposed with an orthogonal
  transformation of $`\mathbb{R}^n`.
* {forward}`TauCeti.SpinCStructure.reverse`: the orientation reversal of a $`\operatorname{Spin}^c`
  structure.

## Main results

* {forward}`TauCeti.SpinCStructure.precompIsometryHom_refl`,
  {forward}`TauCeti.SpinCStructure.precompIsometryHom_comp`: the automorphism of
  $`\operatorname{Spin}^c(n)` induced by an isometry of $`\mathbb{R}^n` is functorial.
* {forward}`TauCeti.SpinCStructure.toFrame_precompIsometry_inl`: the frame of $`[p, 1]` in
  {forward}`TauCeti.SpinCStructure.precompIsometry` of $`s` and $`f` is the frame of $`p`
  precomposed with $`f`.
* {forward}`TauCeti.SpinCStructure.toOrientationCover_toFrame_reverse_inl`: the orientation reversal
  transports a model orientation $`o` to the orientation that the original structure transports
  $`-o` to.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

open Bundle MulOpposite CliffordAlgebra

namespace TauCeti

/-! ### Precomposing the frames of a $`\operatorname{Spin}^c` structure with an isometry -/

namespace SpinCStructure

open OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The automorphism $`[g, z] \mapsto [f^{-1} g, z]` of $`\operatorname{Spin}^c(n)` induced by an
isometry {lean}`f` of $`\mathbb{R}^n`, through which
{forward}`TauCeti.SpinCStructure.precompIsometry` is extended: its rotation is $`f^{-1} \pi(g) f`.
-/
noncomputable abbrev precompIsometryHom
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0)) :
    spinCGroup (realCliffordForm n 0) hQ →* spinCGroup (realCliffordForm n 0) hQ :=
  f.symm.toIsometry.spinCGroupMap hQ hQ

/-- The automorphism $`\sigma` of $`\operatorname{Spin}^c(n)` defining
{forward}`TauCeti.SpinCStructure.precompIsometry` of $`s` and $`f` is continuous. -/
theorem continuous_precompIsometryHom
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0)) :
    Continuous (precompIsometryHom f) :=
  f.symm.toIsometry.continuous_spinCGroupMap hQ hQ

/-- The rotation of $`[f^{-1} g, z]` is $`f^{-1} \pi(g) f`: applying $`\pi(g)` after {lean}`f` is
applying {lean}`f` after the rotation of $`[f^{-1} g, z]`. -/
theorem toSpecialOrthogonal_precompIsometryHom_apply
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (g : spinCGroup (realCliffordForm n 0) hQ) (v : Fin n → ℝ) :
    (spinCGroup.toSpecialOrthogonal _ hQ g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (f v) =
      f ((spinCGroup.toSpecialOrthogonal _ hQ (precompIsometryHom f g) :
        (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v) := by
  have h := f.symm.toIsometry.toSpecialOrthogonal_spinCGroupMap_apply hQ hQ g (f v)
  simp only [QuadraticMap.IsometryEquiv.toIsometry_apply,
    QuadraticMap.IsometryEquiv.symm_apply_apply] at h
  rw [h, QuadraticMap.IsometryEquiv.apply_symm_apply]

/-- *Frames precomposed with {lean}`f` are compatible with $`\sigma`*: on
{lean}`EuclideanSpace ℝ (Fin n)`, applying $`\pi(g)` after {lean}`f` is applying {lean}`f` after the
rotation of $`\sigma(g)`. This is the compatibility hypothesis of
{name}`TauCeti.OrthonormalFrameLift.precomp` for $`r = f` and $`\rho' = \pi \circ \sigma`. -/
theorem toSpecialOrthogonal_realCliffordIsometryEquivEuclidean_apply
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (g : spinCGroup (realCliffordForm n 0) hQ) (v : Fin n → ℝ) :
    (spinCGroup.toSpecialOrthogonal _ hQ g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
        (realCliffordIsometryEquivEuclidean f (WithLp.toLp 2 v)).ofLp =
      (realCliffordIsometryEquivEuclidean f (WithLp.toLp 2
        ((spinCGroup.toSpecialOrthogonal _ hQ (precompIsometryHom f g) :
          (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v))).ofLp := by
  simpa using toSpecialOrthogonal_precompIsometryHom_apply f g v

/-- The automorphism of $`\operatorname{Spin}^c(n)` induced by the identity of $`\mathbb{R}^n` is
the identity. -/
@[simp]
theorem precompIsometryHom_refl :
    precompIsometryHom (QuadraticMap.IsometryEquiv.refl (realCliffordForm n 0)) =
      MonoidHom.id _ :=
  QuadraticMap.Isometry.spinCGroupMap_id hQ

/-- The automorphism of $`\operatorname{Spin}^c(n)` induced by the identity of $`\mathbb{R}^n` fixes
every element. (Not {attr}`@[simp]`: {tactic}`simp` proves it from
{name}`TauCeti.SpinCStructure.precompIsometryHom_refl`.) -/
theorem precompIsometryHom_refl_apply (h : spinCGroup (realCliffordForm n 0) hQ) :
    precompIsometryHom (QuadraticMap.IsometryEquiv.refl (realCliffordForm n 0)) h = h :=
  DFunLike.congr_fun precompIsometryHom_refl h

/-- The automorphisms of $`\operatorname{Spin}^c(n)` induced by isometries {lean}`f` and {lean}`g`
of $`\mathbb{R}^n` compose to the one induced by $`f \circ g`:
$`\sigma_g \circ \sigma_f = \sigma_{f \circ g}`. (Not {attr}`@[simp]`: {name}`precompIsometryHom` is
reducible, so {name}`QuadraticMap.Isometry.spinCGroupMap_comp` already rewrites its left-hand side.)
-/
theorem precompIsometryHom_comp
    (f g : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0)) :
    (precompIsometryHom g).comp (precompIsometryHom f) = precompIsometryHom (g.trans f) :=
  QuadraticMap.Isometry.spinCGroupMap_comp _ hQ hQ _ hQ

/-- Pointwise form of {name}`TauCeti.SpinCStructure.precompIsometryHom_comp`:
$`\sigma_g(\sigma_f(h)) = \sigma_{f \circ g}(h)`. -/
@[simp]
theorem precompIsometryHom_comp_apply
    (f g : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (h : spinCGroup (realCliffordForm n 0) hQ) :
    precompIsometryHom g (precompIsometryHom f h) = precompIsometryHom (g.trans f) h :=
  DFunLike.congr_fun (precompIsometryHom_comp f g) h

/-- The lift along $`\rho \circ \sigma`, for the rotation homomorphism $`\rho` of
$`\operatorname{Spin}^c(n)` and $`\sigma` equal to
{lean}`TauCeti.SpinCStructure.precompIsometryHom f`, with the principal bundle of a
$`\operatorname{Spin}^c` structure {lean}`s` and its frames precomposed with {lean}`f`
({name}`TauCeti.OrthonormalFrameLift.precomp`); its extension along $`\sigma` is
{forward}`TauCeti.SpinCStructure.precompIsometry` of $`s` and $`f`. -/
noncomputable abbrev precompIsometryLift
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (s : SpinCStructure F V n) :
    OrthonormalFrameLift F V n (spinCGroup (realCliffordForm n 0) hQ)
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) _)).comp (precompIsometryHom f)) :=
  s.precomp (realCliffordIsometryEquivEuclidean f) _
    (toSpecialOrthogonal_realCliffordIsometryEquivEuclidean_apply f)

/-- The *precomposition of a $`\operatorname{Spin}^c` structure* {lean}`s` with an isometry
{lean}`f` of $`\mathbb{R}^n`: the $`\operatorname{Spin}^c` structure whose principal bundle is
$`P \times_\sigma \operatorname{Spin}^c(n)`, for the automorphism
$`\sigma : [g, z] \mapsto [f^{-1} g, z]` of $`\operatorname{Spin}^c(n)`
({name}`TauCeti.SpinCStructure.precompIsometryHom`), and in which the frame of $`[p, 1]` is the
frame of $`p` precomposed with {lean}`f`
({forward}`TauCeti.SpinCStructure.toFrame_precompIsometry_inl`). When {lean}`f` reverses
orientation, it is a $`\operatorname{Spin}^c` structure for the opposite orientation of the bundle.
Its body is exposed so that the fibre at $`x` of its principal bundle
({name}`TauCeti.OrthonormalFrameLift.P`) unfolds to
$`P \times_\sigma \operatorname{Spin}^c(n)` downstream. -/
@[expose]
noncomputable def precompIsometry
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (s : SpinCStructure F V n) : SpinCStructure F V n :=
  (s.precompIsometryLift f).extendSpinC (precompIsometryHom f) (continuous_precompIsometryHom f)
    rfl

/-- *The frame of $`[p, 1]`* in the precomposition of a $`\operatorname{Spin}^c` structure with
{lean}`f` is the frame of {lean}`p` precomposed with {lean}`f`. -/
@[simp]
theorem toFrame_precompIsometry_inl
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0)) (s : SpinCStructure F V n)
    (x : X) (p : s.P x) :
    (s.precompIsometry f).toFrame ⟨x, PrincipalBundle.Extend.inl (precompIsometryHom f)
        (continuous_precompIsometryHom f) p⟩ =
      ⟨(s.toFrame ⟨x, p⟩).proj, (realCliffordIsometryEquivEuclidean f).trans
        (s.toFrame ⟨x, p⟩).frame⟩ := by
  unfold precompIsometry
  exact (toFrame_extendSpinC_inl (s.precompIsometryLift f) _ _ _ x p).trans
    (toFrame_precomp _ _ _ _ _)

/-- The precomposition of a $`\operatorname{Spin}^c` structure with {lean}`f` transports a model
orientation {lean}`o` of {lean}`EuclideanSpace ℝ (Fin n)`, along the frame of $`[p, 1]`, to the
orientation that the frame of {lean}`p` transports $`f(o)` to. -/
theorem toOrientationCover_toFrame_precompIsometry_inl
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0)) (s : SpinCStructure F V n)
    {ι : Type*} (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) ι) (x : X) (p : s.P x) :
    OrthonormalFrameBundle.toOrientationCover o ((s.precompIsometry f).toFrame ⟨x,
        PrincipalBundle.Extend.inl (precompIsometryHom f)
          (continuous_precompIsometryHom f) p⟩) =
      OrthonormalFrameBundle.toOrientationCover
        (Orientation.map ι (realCliffordIsometryEquivEuclidean f).toLinearEquiv o)
        (s.toFrame ⟨x, p⟩) := by
  rw [toFrame_precompIsometry_inl, OrthonormalFrameBundle.toOrientationCover_eq_mk,
    OrthonormalFrameBundle.toOrientationCover_eq_mk, LinearIsometryEquiv.toLinearEquiv_trans,
    Orientation.map_trans]

/-- *Precomposition with an orientation-reversing isometry reverses orientation*: if $`\det f < 0`,
the precomposition of a $`\operatorname{Spin}^c` structure with {lean}`f` transports a model
orientation {lean}`o` of {lean}`EuclideanSpace ℝ (Fin n)`, along the frame of $`[p, 1]`, to the
orientation that the frame of {lean}`p` transports $`-o` to. -/
theorem toOrientationCover_toFrame_precompIsometry_inl_of_det_neg
    (f : (realCliffordForm n 0).IsometryEquiv (realCliffordForm n 0))
    (hf : LinearMap.det (f.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) < 0)
    (s : SpinCStructure F V n) {ι : Type*} [Fintype ι] (hι : Fintype.card ι = n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) ι) (x : X) (p : s.P x) :
    OrthonormalFrameBundle.toOrientationCover o ((s.precompIsometry f).toFrame ⟨x,
        PrincipalBundle.Extend.inl (precompIsometryHom f)
          (continuous_precompIsometryHom f) p⟩) =
      OrthonormalFrameBundle.toOrientationCover (-o) (s.toFrame ⟨x, p⟩) := by
  rw [toOrientationCover_toFrame_precompIsometry_inl, (Orientation.map_eq_neg_iff_det_neg o _
    (by simp [finrank_euclideanSpace, hι])).2 (by rwa [det_realCliffordIsometryEquivEuclidean])]

/-- The *orientation reversal* of a $`\operatorname{Spin}^c` structure: its precomposition with the
reflection of $`\mathbb{R}^n` in the first coordinate hyperplane. The frame of $`[p, 1]` is the
frame of $`p` with its first vector negated, and the structure is a $`\operatorname{Spin}^c`
structure for the opposite orientation of the bundle
({forward}`TauCeti.SpinCStructure.toOrientationCover_toFrame_reverse_inl`). -/
noncomputable abbrev reverse (s : SpinCStructure F V n) : SpinCStructure F V n :=
  s.precompIsometry (realCliffordCoordReflection 0)

/-- *The orientation reversal reverses orientation*: it transports a model orientation {lean}`o` of
{lean}`EuclideanSpace ℝ (Fin n)`, along the frame of $`[p, 1]`, to the orientation that the frame of
{lean}`p` transports $`-o` to. -/
theorem toOrientationCover_toFrame_reverse_inl (s : SpinCStructure F V n) {ι : Type*}
    [Fintype ι] (hι : Fintype.card ι = n) (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) ι) (x : X)
    (p : s.P x) :
    OrthonormalFrameBundle.toOrientationCover o (s.reverse.toFrame ⟨x,
        PrincipalBundle.Extend.inl (precompIsometryHom (realCliffordCoordReflection 0))
          (continuous_precompIsometryHom (realCliffordCoordReflection 0)) p⟩) =
      OrthonormalFrameBundle.toOrientationCover (-o) (s.toFrame ⟨x, p⟩) :=
  toOrientationCover_toFrame_precompIsometry_inl_of_det_neg _
    (by rw [det_realCliffordCoordReflection]; norm_num) s hι o x p

end SpinCStructure

end TauCeti
