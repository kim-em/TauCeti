/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.PathSpace.Seamed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Seamed paths along an ambient isotopy

Let $`\Phi` be an ambient isotopy of $`X` ({name}`TauCeti.AmbientIsotopy`), a continuous family of
homeomorphisms $`\Phi_t`, $`t \in [0, 1]`, starting at $`\Phi_0 = id`, and let
$`\varphi, \psi : X \to X` with $`\psi = \Phi_1 \circ \varphi`. Moving each point of a
$`\varphi`-seamed path $`\gamma` by the isotopy at its own time,

$`\gamma \mapsto (t \mapsto \Phi_t(\gamma(t)))`,

gives a $`\psi`-seamed path: it starts at $`\Phi_0 (\gamma 0) = \gamma 0` and ends at
$`\Phi_1 (\gamma 1) = \Phi_1 (\varphi (\gamma 0)) = \psi (\gamma 0)`. Undoing the isotopy pointwise
is the inverse, so this is a homeomorphism between the spaces of $`\varphi`-seamed and of
$`\psi`-seamed paths ({forward}`TauCeti.SeamedPath.isotopyHomeomorph`).

This is how the configuration space of the Floer theory of a symplectomorphism is transported along
a Hamiltonian deformation of the symplectomorphism. For $`\varphi = id` the $`\varphi`-seamed paths
are the free loops ({name}`TauCeti.SeamedPath.idHomeomorph`), and the homeomorphism identifies free
loops $`v` with $`\Phi_1`-seamed paths $`t \mapsto \Phi_t(v(t))`. For the flow
$`\Phi_t = \varphi_H^t` of a Hamiltonian $`H` this is the dictionary
$`w(s, t) = \varphi_H^t (v(s, t))` between Hamiltonian Floer cylinders and the cylinders of the
fixed-point Floer theory of $`\varphi_H^1`; the constant loop at a point $`x` goes to the trajectory
$`t \mapsto \varphi_H^t x`.

## Main definitions

* {forward}`TauCeti.SeamedPath.isotopyHomeomorph` Φ h: the homeomorphism
  $`\gamma \mapsto (t \mapsto \Phi_t(\gamma(t)))` from the $`\varphi`-seamed paths to the
  $`\psi`-seamed paths, for $`h : \forall x,\ \Phi_1(\varphi(x)) = \psi(x)`.

## Main results

* {forward}`TauCeti.SeamedPath.isotopyHomeomorph_apply`,
  {forward}`TauCeti.SeamedPath.isotopyHomeomorph_symm_apply`: the homeomorphism and its inverse move
  each point by the isotopy, respectively its inverse, at its own time.
* {forward}`TauCeti.SeamedPath.isotopyHomeomorph_refl`: the constant isotopy gives the identity.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti.SeamedPath

variable {X : Type*} [TopologicalSpace X] (Φ : AmbientIsotopy X) {φ ψ : X → X}

/-- The seam relation of the path $`t \mapsto \Phi_t(\gamma(t))` for a {lean}`φ`-seamed path
{lean}`γ`, when $`\Phi_1 \circ \varphi = \psi`. -/
private theorem apply_isotopy_seam (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath φ) :
    Φ.toContinuousMap (1, γ.val 1) = ψ (Φ.toContinuousMap (0, γ.val 0)) := by
  rw [Φ.map_zero_left, apply_one, ← h, AmbientIsotopy.final_apply]

/-- The map $`\gamma \mapsto (t \mapsto \Phi_t(\gamma(t)))` from {lean}`φ`-seamed paths to
{lean}`ψ`-seamed paths, when $`\Phi_1 \circ \varphi = \psi`. -/
private def isotopyMap (h : ∀ x, Φ.final (φ x) = ψ x) : C(SeamedPath φ, SeamedPath ψ) :=
  continuousFamily (fun p : SeamedPath φ × I ↦ Φ.toContinuousMap (p.2, p.1.val p.2))
    (Φ.toContinuousMap.continuous.comp (continuous_snd.prodMk
      (continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))))
    (apply_isotopy_seam Φ h)

private theorem isotopyMap_apply (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath φ) (t : I) :
    (isotopyMap Φ h γ).val t = Φ.toContinuousMap (t, γ.val t) :=
  continuousFamily_apply _ _ _ γ t

/-- *Seamed paths along an ambient isotopy.* For an ambient isotopy {lean}`Φ` of {lean}`X` and maps
$`\varphi, \psi : X \to X` with $`\Phi_1 \circ \varphi = \psi`, moving each point of a
{lean}`φ`-seamed path by the isotopy at its own time,
$`\gamma \mapsto (t \mapsto \Phi_t(\gamma(t)))`, is a homeomorphism onto the {lean}`ψ`-seamed paths.
Its inverse moves each point by the inverse isotopy,
$`\gamma \mapsto (t \mapsto \Phi_t^{-1}(\gamma(t)))`. -/
def isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x) : SeamedPath φ ≃ₜ SeamedPath ψ where
  toFun := isotopyMap Φ h
  invFun := isotopyMap Φ.symm (Φ.symm_final_of_final h)
  left_inv γ := ext fun t ↦ by rw [isotopyMap_apply, isotopyMap_apply,
    AmbientIsotopy.symm_apply_apply_slice]
  right_inv γ := ext fun t ↦ by rw [isotopyMap_apply, isotopyMap_apply,
    AmbientIsotopy.apply_symm_apply_slice]
  continuous_toFun := (isotopyMap Φ h).continuous
  continuous_invFun := (isotopyMap Φ.symm (Φ.symm_final_of_final h)).continuous

/-- The seamed path {lean}`isotopyHomeomorph Φ h γ` passes at time {lean}`t` through
$`\Phi_t(\gamma(t))`. -/
@[simp]
theorem isotopyHomeomorph_apply (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath φ) (t : I) :
    (isotopyHomeomorph Φ h γ).val t = Φ.toContinuousMap (t, γ.val t) :=
  isotopyMap_apply Φ h γ t

/-- The inverse of {lean}`isotopyHomeomorph Φ h` moves the point at time {lean}`t` by the inverse
isotopy, $`\Phi_t^{-1}`. -/
@[simp]
theorem isotopyHomeomorph_symm_apply (h : ∀ x, Φ.final (φ x) = ψ x) (γ : SeamedPath ψ) (t : I) :
    ((isotopyHomeomorph Φ h).symm γ).val t = Φ.symm.toContinuousMap (t, γ.val t) :=
  isotopyMap_apply Φ.symm _ γ t

/-- The constant isotopy moves no seamed path. -/
@[simp]
theorem isotopyHomeomorph_refl :
    isotopyHomeomorph (AmbientIsotopy.refl X) (fun x ↦ AmbientIsotopy.final_refl (φ x)) =
      Homeomorph.refl (SeamedPath φ) :=
  Homeomorph.ext fun _ ↦ ext fun _ ↦ by simp

end TauCeti.SeamedPath
