/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
import Mathlib.Algebra.Module.Submodule.Map
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Semiconj
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugacy of hyperbolic sets

A $`C^1` diffeomorphism $`h` conjugating two $`C^1` diffeomorphisms carries hyperbolic splittings
and compact hyperbolic sets of one to those of the other.

## Main definitions

* {forward}`TauCeti.HyperbolicSplitting.map`: the image of a hyperbolic splitting of $`f` over
  $`\Lambda` under a conjugacy $`h` from $`f` to $`g`, a hyperbolic splitting of $`g` over
  $`h '' \Lambda`. Its stable and unstable subspaces are the images under $`Dh`
  ({forward}`TauCeti.HyperbolicSplitting.stable_map`,
  {forward}`TauCeti.HyperbolicSplitting.unstable_map`), equivalently the preimages under
  $`D(h^{-1})` at an arbitrary point of $`h '' \Lambda`
  ({forward}`TauCeti.HyperbolicSplitting.stable_map_eq_comap`,
  {forward}`TauCeti.HyperbolicSplitting.unstable_map_eq_comap`), its rate is unchanged, and its
  constant is scaled by bounds for $`\|Dh\|` on $`\Lambda` and $`\|D(h^{-1})\|` on $`h '' \Lambda`.

## Main results

* {forward}`TauCeti.IsHyperbolicSet.image_of_semiconj`: the image of a hyperbolic set under a
  conjugacy is a hyperbolic set of the conjugate map.
-/

public section

open Bundle ContinuousLinearMap Filter Function Set
open scoped Manifold Topology

namespace TauCeti

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]
  {h : M ≃ₘ^1⟮I, J⟯ N} {Λ : Set M}

open scoped Classical in
/-- A conjugacy sends a tangent subspace family on a set to its derivative image over the image set:
the pushforward {name}`Diffeomorph.pushTangentSubspace` of the family extended by $`\bot` off
{lean}`Λ`.
-/
private noncomputable def pushSubspace
    (h : M ≃ₘ^1⟮I, J⟯ N) (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (y : h '' Λ) : Submodule ℝ (TangentSpace J (y : N)) :=
  h.pushTangentSubspace (fun x ↦ if hx : x ∈ Λ then V ⟨x, hx⟩ else ⊥) y

private theorem pushSubspace_apply_image
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))) {x : M} (hx : x ∈ Λ) :
    pushSubspace h V ⟨h x, mem_image_of_mem h hx⟩ =
      (V ⟨x, hx⟩).map (mfderiv I J h x).toLinearMap :=
  (h.pushTangentSubspace_apply_image _ x).trans (by simp only [hx, ↓reduceDIte])

/-- At an arbitrary point {lean}`y` of the image set, the pushed subspace is the preimage of the
subspace at $`h^{-1} y` under $`D(h^{-1})_y`. -/
private theorem pushSubspace_eq_comap
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))) (y : h '' Λ) :
    pushSubspace h V y =
      (V ⟨h.symm y, mem_image_equiv.mp y.property⟩).comap (mfderiv J I h.symm y).toLinearMap :=
  (h.pushTangentSubspace_eq_comap one_ne_zero _ y).trans
    (by split_ifs with hy
        · rfl
        · exact absurd (mem_image_equiv.mp y.property) hy)

/-- Invariance of a subspace family transfers to its image under the conjugating derivative. -/
private theorem map_pushSubspace {f : M → M} {g : N → N}
    (hc : Semiconj h f g) (hf : MapsTo f Λ Λ) (hg : MapsTo g (h '' Λ) (h '' Λ))
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hV : ∀ x : Λ, (V x).map (mfderiv I I f x).toLinearMap = V ⟨f x, hf x.property⟩)
    (y : h '' Λ) :
    (pushSubspace h V y).map (mfderiv J J g y).toLinearMap =
      pushSubspace h V ⟨g y, hg y.property⟩ := by
  obtain ⟨_, x, hx, rfl⟩ := y
  have hy : (⟨g (h x), hg (mem_image_of_mem h hx)⟩ : h '' Λ) =
      ⟨h (f x), mem_image_of_mem h (hf hx)⟩ := Subtype.ext (hc x).symm
  rw [hy, pushSubspace_apply_image V hx, pushSubspace_apply_image V (hf hx)]
  -- As in `Diffeomorph.map_mfderiv_map_mfderiv_of_semiconj`, the fibres at `g (h x)` and
  -- `h (f x)` are both `F`.
  exact (h.map_mfderiv_map_mfderiv_of_semiconj one_ne_zero hc x (V ⟨x, hx⟩)).trans
    (congrArg (fun W ↦ W.map (mfderiv I J h (f x)).toLinearMap) (hV ⟨x, hx⟩))

section Norm

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]

/-- A derivative estimate on a subspace family transfers to its image under the conjugating
derivative, scaled by bounds for both conjugacy derivatives. -/
private theorem norm_mfderiv_le_of_mem_pushSubspace {a : M → M} {b : N → N}
    (hab : Semiconj h a b) (ha : MapsTo a Λ Λ) {A B c : ℝ}
    (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B)
    (V : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (hV : ∀ x : Λ, ∀ v ∈ V x, ‖mfderiv I I a x v‖ ≤ c * ‖v‖)
    (y : h '' Λ) (v : TangentSpace J (y : N)) (hv : v ∈ pushSubspace h V y) :
    ‖mfderiv J J b y v‖ ≤ A * c * B * ‖v‖ := by
  obtain ⟨_, x, hx, rfl⟩ := y
  rw [pushSubspace_apply_image V hx] at hv
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
  exact h.norm_mfderiv_apply_le_of_semiconj one_ne_zero hab (hAB (a x) (ha hx))
    (hBA (h x) (mem_image_of_mem h hx)) (hV ⟨x, hx⟩ w hw)

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {g : N ≃ₘ^1⟮J, J⟯ N} {A B : ℝ}

/-- The image of a hyperbolic splitting of {lean}`f` over {lean}`Λ` under a $`C^1` diffeomorphism
{lean}`h` conjugating {lean}`f` to {lean}`g`, a hyperbolic splitting of {lean}`g` over
$`h '' \Lambda`. Its subspaces are the images under $`Dh`, the rate is unchanged, and the constant
{name}`C` becomes $`A \cdot C \cdot B` for bounds {lean}`A` and {lean}`B` on $`\|Dh\|` over
{lean}`Λ` and on $`\|D(h^{-1})\|` over $`h '' \Lambda`. -/
noncomputable def map (S : HyperbolicSplitting I f Λ) (h : M ≃ₘ^1⟮I, J⟯ N) (hc : Semiconj h f g)
    (himage : ⇑f '' Λ = Λ) (hA : 0 < A) (hB : 0 < B)
    (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B) :
    HyperbolicSplitting J g (h '' Λ) where
  C := A * S.C * B
  rate := S.rate
  stable := pushSubspace h S.stable
  unstable := pushSubspace h S.unstable
  mapsTo := hc.mapsTo_image S.mapsTo
  C_pos := mul_pos (mul_pos hA S.C_pos) hB
  rate_pos := S.rate_pos
  rate_lt_one := S.rate_lt_one
  isCompl y := by
    obtain ⟨_, x, hx, rfl⟩ := y
    rw [pushSubspace_apply_image _ hx, pushSubspace_apply_image _ hx,
      ← h.mfderivToContinuousLinearEquiv_toLinearMap (by simp)]
    exact Submodule.isCompl_map _ (S.isCompl ⟨x, hx⟩)
  map_stable := map_pushSubspace hc S.mapsTo _ _ S.map_stable
  map_unstable := map_pushSubspace hc S.mapsTo _ _ S.map_unstable
  norm_stable_le y n v hv :=
    (norm_mfderiv_le_of_mem_pushSubspace (hc.iterate_right n) (S.mapsTo.iterate n) hAB hBA
      S.stable (fun x ↦ S.norm_stable_le x n) y v hv).trans_eq (by ring)
  norm_unstable_le y n v hv := by
    have hfsymm : MapsTo f.symm Λ Λ := (f.image_eq_preimage_symm Λ ▸ himage).ge
    have hcsymm : Semiconj h f.symm g.symm :=
      hc.inverses_right f.apply_symm_apply g.symm_apply_apply
    exact (norm_mfderiv_le_of_mem_pushSubspace (hcsymm.iterate_right n) (hfsymm.iterate n) hAB
      hBA S.unstable (fun x ↦ S.norm_unstable_le x n) y v hv).trans_eq (by ring)

section Map

variable (S : HyperbolicSplitting I f Λ) (hc : Semiconj h f g)
    (himage : ⇑f '' Λ = Λ) (hA : 0 < A) (hB : 0 < B)
    (hAB : ∀ x ∈ Λ, ‖mfderiv I J h x‖ ≤ A) (hBA : ∀ y ∈ h '' Λ, ‖mfderiv J I h.symm y‖ ≤ B)

@[simp]
theorem C_map : (S.map h hc himage hA hB hAB hBA).C = A * S.C * B := by
  unfold map; rfl

@[simp]
theorem rate_map : (S.map h hc himage hA hB hAB hBA).rate = S.rate := by
  unfold map; rfl

/-- The stable subspace of {lean}`S.map h hc himage hA hB hAB hBA` at {lean}`h x` is the image of
the stable subspace of {lean}`S` at {lean}`x` under $`Dh_x`. -/
@[simp]
theorem stable_map {x : M} (hx : x ∈ Λ) :
    (S.map h hc himage hA hB hAB hBA).stable ⟨h x, mem_image_of_mem h hx⟩ =
      (S.stable ⟨x, hx⟩).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact pushSubspace_apply_image _ hx

/-- The unstable subspace of {lean}`S.map h hc himage hA hB hAB hBA` at {lean}`h x` is the image of
the unstable subspace of {lean}`S` at {lean}`x` under $`Dh_x`. -/
@[simp]
theorem unstable_map {x : M} (hx : x ∈ Λ) :
    (S.map h hc himage hA hB hAB hBA).unstable ⟨h x, mem_image_of_mem h hx⟩ =
      (S.unstable ⟨x, hx⟩).map (mfderiv I J h x).toLinearMap := by
  unfold map; exact pushSubspace_apply_image _ hx

/-- The stable subspace of {lean}`S.map h hc himage hA hB hAB hBA` at an arbitrary point {lean}`y`
of $`h '' \Lambda` is the preimage of the stable subspace of {lean}`S` at $`h^{-1} y` under
$`D(h^{-1})_y`. -/
theorem stable_map_eq_comap (y : h '' Λ) :
    (S.map h hc himage hA hB hAB hBA).stable y =
      (S.stable ⟨h.symm y, mem_image_equiv.mp y.property⟩).comap
        (mfderiv J I h.symm y).toLinearMap := by
  unfold map; exact pushSubspace_eq_comap _ y

/-- The unstable subspace of {lean}`S.map h hc himage hA hB hAB hBA` at an arbitrary point {lean}`y`
of $`h '' \Lambda` is the preimage of the unstable subspace of {lean}`S` at $`h^{-1} y` under
$`D(h^{-1})_y`. -/
theorem unstable_map_eq_comap (y : h '' Λ) :
    (S.map h hc himage hA hB hAB hBA).unstable y =
      (S.unstable ⟨h.symm y, mem_image_equiv.mp y.property⟩).comap
        (mfderiv J I h.symm y).toLinearMap := by
  unfold map; exact pushSubspace_eq_comap _ y

end Map

end HyperbolicSplitting

end Norm

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]

/-- Conjugate $`C^1` diffeomorphisms have conjugate hyperbolic sets, for any continuous Riemannian
metric on the target. See {name}`TauCeti.HyperbolicSplitting.map` for the image of a splitting, with
its subspaces and constants. -/
theorem IsHyperbolicSet.image_of_semiconj
    [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
    {f : M ≃ₘ^1⟮I, I⟯ M} {g : N ≃ₘ^1⟮J, J⟯ N}
    (hΛ : IsHyperbolicSet I f Λ) (hc : Semiconj h f g) :
    IsHyperbolicSet J g (h '' Λ) := by
  let _ := hΛ.isContinuousRiemannianBundle
  obtain ⟨S⟩ := hΛ.nonempty_hyperbolicSplitting
  have hK := hΛ.isCompact.image h.continuous
  have hginv : g '' (h '' Λ) = h '' Λ :=
    (hc.set_image Λ).symm.trans (congrArg (Set.image h) hΛ.image_eq)
  obtain ⟨A, hA, hAB⟩ := hΛ.isCompact.exists_pos_bound_norm_mfderiv
    (fun x _ ↦ h.contMDiffAt (x := x))
  obtain ⟨B, hB, hBA⟩ := hK.exists_pos_bound_norm_mfderiv
    (fun y _ ↦ h.symm.contMDiffAt (x := y))
  exact .mk hK hginv (S.map h hc hΛ.image_eq hA hB hAB hBA)

end TauCeti
