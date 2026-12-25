/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.BaseChange
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of relevant pairs

Let $`K \to K'` be a map of commutative rings carrying compatible involutions $`\sigma` of $`K` and
$`\sigma'` of $`K'`, and let $`i : W \to V` make $`(W, V)` a relevant pair of hermitian spaces over
$`K`, of codimension $`2 r + 1`. Extending scalars gives the embedding
$`1 \otimes i : K' \otimes_{K} W \to K' \otimes_{K} V` of the base-changed hermitian spaces
({name}`TauCeti.SignedHermitianSpace.baseChange`). When $`K` is a field, this is again a relevant
pair of codimension $`2 r + 1`, for any commutative $`K`-algebra $`K'` with a compatible involution.

The proof goes through frames, which base change whenever $`K` is artinian and the spaces are finite
free. A frame $`x`, $`y`, $`e` of $`i` base changes to the frame $`1 \otimes x`, $`1 \otimes y`,
$`1 \otimes e` of $`1 \otimes i`, whose line vector has norm the image of $`h(e, e)`; so the
relevant complement $`H^r \bot \langle a\rangle` of $`i` becomes the relevant complement
$`H^r \bot \langle a\rangle` of $`1 \otimes i`, with $`a` read in $`K'`. In particular the
orthogonal complement of the base-changed image is the base change of the orthogonal complement.

The ring $`K'` need not be a field. For a quadratic field extension $`E/F` and a field extension
$`F'/F` splitting $`E`, the algebra $`K' = E \otimes_F F'` is $`F' \times F'` with the involution
exchanging the factors, and $`K' \otimes_{E} V = F' \otimes_F V`: this is the base change of a
unitary relevant pair to the split, general linear, case.

## Main definitions

* {forward}`TauCeti.SignedHermitianSpace.RelevantFrame.baseChange`: the base change $`1 \otimes x`,
  $`1 \otimes y`, $`1 \otimes e` of a frame.

## Main statements

* {forward}`TauCeti.SignedHermitianSpace.range_relevantComplementMap_one_tmul`: the span of
  $`1 \otimes x`, $`1 \otimes y`, $`1 \otimes e` is the base change of the span of $`x`, $`y`, $`e`.
* {forward}`TauCeti.SignedHermitianSpace.RelevantFrame.baseChange_map`: base change commutes with
  the transport of frames along isometries.
* {forward}`TauCeti.SignedHermitianSpace.RelevantFrame.orthogonalBilin_range_baseChange`,
  {forward}`TauCeti.SignedHermitianSpace.IsRelevantPair.orthogonalBilin_range_baseChange`: the
  orthogonal complement of $`(1 \otimes i) (K' \otimes W)` is the base change of $`i(W)^{\perp}`.
* {forward}`TauCeti.SignedHermitianSpace.IsRelevantPair.baseChange`: over a field, base change
  preserves relevance.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §2 and §12.
-/

public section

open Module TensorProduct

namespace TauCeti

namespace SignedHermitianSpace

section CommRing

variable {K K' V : Type*} [CommRing K] [CommRing K'] [Algebra K K'] [AddCommGroup V] [Module K V]

variable (K') in
/-- The span of the vectors $`1 \otimes x_j`, $`1 \otimes y_j`, $`1 \otimes e` of
$`K' \otimes_{K} V` is the base change of the span of $`x_j`, $`y_j`, {lean}`e`. -/
theorem range_relevantComplementMap_one_tmul {r : ℕ} (x y : Fin r → V) (e : V) :
    LinearMap.range (relevantComplementMap K' (fun j ↦ (1 : K') ⊗ₜ[K] x j)
      (fun j ↦ (1 : K') ⊗ₜ[K] y j) ((1 : K') ⊗ₜ[K] e)) =
      (LinearMap.range (relevantComplementMap K x y e)).baseChange K' := by
  simp only [range_relevantComplementMap, range_hyperbolicFrameMap, Submodule.baseChange_sup,
    Submodule.baseChange_span, ← Set.range_comp, Set.image_singleton, Function.comp_def,
    TensorProduct.mk_apply]

variable {W W' V' : Type*} [IsArtinianRing K] {σ : K →+* K} {σ' : K' →+* K'}
  [RingHomInvPair σ' σ'] (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k))
  [AddCommGroup W] [Module K W] [Module.Free K V] [Module.Finite K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1} {i : W →ₗ[K] V}

include hσ in
/-- If {lean}`v` is orthogonal to $`i(W)`, then $`1 \otimes v` is orthogonal to
$`(1 \otimes i) (K' \otimes W)`. -/
private theorem baseChange_form_baseChange_one_tmul {v : V} (hv : ∀ w, HV.form (i w) v = 0)
    (u : K' ⊗[K] W) : (HV.baseChange K' σ' hσ).form (i.baseChange K' u) (1 ⊗ₜ v) = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul a w => simp [hv]
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]

namespace RelevantFrame

variable [Module.Free K W] [Module.Finite K W] {r : ℕ} (f : RelevantFrame HW HV i r)

variable (K' σ') in
/-- *Base change of frames.* A frame {name}`x`, {name}`y`, {name}`e` of a relevant pair
$`i : W \to V` gives the frame $`1 \otimes x`, $`1 \otimes y`, $`1 \otimes e` of the base-changed
pair $`1 \otimes i : K' \otimes_{K} W \to K' \otimes_{K} V`. The line vector $`1 \otimes e` has norm
the image of $`h(e, e)`, so the complement $`H^r \bot \langle h e e\rangle` of the frame becomes the
complement $`H^r \bot \langle h e e\rangle` over {lean}`K'`. -/
noncomputable def baseChange :
    RelevantFrame (HW.baseChange K' σ' hσ) (HV.baseChange K' σ' hσ) (i.baseChange K') r where
  x j := 1 ⊗ₜ f.x j
  y j := 1 ⊗ₜ f.y j
  e := 1 ⊗ₜ f.e
  map_app u v := by
    rw [baseChange_form, baseChange_form]
    exact LinearMap.baseChangeSesq_baseChange_apply_baseChange hσ f.map_app u v
  isHyperbolicFrame :=
    ⟨fun j k ↦ by simp [f.isHyperbolicFrame.form_left],
      fun j k ↦ by simp [f.isHyperbolicFrame.form_right],
      fun j k ↦ by simp [f.isHyperbolicFrame.form_left_right, apply_ite (algebraMap K K')]⟩
  isUnit_form_self := by simpa using f.isUnit_form_self.map (algebraMap K K')
  form_x_e j := by simp [f.form_x_e]
  form_y_e j := by simp [f.form_y_e]
  form_apply_x u j := baseChange_form_baseChange_one_tmul hσ (f.form_apply_x · j) u
  form_apply_y u j := baseChange_form_baseChange_one_tmul hσ (f.form_apply_y · j) u
  form_apply_e u := baseChange_form_baseChange_one_tmul hσ f.form_apply_e u
  sup_eq_top := by
    rw [LinearMap.range_baseChange, range_relevantComplementMap_one_tmul,
      ← Submodule.baseChange_sup, f.sup_eq_top, Submodule.baseChange_top]

/-- The base-changed frame has hyperbolic vectors $`1 \otimes x_j`. -/
@[simp]
theorem baseChange_x (j : Fin r) : (f.baseChange K' σ' hσ).x j = 1 ⊗ₜ f.x j :=
  (rfl)

/-- The base-changed frame has dual hyperbolic vectors $`1 \otimes y_j`. -/
@[simp]
theorem baseChange_y (j : Fin r) : (f.baseChange K' σ' hσ).y j = 1 ⊗ₜ f.y j :=
  (rfl)

/-- The base-changed frame has line vector $`1 \otimes e`. -/
@[simp]
theorem baseChange_e : (f.baseChange K' σ' hσ).e = 1 ⊗ₜ f.e :=
  (rfl)

include f in
/-- *Base change of the orthogonal complement.* For a framed relevant pair $`i : W \to V`, the
orthogonal complement of the base-changed image $`(1 \otimes i) (K' \otimes_{K} W)` is the base
change of the orthogonal complement $`i(W)^{\perp}`. -/
theorem orthogonalBilin_range_baseChange :
    (LinearMap.range (i.baseChange K')).orthogonalBilin (HV.baseChange K' σ' hσ).form =
      ((LinearMap.range i).orthogonalBilin HV.form).baseChange K' := by
  rw [← (f.baseChange K' σ' hσ).range_relevantComplementMap, ← f.range_relevantComplementMap]
  exact range_relevantComplementMap_one_tmul K' f.x f.y f.e

variable [AddCommGroup W'] [Module K W'] [Module.Free K W'] [Module.Finite K W']
  [AddCommGroup V'] [Module K V'] [Module.Free K V'] [Module.Finite K V']
  {HW' : SignedHermitianSpace K W' σ 1} {HV' : SignedHermitianSpace K V' σ 1} {i' : W' →ₗ[K] V'}

/-- *Base change commutes with transport.* Base changing the transport of a frame along isometries
{lean}`φ`, {lean}`ψ` intertwining {lean}`i` and {lean}`i'` gives the transport of the base-changed
frame along the base-changed isometries $`1 \otimes \varphi`, $`1 \otimes \psi`. -/
theorem baseChange_map (φ : IsometryEquiv HW HW') (ψ : IsometryEquiv HV HV')
    (hi : ∀ w, ψ (i w) = i' (φ w)) :
    (f.map φ ψ hi).baseChange K' σ' hσ =
      (f.baseChange K' σ' hσ).map (φ.baseChange (hσ := hσ)) (ψ.baseChange (hσ := hσ))
        (IsometryEquiv.baseChange_apply_baseChange hi) := by
  ext <;> simp

end RelevantFrame

end CommRing

/-! ### Relevant pairs over a field -/

section Field

variable {K K' W V : Type*} [Field K] [CommRing K'] [Algebra K K'] {σ : K →+* K}
  {σ' : K' →+* K'} [RingHomInvPair σ σ] [RingHomInvPair σ' σ']
  (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k))
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1} {i : W →ₗ[K] V}
  {r : ℕ}

/-- *Base change of relevant pairs.* Over a field {lean}`K`, if $`i : W \to V` makes $`(W, V)` a
relevant pair of codimension $`2 r + 1`, then so does
$`1 \otimes i : K' \otimes_{K} W \to K' \otimes_{K} V` for the base-changed hermitian spaces over
any {lean}`K`-algebra {lean}`K'` with a compatible involution. -/
theorem IsRelevantPair.baseChange (h : IsRelevantPair HW HV i r) :
    IsRelevantPair (HW.baseChange K' σ' hσ) (HV.baseChange K' σ' hσ) (i.baseChange K') r :=
  (h.nonempty_relevantFrame.some.baseChange K' σ' hσ).isRelevantPair

/-- *Base change of the orthogonal complement.* Over a field {lean}`K`, for a relevant pair
$`i : W \to V`, the orthogonal complement of the base-changed image
$`(1 \otimes i) (K' \otimes_{K} W)` is the base change of the orthogonal complement $`i(W)^{\perp}`.
-/
theorem IsRelevantPair.orthogonalBilin_range_baseChange (h : IsRelevantPair HW HV i r) :
    (LinearMap.range (i.baseChange K')).orthogonalBilin (HV.baseChange K' σ' hσ).form =
      ((LinearMap.range i).orthogonalBilin HV.form).baseChange K' :=
  h.nonempty_relevantFrame.some.orthogonalBilin_range_baseChange hσ

end Field

end SignedHermitianSpace

end TauCeti
