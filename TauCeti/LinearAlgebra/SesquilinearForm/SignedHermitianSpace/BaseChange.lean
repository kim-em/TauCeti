/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.BaseChange
public import TauCeti.LinearAlgebra.SesquilinearForm.Separating
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Determinant
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of signed hermitian spaces

Let $`K \to K'` be a map of commutative rings carrying involutions $`\sigma` of $`K` and $`\sigma'`
of $`K'` that are compatible:
$`\sigma'(\operatorname{algebraMap}(k)) = \operatorname{algebraMap}(\sigma(k))`. A signed hermitian
space $`(V, h)` over $`K` has the base-changed form $`h_{K'}` on $`V' = K' \otimes_{K} V`
({name}`LinearMap.baseChangeSesq`), determined on pure tensors by
$`h_{K'}(a \otimes x, b \otimes y) = \sigma'(a) \cdot b \cdot h(x, y)`. For a quadratic étale
algebra $`E/F` with involution $`\sigma`, a field extension $`F'/F`, $`E' = E \otimes_F F'` and
$`\sigma' = \sigma \otimes 1`, this is the base change $`V \otimes_F F' = V \otimes_E E'` of a
hermitian space.

If $`h` is $`\varepsilon`-hermitian, so is $`h_{K'}`. In the basis $`1 \otimes b_i` of $`V'` its
Gram matrix is the image of the Gram matrix of $`h` in a basis $`b` of $`V`
({name}`LinearMap.toMatrix₂_baseChangeSesq`). Over an artinian ring $`K`, such as a field or a
quadratic étale algebra over a field, the Gram matrix of a nondegenerate form is invertible
({name}`TauCeti.SignedHermitianSpace.isUnit_toMatrix₂`), so its image is invertible too and
$`h_{K'}` is again nondegenerate: a finite free signed hermitian space $`H` over $`K` has a base
change {forward}`TauCeti.SignedHermitianSpace.baseChange` of H with respect to K', σ' and hσ over
$`K'`. Base change carries isometric equivalences to isometric equivalences, and Gram determinants
to their images.

## Main definitions

* {forward}`TauCeti.SignedHermitianSpace.baseChange`: the base change of a finite free signed
  hermitian space over an artinian ring.
* {forward}`TauCeti.SignedHermitianSpace.IsometryEquiv.baseChange`: the base change of an isometric
  equivalence.

## Main statements

* {forward}`TauCeti.SignedHermitianSpace.baseChangeSesq_swap`: the base change of an
  $`\varepsilon`-hermitian form is $`\varepsilon`-hermitian.
* {forward}`TauCeti.SignedHermitianSpace.det_toMatrix₂_baseChange`: the Gram determinant of the base
  change is the image of the Gram determinant.
* {forward}`TauCeti.SignedHermitianSpace.Equivalent.baseChange`: base change preserves isometry.
* {forward}`TauCeti.SignedHermitianSpace.IsometryEquiv.baseChange_apply_baseChange`: base change
  preserves the intertwining of linear maps by isometric equivalences.
-/

public section

open Matrix Module TensorProduct

namespace TauCeti

namespace SignedHermitianSpace

variable {K K' V V₁ V₂ : Type*} [CommRing K] [CommRing K'] [Algebra K K'] {σ : K →+* K}
  {σ' : K' →+* K'} {ε : ℤˣ} [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

variable (K' σ') (hσ : ∀ k, σ' (algebraMap K K' k) = algebraMap K K' (σ k))

/-- The base change of an {lean}`ε`-hermitian form is {lean}`ε`-hermitian. -/
theorem baseChangeSesq_swap (H : SignedHermitianSpace K V σ ε) [RingHomInvPair σ' σ']
    (u v : K' ⊗[K] V) :
    H.form.baseChangeSesq K' σ' hσ v u = ε • σ' (H.form.baseChangeSesq K' σ' hσ u v) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂]
    | tmul b y =>
      rw [LinearMap.baseChangeSesq_tmul, LinearMap.baseChangeSesq_tmul, H.form_swap x y]
      simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, hσ,
        RingHomInvPair.comp_apply_eq₂]
      ring

variable [IsArtinianRing K] [Module.Free K V] [Module.Finite K V] [RingHomInvPair σ' σ']

/-- The base change of a finite free signed hermitian space over an artinian ring is nondegenerate:
in the basis $`1 \otimes b_i` its Gram matrix is the image of the invertible Gram matrix of the
space ({name}`TauCeti.SignedHermitianSpace.isUnit_toMatrix₂`). -/
theorem separatingLeft_baseChangeSesq (H : SignedHermitianSpace K V σ ε) :
    (H.form.baseChangeSesq K' σ' hσ).SeparatingLeft := by
  classical
  let b := Module.Free.chooseBasis K V
  refine LinearMap.separatingLeft_of_isUnit_toMatrix₂
    (fun a₁ a₂ h ↦ by simpa using congrArg σ' h) (b.baseChange K') ?_
  rw [LinearMap.toMatrix₂_baseChangeSesq]
  exact (H.isUnit_toMatrix₂ b).map (algebraMap K K').mapMatrix

/-- The *base change* of a finite free signed hermitian space {lean}`H` over an artinian ring
{lean}`K` to {lean}`K'`, along an involution {lean}`σ'` of {lean}`K'` compatible with the involution
{lean}`σ` of {lean}`K`: the module $`K' \otimes_{K} V` with the form
$`h_{K'}(a \otimes x, b \otimes y) = \sigma'(a) \cdot b \cdot h(x, y)`. -/
noncomputable def baseChange (H : SignedHermitianSpace K V σ ε) :
    SignedHermitianSpace K' (K' ⊗[K] V) σ' ε where
  form := H.form.baseChangeSesq K' σ' hσ
  form_swap := baseChangeSesq_swap K' σ' hσ H
  separatingLeft := separatingLeft_baseChangeSesq K' σ' hσ H

variable {K' σ' hσ}

@[simp]
theorem baseChange_form (H : SignedHermitianSpace K V σ ε) :
    (H.baseChange K' σ' hσ).form = H.form.baseChangeSesq K' σ' hσ :=
  (rfl)

/-- *The Gram determinant of the base change* in the basis $`1 \otimes b_i` is the image of the Gram
determinant. In particular the determinant class of the base change is the image of the
determinant class. -/
theorem det_toMatrix₂_baseChange (H : SignedHermitianSpace K V σ ε) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι K V) :
    (LinearMap.toMatrix₂ (b.baseChange K') (b.baseChange K') (H.baseChange K' σ' hσ).form).det =
      algebraMap K K' (LinearMap.toMatrix₂ b b H.form).det := by
  rw [baseChange_form, LinearMap.toMatrix₂_baseChangeSesq, RingHom.map_det,
    RingHom.mapMatrix_apply]

variable [Module.Free K V₁] [Module.Finite K V₁] [Module.Free K V₂] [Module.Finite K V₂]
  {H₁ : SignedHermitianSpace K V₁ σ ε} {H₂ : SignedHermitianSpace K V₂ σ ε}

/-- The *base change of an isometric equivalence* $`f : H_1 \simeq H_2`: the equivalence
$`1 \otimes f : K' \otimes_{K} V_1 \simeq K' \otimes_{K} V_2`. -/
noncomputable def IsometryEquiv.baseChange (f : IsometryEquiv H₁ H₂) :
    IsometryEquiv (H₁.baseChange K' σ' hσ) (H₂.baseChange K' σ' hσ) where
  toLinearEquiv := f.toLinearEquiv.baseChange K K' V₁ V₂
  map_app' x y := by
    rw [baseChange_form, baseChange_form, LinearMap.toFun_eq_coe, LinearEquiv.coe_baseChange]
    refine LinearMap.baseChangeSesq_baseChange_apply_baseChange hσ (fun v w ↦ ?_) x y
    rw [LinearEquiv.coe_toLinearMap, coe_toLinearEquiv]
    exact f.map_app v w

@[simp]
theorem IsometryEquiv.baseChange_tmul (f : IsometryEquiv H₁ H₂) (a : K') (x : V₁) :
    f.baseChange (K' := K') (σ' := σ') (hσ := hσ) (a ⊗ₜ x) = a ⊗ₜ f x := by
  rw [← coe_toLinearEquiv, ← coe_toLinearEquiv]
  exact LinearEquiv.baseChange_tmul ..

/-- *Base change preserves intertwining.* If isometric equivalences {lean}`φ`, {lean}`ψ` intertwine
the linear maps {lean}`i` and {lean}`i'`, then their base changes $`1 \otimes \varphi`,
$`1 \otimes \psi` intertwine $`1 \otimes i` and $`1 \otimes i'`. -/
theorem IsometryEquiv.baseChange_apply_baseChange {V₃ V₄ : Type*} [AddCommGroup V₃]
    [Module K V₃] [Module.Free K V₃] [Module.Finite K V₃] [AddCommGroup V₄] [Module K V₄]
    [Module.Free K V₄] [Module.Finite K V₄] {H₃ : SignedHermitianSpace K V₃ σ ε}
    {H₄ : SignedHermitianSpace K V₄ σ ε} {φ : IsometryEquiv H₁ H₂} {ψ : IsometryEquiv H₃ H₄}
    {i : V₁ →ₗ[K] V₃} {i' : V₂ →ₗ[K] V₄} (hi : ∀ w, ψ (i w) = i' (φ w)) (u : K' ⊗[K] V₁) :
    ψ.baseChange (σ' := σ') (hσ := hσ) (i.baseChange K' u) =
      i'.baseChange K' (φ.baseChange (σ' := σ') (hσ := hσ) u) := by
  induction u using TensorProduct.inductionOn with
  | tmul a w => simp [hi]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- *Base change preserves isometry.* -/
theorem Equivalent.baseChange (h : Equivalent H₁ H₂) :
    Equivalent (H₁.baseChange K' σ' hσ) (H₂.baseChange K' σ' hσ) :=
  let ⟨f⟩ := h.nonempty
  f.baseChange.equivalent

end SignedHermitianSpace

end TauCeti
