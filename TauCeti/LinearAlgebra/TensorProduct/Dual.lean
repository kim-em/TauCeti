/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.LeftExact
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of tensor duality

The canonical map $`E^* \otimes F^* \to (E \otimes F)^*` commutes with precomposition in both
variables. In particular it transports the tensor product of transposed endomorphisms to the
transpose of their tensor product. This applies to grading operators as well as algebra actions.
Dually to a map $`\Delta : M \to N_1 \otimes N_2`, tensor duality gives the bilinear cup product
$`a \cup b = (a \otimes b) \circ \Delta` of linear forms on $`N_1` and on $`N_2`
({forward}`LinearMap.cupProduct`), natural in maps intertwining the diagonals
({forward}`LinearMap.cupProduct_comp_comp`). Without any finiteness, the map is injective as soon as
$`F^*` is free, in particular over a field ({forward}`TensorProduct.dualDistrib_injective`). For
finite projective modules it is Mathlib's equivalence {name}`TensorProduct.dualDistribEquiv`, and
for linear isomorphisms $`\alpha` and $`\beta` naturality reads: pairing with dual factors
transported by $`\alpha^{-1}` and $`\beta^{-1}` is pairing after $`(\alpha \otimes \beta)^{-1}`
({forward}`TensorProduct.dualDistribEquiv_map_symm_dualMap_apply`).

For finite projective modules $`L` and $`M`, swapping the factors and identifying $`L` with its
double dual gives the canonical isomorphism $`L \otimes M^* \simeq (M \otimes L^*)^*`
({forward}`TensorProduct.dualFlipEquiv`), which pairs $`l \otimes \mu` with $`m \otimes \theta` to
$`\mu(m) \cdot \theta(l)`. It is natural in both modules
({forward}`TensorProduct.dualFlipEquiv_congr`).

For a finite projective module $`N`, the tensor product $`N \otimes T` is the module of linear maps
from the dual of $`N` to $`T` ({forward}`TauCeti.tensorEquivDualHom`). So for a map $`d : N \to P`
of finite projective modules, the kernel of $`d \otimes T` is the module of linear maps to $`T` from
the cokernel of the dual map of $`d` ({forward}`TauCeti.kerRTensorEquivHomDualCokernel`).
-/

public section

namespace LinearMap

open Module TensorProduct

variable {R E F E' F' : Type*} [CommSemiring R]
  [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
  [AddCommMonoid E'] [Module R E'] [AddCommMonoid F'] [Module R F']

/-- Tensor duality is contravariantly natural in both module variables. No finiteness or
projectivity is needed for the canonical map to intertwine precomposition. -/
theorem dualDistrib_comp_map_dualMap (f : E →ₗ[R] E') (g : F →ₗ[R] F') :
    dualDistrib R E F ∘ₗ map f.dualMap g.dualMap =
      (map f g).dualMap ∘ₗ dualDistrib R E' F' := by
  ext φ ψ e w
  simp

/-- *The cup product along {lean}`Δ`.* For a linear map $`\Delta : M \to N_1 \otimes N_2`, the
{lean}`R`-bilinear product of linear forms $`a \cup b = (a \otimes b) \circ \Delta` on {lean}`N₁`
and on {lean}`N₂`, a linear form on {lean}`M`, through the evaluation
{name}`TensorProduct.dualDistrib` of $`a \otimes b` on tensors. Dual to a diagonal of chain
complexes, it is a cup product of cochains. -/
noncomputable def cupProduct {M N₁ N₂ : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N₁]
    [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (Δ : M →ₗ[R] N₁ ⊗[R] N₂) :
    (N₁ →ₗ[R] R) →ₗ[R] (N₂ →ₗ[R] R) →ₗ[R] M →ₗ[R] R :=
  (TensorProduct.mk R _ _).compr₂ (Δ.dualMap ∘ₗ TensorProduct.dualDistrib R _ _)

/-- The cup product $`a \cup b` along {lean}`Δ` is $`\mu \circ (a \otimes b) \circ \Delta`, for the
multiplication $`\mu` of {lean}`R`. -/
theorem cupProduct_apply {M N₁ N₂ : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N₁]
    [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (Δ : M →ₗ[R] N₁ ⊗[R] N₂) (a : N₁ →ₗ[R] R)
    (b : N₂ →ₗ[R] R) :
    Δ.cupProduct a b = mul' R R ∘ₗ TensorProduct.map a b ∘ₗ Δ := by
  have h : TensorProduct.dualDistrib R _ _ (a ⊗ₜ b) = mul' R R ∘ₗ TensorProduct.map a b :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [cupProduct, compr₂_apply, TensorProduct.mk_apply, comp_apply, h, dualMap_apply',
    comp_assoc]

/-- *The cup product with a linear form on the left.* For a linear form {lean}`ε` on {lean}`N₁`, the
cup product $`\varepsilon \cup b` along {lean}`Δ` is {lean}`b` composed with
$`(\varepsilon \otimes 1) \circ \Delta : M \to R \otimes N_2 \simeq N_2`. In particular {lean}`ε` is
a left unit for the cup product when $`(\varepsilon \otimes 1) \circ \Delta` is the identity, a left
counit law for {lean}`Δ`. -/
theorem cupProduct_apply_eq_comp_lid_rTensor {M N₁ N₂ : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (Δ : M →ₗ[R] N₁ ⊗[R] N₂)
    (ε : N₁ →ₗ[R] R) (b : N₂ →ₗ[R] R) :
    Δ.cupProduct ε b = b ∘ₗ (TensorProduct.lid R N₂).toLinearMap ∘ₗ ε.rTensor N₂ ∘ₗ Δ := by
  have h : mul' R R ∘ₗ TensorProduct.map ε b =
      b ∘ₗ (TensorProduct.lid R N₂).toLinearMap ∘ₗ ε.rTensor N₂ :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [cupProduct_apply, ← comp_assoc, h, comp_assoc, comp_assoc]

/-- *The cup product with a linear form on the right.* For a linear form {lean}`ε` on {lean}`N₂`,
the cup product $`a \cup \varepsilon` along {lean}`Δ` is {lean}`a` composed with
$`(1 \otimes \varepsilon) \circ \Delta : M \to N_1 \otimes R \simeq N_1`. In particular {lean}`ε` is
a right unit for the cup product when $`(1 \otimes \varepsilon) \circ \Delta` is the identity, a
right counit law for {lean}`Δ`. -/
theorem cupProduct_apply_eq_comp_rid_lTensor {M N₁ N₂ : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] (Δ : M →ₗ[R] N₁ ⊗[R] N₂)
    (a : N₁ →ₗ[R] R) (ε : N₂ →ₗ[R] R) :
    Δ.cupProduct a ε = a ∘ₗ (TensorProduct.rid R N₁).toLinearMap ∘ₗ ε.lTensor N₁ ∘ₗ Δ := by
  have h : mul' R R ∘ₗ TensorProduct.map a ε =
      a ∘ₗ (TensorProduct.rid R N₁).toLinearMap ∘ₗ ε.lTensor N₁ :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  rw [cupProduct_apply, ← comp_assoc, h, comp_assoc, comp_assoc]

/-- *Naturality of the cup product.* If linear maps {lean}`g₀`, {lean}`g₁` and {lean}`g₂` intertwine
two diagonals, $`(g_1 \otimes g_2) \circ \Delta = \Delta' \circ g_0`, then the cup product along
{lean}`Δ` of linear forms pulled back along {lean}`g₁` and {lean}`g₂` is the pullback along
{lean}`g₀` of their cup product along {lean}`Δ'`. -/
theorem cupProduct_comp_comp {M N₁ N₂ M' N₁' N₂' : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N₁'] [Module R N₁'] [AddCommMonoid N₂'] [Module R N₂']
    {Δ : M →ₗ[R] N₁ ⊗[R] N₂} {Δ' : M' →ₗ[R] N₁' ⊗[R] N₂'} {g₀ : M →ₗ[R] M'} {g₁ : N₁ →ₗ[R] N₁'}
    {g₂ : N₂ →ₗ[R] N₂'} (h : TensorProduct.map g₁ g₂ ∘ₗ Δ = Δ' ∘ₗ g₀) (a : N₁' →ₗ[R] R)
    (b : N₂' →ₗ[R] R) :
    Δ.cupProduct (a ∘ₗ g₁) (b ∘ₗ g₂) = Δ'.cupProduct a b ∘ₗ g₀ := by
  rw [cupProduct_apply, cupProduct_apply, TensorProduct.map_comp, comp_assoc, comp_assoc, h,
    comp_assoc]

end LinearMap

namespace TensorProduct

open Module

section Naturality

variable {R E F E' F' : Type*} [CommSemiring R]
  [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
  [AddCommMonoid E'] [Module R E'] [AddCommMonoid F'] [Module R F']
  [Module.Finite R E] [Projective R E] [Module.Finite R F] [Projective R F]
  [Module.Finite R E'] [Projective R E'] [Module.Finite R F'] [Projective R F']

/-- Pairing through {name}`dualDistribEquiv` with dual factors transported by the inverses of linear
isomorphisms {lean}`α` and {lean}`β` is pairing after the inverse of $`\alpha \otimes \beta`. This
is the pointwise form of {name}`LinearMap.dualDistrib_comp_map_dualMap` for $`\alpha^{-1}` and
$`\beta^{-1}`. -/
theorem dualDistribEquiv_map_symm_dualMap_apply (α : E ≃ₗ[R] E') (β : F ≃ₗ[R] F')
    (ψ : Dual R E ⊗[R] Dual R F) (t : E' ⊗[R] F') :
    dualDistribEquiv R E' F' (map α.symm.dualMap.toLinearMap β.symm.dualMap.toLinearMap ψ) t =
      dualDistribEquiv R E F ψ ((congr α β).symm.toLinearMap t) := by
  have hα : α.symm.dualMap.toLinearMap = α.symm.toLinearMap.dualMap := by ext; simp
  have hβ : β.symm.dualMap.toLinearMap = β.symm.toLinearMap.dualMap := by ext; simp
  simpa only [← toLinearMap_dualDistribEquiv, LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
    LinearMap.dualMap_apply, congr_symm, toLinearMap_congr, hα, hβ] using
    congr($(LinearMap.dualDistrib_comp_map_dualMap α.symm.toLinearMap β.symm.toLinearMap) ψ t)

end Naturality

section Injectivity

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Tensor duality $`M^* \otimes N^* \to (M \otimes N)^*` is injective when $`N^*` is free, for
instance over a field, with no finiteness assumption on {lean}`M` or {lean}`N`. -/
theorem dualDistrib_injective [Module.Free R (Dual R N)] :
    Function.Injective (dualDistrib R M N) := by
  classical
  let 𝒞 := Module.Free.chooseBasis R (Dual R N)
  -- The coordinates of `t` in the basis `𝒞` of the right factor are read off from the
  -- functionals `n ↦ dualDistrib t (m ⊗ n)`.
  have key (t : Dual R M ⊗[R] Dual R N) (m : M) (j) :
      𝒞.repr (dualDistrib R M N t ∘ₗ TensorProduct.mk R M N m) j =
        equivFinsuppOfBasisRight 𝒞 t j m := by
    induction t using TensorProduct.inductionOn with
    | tmul f g =>
      have : dualDistrib R M N (f ⊗ₜ g) ∘ₗ TensorProduct.mk R M N m = f m • g := by
        ext n; simp
      simp [this, mul_comm]
    | add s t hs ht => simp [LinearMap.add_comp, hs, ht]
  intro s t h
  apply (equivFinsuppOfBasisRight 𝒞).injective
  ext j m
  rw [← key, ← key, h]

end Injectivity

section DualFlip

variable (R L M : Type*) [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [Module.Finite R L] [Projective R L] [Module.Finite R M] [Projective R M]

/-- The canonical isomorphism $`L \otimes M^* \simeq (M \otimes L^*)^*` of finite projective
modules, pairing $`l \otimes \mu` with $`m \otimes \theta` to $`\mu(m) \cdot \theta(l)`. -/
noncomputable def dualFlipEquiv : L ⊗[R] Dual R M ≃ₗ[R] Dual R (M ⊗[R] Dual R L) :=
  TensorProduct.comm R L (Dual R M) ≪≫ₗ (evalEquiv R L).lTensor (Dual R M) ≪≫ₗ
    dualDistribEquiv R M (Dual R L)

variable {R L M}

/-- {name}`TensorProduct.dualFlipEquiv` pairs $`l \otimes \mu` with $`m \otimes \theta` to
{lean}`μ m * θ l`. -/
@[simp]
theorem dualFlipEquiv_tmul_tmul (l : L) (μ : Dual R M) (m : M) (θ : Dual R L) :
    dualFlipEquiv R L M (l ⊗ₜ μ) (m ⊗ₜ θ) = μ m * θ l := by
  simp [dualFlipEquiv, mul_comm]

/-- {name}`TensorProduct.dualFlipEquiv` is natural in both modules: transporting $`L \otimes M^*`
along linear isomorphisms {lean}`eL : L ≃ L'` and {lean}`eM : M ≃ M'` corresponds to transporting
$`(M \otimes L^*)^*` along the inverse transpose of the induced isomorphism
$`M \otimes L^* \simeq M' \otimes L'^*`. -/
theorem dualFlipEquiv_congr {L' M' : Type*} [AddCommGroup L'] [Module R L'] [AddCommGroup M']
    [Module R M'] [Module.Finite R L'] [Projective R L'] [Module.Finite R M'] [Projective R M']
    (eL : L ≃ₗ[R] L') (eM : M ≃ₗ[R] M') (t : L ⊗[R] Dual R M) :
    dualFlipEquiv R L' M' (congr eL eM.symm.dualMap t) =
      (congr eM eL.symm.dualMap).symm.dualMap (dualFlipEquiv R L M t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul l μ =>
    refine TensorProduct.ext' fun m θ ↦ ?_
    simp [LinearEquiv.dualMap_symm]

end DualFlip

end TensorProduct

namespace TauCeti

open Module TensorProduct

section Semimodule

variable (B N : Type*) {P : Type*} (T : Type*) [CommSemiring B]
  [AddCommMonoid N] [Module B N] [Module.Finite B N] [Projective B N]
  [AddCommMonoid P] [Module B P] [AddCommMonoid T] [Module B T]

/-- For a finite projective module {lean}`N`, the tensor product $`N \otimes T` is the module of
linear maps from the dual of {lean}`N` to {lean}`T`. The tensor $`n \otimes t` is the map
$`\varphi \mapsto \varphi n \cdot t`. This is {name}`LinearMap.tensorComponentEquiv` with the finite
projective module as the left factor. -/
noncomputable def tensorEquivDualHom : N ⊗[B] T ≃ₗ[B] (Dual B N →ₗ[B] T) :=
  (TensorProduct.comm B N T).trans LinearMap.tensorComponentEquiv

variable {B N}

@[simp]
theorem tensorEquivDualHom_tmul (n : N) (t : T) (φ : Dual B N) :
    tensorEquivDualHom B N T (n ⊗ₜ t) φ = φ n • t := by
  simp [tensorEquivDualHom]

/-- The isomorphism {name}`tensorEquivDualHom` is natural in the finite projective module. -/
@[simp]
theorem tensorEquivDualHom_rTensor [Module.Finite B P] [Projective B P] (d : N →ₗ[B] P)
    (x : N ⊗[B] T) :
    tensorEquivDualHom B P T (d.rTensor T x) = tensorEquivDualHom B N T x ∘ₗ d.dualMap := by
  ext φ
  simp [tensorEquivDualHom, ← LinearMap.lTensor_comm, LinearMap.lTensor_def,
    LinearMap.dualMap_apply']

/-- The isomorphism {name}`tensorEquivDualHom` is natural in the coefficient module. -/
@[simp]
theorem tensorEquivDualHom_lTensor {T' : Type*} [AddCommMonoid T'] [Module B T'] (g : T →ₗ[B] T')
    (x : N ⊗[B] T) :
    tensorEquivDualHom B N T' (g.lTensor N x) = g ∘ₗ tensorEquivDualHom B N T x := by
  ext φ
  simp [tensorEquivDualHom, ← LinearMap.rTensor_comm]

/-- An element of $`N \otimes T` is in the kernel of $`d \otimes T` exactly when the linear map on
the dual of {lean}`N` kills the image of the dual map of {lean}`d`. The target of {lean}`d` is
projective and need not be finite. -/
theorem mem_ker_rTensor_iff_range_dualMap_le [Projective B P] (d : N →ₗ[B] P) (x : N ⊗[B] T) :
    x ∈ LinearMap.ker (d.rTensor T) ↔
      LinearMap.range d.dualMap ≤ LinearMap.ker (tensorEquivDualHom B N T x) := by
  -- The contraction of the image of `x` with a linear form on `P` is a value of the linear map.
  have h (φ : Dual B P) : LinearMap.tensorComponent φ (TensorProduct.comm B P T (d.rTensor T x)) =
      tensorEquivDualHom B N T x (d.dualMap φ) := by
    simp [tensorEquivDualHom, ← LinearMap.lTensor_comm, LinearMap.lTensor_def,
      LinearMap.dualMap_apply']
  rw [LinearMap.mem_ker, LinearMap.range_le_ker_iff, LinearMap.ext_iff]
  refine ⟨fun hx φ ↦ by simpa [hx] using (h φ).symm, fun hx ↦ ?_⟩
  refine (TensorProduct.comm B P T).map_eq_zero_iff.mp
    (tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_)
  rw [h, map_zero]
  exact hx φ

end Semimodule

section Module

variable {B N P : Type*} (T : Type*) [CommRing B]
  [AddCommGroup N] [Module B N] [Module.Finite B N] [Projective B N]
  [AddCommGroup P] [Module B P] [Projective B P]
  [AddCommGroup T] [Module B T] (d : N →ₗ[B] P)

/-- The kernel of $`d \otimes T` is the module of linear maps to {lean}`T` from the cokernel of the
dual map of {lean}`d`. -/
noncomputable def kerRTensorEquivHomDualCokernel :
    LinearMap.ker (d.rTensor T) ≃ₗ[B] (Dual B N ⧸ LinearMap.range d.dualMap →ₗ[B] T) :=
  ((tensorEquivDualHom B N T).ofSubmodules _ (LinearMap.ker (LinearMap.lcomp B T d.dualMap)) (by
    ext f
    obtain ⟨x, rfl⟩ := (tensorEquivDualHom B N T).surjective f
    simpa [LinearMap.lcomp_apply', LinearMap.range_le_ker_iff] using
      mem_ker_rTensor_iff_range_dualMap_le T d x)).trans
  ((LinearMap.exact_lcomp_of_exact_of_surjective T (LinearMap.exact_map_mkQ_range d.dualMap)
    (Submodule.mkQ_surjective _)).linearEquivOfInjective
      (LinearMap.lcomp_injective_of_surjective _ (Submodule.mkQ_surjective _))).symm

/-- The kernel tensor of a linear map {lean}`f` on the cokernel of the dual map has the values of
{lean}`f`. -/
@[simp]
theorem tensorEquivDualHom_kerRTensorEquivHomDualCokernel_symm
    (f : Dual B N ⧸ LinearMap.range d.dualMap →ₗ[B] T) (φ : Dual B N) :
    tensorEquivDualHom B N T ((kerRTensorEquivHomDualCokernel T d).symm f) φ =
      f (Submodule.Quotient.mk φ) := by
  simp [kerRTensorEquivHomDualCokernel]

@[simp]
theorem kerRTensorEquivHomDualCokernel_apply_mk (x : LinearMap.ker (d.rTensor T)) (φ : Dual B N) :
    kerRTensorEquivHomDualCokernel T d x (Submodule.Quotient.mk φ) =
      tensorEquivDualHom B N T x φ := by
  rw [← tensorEquivDualHom_kerRTensorEquivHomDualCokernel_symm, LinearEquiv.symm_apply_apply]

end Module

end TauCeti
