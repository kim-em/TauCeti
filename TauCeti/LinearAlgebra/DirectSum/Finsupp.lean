/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import TauCeti.LinearAlgebra.Finsupp.SignReversal
public import TauCeti.LinearAlgebra.TensorProduct.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products with spaces of finitely supported functions

Supplements to Mathlib's {name}`TensorProduct.finsuppScalarLeft`, which identifies
$`(\iota \to_0 R) \otimes_R N` with $`\iota \to_0 N` by taking coefficients against the standard
basis, and to {name}`finsuppTensorFinsupp'`, which identifies
$`(\alpha \to_0 R) \otimes_R (\beta \to_0 R)` with $`\alpha \times \beta \to_0 R`.

## Main results

* {forward}`TensorProduct.finsuppScalarLeft_lTensor_apply`: taking coefficients is natural in $`N`.
* {forward}`TensorProduct.sum_single_tmul_finsuppScalarLeft`: an element is the sum of its
  coefficients against the basis vectors.
* {forward}`finsuppTensorFinsupp'_mapDomain`: the identification of the tensor product of two spaces
  of finitely supported functions with functions on the product of the index types is natural in the
  index types; {forward}`finsuppTensorFinsupp'_map_domLCongr_apply` reads the coefficients after
  reindexing both factors along equivalences.
* {forward}`finsuppTensorFinsupp'_comm_apply`: exchanging the factors exchanges the coordinates.
* {forward}`finsuppTensorFinsupp'_rTensor_apply`, {forward}`finsuppTensorFinsupp'_lTensor_apply`:
  the coefficients of $`(\varphi \otimes 1) t` and $`(1 \otimes \psi) t` are those of $`t`
  multiplied by the matrix of $`\varphi` or $`\psi`.
* {forward}`finsuppTensorFinsupp'_lid_rTensor_apply`,
  {forward}`finsuppTensorFinsupp'_rid_lTensor_apply`: the coefficients of $`(g \otimes 1) t` and
  $`(1 \otimes g) t` for a linear form $`g`, read in $`\beta \to_0 R` and in $`\alpha \to_0 R`.
* {forward}`finsuppTensorFinsupp'_map_signReversal_apply`: the coefficients of the tensor product of
  two sign reversals.
* {forward}`finsuppTensorFinsupp'_map_signEquiv_apply`: the coefficients of
  $`(\varepsilon \otimes \psi) t` for a sign change $`\varepsilon` are those of
  $`(1 \otimes \psi) t` multiplied by the signs.
* {forward}`LinearMap.mul'_map_lapply_lapply`, {forward}`LinearMap.mul'_map_apply_eq_sum`: the
  product of two linear forms evaluated on $`(\alpha \to_0 R) \otimes (\beta \to_0 R)` reads the
  coefficients, weighted by the values of the forms on the basis.
* {forward}`LinearMap.cupProduct_apply_eq_sum`: the value in coordinates of the cup product
  $`a \cup b = (a \otimes b) \circ \Delta` of linear forms along a map $`\Delta` into
  $`(\alpha \to_0 R) \otimes (\beta \to_0 R)`.
* {forward}`LinearMap.cupProduct_comp_eq_iff_comp_eq_rTensor_add_map_comp`: the cup products along a
  map $`\Delta` into $`(\alpha \to_0 R) \otimes (\beta \to_0 R)` satisfy the Leibniz rule for
  $`d_0`, $`d_1` and $`d_2`, twisted by $`\varepsilon` on the first factor, exactly when
  $`\Delta \circ d_0 = (d_1 \otimes 1 + \varepsilon \otimes d_2) \circ \Delta`;
  {forward}`LinearMap.cupProduct_comp_eq_iff_comp_eq_rTensor_add_lTensor_comp` is the untwisted case
  $`\varepsilon = 1`.
* {forward}`domLCongr_trans_finsuppTensorFinsupp'_symm_comp_eq_rTensor_add_map` and
  {forward}`domLCongr_trans_finsuppTensorFinsupp'_symm_comp_eq_rTensor_add_lTensor`: an endomorphism
  of $`\iota \to_0 R`, for $`\iota \simeq \alpha \times \beta`, whose matrix coefficients split as
  those of $`\operatorname{dA} \otimes 1 + \varepsilon_A \otimes \operatorname{dB}` corresponds to
  $`\operatorname{dA} \otimes 1 + \varepsilon_A \otimes \operatorname{dB}` on
  $`(\alpha \to_0 R) \otimes (\beta \to_0 R)`; with $`\varepsilon_A = 1`, to
  $`\operatorname{dA} \otimes 1 + 1 \otimes \operatorname{dB}`.
* {forward}`domLCongr_trans_finsuppTensorFinsupp'_symm_comp_eq_map`: a map from $`\iota \to_0 R` to
  $`\iota' \to_0 R`, for $`\iota \simeq \alpha \times \beta` and
  $`\iota' \simeq \alpha' \times \beta'`, whose matrix coefficients split as those of
  $`\operatorname{dA} \otimes \operatorname{dB}` corresponds to
  $`\operatorname{dA} \otimes \operatorname{dB}`.
* {forward}`LinearMap.lTensor_mapRange_injective`:
  $`N \otimes (\iota \to_0 P) \to N \otimes (\iota \to_0 Q)` is injective when
  $`N \otimes P \to N \otimes Q` is, since {name}`TensorProduct.finsuppRight` identifies it with
  {name}`LinearMap.lTensor` applied to $`f` and $`N` (that is, $`1 \otimes f`) coordinatewise.
-/

public section

namespace TensorProduct

variable {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι] {N N' : Type*}
  [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- The coefficients of $`(1 \otimes g) t` in {lean}`(ι →₀ R) ⊗[R] N'` are the images under
{lean}`g` of the coefficients of {lean}`t`. -/
@[simp]
lemma finsuppScalarLeft_lTensor_apply (g : N →ₗ[R] N') (t : (ι →₀ R) ⊗[R] N) (i : ι) :
    finsuppScalarLeft R N' ι (g.lTensor _ t) i = g (finsuppScalarLeft R N ι t i) := by
  induction t <;> simp_all

/-- An element of {lean}`(ι →₀ R) ⊗[R] N` is the sum of its coefficients against the basis vectors.
-/
lemma sum_single_tmul_finsuppScalarLeft (t : (ι →₀ R) ⊗[R] N) :
    ∑ i ∈ (finsuppScalarLeft R N ι t).support,
      Finsupp.single i (1 : R) ⊗ₜ finsuppScalarLeft R N ι t i = t := by
  simpa [Finsupp.sum, finsuppScalarLeft_symm_apply_single] using
    congr((finsuppScalarLeft R N ι).symm $(Finsupp.sum_single (finsuppScalarLeft R N ι t)))

end TensorProduct

section FinsuppTensorFinsupp

open scoped TensorProduct

variable {R : Type*} [CommSemiring R] {α β α' β' : Type*}

/-- The identification {lean}`(α →₀ R) ⊗[R] (β →₀ R) ≃ (α × β →₀ R)` is natural in the index types:
the tensor product of two pushforwards is the pushforward along the product map. -/
theorem finsuppTensorFinsupp'_mapDomain (g₁ : α → α') (g₂ : β → β') (c : α →₀ R) (d : β →₀ R) :
    finsuppTensorFinsupp' R α' β' (Finsupp.mapDomain g₁ c ⊗ₜ[R] Finsupp.mapDomain g₂ d) =
      Finsupp.mapDomain (Prod.map g₁ g₂) (finsuppTensorFinsupp' R α β (c ⊗ₜ[R] d)) := by
  -- Both sides are linear in `c ⊗ₜ d`, so it suffices to compare them on basis vectors.
  have h : (finsuppTensorFinsupp' R α' β').toLinearMap ∘ₗ
      TensorProduct.map (Finsupp.lmapDomain R R g₁) (Finsupp.lmapDomain R R g₂) =
      Finsupp.lmapDomain R R (Prod.map g₁ g₂) ∘ₗ (finsuppTensorFinsupp' R α β).toLinearMap := by
    ext; simp [Finsupp.mapDomain_single]
  exact congr($h (c ⊗ₜ d))

/-- *Reindexing both factors.* The coefficient of $`(a, b)` in the image of {lean}`t` under the
tensor product of the reindexings {name}`Finsupp.domLCongr` along $`e_1 : \alpha \simeq \alpha'` and
$`e_2 : \beta \simeq \beta'` is the coefficient of $`(e_1^{-1} a, e_2^{-1} b)` in {lean}`t`. -/
@[simp]
theorem finsuppTensorFinsupp'_map_domLCongr_apply (e₁ : α ≃ α') (e₂ : β ≃ β')
    (t : (α →₀ R) ⊗[R] (β →₀ R)) (a : α') (b : β') :
    finsuppTensorFinsupp' R α' β'
        (TensorProduct.map (Finsupp.domLCongr e₁).toLinearMap (Finsupp.domLCongr e₂).toLinearMap
          t) (a, b) =
      finsuppTensorFinsupp' R α β t (e₁.symm a, e₂.symm b) := by
  induction t with
  | tmul x y => simp [finsuppTensorFinsupp'_apply_apply]
  | add t t' ht ht' => simp only [map_add, add_apply, ht, ht']

/-- *The coefficients of {lean}`TensorProduct.comm R _ _ t`.* Under the identifications of
$`(\alpha \to_0 R) \otimes (\beta \to_0 R)` with {lean}`α × β →₀ R` and of
{lean}`(β →₀ R) ⊗[R] (α →₀ R)` with {lean}`β × α →₀ R`, the coefficient of $`(b, a)` in the image of
{lean}`t` under the exchange of the factors is the coefficient of $`(a, b)` in {lean}`t`. -/
@[simp]
theorem finsuppTensorFinsupp'_comm_apply (t : (α →₀ R) ⊗[R] (β →₀ R)) (b : β) (a : α) :
    finsuppTensorFinsupp' R β α (TensorProduct.comm R _ _ t) (b, a) =
      finsuppTensorFinsupp' R α β t (a, b) := by
  induction t with
  | tmul x y => simp [finsuppTensorFinsupp'_apply_apply, mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- *The coefficients of $`(\varphi \otimes 1) t`.* Under the identification of
$`(\alpha \to_0 R) \otimes (\beta \to_0 R)` with {lean}`α × β →₀ R`, the coefficient of $`(a', b)`
in $`(\varphi \otimes 1) t` is the sum over $`a` of the coefficient of $`(a, b)` in {lean}`t` times
the coefficient of {lean}`a'` in $`\varphi a`. -/
theorem finsuppTensorFinsupp'_rTensor_apply [Fintype α] (φ : (α →₀ R) →ₗ[R] α' →₀ R)
    (t : (α →₀ R) ⊗[R] (β →₀ R)) (a' : α') (b : β) :
    finsuppTensorFinsupp' R α' β (φ.rTensor (β →₀ R) t) (a', b) =
      ∑ a, finsuppTensorFinsupp' R α β t (a, b) * φ (Finsupp.single a 1) a' := by
  induction t with
  | tmul x y =>
    -- Expand `x` in the standard basis.
    conv_lhs => rw [LinearMap.rTensor_tmul, finsuppTensorFinsupp'_apply_apply,
      ← Finsupp.univ_sum_single x]
    simp_rw [← Finsupp.smul_single_one _ (x _), map_sum, map_smul, FunLike.coe_sum,
      Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [finsuppTensorFinsupp'_apply_apply, smul_apply, smul_eq_mul]
    ring
  | add x y hx hy => simp [hx, hy, add_mul, Finset.sum_add_distrib]

/-- *The coefficients of $`(1 \otimes \psi) t`.* Under the identification of
$`(\alpha \to_0 R) \otimes (\beta \to_0 R)` with {lean}`α × β →₀ R`, the coefficient of $`(a, b')`
in $`(1 \otimes \psi) t` is the sum over $`b` of the coefficient of $`(a, b)` in {lean}`t` times the
coefficient of {lean}`b'` in $`\psi b`. -/
theorem finsuppTensorFinsupp'_lTensor_apply [Fintype β] (ψ : (β →₀ R) →ₗ[R] β' →₀ R)
    (t : (α →₀ R) ⊗[R] (β →₀ R)) (a : α) (b' : β') :
    finsuppTensorFinsupp' R α β' (ψ.lTensor (α →₀ R) t) (a, b') =
      ∑ b, finsuppTensorFinsupp' R α β t (a, b) * ψ (Finsupp.single b 1) b' := by
  induction t with
  | tmul x y =>
    -- Expand `y` in the standard basis.
    conv_lhs => rw [LinearMap.lTensor_tmul, finsuppTensorFinsupp'_apply_apply,
      ← Finsupp.univ_sum_single y]
    simp_rw [← Finsupp.smul_single_one _ (y _), map_sum, map_smul, FunLike.coe_sum,
      Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [finsuppTensorFinsupp'_apply_apply, smul_apply, smul_eq_mul]
    ring
  | add x y hx hy => simp [hx, hy, add_mul, Finset.sum_add_distrib]

/-- *The coefficients of $`(g \otimes 1) t` for a linear form {lean}`g`.* Under the identification
of {lean}`R ⊗[R] (β →₀ R)` with {lean}`β →₀ R`, the coefficient of {lean}`b` in the image of
{lean}`t` under $`g \otimes 1` is the sum over $`a` of the coefficient of $`(a, b)` in {lean}`t`
times the value of {lean}`g` on the basis vector $`a`. -/
theorem finsuppTensorFinsupp'_lid_rTensor_apply [Fintype α] (g : (α →₀ R) →ₗ[R] R)
    (t : (α →₀ R) ⊗[R] (β →₀ R)) (b : β) :
    TensorProduct.lid R (β →₀ R) (g.rTensor (β →₀ R) t) b =
      ∑ a, finsuppTensorFinsupp' R α β t (a, b) * g (Finsupp.single a 1) := by
  induction t with
  | tmul x y =>
    -- Expand `x` in the standard basis.
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_apply, smul_eq_mul]
    conv_lhs => rw [← Finsupp.univ_sum_single x]
    simp_rw [← Finsupp.smul_single_one _ (x _), map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [finsuppTensorFinsupp'_apply_apply]
    ring
  | add x y hx hy => simp [hx, hy, add_mul, Finset.sum_add_distrib]

/-- *The coefficients of $`(1 \otimes g) t` for a linear form {lean}`g`.* Under the identification
of {lean}`(α →₀ R) ⊗[R] R` with {lean}`α →₀ R`, the coefficient of {lean}`a` in the image of
{lean}`t` under $`1 \otimes g` is the sum over $`b` of the coefficient of $`(a, b)` in {lean}`t`
times the value of {lean}`g` on the basis vector $`b`. -/
theorem finsuppTensorFinsupp'_rid_lTensor_apply [Fintype β] (g : (β →₀ R) →ₗ[R] R)
    (t : (α →₀ R) ⊗[R] (β →₀ R)) (a : α) :
    TensorProduct.rid R (α →₀ R) (g.lTensor (α →₀ R) t) a =
      ∑ b, finsuppTensorFinsupp' R α β t (a, b) * g (Finsupp.single b 1) := by
  induction t with
  | tmul x y =>
    -- Expand `y` in the standard basis.
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_apply, smul_eq_mul]
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    simp_rw [← Finsupp.smul_single_one _ (y _), map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [finsuppTensorFinsupp'_apply_apply]
    ring
  | add x y hx hy => simp [hx, hy, add_mul, Finset.sum_add_distrib]

namespace LinearMap

/-- *Coordinates of $`(\alpha \to_0 R) \otimes (\beta \to_0 R)`.* Evaluating the coordinate forms at
{lean}`a` and at {lean}`b` on the two factors and multiplying reads the coefficient of $`(a, b)`. -/
theorem mul'_map_lapply_lapply (t : (α →₀ R) ⊗[R] (β →₀ R)) (a : α) (b : β) :
    LinearMap.mul' R R (TensorProduct.map (FunLike.evalLinearMap R (α →₀ R) a)
        (FunLike.evalLinearMap R (β →₀ R) b) t) =
      finsuppTensorFinsupp' R α β t (a, b) := by
  induction t with
  | tmul x y => simp [finsuppTensorFinsupp'_apply_apply]
  | add x y hx hy => simp [hx, hy]

/-- *A product of linear forms on $`(\alpha \to_0 R) \otimes (\beta \to_0 R)`.* For finite {lean}`α`
and {lean}`β`, the product of two linear forms {lean}`f` and {lean}`g`, evaluated on {lean}`t`, is
the sum over $`(a, b)` of the coefficient of $`(a, b)` in {lean}`t` times $`f(a) \cdot g(b)`. -/
theorem mul'_map_apply_eq_sum [Fintype α] [Fintype β] (f : (α →₀ R) →ₗ[R] R)
    (g : (β →₀ R) →ₗ[R] R) (t : (α →₀ R) ⊗[R] (β →₀ R)) :
    LinearMap.mul' R R (TensorProduct.map f g t) =
      ∑ x : α × β, finsuppTensorFinsupp' R α β t x *
        (f (Finsupp.single x.1 1) * g (Finsupp.single x.2 1)) := by
  induction t with
  | tmul x y =>
    -- Expand `x` and `y` in the standard bases.
    conv_lhs => rw [TensorProduct.map_tmul, LinearMap.mul'_apply, ← Finsupp.univ_sum_single x,
      ← Finsupp.univ_sum_single y]
    simp_rw [← Finsupp.smul_single_one _ (x _), ← Finsupp.smul_single_one _ (y _), map_sum,
      map_smul, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [finsuppTensorFinsupp'_apply_apply, smul_eq_mul, smul_eq_mul]
    ring
  | add x y hx hy => simp [hx, hy, add_mul, Finset.sum_add_distrib]

/-- *The cup product along {lean}`Δ` in coordinates.* For finite {lean}`α` and {lean}`β` and
{lean}`Δ : M → (α →₀ R) ⊗ (β →₀ R)`, the value of $`a \cup b` at {lean}`m` is the sum over $`(p, q)`
of the coefficient of $`(p, q)` in {lean}`Δ m` times $`a(p) \cdot b(q)`. -/
theorem cupProduct_apply_eq_sum [Fintype α] [Fintype β] {M : Type*} [AddCommMonoid M]
    [Module R M] (Δ : M →ₗ[R] (α →₀ R) ⊗[R] (β →₀ R)) (a : (α →₀ R) →ₗ[R] R)
    (b : (β →₀ R) →ₗ[R] R) (m : M) :
    Δ.cupProduct a b m =
      ∑ x : α × β, finsuppTensorFinsupp' R α β (Δ m) x *
        (a (Finsupp.single x.1 1) * b (Finsupp.single x.2 1)) := by
  rw [cupProduct_apply, comp_apply, comp_apply, mul'_map_apply_eq_sum]

/-- *The twisted Leibniz rule of the cup product along {lean}`Δ`.* Let
{lean}`Δ : M → (α →₀ R) ⊗ (β →₀ R)`, let {lean}`d₀`, {lean}`d₁` and {lean}`d₂` be endomorphisms of
{lean}`M`, {lean}`α →₀ R` and {lean}`β →₀ R`, and let {lean}`ε` be an endomorphism of
{lean}`α →₀ R`. The cup products $`a \cup b = \mu \circ (a \otimes b) \circ \Delta` of linear forms
satisfy $`(a \cup b) \circ d_0 = (a \circ d_1) \cup b + (a \circ \varepsilon) \cup (b \circ d_2)`
for all $`a` and $`b` exactly when
$`\Delta \circ d_0 = (d_1 \otimes 1 + \varepsilon \otimes d_2) \circ \Delta`. With {lean}`ε` the
Koszul sign $`(-1)^{|a|}` on a graded basis, this is the graded Leibniz rule of a cup product dual
to a diagonal. -/
theorem cupProduct_comp_eq_iff_comp_eq_rTensor_add_map_comp {M : Type*}
    [AddCommMonoid M] [Module R M] (Δ : M →ₗ[R] (α →₀ R) ⊗[R] (β →₀ R)) (d₀ : M →ₗ[R] M)
    (d₁ ε : (α →₀ R) →ₗ[R] α →₀ R) (d₂ : (β →₀ R) →ₗ[R] β →₀ R) :
    (∀ (a : (α →₀ R) →ₗ[R] R) (b : (β →₀ R) →ₗ[R] R),
        Δ.cupProduct a b ∘ₗ d₀ = Δ.cupProduct (a ∘ₗ d₁) b + Δ.cupProduct (a ∘ₗ ε) (b ∘ₗ d₂)) ↔
      Δ ∘ₗ d₀ = (d₁.rTensor _ + TensorProduct.map ε d₂) ∘ₗ Δ := by
  -- The right side of the Leibniz rule is `μ ∘ (a ⊗ b) ∘ (d₁ ⊗ 1 + ε ⊗ d₂) ∘ Δ`.
  have hR : ∀ (a : (α →₀ R) →ₗ[R] R) (b : (β →₀ R) →ₗ[R] R),
      Δ.cupProduct (a ∘ₗ d₁) b + Δ.cupProduct (a ∘ₗ ε) (b ∘ₗ d₂) =
        mul' R R ∘ₗ TensorProduct.map a b ∘ₗ (d₁.rTensor _ + TensorProduct.map ε d₂) ∘ₗ Δ := by
    intro a b
    refine LinearMap.ext fun c ↦ ?_
    simp only [cupProduct_apply, LinearMap.add_apply, LinearMap.comp_apply, _root_.map_add,
      LinearMap.map_rTensor, TensorProduct.map_map]
  simp_rw [hR, cupProduct_apply, comp_assoc]
  refine ⟨fun h ↦ ?_, fun h a b ↦ by rw [h]⟩
  -- Test the Leibniz rule against the coordinate forms: they read the coefficients of the two
  -- sides of the identity.
  refine LinearMap.ext fun m ↦ (finsuppTensorFinsupp' R α β).injective (Finsupp.ext fun x ↦ ?_)
  have := congr($(h (FunLike.evalLinearMap R (α →₀ R) x.1)
    (FunLike.evalLinearMap R (β →₀ R) x.2)) m)
  simpa only [comp_apply, mul'_map_lapply_lapply, Prod.mk.eta] using this

/-- *The Leibniz rule of the cup product along {lean}`Δ`.* Let {lean}`Δ : M → (α →₀ R) ⊗ (β →₀ R)`
and let {lean}`d₀`, {lean}`d₁` and {lean}`d₂` be endomorphisms of {lean}`M`, {lean}`α →₀ R` and
{lean}`β →₀ R`. The cup products $`a \cup b = \mu \circ (a \otimes b) \circ \Delta` of linear forms
satisfy $`(a \cup b) \circ d_0 = (a \circ d_1) \cup b + a \cup (b \circ d_2)` for all $`a` and $`b`
exactly when $`\Delta \circ d_0 = (d_1 \otimes 1 + 1 \otimes d_2) \circ \Delta`. This is the
untwisted case $`\varepsilon = 1` of
{name}`LinearMap.cupProduct_comp_eq_iff_comp_eq_rTensor_add_map_comp`. -/
theorem cupProduct_comp_eq_iff_comp_eq_rTensor_add_lTensor_comp {M : Type*}
    [AddCommMonoid M] [Module R M] (Δ : M →ₗ[R] (α →₀ R) ⊗[R] (β →₀ R)) (d₀ : M →ₗ[R] M)
    (d₁ : (α →₀ R) →ₗ[R] α →₀ R) (d₂ : (β →₀ R) →ₗ[R] β →₀ R) :
    (∀ (a : (α →₀ R) →ₗ[R] R) (b : (β →₀ R) →ₗ[R] R),
        Δ.cupProduct a b ∘ₗ d₀ = Δ.cupProduct (a ∘ₗ d₁) b + Δ.cupProduct a (b ∘ₗ d₂)) ↔
      Δ ∘ₗ d₀ = (d₁.rTensor _ + d₂.lTensor _) ∘ₗ Δ := by
  simpa only [comp_id, lTensor_def] using
    cupProduct_comp_eq_iff_comp_eq_rTensor_add_map_comp Δ d₀ d₁ id d₂

end LinearMap

/-- *An endomorphism with split coefficients is
$`\operatorname{dA} \otimes 1 + \varepsilon_A \otimes \operatorname{dB}`.* Let
$`e : \iota \simeq \alpha \times \beta`. If the coefficient of $`(p', q')` in the image under
{lean}`d` of the basis vector $`(p, q)` is the coefficient of $`p'` in $`\varepsilon_A(p)` times the
coefficient of $`q'` in $`\operatorname{dB}(q)`, plus the coefficient of $`p'` in
$`\operatorname{dA}(p)` when $`q = q'`, then under the identification of {lean}`ι →₀ R` with
$`(\alpha \to_0 R) \otimes (\beta \to_0 R)` along {lean}`e`, the map {lean}`d` is
$`\operatorname{dA} \otimes 1 + \varepsilon_A \otimes \operatorname{dB}`. This is the form of the
boundary of a product chain complex on bases, with {lean}`εA` the Koszul sign $`(-1)^{|p|}` of the
first factor. -/
theorem domLCongr_trans_finsuppTensorFinsupp'_symm_comp_eq_rTensor_add_map {ι : Type*}
    [DecidableEq β] (e : ι ≃ α × β) (d : (ι →₀ R) →ₗ[R] ι →₀ R)
    (dA εA : (α →₀ R) →ₗ[R] α →₀ R) (dB : (β →₀ R) →ₗ[R] β →₀ R)
    (hd : ∀ p p' q q', d (Finsupp.single (e.symm (p, q)) 1) (e.symm (p', q')) =
      εA (Finsupp.single p 1) p' * dB (Finsupp.single q 1) q' +
        if q = q' then dA (Finsupp.single p 1) p' else 0) :
    ((Finsupp.domLCongr e).trans (finsuppTensorFinsupp' R α β).symm).toLinearMap ∘ₗ d =
      (dA.rTensor (β →₀ R) + TensorProduct.map εA dB) ∘ₗ
        ((Finsupp.domLCongr e).trans (finsuppTensorFinsupp' R α β).symm).toLinearMap := by
  classical
  set Φ := (Finsupp.domLCongr e).trans (finsuppTensorFinsupp' R α β).symm
  -- Compare both sides on basis vectors, coefficient by coefficient after applying `Φ.symm`.
  refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨p, q⟩, rfl⟩ := e.symm.surjective i
  refine Φ.symm.injective (Finsupp.ext fun j ↦ ?_)
  obtain ⟨⟨p', q'⟩, rfl⟩ := e.symm.surjective j
  simp [Φ, hd, finsuppTensorFinsupp'_symm_single_eq_tmul_single_one, Finsupp.single_apply,
    finsuppTensorFinsupp'_apply_apply, Finsupp.domLCongr_apply, add_comm, eq_comm]

/-- *An endomorphism with split coefficients is
$`\operatorname{dA} \otimes 1 + 1 \otimes \operatorname{dB}`.* Let
$`e : \iota \simeq \alpha \times \beta`. If the coefficient of $`(p', q')` in the image under
{lean}`d` of the basis vector $`(p, q)` is the coefficient of $`q'` in $`\operatorname{dB}(q)` when
$`p = p'`, plus the coefficient of $`p'` in $`\operatorname{dA}(p)` when $`q = q'`, then under the
identification of {lean}`ι →₀ R` with $`(\alpha \to_0 R) \otimes (\beta \to_0 R)` along {lean}`e`,
the map {lean}`d` is $`\operatorname{dA} \otimes 1 + 1 \otimes \operatorname{dB}`. This is the form
of the boundary of a product chain complex on bases, without Koszul signs. -/
theorem domLCongr_trans_finsuppTensorFinsupp'_symm_comp_eq_rTensor_add_lTensor {ι : Type*}
    [DecidableEq α] [DecidableEq β] (e : ι ≃ α × β) (d : (ι →₀ R) →ₗ[R] ι →₀ R)
    (dA : (α →₀ R) →ₗ[R] α →₀ R) (dB : (β →₀ R) →ₗ[R] β →₀ R)
    (hd : ∀ p p' q q', d (Finsupp.single (e.symm (p, q)) 1) (e.symm (p', q')) =
      (if p = p' then dB (Finsupp.single q 1) q' else 0) +
        if q = q' then dA (Finsupp.single p 1) p' else 0) :
    ((Finsupp.domLCongr e).trans (finsuppTensorFinsupp' R α β).symm).toLinearMap ∘ₗ d =
      (dA.rTensor (β →₀ R) + dB.lTensor (α →₀ R)) ∘ₗ
        ((Finsupp.domLCongr e).trans (finsuppTensorFinsupp' R α β).symm).toLinearMap := by
  rw [LinearMap.lTensor_def]
  refine domLCongr_trans_finsuppTensorFinsupp'_symm_comp_eq_rTensor_add_map e d dA LinearMap.id dB
    fun p p' q q' ↦ ?_
  rw [hd]
  by_cases h : p = p' <;> simp [h]

/-- *A map with product coefficients is a tensor product of maps.* Let
$`e : \iota \simeq \alpha \times \beta` and $`e' : \iota' \simeq \alpha' \times \beta'`. If the
coefficient of $`(p', q')` in the image under {lean}`d` of the basis vector $`(p, q)` is the
coefficient of $`p'` in $`\operatorname{dA}(p)` times the coefficient of $`q'` in
$`\operatorname{dB}(q)`, then under the identifications of {lean}`ι →₀ R` with
$`(\alpha \to_0 R) \otimes (\beta \to_0 R)` along {lean}`e` and of {lean}`ι' →₀ R` with
{lean}`(α' →₀ R) ⊗[R] (β' →₀ R)` along {lean}`e'`, the map {lean}`d` is
$`\operatorname{dA} \otimes \operatorname{dB}`. This is the form of a chain map between product
chain complexes on bases. -/
theorem domLCongr_trans_finsuppTensorFinsupp'_symm_comp_eq_map {ι ι' : Type*} (e : ι ≃ α × β)
    (e' : ι' ≃ α' × β') (d : (ι →₀ R) →ₗ[R] ι' →₀ R) (dA : (α →₀ R) →ₗ[R] α' →₀ R)
    (dB : (β →₀ R) →ₗ[R] β' →₀ R)
    (hd : ∀ p p' q q', d (Finsupp.single (e.symm (p, q)) 1) (e'.symm (p', q')) =
      dA (Finsupp.single p 1) p' * dB (Finsupp.single q 1) q') :
    ((Finsupp.domLCongr e').trans (finsuppTensorFinsupp' R α' β').symm).toLinearMap ∘ₗ d =
      TensorProduct.map dA dB ∘ₗ
        ((Finsupp.domLCongr e).trans (finsuppTensorFinsupp' R α β).symm).toLinearMap := by
  set Φ := (Finsupp.domLCongr e).trans (finsuppTensorFinsupp' R α β).symm
  set Φ' := (Finsupp.domLCongr e').trans (finsuppTensorFinsupp' R α' β').symm
  -- Compare both sides on basis vectors, coefficient by coefficient after applying `Φ'.symm`.
  refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨p, q⟩, rfl⟩ := e.symm.surjective i
  refine Φ'.symm.injective (Finsupp.ext fun j ↦ ?_)
  obtain ⟨⟨p', q'⟩, rfl⟩ := e'.symm.surjective j
  simp [Φ, Φ', hd, finsuppTensorFinsupp'_symm_single_eq_tmul_single_one,
    finsuppTensorFinsupp'_apply_apply, Finsupp.domLCongr_apply]

end FinsuppTensorFinsupp

section SignReversal

open scoped TensorProduct

variable {R : Type*} [CommRing R] {α β : Type*}

/-- *The coefficients of a tensor product of sign reversals.* The coefficient of $`(q, r)` in the
image of {lean}`t` under the tensor product of the sign reversals {name}`Finsupp.signReversal` on
{lean}`S₁` and on {lean}`S₂` is that of {lean}`t`, multiplied by $`-1` for $`q \in S_1` and by $`-1`
for $`r \in S_2`. -/
theorem finsuppTensorFinsupp'_map_signReversal_apply (S₁ : Set α) [DecidablePred (· ∈ S₁)]
    (S₂ : Set β) [DecidablePred (· ∈ S₂)] (t : (α →₀ R) ⊗[R] (β →₀ R)) (q : α) (r : β) :
    finsuppTensorFinsupp' R α β
        (TensorProduct.map (Finsupp.signReversal R S₁).toLinearMap
          (Finsupp.signReversal R S₂).toLinearMap t) (q, r) =
      ((if q ∈ S₁ then -1 else 1) * (if r ∈ S₂ then -1 else 1) : R) *
        finsuppTensorFinsupp' R α β t (q, r) := by
  induction t with
  | tmul x y =>
    rw [TensorProduct.map_tmul, finsuppTensorFinsupp'_apply_apply,
      finsuppTensorFinsupp'_apply_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      Finsupp.signReversal_apply, Finsupp.signReversal_apply]
    by_cases hq : q ∈ S₁ <;> by_cases hr : r ∈ S₂ <;> simp [hq, hr]
  | add t t' ht ht' => simp only [map_add, add_apply, ht, ht', mul_add]

/-- *The coefficients of $`(\varepsilon \otimes \psi) t` for a sign change {lean}`ε`.* The
coefficient of $`(q, r)` in the image of {lean}`t` under the tensor product of the sign change
{name}`Finsupp.signEquiv` by {lean}`ε` and of {lean}`ψ` is that of $`(1 \otimes \psi) t`, multiplied
by the sign {lean}`ε q`. -/
theorem finsuppTensorFinsupp'_map_signEquiv_apply {β' : Type*} (ε : α → ℤˣ)
    (ψ : (β →₀ R) →ₗ[R] β' →₀ R) (t : (α →₀ R) ⊗[R] (β →₀ R)) (q : α) (r : β') :
    finsuppTensorFinsupp' R α β'
        (TensorProduct.map (Finsupp.signEquiv (A := R) R ε).toLinearMap ψ t) (q, r) =
      ((ε q : ℤ) : R) * finsuppTensorFinsupp' R α β' (ψ.lTensor _ t) (q, r) := by
  induction t with
  | tmul x y =>
    rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, finsuppTensorFinsupp'_apply_apply,
      finsuppTensorFinsupp'_apply_apply, LinearEquiv.coe_toLinearMap, Finsupp.signEquiv_apply,
      zsmul_eq_mul, mul_assoc]
  | add t t' ht ht' => simp only [map_add, add_apply, ht, ht', mul_add]

end SignReversal

section MapRange

open TensorProduct

namespace LinearMap

variable {A : Type*} [CommSemiring A] {N : Type*} [AddCommMonoid N] [Module A N]

/-- Tensoring with {lean}`N` commutes with finitely supported families: if
$`N \otimes P \to N \otimes Q` is injective, then so is
$`N \otimes (\iota \to_0 P) \to N \otimes (\iota \to_0 Q)`. -/
theorem lTensor_mapRange_injective {ι P Q : Type*} [AddCommMonoid P] [Module A P]
    [AddCommMonoid Q] [Module A Q] {f : P →ₗ[A] Q} (hf : Function.Injective (f.lTensor N)) :
    Function.Injective
      ((Finsupp.mapRange.linearMap f : (ι →₀ P) →ₗ[A] ι →₀ Q).lTensor N) := by
  classical
  refine fun t t' ht ↦ (finsuppRight A A N P ι).injective ?_
  ext i
  have hcomm : f ∘ₗ FunLike.evalLinearMap A (ι →₀ P) i =
      FunLike.evalLinearMap A (ι →₀ Q) i ∘ₗ
        (Finsupp.mapRange.linearMap f : (ι →₀ P) →ₗ[A] ι →₀ Q) := by
    ext j x
    simp [Finsupp.single_apply, apply_ite f]
  refine hf ?_
  simpa [finsuppRight_apply, ← lTensor_comp_apply, hcomm] using
    congr((FunLike.evalLinearMap A (ι →₀ Q) i).lTensor N $ht)

end LinearMap

end MapRange
