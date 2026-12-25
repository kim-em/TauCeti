/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Prod.Shear
import Mathlib.RingTheory.Finiteness.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of linear maps on products

This file collects determinant formulas for linear maps, linear equivalences, and bases on
products of modules:

* endomorphisms of $`R \times R` in the standard basis {name}`Module.Basis.finTwoProd` of $`R` and
  their action on wedge products of two linear forms ({forward}`LinearMap.det_finTwoProd`,
  {forward}`LinearMap.det_mul_wedge_finTwoProd`);
* endomorphisms of $`K \times V` fixing the second component
  ({forward}`LinearMap.det_eq_fst_of_snd_eq`);
* block lower triangular endomorphisms of $`M_1 \times M_2`, product and
  {name (full := LinearEquiv.skewProd)}`skewProd` automorphisms, changes between product bases,
  shears, and endomorphisms conjugate by a shear to a block triangular map with involutive diagonal
  blocks.

For two endomorphisms $`A` and $`B` of a finite free module $`M`, the endomorphism
$`(u, w) \mapsto (A u - w, B w - u)` of $`M \times M`, whose kernel is the set of orbits
$`u \mapsto w \mapsto u` of the pair, has determinant $`\det(1 - B \circ A)` times that of the
exchange of factors. It is the derivative of the displacement whose zeros are the orbits of period
two of a map, and $`B \circ A` the derivative of the second iterate.

For $`R \times R`, {forward}`LinearMap.det_finTwoProd` is {name}`Matrix.det_fin_two` read through
the basis {name}`Module.Basis.finTwoProd` of $`R`, giving the Jacobian determinant in the change of
variables formula for maps of the plane $`\mathbb{R} \times \mathbb{R}`, and
{forward}`LinearMap.det_mul_wedge_finTwoProd` is the transformation rule of a two-form on the plane
under pullback.

## Main results

* {forward}`Module.Basis.coe_finTwoProd`: the vectors of the basis {name}`Module.Basis.finTwoProd`
  of $`R`.
* {forward}`Module.Basis.det_finTwoProd_apply`: the determinant of two vectors of $`R \times R` with
  respect to the basis {name}`Module.Basis.finTwoProd` of $`R`.
* {forward}`LinearMap.det_finTwoProd`: the determinant of an endomorphism of $`R \times R`.
* {forward}`LinearMap.det_mul_wedge_finTwoProd`: an endomorphism of $`R \times R` multiplies the
  wedge product of two linear forms by its determinant.
* {forward}`LinearMap.det_eq_fst_of_snd_eq`: the determinant of an endomorphism of $`K \times V`
  fixing the second component.
* {forward}`LinearMap.det_eq_det_mul_det_of_fst_apply_inr`: a block lower triangular endomorphism
  $`(x, y) \mapsto (a x, c x + d y)` of $`M_1 \times M_2` has determinant $`\det a \cdot \det d`,
  and {forward}`LinearMap.det_eq_det_snd_comp_comp_inr` is the case $`a = \operatorname{id}`.
* {forward}`LinearMap.det_comp_inr_eq_det_prod_mul`: for a linear map $`A : R \times M_1 \to M_1`
  with a kernel vector $`w`, $`\det(A \circ \operatorname{inr}) = \det \Psi \cdot w_1` with
  $`\Psi (\xi, a) = (A (a, \xi), \mathcal{l} \xi)` and $`\ell(w_2) = 1`.
* {forward}`LinearEquiv.det_prodCongr`:
  $`\det(\operatorname{prodCongr}(e_1, e_2)) = \det e_1 \cdot \det e_2` for finite free modules;
  this is {name}`LinearMap.det_prodMap` for linear equivalences.
* {forward}`LinearEquiv.det_skewProd`: the same determinant formula for block triangular
  automorphisms, independently of the off-diagonal block.
* {forward}`Module.Basis.det_prod`: changes between product bases have the product determinant.
* {forward}`LinearMap.det_shear`, {forward}`LinearMap.det_coe_shear`: the determinant of a shear is
  one, read as a linear equivalence or as a linear map, including when $`V \times W` has no finite
  basis.
* {forward}`LinearMap.det_eq_one_of_add_smul_eq_of_involutive`: an endomorphism of $`V \times V`
  conjugate by a shear to a block triangular map with an involution on both diagonal blocks has
  determinant one.
* {forward}`Module.End.det_blockTriangular`: the determinant of a block upper triangular
  endomorphism {name}`Module.End.blockTriangular` $`a` $`b` applied to $`x` is
  $`\det a \cdot \det b`.
* {forward}`LinearMap.det_prodMap_sub_prodComm`: the determinant of
  $`(u, w) \mapsto (A u - w, B w - u)` is $`\det(1 - B \circ A)` times that of the exchange of
  factors.
-/

public section

namespace Module.Basis

/-- The basis {lean}`Module.Basis.finTwoProd R` consists of the standard basis vectors $`(1, 0)` and
$`(0, 1)`. -/
theorem coe_finTwoProd (R : Type*) [Semiring R] :
    ⇑(Module.Basis.finTwoProd R) = ![((1 : R), (0 : R)), (0, 1)] := by
  ext i : 1
  fin_cases i <;> simp

/-- The determinant of two vectors {lean}`v` and {lean}`w` of $`R \times R` with respect to the
basis {lean}`Module.Basis.finTwoProd R` is the $`2 \times 2` determinant $`v_1 w_2 - v_2 w_1`. -/
theorem det_finTwoProd_apply {R : Type*} [CommRing R] (v w : R × R) :
    (Module.Basis.finTwoProd R).det ![v, w] = v.1 * w.2 - v.2 * w.1 := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, mul_comm]

end Module.Basis

namespace LinearMap

variable {R : Type*} [CommRing R]

/-- The determinant of an endomorphism of $`R \times R` in terms of the images {lean}`A (1, 0)` and
{lean}`A (0, 1)` of the standard basis vectors. -/
theorem det_finTwoProd (A : (R × R) →ₗ[R] R × R) :
    LinearMap.det A = (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd R), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  ring

/-- An endomorphism {lean}`A` of $`R \times R` multiplies the wedge product $`\kappa \land \alpha`
of two linear forms on $`R \times R`, evaluated on the standard basis vectors $`(1, 0)` and
$`(0, 1)`, by its determinant. -/
theorem det_mul_wedge_finTwoProd (A : (R × R) →ₗ[R] R × R) (κ α : (R × R) →ₗ[R] R) :
    LinearMap.det A * (κ (1, 0) * α (0, 1) - κ (0, 1) * α (1, 0)) =
      κ (A (1, 0)) * α (A (0, 1)) - κ (A (0, 1)) * α (A (1, 0)) := by
  have h (φ : (R × R) →ₗ[R] R) (e : R × R) : φ e = e.1 * φ (1, 0) + e.2 * φ (0, 1) := by
    have he : e = e.1 • ((1, 0) : R × R) + e.2 • ((0, 1) : R × R) := by ext <;> simp
    conv_lhs => rw [he]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [det_finTwoProd, h κ (A (1, 0)), h κ (A (0, 1)), h α (A (1, 0)), h α (A (0, 1))]
  ring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An endomorphism {lean}`B` of $`K \times V` that fixes the second component of every vector has
determinant {lean}`(B (1, 0)).1`: it is block triangular, with diagonal blocks multiplication by
{lean}`(B (1, 0)).1` on the axis $`K \times 0` and the identity on the quotient. -/
theorem det_eq_fst_of_snd_eq (B : K × V →ₗ[K] K × V) (hB : ∀ v, (B v).2 = v.2) :
    LinearMap.det B = (B (1, 0)).1 := by
  set W := LinearMap.ker (LinearMap.snd K K V)
  have hW : W ≤ W.comap B := fun v hv ↦ by
    simp only [W, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.snd_apply, hB] at hv ⊢
    exact hv
  -- On the axis `W = K × 0`, `B` is multiplication by `(B (1, 0)).1`.
  have hR : B.restrict (p := W) (q := W) hW = (B (1, 0)).1 • LinearMap.id := by
    refine LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_
    have hw2 : w.2 = 0 := by simpa only [W, LinearMap.mem_ker, LinearMap.snd_apply] using hw
    have hw' : w = w.1 • ((1 : K), (0 : V)) := Prod.ext (by simp) (by simp [hw2])
    have hB1 : B (1, 0) = ((B (1, 0)).1, 0) := Prod.ext rfl (hB _)
    rw [LinearMap.coe_restrict_apply, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul,
      Submodule.coe_mk]
    conv_lhs => rw [hw']
    rw [map_smul, hB1]
    exact Prod.ext (by simp [mul_comm]) (by simp [hw2])
  -- On the quotient by `W`, `B` is the identity.
  have hQ : W.mapQ W B hW = LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.id_apply, Submodule.Quotient.eq]
    simp [W, hB]
  have hWr : Module.finrank K W = 1 := by
    rw [show W = LinearMap.range (LinearMap.inl K K V) from (LinearMap.range_inl K K V).symm,
      LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  rw [LinearMap.det_eq_det_mul_det (W := W) B hW, hR, hQ, LinearMap.det_id, mul_one,
    LinearMap.det_smul, LinearMap.det_id, mul_one, hWr, pow_one]

end Field

section BlockLowerTriangular

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₂] [Module.Finite R M₂]

/-- *The determinant of a block lower triangular map.* An endomorphism {lean}`g` of
$`M_1 \times M_2` that maps $`0 \times M_2` into itself, $`g(x, y) = (a x, c x + d y)`, has
determinant $`\det a \cdot \det d`, where $`a = \operatorname{fst} \circ g \circ \operatorname{inl}`
and $`d = \operatorname{snd} \circ g \circ \operatorname{inr}` are its diagonal blocks,
independently of the off-diagonal block $`c`. -/
theorem det_eq_det_mul_det_of_fst_apply_inr {g : Module.End R (M₁ × M₂)}
    (hg : ∀ y, (g (0, y)).1 = 0) :
    LinearMap.det g = LinearMap.det (fst R M₁ M₂ ∘ₗ g ∘ₗ inl R M₁ M₂) *
      LinearMap.det (snd R M₁ M₂ ∘ₗ g ∘ₗ inr R M₁ M₂) := by
  classical
  let b₁ := Module.Free.chooseBasis R M₁
  let b₂ := Module.Free.chooseBasis R M₂
  have hmat : LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) g =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ (fst R M₁ M₂ ∘ₗ g ∘ₗ inl R M₁ M₂)) 0
        (LinearMap.toMatrix b₁ b₂ (snd R M₁ M₂ ∘ₗ g ∘ₗ inl R M₁ M₂))
        (LinearMap.toMatrix b₂ b₂ (snd R M₁ M₂ ∘ₗ g ∘ₗ inr R M₁ M₂)) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, hg]
  rw [← LinearMap.det_toMatrix (b₁.prod b₂), hmat, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- An endomorphism $`(x, y) \mapsto (x, c x + d y)` of $`M_1 \times M_2`, whose first component is
the first projection, has the determinant of its lower-right block
$`d = \operatorname{snd} \circ g \circ \operatorname{inr}`. -/
theorem det_eq_det_snd_comp_comp_inr {g : Module.End R (M₁ × M₂)}
    (hg : ∀ z, (g z).1 = z.1) :
    LinearMap.det g = LinearMap.det (snd R M₁ M₂ ∘ₗ g ∘ₗ inr R M₁ M₂) := by
  rw [det_eq_det_mul_det_of_fst_apply_inr fun y ↦ hg (0, y)]
  have : fst R M₁ M₂ ∘ₗ g ∘ₗ inl R M₁ M₂ = LinearMap.id := LinearMap.ext fun x ↦ hg (x, 0)
  rw [this, LinearMap.det_id, one_mul]

/-- *The determinant of the restriction to a factor along a kernel vector.* Let
$`A : R \times M_1 \to M_1` be linear, {lean}`w` a vector in its kernel and {lean}`ℓ` a linear form
with {lean}`ℓ w.2 = 1`. Then the restriction {lean}`A ∘ₗ LinearMap.inr R R M₁` of {lean}`A` to
{lean}`M₁` has determinant $`\det \Psi \cdot w_1`, where
$`\Psi (\xi, a) = (A (a, \xi), \mathcal{l} \xi)`. With {lean}`A` the derivative of a family of maps
at a zero and {lean}`w` the velocity of a curve of zeros, this compares the Jacobian of a member of
the family with the parameter velocity of the curve. -/
theorem det_comp_inr_eq_det_prod_mul (A : R × M₁ →ₗ[R] M₁) (ℓ : M₁ →ₗ[R] R)
    {w : R × M₁} (hw : A w = 0) (hℓ : ℓ w.2 = 1) :
    LinearMap.det (A ∘ₗ inr R R M₁) =
      LinearMap.det ((A ∘ₗ (LinearEquiv.prodComm R M₁ R).toLinearMap).prod (ℓ ∘ₗ fst R M₁ R)) *
        w.1 := by
  set Ψ := (A ∘ₗ (LinearEquiv.prodComm R M₁ R).toLinearMap).prod (ℓ ∘ₗ fst R M₁ R)
  -- `K (ξ, a) = (ξ + a w.2, a w.1)`, so that `Ψ ∘ K (ξ, a) = (A (0, ξ), ℓ ξ + a)`.
  set K : Module.End R (M₁ × R) := (fst R M₁ R + (snd R M₁ R).smulRight w.2).prod
    ((snd R M₁ R).smulRight w.1)
  have hAw (ξ : M₁) (a : R) : A (a • w.1, ξ + a • w.2) = A (0, ξ) := by
    rw [show ((a • w.1, ξ + a • w.2) : R × M₁) = (0, ξ) + a • w by ext <;> simp [add_comm],
      map_add, map_smul, hw, smul_zero, add_zero]
  have hA0 (a : R) : A (a • w.1, a • w.2) = 0 := by
    simpa only [zero_add, Prod.mk_zero_zero, map_zero] using hAw 0 a
  have hΨK : LinearMap.det (Ψ ∘ₗ K) = LinearMap.det (A ∘ₗ inr R R M₁) := by
    rw [det_eq_det_mul_det_of_fst_apply_inr fun a ↦ by simpa [Ψ, K] using hA0 a]
    have h₁ : fst R M₁ R ∘ₗ (Ψ ∘ₗ K) ∘ₗ inl R M₁ R = A ∘ₗ inr R R M₁ :=
      LinearMap.ext fun ξ ↦ by simp [Ψ, K]
    have h₂ : snd R M₁ R ∘ₗ (Ψ ∘ₗ K) ∘ₗ inr R M₁ R = LinearMap.id :=
      LinearMap.ext fun a ↦ by simp [Ψ, K, hℓ]
    rw [h₁, h₂, LinearMap.det_id, mul_one]
  -- Conjugated by the swap of factors, `K` becomes lower triangular with diagonal `(w.1, 1)`.
  have hK : LinearMap.det K = w.1 := by
    set σ := LinearEquiv.prodComm R M₁ R
    rw [← LinearMap.det_conj K σ,
      det_eq_det_mul_det_of_fst_apply_inr fun ξ ↦ by simp [σ, K]]
    have h₁ : fst R R M₁ ∘ₗ (σ.toLinearMap ∘ₗ K ∘ₗ σ.symm.toLinearMap) ∘ₗ inl R R M₁ =
        w.1 • LinearMap.id :=
      LinearMap.ext fun a ↦ by simp [σ, K, mul_comm]
    have h₂ : snd R R M₁ ∘ₗ (σ.toLinearMap ∘ₗ K ∘ₗ σ.symm.toLinearMap) ∘ₗ inr R R M₁ =
        LinearMap.id :=
      LinearMap.ext fun ξ ↦ by simp [σ, K]
    rw [h₁, h₂]
    simp
  rw [← hΨK, LinearMap.det_comp, hK]

end BlockLowerTriangular

end LinearMap

namespace LinearEquiv

section CommRing

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₂] [Module.Finite R M₂]

/-- The determinant of a product of linear automorphisms of finite free modules is the product of
their determinants. -/
@[simp]
theorem det_prodCongr (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) :
    (e₁.prodCongr e₂).det = e₁.det * e₂.det := by
  ext
  simp [coe_det, LinearMap.det_prodMap]

/-- The determinant of a block triangular linear automorphism is the product of the
determinants of its diagonal blocks. -/
@[simp]
theorem det_skewProd (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) (f : M₁ →ₗ[R] M₂) :
    (e₁.skewProd e₂ f).det = e₁.det * e₂.det := by
  apply Units.ext
  simp only [coe_det, Units.val_mul]
  rw [LinearMap.det_eq_det_mul_det_of_fst_apply_inr fun y ↦ by simp [LinearEquiv.skewProd_apply]]
  exact congrArg₂ (· * ·)
    (congrArg _ (LinearMap.ext fun x ↦ by simp [LinearEquiv.skewProd_apply]))
    (congrArg _ (LinearMap.ext fun x ↦ by simp [LinearEquiv.skewProd_apply]))

end CommRing

end LinearEquiv

namespace Module.Basis

variable {R E F ι κ : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The determinant of a change between product bases is the product of the two factor
change-of-basis determinants. -/
theorem det_prod (b b' : Basis ι R E) (c c' : Basis κ R F) :
    (b.prod c).det (b'.prod c') = b.det b' * c.det c' := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply]
  have he : (b.prod c).toMatrix (b'.prod c') =
      Matrix.fromBlocks (b.toMatrix b') 0 0 (c.toMatrix c') := by
    ext i j
    cases i <;> cases j <;>
      simp [Basis.toMatrix_apply]
  rw [he, Matrix.det_fromBlocks_zero₂₁]

end Module.Basis

namespace LinearMap

/-- The determinant of a shear, read as a linear map, is one, including when the product has no
finite basis. -/
@[simp]
theorem det_coe_shear {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (s : W →ₗ[R] V) :
    LinearMap.det (s.shear : (V × W) →ₗ[R] (V × W)) = 1 := by
  by_contra h
  -- A determinant other than one forces `P` to be finite and free.
  let P := V × W
  have : Module.Free R P := free_of_det_ne_one h
  have : Module.Finite R P := finite_of_det_ne_one h
  let f : P →ₗ[R] P := inl R V W ∘ₗ s ∘ₗ snd R V W
  -- Over the finite free module `P`, swapping factors makes the shear by `f` block triangular.
  let c := LinearEquiv.prodComm R P P
  have hc : f.shear =
      (c.symm.trans ((LinearEquiv.refl R P).skewProd (LinearEquiv.refl R P) f)).trans c := by
    ext p <;> simp [c, LinearEquiv.skewProd_apply]
  have hf : f.shear.det = 1 := by simp [hc, LinearEquiv.det_skewProd]
  -- Swapping the two W coordinates moves the shear from different copies of P to one copy.
  let e : (P × P) ≃ₗ[R] (P × P) :=
    { toFun := fun p ↦ ((p.1.1, p.2.2), (p.2.1, p.1.2))
      invFun := fun p ↦ ((p.1.1, p.2.2), (p.2.1, p.1.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he : (e.symm.trans f.shear).trans e = s.shear.prodCongr (LinearEquiv.refl R P) := by
    ext p <;> simp [e, f, P]
  have hd := LinearEquiv.det_conj f.shear e
  rw [he, LinearEquiv.det_prodCongr, hf] at hd
  exact h (by simpa using congrArg Units.val hd)

/-- The determinant of a shear is one, including when the product has no finite basis. -/
@[simp]
theorem det_shear {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (s : W →ₗ[R] V) : s.shear.det = 1 :=
  Units.ext (by simp)

/-- *The shear determinant argument.* If {lean}`e` is a linear involution of a free module {lean}`V`
and, with $`w = v_1 + \tau v_2`, $`(L v)_1 + \tau (L v)_2 = e w` and $`(L v)_2 = e v_2 + K w`, then
the shear by {lean}`τ` conjugates {lean}`L` to a block triangular map with diagonal blocks
{lean}`e`, {lean}`e`, so $`\det L = 1`. -/
theorem det_eq_one_of_add_smul_eq_of_involutive {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Free R V] (e : V ≃ₗ[R] V) (he : ∀ x, e (e x) = x) (τ : R)
    (K : V →ₗ[R] V) (L : (V × V) →ₗ[R] (V × V))
    (h₁ : ∀ v, (L v).1 + τ • (L v).2 = e (v.1 + τ • v.2))
    (h₂ : ∀ v, (L v).2 = e v.2 + K (v.1 + τ • v.2)) :
    LinearMap.det L = 1 := by
  by_cases hV : Module.Finite R V
  · set S := (τ • LinearMap.id : V →ₗ[R] V).shear
    have hcomm : S.toLinearMap ∘ₗ L = (e.skewProd e K).toLinearMap ∘ₗ S.toLinearMap := by
      refine LinearMap.ext fun v ↦ Prod.ext ?_ ?_
      · simp [S, LinearEquiv.skewProd_apply, h₁]
      · simp [S, LinearEquiv.skewProd_apply, h₂]
    have hdet := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_coe_shear, one_mul, mul_one,
      ← LinearEquiv.coe_det, LinearEquiv.det_skewProd] at hdet
    rw [hdet, ← LinearEquiv.det_trans, show e.trans e = .refl R V from LinearEquiv.ext he,
      LinearEquiv.det_refl, Units.val_one]
  · exact det_eq_one_of_not_module_finite
      (fun _ ↦ hV (.of_surjective _ (fst_surjective (M₂ := V)))) L

end LinearMap

namespace Module.End

/-- The determinant of a block upper triangular endomorphism $`(v, w) \mapsto (a v + x w, b w)` is
$`\det a \cdot \det b`, independent of the off-diagonal block {lean}`x`. -/
@[simp]
theorem det_blockTriangular {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Free R V] [Module.Finite R V] [Module.Free R W]
    [Module.Finite R W] (a : Module.End R V) (b : Module.End R W) (x : W →ₗ[R] V) :
    LinearMap.det (a.blockTriangular b x) = LinearMap.det a * LinearMap.det b := by
  let c : (W × V) ≃ₗ[R] (V × W) := LinearEquiv.prodComm R W V
  let M : Module.End R (W × V) := c.symm.toLinearMap ∘ₗ a.blockTriangular b x ∘ₗ c.toLinearMap
  rw [← LinearMap.det_conj (a.blockTriangular b x) c.symm, LinearEquiv.symm_symm]
  have hfst : ∀ v : V, (M (0, v)).1 = 0 := fun v ↦ by simp [M, c]
  rw [LinearMap.det_eq_det_mul_det_of_fst_apply_inr hfst, mul_comm]
  have h1 : LinearMap.fst R W V ∘ₗ M ∘ₗ LinearMap.inl R W V = b :=
    LinearMap.ext fun w ↦ by simp [M, c]
  have h2 : LinearMap.snd R W V ∘ₗ M ∘ₗ LinearMap.inr R W V = a :=
    LinearMap.ext fun v ↦ by simp [M, c]
  rw [h1, h2]

end Module.End

namespace LinearMap

/-- *The determinant of $`(u, w) \mapsto (A u - w, B w - u)`* is $`\det(1 - B \circ A)` times the
determinant of the exchange of the two factors, which is $`\pm1`. The shear
$`(x, y) \mapsto (x, y + B x)` and the exchange carry the map to the block triangular map
$`(u, w) \mapsto (-u + A w, (B \circ A - 1) w)`.
-/
theorem det_prodMap_sub_prodComm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (A B : M →ₗ[R] M) :
    (A.prodMap B - (LinearEquiv.prodComm R M M : M × M →ₗ[R] M × M)).det =
      (LinearEquiv.prodComm R M M : M × M →ₗ[R] M × M).det * (1 - B ∘ₗ A).det := by
  set c : Module.End R (M × M) := (LinearEquiv.prodComm R M M : M × M →ₗ[R] M × M)
  set L : Module.End R (M × M) :=
    ((LinearEquiv.refl R M).skewProd (LinearEquiv.refl R M) B : M × M →ₗ[R] M × M)
  have hL : L.det = 1 := by
    rw [← LinearEquiv.coe_det, LinearEquiv.det_skewProd, LinearEquiv.det_refl]
    simp
  -- The shear and the exchange make the map block triangular.
  have hblock : L ∘ₗ (A.prodMap B - c) ∘ₗ c =
      Module.End.blockTriangular (-1 : Module.End R M) (B ∘ₗ A - 1) A := by
    refine LinearMap.ext fun z ↦ Prod.ext ?_ ?_ <;>
      simp only [L, c, coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.prodComm_apply, LinearMap.sub_apply, prodMap_apply, Prod.fst_swap,
        Prod.snd_swap, Prod.swap_swap, LinearEquiv.skewProd_apply, Prod.fst_sub,
        LinearEquiv.refl_apply, Prod.snd_sub, map_sub, Module.End.blockTriangular_apply,
        LinearMap.neg_apply, one_apply_eq_self] <;>
      abel
  have hneg : (B ∘ₗ A - 1).det = (-1 : Module.End R M).det * (1 - B ∘ₗ A).det := by
    rw [← det_comp]
    congr 1
    ext
    simp
  have hdet : (A.prodMap B - c).det * c.det = (1 - B ∘ₗ A).det := by
    have h := congrArg LinearMap.det hblock
    simp only [det_comp, hL, one_mul, Module.End.det_blockTriangular, hneg] at h
    rw [h, ← mul_assoc, ← det_comp,
      show (-1 : Module.End R M) ∘ₗ (-1) = 1 from LinearMap.ext fun _ ↦ by simp,
      Module.End.one_eq_id, det_id, one_mul]
  -- Swapping the factors twice is the identity, so `det c * det c = det (c ∘ₗ c) = 1`.
  have hcc : c.det * c.det = 1 := by
    rw [← det_comp, show c ∘ₗ c = LinearMap.id from LinearMap.ext fun z ↦ by simp [c], det_id]
  rw [← hdet]
  calc (A.prodMap B - c).det = (A.prodMap B - c).det * (c.det * c.det) := by rw [hcc, mul_one]
    _ = c.det * ((A.prodMap B - c).det * c.det) := mul_left_comm _ _ _

end LinearMap
