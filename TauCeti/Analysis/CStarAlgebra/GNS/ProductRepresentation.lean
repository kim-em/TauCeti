/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import TauCeti.Algebra.Algebra.Bilinear
public import TauCeti.Algebra.Star.TensorProductLift
public import TauCeti.Analysis.CStarAlgebra.GNS.RightRepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The product representation of a tracial functional

Let $`f` be a tracial positive functional on a possibly nonunital C⋆-algebra $`A`, with GNS
representation $`\pi_f` and right representation $`\pi_f^{\mathrm{op}}` of $`A^{mop}` on the GNS
space $`L^2(A, f)` ({module}`TauCeti.Analysis.CStarAlgebra.GNS.RightRepresentation`). The two
representations commute, so they combine to the star homomorphism
{forward}`PositiveLinearMap.gnsProductNonUnitalStarAlgHom` of the algebraic tensor product
$`A \otimes A^{mop}`,
$`a \otimes b^{\mathrm{op}} \mapsto \pi_f(a) \pi_f^{\mathrm{op}}(b^{\mathrm{op}})`, which acts on
classes by $`[c] \mapsto [a c b]`.

The _tensor functional_ {forward}`PositiveLinearMap.gnsTensorFunctional` is the linear functional
$`\mu_f(a \otimes b^{\mathrm{op}}) = f(a b)` on $`A \otimes A^{mop}`, that is $`f` composed with the
multiplication map {name}`TauCeti.LinearMap.mulUnop'`, $`A \otimes A^{mop} \to A`
({module}`TauCeti.Algebra.Algebra.Bilinear`,
{forward}`PositiveLinearMap.gnsTensorFunctional_apply`). It is defined for every positive
functional. For tracial $`f`, $`\mu_f(s^\star t) = f((m(s))^\star m(t))` with $`m` the
multiplication map ({forward}`PositiveLinearMap.gnsTensorFunctional_star_mul`), so $`\mu_f` is
positive ({forward}`PositiveLinearMap.gnsTensorFunctional_star_mul_self_nonneg`).

For unital $`A`, the product representation is unital,
{forward}`PositiveLinearMap.gnsProductStarAlgHom`, and $`\mu_f` is its vector functional at the GNS
vector $`\Omega = [1]`,
$`\mu_f(t) = \langle \Omega, (\pi_f \times \pi_f^{\mathrm{op}})(t) \Omega \rangle`
({forward}`PositiveLinearMap.gnsTensorFunctional_eq_inner`). Hence $`\mu_f(1) = f 1` and
$`\mu_f(t^\star t) = \|(\pi_f \times \pi_f^{\mathrm{op}})(t) \Omega\|^2`.

On classes,
$`(\pi_f \times \pi_f^{\mathrm{op}})(t)[c] = [\operatorname{mulLeftRight}_{\mathbb{C}, A}(t)(c)]`,
with {name}`AlgHom.mulLeftRight` over $`\mathbb{C}` and $`A`,
({forward}`PositiveLinearMap.gnsProductNonUnitalStarAlgHom_apply_toGNS`). Hence, for a faithful
trace on a finite-dimensional $`A`, the product representation is bijective when
$`\operatorname{mulLeftRight}_{\mathbb{C}, A}` is
({forward}`PositiveLinearMap.gnsProductNonUnitalStarAlgHom_bijective`).

## References

* N. P. Brown, _Invariant means and finite representation theory of C⋆-algebras_, Mem. Amer. Math.
  Soc. 184 (2006), §3.1, for the tensor functional $`a \otimes b^{\mathrm{op}} \mapsto \tau(a b)` of
  a tracial state.
-/

public section

open scoped InnerProductSpace ComplexOrder TensorProduct
open MulOpposite

namespace PositiveLinearMap

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (f : A →ₚ[ℂ] ℂ)

/-- *The product representation* of a tracial positive functional: the star homomorphism
$`\pi_f \times \pi_f^{\mathrm{op}} : A \otimes A^{mop} \to B(L^2(A, f))`,
$`a \otimes b^{\mathrm{op}} \mapsto \pi_f(a) \pi_f^{\mathrm{op}}(b^{\mathrm{op}})`, on the algebraic
tensor product. -/
noncomputable def gnsProductNonUnitalStarAlgHom (hf : ∀ a b, f (a * b) = f (b * a)) :
    A ⊗[ℂ] Aᵐᵒᵖ →⋆ₙₐ[ℂ] (f.GNS →L[ℂ] f.GNS) :=
  Algebra.TensorProduct.liftNonUnitalStarAlgHom f.gnsNonUnitalStarAlgHom
    (f.gnsRightNonUnitalStarAlgHom hf)
    (f.commute_gnsNonUnitalStarAlgHom_gnsRightNonUnitalStarAlgHom hf)

@[simp]
theorem gnsProductNonUnitalStarAlgHom_tmul (hf : ∀ a b, f (a * b) = f (b * a)) (a : A)
    (b : Aᵐᵒᵖ) :
    f.gnsProductNonUnitalStarAlgHom hf (a ⊗ₜ b) =
      f.gnsNonUnitalStarAlgHom a * f.gnsRightNonUnitalStarAlgHom hf b :=
  Algebra.TensorProduct.liftNonUnitalStarAlgHom_tmul _ a b

/-- The product representation acts on classes by two-sided multiplication:
$`(\pi_f \times \pi_f^{\mathrm{op}})(a \otimes b^{\mathrm{op}})[c] = [a c b]`. -/
theorem gnsProductNonUnitalStarAlgHom_tmul_apply_toGNS (hf : ∀ a b, f (a * b) = f (b * a))
    (a b c : A) :
    f.gnsProductNonUnitalStarAlgHom hf (a ⊗ₜ op b) (f.toGNS c) = f.toGNS (a * c * b) := by
  simp [mul_assoc]

/-- *The tensor functional* $`\mu_f` of a positive functional {lean}`f`: the linear functional on
$`A \otimes A^{mop}` with $`\mu_f(a \otimes b^{\mathrm{op}}) = f(a b)`, that is, {lean}`f` composed
with multiplication $`A \otimes A^{mop} \to A`. -/
noncomputable def gnsTensorFunctional : A ⊗[ℂ] Aᵐᵒᵖ →ₗ[ℂ] ℂ :=
  (f : A →ₗ[ℂ] ℂ) ∘ₗ TauCeti.LinearMap.mulUnop' ℂ A

omit [StarOrderedRing A] in
/-- The tensor functional is {lean}`f` composed with the multiplication map:
$`\mu_f(t) = f(m(t))` for every tensor {lean}`t`. -/
theorem gnsTensorFunctional_apply (t : A ⊗[ℂ] Aᵐᵒᵖ) :
    f.gnsTensorFunctional t = f (TauCeti.LinearMap.mulUnop' ℂ A t) :=
  (rfl)

omit [StarOrderedRing A] in
/-- The tensor functional on elementary tensors: $`\mu_f(a \otimes b^{\mathrm{op}}) = f(a b)`. -/
@[simp]
theorem gnsTensorFunctional_tmul (a : A) (b : Aᵐᵒᵖ) :
    f.gnsTensorFunctional (a ⊗ₜ b) = f (a * b.unop) := by
  rw [gnsTensorFunctional_apply, TauCeti.LinearMap.mulUnop'_tmul]

omit [StarOrderedRing A] in
/-- For tracial {lean}`f`, the tensor functional at $`s^\star t` is {lean}`f` at
$`(m(s))^\star m(t)`, for $`m` the multiplication map $`A \otimes A^{mop} \to A`. -/
theorem gnsTensorFunctional_star_mul (hf : ∀ a b, f (a * b) = f (b * a))
    (s t : A ⊗[ℂ] Aᵐᵒᵖ) :
    f.gnsTensorFunctional (star s * t) =
      f (star (TauCeti.LinearMap.mulUnop' ℂ A s) * TauCeti.LinearMap.mulUnop' ℂ A t) := by
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' => simp [star_add, add_mul, hs, hs']
  | tmul a b =>
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [mul_add, map_add, ht, ht']
    | tmul a' b' => simpa [mul_assoc] using hf (star a * a' * b'.unop) (star b.unop)

/-- For tracial {lean}`f`, the tensor functional is positive: $`0 \le \mu_f(t^\star t)`. -/
theorem gnsTensorFunctional_star_mul_self_nonneg (hf : ∀ a b, f (a * b) = f (b * a))
    (t : A ⊗[ℂ] Aᵐᵒᵖ) : 0 ≤ f.gnsTensorFunctional (star t * t) := by
  rw [f.gnsTensorFunctional_star_mul hf]
  exact f.map_nonneg (star_mul_self_nonneg _)

end NonUnital

section Unital

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)

/-- The product representation of a tracial functional on a unital C⋆-algebra is unital. -/
@[simp]
theorem gnsProductNonUnitalStarAlgHom_one (hf : ∀ a b, f (a * b) = f (b * a)) :
    f.gnsProductNonUnitalStarAlgHom hf 1 = 1 :=
  f.gns_continuousLinearMap_ext fun c ↦ by simp [Algebra.TensorProduct.one_def]

/-- *The unital product representation* of a tracial positive functional on a unital C⋆-algebra:
$`\pi_f \times \pi_f^{\mathrm{op}}` as a unital star homomorphism
$`A \otimes A^{mop} \to B(L^2(A, f))`. -/
noncomputable def gnsProductStarAlgHom (hf : ∀ a b, f (a * b) = f (b * a)) :
    A ⊗[ℂ] Aᵐᵒᵖ →⋆ₐ[ℂ] (f.GNS →L[ℂ] f.GNS) :=
  { f.gnsProductNonUnitalStarAlgHom hf with
    map_one' := f.gnsProductNonUnitalStarAlgHom_one hf
    commutes' r := by simp [Algebra.algebraMap_eq_smul_one] }

@[simp]
theorem coe_gnsProductStarAlgHom (hf : ∀ a b, f (a * b) = f (b * a)) :
    ⇑(f.gnsProductStarAlgHom hf) = f.gnsProductNonUnitalStarAlgHom hf :=
  (rfl)

/-- The unital product representation has underlying non-unital star homomorphism
{name}`gnsProductNonUnitalStarAlgHom`. -/
@[simp]
theorem toNonUnitalStarAlgHom_gnsProductStarAlgHom (hf : ∀ a b, f (a * b) = f (b * a)) :
    (f.gnsProductStarAlgHom hf).toNonUnitalStarAlgHom =
      f.gnsProductNonUnitalStarAlgHom hf :=
  (rfl)

/-- For tracial {lean}`f`, the tensor functional is the vector functional of the product
representation at the GNS vector:
$`\mu_f(t) = \langle \Omega, (\pi_f \times \pi_f^{\mathrm{op}})(t) \Omega \rangle`. -/
theorem gnsTensorFunctional_eq_inner (hf : ∀ a b, f (a * b) = f (b * a)) (t : A ⊗[ℂ] Aᵐᵒᵖ) :
    f.gnsTensorFunctional t =
      ⟪f.gnsVector, f.gnsProductNonUnitalStarAlgHom hf t f.gnsVector⟫_ℂ := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp [ht, ht', inner_add_right]
  | tmul a b => simp

omit [StarOrderedRing A] in
/-- The tensor functional takes the value {lean}`f 1` at the unit, so it is normalized for a
state. -/
@[simp]
theorem gnsTensorFunctional_one : f.gnsTensorFunctional 1 = f 1 := by
  simp [Algebra.TensorProduct.one_def]

/-- For tracial {lean}`f`, the tensor functional at $`t^\star t` is the squared norm of
$`(\pi_f \times \pi_f^{\mathrm{op}})(t) \Omega`. -/
theorem gnsTensorFunctional_star_mul_self (hf : ∀ a b, f (a * b) = f (b * a))
    (t : A ⊗[ℂ] Aᵐᵒᵖ) :
    f.gnsTensorFunctional (star t * t) =
      (‖f.gnsProductNonUnitalStarAlgHom hf t f.gnsVector‖ ^ 2 : ℝ) := by
  simp [f.gnsTensorFunctional_eq_inner hf, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]

/-- On GNS classes, the product representation acts as {name}`AlgHom.mulLeftRight`:
$`(\pi_f \times \pi_f^{\mathrm{op}})(t)[c] = [t \cdot c]`, where $`a \otimes b^{\mathrm{op}}` acts
by $`c \mapsto a c b`. -/
theorem gnsProductNonUnitalStarAlgHom_apply_toGNS (hf : ∀ a b, f (a * b) = f (b * a))
    (t : A ⊗[ℂ] Aᵐᵒᵖ) (c : A) :
    f.gnsProductNonUnitalStarAlgHom hf t (f.toGNS c) =
      f.toGNS (AlgHom.mulLeftRight ℂ A t c) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [← op_unop b, gnsProductNonUnitalStarAlgHom_tmul_apply_toGNS, AlgHom.mulLeftRight_apply,
      unop_op]
  | add t t' ht ht' =>
    rw [map_add, add_apply, ht, ht', map_add, LinearMap.add_apply, map_add]

/-- The product representation of a faithful trace on a finite-dimensional C⋆-algebra {lean}`A` is
bijective when {lean}`(AlgHom.mulLeftRight ℂ A : A ⊗[ℂ] Aᵐᵒᵖ →ₐ[ℂ] Module.End ℂ A)` is bijective
(for instance, when {lean}`A` is Azumaya over $`\mathbb{C}`). -/
theorem gnsProductNonUnitalStarAlgHom_bijective [FiniteDimensional ℂ A]
    (hf : ∀ a b, f (a * b) = f (b * a)) (hfaith : ∀ a, f (star a * a) = 0 → a = 0)
    (hA : Function.Bijective (AlgHom.mulLeftRight ℂ A)) :
    Function.Bijective (f.gnsProductNonUnitalStarAlgHom hf) := by
  -- Through the GNS class map, the product representation is `AlgHom.mulLeftRight ℂ A`.
  have hT := f.toGNS_bijective_of_finiteDimensional hfaith
  set e := LinearEquiv.ofBijective f.toGNS.toLinearMap hT
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ ?_, fun S ↦ ?_⟩
  · refine hA.1 ((map_zero (AlgHom.mulLeftRight ℂ A)).symm ▸ LinearMap.ext fun c ↦ hT.1 ?_)
    rw [← f.gnsProductNonUnitalStarAlgHom_apply_toGNS hf, ht]
    simp
  · obtain ⟨t, ht⟩ := hA.2 (e.symm.toLinearMap ∘ₗ (S : f.GNS →ₗ[ℂ] f.GNS) ∘ₗ e.toLinearMap)
    refine ⟨t, ContinuousLinearMap.ext fun x ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hT.2 x
    rw [f.gnsProductNonUnitalStarAlgHom_apply_toGNS hf, ht]
    exact e.apply_symm_apply _

end Unital

end PositiveLinearMap
