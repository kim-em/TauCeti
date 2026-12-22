/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Coop
public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.Coalgebra.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew-Hopf pairings

A skew-Hopf pairing of bialgebras $`A` and $`B` over $`R` is a bilinear form
$`\varphi : A \times B \to R` with

* $`\varphi(1, b) = \varepsilon(b)` and $`\varphi(a, 1) = \varepsilon(a)`;
* $`\varphi(a a', b) = \Sigma \varphi(a', b_1) \varphi(a, b_2)`;
* $`\varphi(a, b b') = \Sigma \varphi(a_1, b) \varphi(a_2, b')`.

Equivalently, $`\varphi` is a Hopf pairing of $`A` with the co-opposite of $`B`. This is the datum
along which the Drinfeld double of $`A` and $`B` is formed (Heckenberger, §4.1, following Joseph's
book). Heckenberger also lists $`\varphi(S a, b) = \varphi(a, S^{-1} b)` among the axioms; the
double does not use it, and it is not required here.

When $`B` is a Hopf algebra, $`(a, b) \mapsto \varphi(a, S b)` is a two-sided convolution inverse of
$`\varphi`
({forward (full := TauCeti.SkewHopfPairing.sum_apply_mul_apply_antipode)}`SkewHopfPairing.sum_apply_mul_apply_antipode`,
{forward (full := TauCeti.SkewHopfPairing.sum_apply_antipode_mul_apply)}`SkewHopfPairing.sum_apply_antipode_mul_apply`).

The pairing makes $`A` a module algebra in two ways, by contracting one leg of the coproduct of
$`A` against $`B`:

* $`b \rightharpoonup a = \Sigma a_1 \varphi(a_2, b)`, a module algebra over the co-opposite of $`B`
  ({forward (full := TauCeti.SkewHopfPairing.contractRight)}`SkewHopfPairing.contractRight`). This
  is the convolution action ({name}`TauCeti.Comodule.convolutionAction`) on the regular comodule
  $`A`, pulled back along the algebra map $`b \mapsto \varphi(\cdot, b)` into the convolution dual
  of $`A` ({forward (full := TauCeti.SkewHopfPairing.toConvAlgHom)}`SkewHopfPairing.toConvAlgHom`);
* $`b \cdot a = \Sigma \varphi(a_1, S b) a_2`, a module algebra over $`B` when $`B` is a Hopf
  algebra ({forward (full := TauCeti.SkewHopfPairing.contractLeft)}`SkewHopfPairing.contractLeft`).

The two actions commute, so together they make $`A` a module algebra over $`B \otimes B^{cop}`
({forward (full := TauCeti.SkewHopfPairing.contractBoth)}`SkewHopfPairing.contractBoth`), with
$`(x \otimes z) \cdot a = \Sigma \varphi(a_1, S x) a_2 \varphi(a_3, z)`. This is the action through
which the double of $`A` and $`B` embeds in a smash product.

## Main definitions

* {forward}`TauCeti.SkewHopfPairing` $`R` $`A` $`B`: skew-Hopf pairings of $`A` and $`B`.
* {forward}`TauCeti.SkewHopfPairing.toConvAlgHom`: the algebra map $`b \mapsto \varphi(\cdot, b)`
  from $`B` into the convolution algebra of the linear dual of $`A`.
* {forward}`TauCeti.SkewHopfPairing.contractRight`, {forward}`TauCeti.SkewHopfPairing.contractLeft`
  and {forward}`TauCeti.SkewHopfPairing.contractBoth`: the module algebra structures on $`A`
  described above.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra

namespace TauCeti

section

variable (R A B : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B]

/-- A skew-Hopf pairing of bialgebras {lean}`A` and {lean}`B`: a bilinear form $`\varphi` with
$`\varphi(1, b) = \varepsilon(b)`, $`\varphi(a, 1) = \varepsilon(a)`,
$`\varphi(a a', b) = \Sigma \varphi(a', b_1) \varphi(a, b_2)` and
$`\varphi(a, b b') = \Sigma \varphi(a_1, b) \varphi(a_2, b')`. -/
structure SkewHopfPairing where
  /-- The underlying bilinear form. -/
  toLinearMap : A →ₗ[R] B →ₗ[R] R
  /-- Pairing with the unit of {lean}`A` is the counit of {lean}`B`. -/
  one_left : ∀ b, toLinearMap 1 b = counit b
  /-- Pairing with the unit of {lean}`B` is the counit of {lean}`A`. -/
  one_right : ∀ a, toLinearMap a 1 = counit a
  /-- A product in {lean}`A` pairs with the reversed coproduct of {lean}`B`. -/
  mul_left : ∀ a a' b, toLinearMap (a * a') b =
    LinearMap.mul' R R (TensorProduct.map (toLinearMap a') (toLinearMap a) (comul b))
  /-- A product in {lean}`B` pairs with the coproduct of {lean}`A`. -/
  mul_right : ∀ a b b', toLinearMap a (b * b') =
    LinearMap.mul' R R (TensorProduct.map (toLinearMap.flip b) (toLinearMap.flip b') (comul a))

end

namespace SkewHopfPairing

/-- Shared {name (full := TauCeti.LeftModuleAlgebra.action_mul)}`action_mul` step for both
contractions: if {lean}`act` contracts one leg of $`\Delta` against coefficients {lean}`c` that
split products via $`\Delta h`, then {lean}`act` satisfies the module-algebra product law at
{lean}`h`. -/
private theorem action_mul_of_contraction {R A H ι ι' κ : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [Semiring H] [Bialgebra R H]
    (act : H →ₐ[R] Module.End R A) (c : A → H → R)
    {h : H} (rh : Repr R h κ) {a a' : A}
    {s : Finset ι} {t : Finset ι'} (f g : ι → A) (f' g' : ι' → A)
    (hprod : act h (a * a') = ∑ i ∈ s, ∑ j ∈ t, c (g i * g' j) h • (f i * f' j))
    (ha : ∀ y, act y a = ∑ i ∈ s, c (g i) y • f i)
    (ha' : ∀ y, act y a' = ∑ j ∈ t, c (g' j) y • f' j)
    (hmul : ∀ x x', c (x * x') h = ∑ k ∈ rh.index, c x' (rh.right k) * c x (rh.left k)) :
    act h (a * a') = LinearMap.mul' R A
      (((Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
        (Algebra.TensorProduct.map act act)).comp
          (Bialgebra.comulAlgHom R H) h (a ⊗ₜ[R] a')) := by
  have hrhs : LinearMap.mul' R A
      (((Module.endTensorEndAlgHom (R := R) (S := R) (A := R)).comp
        (Algebra.TensorProduct.map act act)).comp
          (Bialgebra.comulAlgHom R H) h (a ⊗ₜ[R] a')) =
      ∑ k ∈ rh.index, act (rh.left k) a * act (rh.right k) a' := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← rh.eq]
    simp [Module.endTensorEndAlgHom_apply]
  rw [hrhs, hprod]
  simp_rw [hmul, Finset.sum_smul, ha, ha', Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

section Bialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B]

instance : FunLike (SkewHopfPairing R A B) A (B →ₗ[R] R) where
  coe φ := φ.toLinearMap
  coe_injective φ ψ h := by
    obtain ⟨φ, _⟩ := φ
    obtain ⟨ψ, _⟩ := ψ
    congr
    exact LinearMap.ext fun a ↦ congrFun h a

instance : LinearMapClass (SkewHopfPairing R A B) R A (B →ₗ[R] R) where
  map_add φ := φ.toLinearMap.map_add
  map_smulₛₗ φ := φ.toLinearMap.map_smul

@[simp]
theorem coe_mk (f : A →ₗ[R] B →ₗ[R] R) (h₁ h₂ h₃ h₄) :
    ⇑(⟨f, h₁, h₂, h₃, h₄⟩ : SkewHopfPairing R A B) = ⇑f :=
  rfl

variable (φ : SkewHopfPairing R A B)

@[simp]
theorem toLinearMap_apply (a : A) : φ.toLinearMap a = φ a :=
  rfl

/-- Two skew-Hopf pairings are equal when they agree on all pairs. -/
@[ext]
theorem ext {ψ : SkewHopfPairing R A B} (h : ∀ a b, φ a b = ψ a b) : φ = ψ :=
  DFunLike.coe_injective (funext fun a ↦ LinearMap.ext (h a))

@[simp]
theorem apply_one_left (b : B) : φ 1 b = counit b :=
  φ.one_left b

@[simp]
theorem apply_one_right (a : A) : φ a 1 = counit a :=
  φ.one_right a

/-- $`\varphi(a a', b) = \Sigma \varphi(a', b_1) \varphi(a, b_2)` in any representation of
$`\Delta b`. -/
theorem apply_mul_left {b : B} {ι : Type*} (r : Repr R b ι) (a a' : A) :
    φ (a * a') b = ∑ i ∈ r.index, φ a' (r.left i) * φ a (r.right i) := by
  rw [← toLinearMap_apply, φ.mul_left, ← r.eq]
  simp [map_sum]

/-- $`\varphi(a, b b') = \Sigma \varphi(a_1, b) \varphi(a_2, b')` in any representation of
$`\Delta a`. -/
theorem apply_mul_right {a : A} {ι : Type*} (r : Repr R a ι) (b b' : B) :
    φ a (b * b') = ∑ i ∈ r.index, φ (r.left i) b * φ (r.right i) b' := by
  rw [← toLinearMap_apply, φ.mul_right, ← r.eq]
  simp [map_sum]

/-! ### Contracting the right leg -/

/-- The pairing as the algebra map $`b \mapsto \varphi(\cdot, b)` from {lean}`B` into the
convolution algebra of the linear dual of {lean}`A`. It is multiplicative because
$`\varphi(a, b b') = \Sigma \varphi(a_1, b) \varphi(a_2, b')`. -/
noncomputable def toConvAlgHom : B →ₐ[R] WithConv (A →ₗ[R] R) :=
  AlgHom.ofLinearMap
    ((WithConv.linearEquiv R (A →ₗ[R] R)).symm.toLinearMap ∘ₗ φ.toLinearMap.flip)
    (WithConv.ext <| LinearMap.ext fun a ↦ by simp)
    fun b b' ↦ WithConv.ext <| LinearMap.ext fun a ↦ by
      simpa [(ℛ R a).convMul_apply] using φ.apply_mul_right (ℛ R a) b b'

@[simp]
theorem ofConv_toConvAlgHom (b : B) : (φ.toConvAlgHom b).ofConv = φ.toLinearMap.flip b := by
  simp [toConvAlgHom]

private theorem convolutionAction_toConvAlgHom {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    Comodule.convolutionAction (R := R) (C := A) (M := A) (φ.toConvAlgHom b) a =
      ∑ i ∈ r.index, φ (r.right i) b • r.left i := by
  simp [← r.eq, map_sum]

/-- The module algebra structure $`b \rightharpoonup a = \Sigma a_1 \varphi(a_2, b)` on {lean}`A`
over the co-opposite of {lean}`B`: the convolution action of $`\varphi(\cdot, b)` on the regular
comodule {lean}`A`. -/
noncomputable def contractRight : LeftModuleAlgebra R (Coop B) A where
  action := (Comodule.convolutionAction (R := R) (C := A) (M := A)).comp
    (φ.toConvAlgHom.comp (Coop.algEquiv R B).toAlgHom)
  action_one b := by
    induction b with | mk b =>
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def, Coop.counit_apply]
  action_mul b a a' := by
    induction b with | mk b =>
    let ra := ℛ R a
    let ra' := ℛ R a'
    refine action_mul_of_contraction _ (fun x y ↦ φ x y.val) (ℛ R b).coop
      (s := ra.index) (t := ra'.index) ra.left ra.right ra'.left ra'.right ?_ ?_ ?_ (fun x x' ↦ ?_)
    · simpa [Finset.sum_product] using φ.convolutionAction_toConvAlgHom (ra.mul ra') b
    · intro y; simpa using φ.convolutionAction_toConvAlgHom ra y.val
    · intro y; simpa using φ.convolutionAction_toConvAlgHom ra' y.val
    · simpa using φ.apply_mul_left (ℛ R b) x x'

/-- $`b \rightharpoonup \cdot` is the convolution action of $`\varphi(\cdot, b)` on the regular
comodule {lean}`A`. -/
theorem contractRight_action_eq_convolutionAction (b : B) :
    φ.contractRight.action (Coop.mk b) =
      Comodule.convolutionAction (R := R) (C := A) (M := A) (φ.toConvAlgHom b) := by
  simp [contractRight]

/-- $`b \rightharpoonup a = \Sigma a_1 \varphi(a_2, b)` in any representation of $`\Delta a`. -/
theorem contractRight_action {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractRight.action (Coop.mk b) a = ∑ i ∈ r.index, φ (r.right i) b • r.left i := by
  rw [contractRight_action_eq_convolutionAction, φ.convolutionAction_toConvAlgHom r]

/-- $`\Delta(b \rightharpoonup a) = a_1 \otimes (b \rightharpoonup a_2)`. -/
theorem comul_contractRight_action (b : B) (a : A) :
    comul (R := R) (φ.contractRight.action (Coop.mk b) a) =
      (φ.contractRight.action (Coop.mk b)).lTensor A (comul a) := by
  have hφ : Comodule.convolutionAction (R := R) (C := A) (M := A) (φ.toConvAlgHom b) =
      Comodule.coactComponent (R := R) (C := A) (φ.toLinearMap.flip b) :=
    LinearMap.ext fun a ↦ by
      rw [Comodule.convolutionAction_apply, Comodule.coactComponent_apply, ofConv_toConvAlgHom]
  have hc : Comodule.coactComponent (R := R) (C := A) (M := A) (φ.toLinearMap.flip b) =
      LinearMap.tensorComponent (φ.toLinearMap.flip b) ∘ₗ comul :=
    LinearMap.ext fun a ↦ by
      rw [Comodule.coactComponent_apply, LinearMap.comp_apply, Comodule.instSelf_coact]
  have h := Comodule.coact_coactComponent (R := R) (C := A) (M := A) (φ.toLinearMap.flip b) a
  rw [Comodule.instSelf_coact, ← hc] at h
  rw [contractRight_action_eq_convolutionAction, hφ, h]

end Bialgebra

section Antipode

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] (φ : SkewHopfPairing R A B)

/-! ### Convolution inverse -/

/-- $`\Sigma \varphi(a_1, b_1) \varphi(a_2, S b_2) = \varepsilon(a) \varepsilon(b)`: the form
$`(a, b) \mapsto \varphi(a, S b)` is a right convolution inverse of {lean}`φ`. -/
theorem sum_apply_mul_apply_antipode {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (rb.left j) * φ (ra.right i) (HopfAlgebra.antipode R (rb.right j)) =
      counit a * counit b := by
  rw [Finset.sum_comm]
  simp_rw [← φ.apply_mul_right ra, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul rb]
  simp [mul_comm]

/-- $`\Sigma \varphi(a_1, S b_1) \varphi(a_2, b_2) = \varepsilon(a) \varepsilon(b)`: the form
$`(a, b) \mapsto \varphi(a, S b)` is a left convolution inverse of {lean}`φ`. -/
theorem sum_apply_antipode_mul_apply {a : A} {b : B} {ι κ : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (HopfAlgebra.antipode R (rb.left j)) * φ (ra.right i) (rb.right j) =
      counit a * counit b := by
  rw [Finset.sum_comm]
  simp_rw [← φ.apply_mul_right ra, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul rb]
  simp [mul_comm]


/-! ### Contracting the left leg against the antipode -/

/-- The bilinear map $`(b, a) \mapsto \Sigma \varphi(a_1, S b) a_2`. -/
private noncomputable def contractLeftₗ : B →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R (fun b a ↦ TensorProduct.lid R A
      ((φ.toLinearMap.flip (HopfAlgebra.antipode R b)).rTensor A (comul a)))
    (fun b b' a ↦ by simp [LinearMap.rTensor_add])
    (fun c b a ↦ by simp [LinearMap.rTensor_smul])
    (fun b a a' ↦ by simp)
    (fun c b a ↦ by simp)

private theorem contractLeftₗ_def (b : B) (a : A) :
    φ.contractLeftₗ b a = TensorProduct.lid R A
      ((φ.toLinearMap.flip (HopfAlgebra.antipode R b)).rTensor A (comul a)) :=
  rfl

private theorem contractLeftₗ_apply {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractLeftₗ b a = ∑ i ∈ r.index, φ (r.left i) (HopfAlgebra.antipode R b) • r.right i := by
  simp [contractLeftₗ, ← r.eq, map_sum]

private theorem comul_contractLeftₗ (b : B) (a : A) :
    comul (R := R) (φ.contractLeftₗ b a) = (φ.contractLeftₗ b).rTensor A (comul a) :=
  LinearMap.congr_fun (LinearMap.comp_lid_rTensor_of_coassoc (comul (R := R) (A := A))
    (Coalgebra.coassoc_apply (R := R)) (φ.toLinearMap.flip (HopfAlgebra.antipode R b))) a

private theorem contractLeftₗ_mul (b b' : B) :
    φ.contractLeftₗ (b * b') = φ.contractLeftₗ b * φ.contractLeftₗ b' := by
  have hcomp : φ.toLinearMap.flip (HopfAlgebra.antipode R b) ∘ₗ φ.contractLeftₗ b' =
      φ.toLinearMap.flip (HopfAlgebra.antipode R (b * b')) := by
    ext a
    simp [φ.contractLeftₗ_apply (ℛ R a), HopfAlgebra.antipode_mul_antidistrib,
      φ.apply_mul_right (ℛ R a), map_sum]
  ext a
  rw [mul_apply_eq_comp, contractLeftₗ_def, contractLeftₗ_def, comul_contractLeftₗ,
    ← LinearMap.rTensor_comp_apply, hcomp]

private theorem contractLeftₗ_one : φ.contractLeftₗ 1 = 1 := by
  ext a
  simp [φ.contractLeftₗ_apply (ℛ R a), sum_counit_smul]

/-- The module algebra structure $`b \cdot a = \Sigma \varphi(a_1, S b) a_2` on {lean}`A` over
{lean}`B`. -/
noncomputable def contractLeft : LeftModuleAlgebra R B A where
  action := AlgHom.ofLinearMap φ.contractLeftₗ φ.contractLeftₗ_one φ.contractLeftₗ_mul
  action_one b := by
    simp [contractLeftₗ, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  action_mul b a a' := by
    let ra := ℛ R a
    let ra' := ℛ R a'
    refine action_mul_of_contraction _ (fun x y ↦ φ x (HopfAlgebra.antipode R y)) (ℛ R b)
      (s := ra.index) (t := ra'.index) ra.right ra.left ra'.right ra'.left ?_ ?_ ?_ (fun x x' ↦ ?_)
    · simpa [Finset.sum_product] using φ.contractLeftₗ_apply (ra.mul ra') b
    · intro y; exact φ.contractLeftₗ_apply ra y
    · intro y; exact φ.contractLeftₗ_apply ra' y
    · simpa using φ.apply_mul_left (ℛ R b).antipode x x'

/-- $`b \cdot a = \Sigma \varphi(a_1, S b) a_2` in any representation of $`\Delta a`. -/
theorem contractLeft_action {a : A} {ι : Type*} (r : Repr R a ι) (b : B) :
    φ.contractLeft.action b a =
      ∑ i ∈ r.index, φ (r.left i) (HopfAlgebra.antipode R b) • r.right i := by
  simp [contractLeft, φ.contractLeftₗ_apply r]

/-- $`\Delta(b \cdot a) = (b \cdot a_1) \otimes a_2`. -/
theorem comul_contractLeft_action (b : B) (a : A) :
    comul (R := R) (φ.contractLeft.action b a) =
      (φ.contractLeft.action b).rTensor A (comul a) :=
  φ.comul_contractLeftₗ b a

/-- The two contractions commute. -/
theorem commute_contractLeft_contractRight (x : B) (z : Coop B) :
    Commute (φ.contractLeft.action x) (φ.contractRight.action z) := by
  induction z with | mk z =>
  refine LinearMap.ext fun a ↦ ?_
  simp only [mul_apply_eq_comp, contractLeft, AlgHom.ofLinearMap_apply]
  rw [contractLeftₗ_def, contractLeftₗ_def, comul_contractRight_action,
    ← LinearMap.lTensor_rTensor_comm, LinearMap.lid_lTensor_apply]

/-- The module algebra structure on {lean}`A` over $`B \otimes B^{cop}` combining the two
contractions: $`(x \otimes z) \cdot a = \Sigma \varphi(a_1, S x) a_2 \varphi(a_3, z)`. -/
noncomputable def contractBoth : LeftModuleAlgebra R (B ⊗[R] Coop B) A :=
  φ.contractLeft.tensorLift φ.contractRight φ.commute_contractLeft_contractRight

@[simp]
theorem contractBoth_action_tmul (x : B) (z : Coop B) (a : A) :
    φ.contractBoth.action (x ⊗ₜ[R] z) a =
      φ.contractLeft.action x (φ.contractRight.action z a) := by
  simp [contractBoth]

/-- $`(x \otimes z) \cdot a = \Sigma \varphi(a_1, S x) a_2 \varphi(a_3, z)`, for a representation
{lean}`r` of $`\Delta a` and representations $`s(i)` of the coproducts of its right legs. -/
theorem contractBoth_action_tmul_mk {a : A} {ι : Type*} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.right i) (κ i)) (x z : B) :
    φ.contractBoth.action (x ⊗ₜ[R] Coop.mk z) a =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (φ (r.left i) (HopfAlgebra.antipode R x) * φ ((s i).right j) z) • (s i).left j := by
  rw [contractBoth_action_tmul, ← mul_apply_eq_comp,
    (φ.commute_contractLeft_contractRight x (Coop.mk z)).eq, mul_apply_eq_comp,
    φ.contractLeft_action r, map_sum]
  simp only [map_smul, φ.contractRight_action (s _), Finset.smul_sum, smul_smul]

end Antipode

end SkewHopfPairing

end TauCeti
