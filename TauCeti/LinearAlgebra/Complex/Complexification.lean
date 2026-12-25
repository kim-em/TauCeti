/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.Complex.Conjugation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# The complexification of a real vector space

For a real vector space $`X`, the complexification $`X_{\mathbb{C}} = X \oplus i X` is the complex
vector space of formal sums $`x + i y` with $`x, y \in X`, where
$`(a + b i) \cdot (x + i y) = (a x - b y) + i (b x + a y)`. A real-linear map $`T` extends to the
complex-linear map $`T_{\mathbb{C}}(x + i y) = T(x) + i T(y)`.

This file contains the purely algebraic part of the construction. The Taylor seminorm on
$`X_{\mathbb{C}}` for a real seminormed space $`X`, and the complexification of bounded operators,
are in {module -checked}`TauCeti.Analysis.Normed.Module.Complexification`.

## Main declarations

* {forward}`TauCeti.Complexification`: the complexification of a real vector space, with its complex
  module structure and conjugation {forward}`TauCeti.Complexification.conj`.
* {forward}`TauCeti.Complexification.ofReal`, {forward}`TauCeti.Complexification.re_add_I_smul_im`:
  the real embedding, and the decomposition $`z = \operatorname{re}(z) + i \operatorname{im}(z)`;
  {forward}`TauCeti.Complexification.reLm`, {forward}`TauCeti.Complexification.imLm` and
  {forward}`TauCeti.Complexification.ofRealLm` are the real-linear real part, imaginary part and
  real embedding.
* {forward}`TauCeti.Complexification.equivProdLm`: $`X_{\mathbb{C}}` is real-linearly equivalent to
  $`X \times X`, so it is finite-dimensional over $`\mathbb{R}` when $`X` is
  ({forward}`TauCeti.Complexification.instFiniteReal`).
* {forward}`TauCeti.Complexification.ext_ofReal`: complex-(semi)linear maps out of $`X_{\mathbb{C}}`
  are determined on $`X`.
* {forward}`LinearMap.complexify`: the complex-linear extension $`T_{\mathbb{C}}` of a real-linear
  map $`T`, the unique one ({forward}`LinearMap.eq_complexify_iff`); it is injective exactly when
  $`T` is ({forward}`LinearMap.injective_complexify_iff`) and has finite rank exactly when $`T` does
  ({forward}`LinearMap.hasFiniteRange_complexify_iff`); it commutes with conjugation
  ({forward}`LinearMap.conj_complexify`).
* {forward}`TauCeti.tensorEquivComplexification`: the algebraic isomorphism
  $`\mathbb{C} \otimes_{\mathbb{R}} W \simeq_{\mathbb{C}} W_{\mathbb{C}}` ($`\mathbb{C}`-linear),
  which turns base change into complexification
  ({forward}`LinearMap.tensorEquivComplexification_baseChange`,
  {forward}`LinearMap.arrowCongr_tensorEquivComplexification_baseChange`), so the real embedding is
  a base change ({forward}`TauCeti.Complexification.isBaseChange`).
* {forward}`TauCeti.Complexification.linearMapEquiv`: the complexification of the real Hom space is
  the complex Hom space between complexifications, via the canonical map
  {name}`LinearMap.tensorProduct`
  ({forward}`TauCeti.Complexification.linearMapEquiv_tensorEquivComplexification`).
* {forward}`TauCeti.Complexification.instFiniteComplex`,
  {forward}`TauCeti.Complexification.finrank_complex`: the complexification of a finite-dimensional
  real vector space is finite-dimensional over $`\mathbb{C}`, of complex dimension the real
  dimension of the original space.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

/-- The complexification $`X \oplus i X` of a real vector space {lean}`X`: an element with real part
{forward (full := TauCeti.Complexification.re)}`re` and imaginary part
{forward (full := TauCeti.Complexification.im)}`im` stands for the formal sum
$`\operatorname{re} + i \operatorname{im}`. -/
@[ext]
structure Complexification (X : Type*) where
  /-- The real part of an element of the complexification. -/
  re : X
  /-- The imaginary part of an element of the complexification. -/
  im : X

namespace Complexification

section Module

variable {X : Type*}

instance [Zero X] : Zero (Complexification X) := ⟨⟨0, 0⟩⟩

instance [Add X] : Add (Complexification X) := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩

instance [Neg X] : Neg (Complexification X) := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

instance [Sub X] : Sub (Complexification X) := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

instance [SMul ℕ X] : SMul ℕ (Complexification X) := ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

instance [SMul ℤ X] : SMul ℤ (Complexification X) := ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

@[simp] theorem zero_re [Zero X] : (0 : Complexification X).re = 0 := (rfl)
@[simp] theorem zero_im [Zero X] : (0 : Complexification X).im = 0 := (rfl)
@[simp] theorem add_re [Add X] (z w : Complexification X) : (z + w).re = z.re + w.re := (rfl)
@[simp] theorem add_im [Add X] (z w : Complexification X) : (z + w).im = z.im + w.im := (rfl)
@[simp] theorem neg_re [Neg X] (z : Complexification X) : (-z).re = -z.re := (rfl)
@[simp] theorem neg_im [Neg X] (z : Complexification X) : (-z).im = -z.im := (rfl)
@[simp] theorem sub_re [Sub X] (z w : Complexification X) : (z - w).re = z.re - w.re := (rfl)
@[simp] theorem sub_im [Sub X] (z w : Complexification X) : (z - w).im = z.im - w.im := (rfl)

instance [AddCommGroup X] : AddCommGroup (Complexification X) :=
  Function.Injective.addCommGroup (fun z : Complexification X ↦ (z.re, z.im))
    (fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Complexification.ext h.1 h.2)
    (rfl) (fun _ _ ↦ (rfl)) (fun _ ↦ (rfl)) (fun _ _ ↦ (rfl)) (fun _ _ ↦ (rfl))
    (fun _ _ ↦ (rfl))

/-- The embedding $`x \mapsto x + i 0` of a real vector space into its complexification. -/
def ofReal [Zero X] (x : X) : Complexification X := ⟨x, 0⟩

@[simp] theorem ofReal_re [Zero X] (x : X) : (ofReal x).re = x := (rfl)
@[simp] theorem ofReal_im [Zero X] (x : X) : (ofReal x).im = 0 := (rfl)

/-- The real embedding sends zero to zero. -/
@[simp] theorem ofReal_zero [Zero X] : ofReal (0 : X) = 0 := (rfl)

variable [AddCommGroup X] [Module ℝ X]

/-- Complex scalars act by $`(a + b i) \cdot (x + i y) = (a x - b y) + i (b x + a y)`. -/
instance : SMul ℂ (Complexification X) :=
  ⟨fun c z ↦ ⟨c.re • z.re - c.im • z.im, c.im • z.re + c.re • z.im⟩⟩

@[simp]
theorem smul_re (c : ℂ) (z : Complexification X) : (c • z).re = c.re • z.re - c.im • z.im :=
  (rfl)

@[simp]
theorem smul_im (c : ℂ) (z : Complexification X) : (c • z).im = c.im • z.re + c.re • z.im :=
  (rfl)

instance : Module ℂ (Complexification X) where
  one_smul z := by ext <;> simp
  mul_smul c d z := by ext <;> simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im] <;>
    module
  smul_zero c := by ext <;> simp
  smul_add c z w := by ext <;> simp only [smul_re, smul_im, add_re, add_im] <;> module
  add_smul c d z := by ext <;> simp only [smul_re, smul_im, add_re, add_im, Complex.add_re,
    Complex.add_im] <;> module
  zero_smul z := by ext <;> simp

/-- Real scalars act componentwise. -/
@[simp]
theorem real_smul_re (r : ℝ) (z : Complexification X) : (r • z).re = r • z.re := by
  simp [← Complex.coe_smul]

/-- Real scalars act componentwise. -/
@[simp]
theorem real_smul_im (r : ℝ) (z : Complexification X) : (r • z).im = r • z.im := by
  simp [← Complex.coe_smul]

/-- Every element of the complexification is $`\operatorname{re} + i \operatorname{im}`. -/
theorem re_add_I_smul_im (z : Complexification X) :
    ofReal z.re + Complex.I • ofReal z.im = z := by
  ext <;> simp

/-- For a complex vector space {lean}`X`, an element {lean}`c` of the complexification with
$`\operatorname{Re}(c) = i \operatorname{Im}(c)` is acted on through its real part:
$`\operatorname{Re} (a \cdot c) = a \cdot \operatorname{Re} c`. -/
theorem smul_re_of_re_eq_I_smul_im [Module ℂ X] [IsScalarTower ℝ ℂ X] {c : Complexification X}
    (hc : c.re = Complex.I • c.im) (a : ℂ) : (a • c).re = a • c.re := by
  have him : c.im = -(Complex.I • c.re) := by
    rw [hc, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [smul_re, him, smul_neg, sub_neg_eq_add, Complex.re_smul_add_im_smul]

/-- Complex-semilinear maps out of the complexification agree once they agree on real vectors. -/
theorem ext_ofReal {S E : Type*} [Semiring S] {σ : ℂ →+* S} [AddCommMonoid E] [Module S E]
    {f g : Complexification X →ₛₗ[σ] E} (h : ∀ x, f (ofReal x) = g (ofReal x)) : f = g := by
  ext z
  rw [← re_add_I_smul_im z]
  simp only [map_add, map_smulₛₗ, h]

variable (X) in
/-- The complexification is real-linearly equivalent to $`X \times X` via $`z \mapsto (re z, im z)`.
-/
def equivProdLm : Complexification X ≃ₗ[ℝ] X × X where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := (rfl)
  map_smul' _ _ := by ext <;> simp
  left_inv _ := (rfl)
  right_inv _ := (rfl)

@[simp]
theorem equivProdLm_apply (z : Complexification X) : equivProdLm X z = (z.re, z.im) := (rfl)

@[simp]
theorem equivProdLm_symm_apply (p : X × X) : (equivProdLm X).symm p = ⟨p.1, p.2⟩ := (rfl)

variable (X)

/-- The real part, as a real-linear map: the first coordinate of {name}`equivProdLm`. -/
def reLm : Complexification X →ₗ[ℝ] X := LinearMap.fst ℝ X X ∘ₗ (equivProdLm X).toLinearMap

/-- The imaginary part, as a real-linear map: the second coordinate of {name}`equivProdLm`. -/
def imLm : Complexification X →ₗ[ℝ] X := LinearMap.snd ℝ X X ∘ₗ (equivProdLm X).toLinearMap

/-- The real embedding, as a real-linear map: the first inclusion through {name}`equivProdLm`. -/
def ofRealLm : X →ₗ[ℝ] Complexification X :=
  (equivProdLm X).symm.toLinearMap ∘ₗ LinearMap.inl ℝ X X

variable {X}

@[simp] theorem reLm_apply (z : Complexification X) : reLm X z = z.re := (rfl)
@[simp] theorem imLm_apply (z : Complexification X) : imLm X z = z.im := (rfl)
@[simp] theorem ofRealLm_apply (x : X) : ofRealLm X x = ofReal x := (rfl)

/-- The complexification of a finite-dimensional real vector space is finite-dimensional over
$`\mathbb{R}`. -/
instance instFiniteReal [Module.Finite ℝ X] : Module.Finite ℝ (Complexification X) :=
  .equiv (equivProdLm X).symm

end Module

/-- Complex conjugation $`x + i y \mapsto x - i y` on {lean}`TauCeti.Complexification W`, as a
{lean}`starRingEnd ℂ`-semilinear involution. -/
def conj (W : Type*) [AddCommGroup W] [Module ℝ W] :
    Complexification W →ₛₗ[starRingEnd ℂ] Complexification W where
  toFun z := ⟨z.re, -z.im⟩
  map_add' _ _ := by ext <;> simp; abel
  map_smul' _ _ := by
    ext <;> simp only [smul_re, smul_im, Complex.conj_re, Complex.conj_im] <;> module

section
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
@[simp] theorem conj_re (z : Complexification W) : (conj W z).re = z.re := (rfl)
@[simp] theorem conj_im (z : Complexification W) : (conj W z).im = -z.im := (rfl)
@[simp] theorem conj_conj (z : Complexification W) : conj W (conj W z) = z := by ext <;> simp
@[simp] theorem conj_ofReal (w : W) : conj W (ofReal w) = ofReal w := by ext <;> simp
end

end Complexification

end TauCeti

namespace Module.Basis

open TauCeti
open scoped ComplexConjugate

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {κ : Type*}
  {b : Module.Basis κ ℂ (Complexification F)}

/-- *A real basis reads conjugation as conjugation of coordinates.* If every vector of a basis of
the complexification is real, $`\operatorname{conj}(b_k) = b_k`, then the coordinates of
{lean}`Complexification.conj F z` are the conjugates of those of {lean}`z`: the conjugation is then
the conjugation of the coordinates {name}`Module.Basis.coordConj`. -/
@[simp]
theorem repr_conj_apply (hb : ∀ k, Complexification.conj F (b k) = b k) (z : Complexification F)
    (k : κ) : b.repr (Complexification.conj F z) k = conj (b.repr z k) :=
  b.repr_map_of_forall_map_eq (Complexification.conj F) hb z k

end Module.Basis

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

variable (W) in
/-- The canonical $`\mathbb{C}`-linear isomorphism {lean}`ℂ ⊗[ℝ] W ≃ₗ[ℂ] TauCeti.Complexification W`
sending $`u` to $`\langle\operatorname{realPart}(W, u), \operatorname{imaginaryPart}(W, u)\rangle`
and $`\langle x, y\rangle` to $`1 \otimes x + I \otimes y`: the real-linear
{lean}`TauCeti.complexificationLinearEquivProd W` followed by
{lean}`(Complexification.equivProdLm W).symm`, which is complex-linear. -/
def tensorEquivComplexification : ℂ ⊗[ℝ] W ≃ₗ[ℂ] Complexification W where
  __ := (complexificationLinearEquivProd W).trans (Complexification.equivProdLm W).symm
  map_smul' _ _ := by ext <;> simp [add_comm]

@[simp] theorem tensorEquivComplexification_re (u : ℂ ⊗[ℝ] W) :
    (tensorEquivComplexification W u).re = realPart W u := by
  simp [tensorEquivComplexification]
@[simp] theorem tensorEquivComplexification_im (u : ℂ ⊗[ℝ] W) :
    (tensorEquivComplexification W u).im = imaginaryPart W u := by
  simp [tensorEquivComplexification]
@[simp] theorem tensorEquivComplexification_tmul (c : ℂ) (w : W) :
    tensorEquivComplexification W (c ⊗ₜ[ℝ] w) = c • Complexification.ofReal w := by ext <;> simp
@[simp] theorem tensorEquivComplexification_symm_apply (z : Complexification W) :
    (tensorEquivComplexification W).symm z = 1 ⊗ₜ[ℝ] z.re + Complex.I ⊗ₜ[ℝ] z.im := by
  simp [tensorEquivComplexification]

/-- {name}`tensorEquivComplexification` intertwines {name}`tmulConj` with
{name}`Complexification.conj`. -/
theorem tensorEquivComplexification_tmulConj (u : ℂ ⊗[ℝ] W) :
    tensorEquivComplexification W (tmulConj W u) =
      Complexification.conj W (tensorEquivComplexification W u) := by ext <;> simp

variable (W) in
/-- The real embedding $`W \to W_{\mathbb{C}}` is a base change of {lean}`W` to $`\mathbb{C}`, so
real-linear maps from {lean}`W` to any complex module extend uniquely to complex-linear maps out of
$`W_{\mathbb{C}}` ({name}`IsBaseChange.lift`). -/
theorem Complexification.isBaseChange : IsBaseChange ℂ (Complexification.ofRealLm W) :=
  .of_equiv (tensorEquivComplexification W) fun w ↦ by simp

/-- The complexification of a finite-dimensional real vector space is finite-dimensional over
$`\mathbb{C}`. -/
instance Complexification.instFiniteComplex [Module.Finite ℝ W] :
    Module.Finite ℂ (Complexification W) :=
  .equiv (tensorEquivComplexification W)

/-- The complexification of a real vector space has complex dimension its real dimension. -/
@[simp] theorem Complexification.finrank_complex :
    Module.finrank ℂ (Complexification W) = Module.finrank ℝ W :=
  (tensorEquivComplexification W).finrank_eq.symm.trans Module.finrank_baseChange

end TauCeti

namespace LinearMap

open TauCeti TauCeti.Complexification

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The complexification $`T_{\mathbb{C}}(x + i y) = T(x) + i T(y)` of a real-linear map, a
complex-linear map: the base change {lean}`T.baseChange ℂ`, transported along
{name}`TauCeti.tensorEquivComplexification`. -/
def complexify (T : X →ₗ[ℝ] Y) : Complexification X →ₗ[ℂ] Complexification Y :=
  (tensorEquivComplexification Y).toLinearMap ∘ₗ T.baseChange ℂ ∘ₗ
    (tensorEquivComplexification X).symm.toLinearMap

/-- {name}`TauCeti.tensorEquivComplexification` intertwines base change to $`\mathbb{C}` with
{name}`LinearMap.complexify`. -/
theorem tensorEquivComplexification_baseChange (T : X →ₗ[ℝ] Y) (u : ℂ ⊗[ℝ] X) :
    tensorEquivComplexification Y (T.baseChange ℂ u) =
      T.complexify (tensorEquivComplexification X u) := by
  simp [complexify]

/-- {name}`LinearMap.complexify` is base change to $`\mathbb{C}` transported along
{name}`TauCeti.tensorEquivComplexification`. -/
@[simp]
theorem arrowCongr_tensorEquivComplexification_baseChange (T : X →ₗ[ℝ] Y) :
    (tensorEquivComplexification X).arrowCongr (tensorEquivComplexification Y) (T.baseChange ℂ) =
      T.complexify :=
  ext fun z ↦ by
    rw [LinearEquiv.arrowCongr_apply, tensorEquivComplexification_baseChange,
      LinearEquiv.apply_symm_apply]

@[simp]
theorem complexify_apply_re (T : X →ₗ[ℝ] Y) (z : Complexification X) :
    (T.complexify z).re = T z.re := by
  simp [complexify]

@[simp]
theorem complexify_apply_im (T : X →ₗ[ℝ] Y) (z : Complexification X) :
    (T.complexify z).im = T z.im := by
  simp [complexify]

/-- $`T_{\mathbb{C}}(x + i y) = T(x) + i T(y)`. -/
theorem complexify_apply (T : X →ₗ[ℝ] Y) (z : Complexification X) :
    T.complexify z = ⟨T z.re, T z.im⟩ := by
  ext <;> simp

@[simp]
theorem complexify_ofReal (T : X →ₗ[ℝ] Y) (x : X) :
    T.complexify (ofReal x) = ofReal (T x) := by
  ext <;> simp

/-- Complexification sends the zero map to the zero map. -/
@[simp]
theorem complexify_zero : (0 : X →ₗ[ℝ] Y).complexify = 0 := by
  simp [complexify]

/-- Complexification is additive. -/
@[simp]
theorem complexify_add (S T : X →ₗ[ℝ] Y) : (S + T).complexify = S.complexify + T.complexify := by
  simp [complexify, baseChange_add, add_comp, comp_add]

/-- Complexification commutes with negation. -/
@[simp]
theorem complexify_neg (T : X →ₗ[ℝ] Y) : (-T).complexify = -T.complexify := by
  simp [complexify, baseChange_neg, neg_comp, comp_neg]

/-- Complexification commutes with subtraction. -/
@[simp]
theorem complexify_sub (S T : X →ₗ[ℝ] Y) : (S - T).complexify = S.complexify - T.complexify := by
  simp [complexify, baseChange_sub, sub_comp, comp_sub]

/-- Complexification commutes with real scalar multiplication. -/
@[simp]
theorem complexify_smul (r : ℝ) (T : X →ₗ[ℝ] Y) : (r • T).complexify = r • T.complexify := by
  simp [complexify, baseChange_smul, smul_comp, comp_smul]

/-- Complexification preserves identity maps. -/
@[simp]
theorem complexify_id : (LinearMap.id : X →ₗ[ℝ] X).complexify = LinearMap.id := by
  simp [complexify, baseChange_id]

/-- Complexification preserves composition. -/
@[simp]
theorem complexify_comp {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (T : Y →ₗ[ℝ] Z)
    (S : X →ₗ[ℝ] Y) : (T ∘ₗ S).complexify = T.complexify ∘ₗ S.complexify := by
  simp [complexify, baseChange_comp, comp_assoc]

/-- Complexification preserves and reflects injectivity. -/
@[simp]
theorem injective_complexify_iff (T : X →ₗ[ℝ] Y) :
    Function.Injective T.complexify ↔ Function.Injective T := by
  -- `T_ℂ` is `T.baseChange ℂ` up to equivalences, and `ℂ` is faithfully flat over `ℝ`.
  rw [complexify, coe_comp, coe_comp, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_injective, EquivLike.injective_comp, baseChange_eq_lTensor,
    Module.FaithfullyFlat.lTensor_injective_iff_injective]

/-- Complexification preserves and reflects finite rank. -/
@[simp]
theorem hasFiniteRange_complexify_iff (T : X →ₗ[ℝ] Y) :
    T.complexify.HasFiniteRange ↔ T.HasFiniteRange := by
  -- Since `ℂ` is finite over `ℝ`, it suffices to compare real ranges.
  rw [hasFiniteRange_iff_range, ← Submodule.FG.restrictScalars_iff (R := ℝ),
    ← range_restrictScalars, ← hasFiniteRange_iff_range]
  -- `T = re ∘ T_ℂ ∘ ofReal`, and over `ℝ`, `T_ℂ` is `T × T` conjugated by `X_ℂ ≃ X × X`.
  have hT : T = reLm Y ∘ₗ T.complexify.restrictScalars ℝ ∘ₗ ofRealLm X := by
    ext x
    simp
  have hreal : T.complexify.restrictScalars ℝ =
      (equivProdLm Y).symm.toLinearMap ∘ₗ T.prodMap T ∘ₗ (equivProdLm X).toLinearMap := by
    ext z <;> simp
  refine ⟨fun h ↦ hT ▸ (h.comp_right _).comp_left _, fun h ↦ hreal ▸ ?_⟩
  have hprod : (T.prodMap T).HasFiniteRange := by
    rw [hasFiniteRange_iff_range, range_prodMap]
    exact Submodule.FG.prod h h
  exact (hprod.comp_right _).comp_left _

/-- The complexification is the unique complex-linear extension of {lean}`T`. -/
theorem eq_complexify_iff (T : X →ₗ[ℝ] Y) (S : Complexification X →ₗ[ℂ] Complexification Y) :
    S = T.complexify ↔ ∀ x, S (ofReal x) = ofReal (T x) :=
  ⟨fun h x ↦ h ▸ complexify_ofReal T x, fun h ↦ ext_ofReal fun x ↦ by simp [h]⟩

/-- Complexification of a real-linear map commutes with complex conjugation. -/
theorem conj_complexify (T : X →ₗ[ℝ] Y) (z : Complexification X) :
    conj Y (T.complexify z) = T.complexify (conj X z) := by
  obtain ⟨u, rfl⟩ := (tensorEquivComplexification X).surjective z
  simpa [-tmulConj_baseChange, tensorEquivComplexification_baseChange,
    tensorEquivComplexification_tmulConj] using
    congrArg (tensorEquivComplexification Y) (tmulConj_baseChange T u)

end LinearMap

namespace TauCeti.Complexification

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Transported along {name}`TauCeti.tensorEquivComplexification`, the canonical map
{name}`LinearMap.tensorProduct` sends {lean}`u` to
$`\operatorname{re}(u)_{\mathbb{C}} + i \operatorname{im}(u)_{\mathbb{C}}`. -/
private theorem arrowCongr_tensorProduct_tensorEquivComplexification_symm
    (u : Complexification (X →ₗ[ℝ] Y)) :
    (tensorEquivComplexification X).arrowCongr (tensorEquivComplexification Y)
        (LinearMap.tensorProduct ℝ ℂ X Y ((tensorEquivComplexification _).symm u)) =
      u.re.complexify + Complex.I • u.im.complexify := by
  -- On pure tensors, the canonical map is `LinearMap.tensorProduct_tmul`.
  simp [-LinearMap.tensorProduct_apply]

variable (X Y) in
/-- Complexification of the real Hom space agrees with the complex Hom space between
complexifications: the canonical map {name}`LinearMap.tensorProduct` from {lean}`ℂ ⊗[ℝ] (X →ₗ[ℝ] Y)`
to {lean}`ℂ ⊗[ℝ] X →ₗ[ℂ] ℂ ⊗[ℝ] Y`, transported along {name}`TauCeti.tensorEquivComplexification`,
sends $`u` to $`\operatorname{re}(u)_{\mathbb{C}} + i \operatorname{im}(u)_{\mathbb{C}}`; the
inverse takes $`T` to the real and imaginary parts of its restriction to real vectors. -/
def linearMapEquiv :
    Complexification (X →ₗ[ℝ] Y) ≃ₗ[ℂ] (Complexification X →ₗ[ℂ] Complexification Y) where
  __ := ((tensorEquivComplexification X).arrowCongr (tensorEquivComplexification Y)).toLinearMap ∘ₗ
    LinearMap.tensorProduct ℝ ℂ X Y ∘ₗ (tensorEquivComplexification (X →ₗ[ℝ] Y)).symm.toLinearMap
  invFun T := ⟨reLm Y ∘ₗ T.restrictScalars ℝ ∘ₗ ofRealLm X,
    imLm Y ∘ₗ T.restrictScalars ℝ ∘ₗ ofRealLm X⟩
  left_inv u := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_toLinearMap,
      arrowCongr_tensorProduct_tensorEquivComplexification_symm]
    ext <;> simp
  right_inv T := ext_ofReal fun _ ↦ by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_toLinearMap,
      arrowCongr_tensorProduct_tensorEquivComplexification_symm]
    ext <;> simp

/-- {lean}`u` extends to $`\operatorname{re}(u)_{\mathbb{C}} + i \operatorname{im}(u)_{\mathbb{C}}`.
-/
theorem linearMapEquiv_apply (u : Complexification (X →ₗ[ℝ] Y)) :
    linearMapEquiv X Y u = u.re.complexify + Complex.I • u.im.complexify :=
  arrowCongr_tensorProduct_tensorEquivComplexification_symm u

/-- On tensors, {name}`linearMapEquiv` is the canonical map {name}`LinearMap.tensorProduct`,
transported along {name}`TauCeti.tensorEquivComplexification`. -/
theorem linearMapEquiv_tensorEquivComplexification (u : ℂ ⊗[ℝ] (X →ₗ[ℝ] Y)) :
    linearMapEquiv X Y (tensorEquivComplexification _ u) =
      (tensorEquivComplexification X).arrowCongr (tensorEquivComplexification Y)
        (LinearMap.tensorProduct ℝ ℂ X Y u) := by
  simp [linearMapEquiv]

/-- The inverse takes the real and imaginary parts of the restriction to real vectors. -/
theorem linearMapEquiv_symm_apply (T : Complexification X →ₗ[ℂ] Complexification Y) :
    (linearMapEquiv X Y).symm T = ⟨reLm Y ∘ₗ T.restrictScalars ℝ ∘ₗ ofRealLm X,
      imLm Y ∘ₗ T.restrictScalars ℝ ∘ₗ ofRealLm X⟩ := (rfl)

@[simp] theorem linearMapEquiv_apply_re (u : Complexification (X →ₗ[ℝ] Y))
    (v : Complexification X) : (linearMapEquiv X Y u v).re = u.re v.re - u.im v.im := by
  simp [linearMapEquiv_apply, sub_eq_add_neg]
@[simp] theorem linearMapEquiv_apply_im (u : Complexification (X →ₗ[ℝ] Y))
    (v : Complexification X) : (linearMapEquiv X Y u v).im = u.im v.re + u.re v.im := by
  simp [linearMapEquiv_apply, add_comm]

/-- Real-linear maps extend by their complexification. -/
@[simp] theorem linearMapEquiv_ofReal (T : X →ₗ[ℝ] Y) :
    linearMapEquiv X Y (ofReal T) = T.complexify := by
  ext <;> simp

/-- Real part of the inverse: restriction to real vectors followed by the real part. -/
@[simp] theorem linearMapEquiv_symm_apply_re (T : Complexification X →ₗ[ℂ] Complexification Y)
    (x : X) : ((linearMapEquiv X Y).symm T).re x = (T (ofReal x)).re := (rfl)

/-- Imaginary part of the inverse: restriction to real vectors followed by the imaginary part. -/
@[simp] theorem linearMapEquiv_symm_apply_im (T : Complexification X →ₗ[ℂ] Complexification Y)
    (x : X) : ((linearMapEquiv X Y).symm T).im x = (T (ofReal x)).im := (rfl)

end TauCeti.Complexification
