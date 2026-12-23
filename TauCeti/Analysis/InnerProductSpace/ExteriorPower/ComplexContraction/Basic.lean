/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
public import TauCeti.Geometry.Symplectic.Complex.HermitianForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Wedge and contraction by complex vectors

Let $`V` be a real inner product space. On the complexified exterior powers
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V`, with the Hermitian Gram metric $`h` =
{name}`LinearMap.BilinForm.sesqComplexification` of {name}`innerₗ` on $`\bigwedge^k V`,
conjugate-linear in the first slot, a complex vector $`\theta \in \mathbb{C} \otimes_{\mathbb{R}} V`
acts by

* exterior multiplication $`e_{\theta} x = \theta \land x` ({forward}`TauCeti.complexWedgeLeft`),
  complex-linear in $`\theta`;
* contraction $`i_{\theta}` ({forward}`TauCeti.complexContraction`), conjugate-linear in $`\theta`:
  for $`\theta = c \otimes u` it is $`\operatorname{conj}(c)` times the complexification of the
  contraction by $`\langle u, \cdot \rangle`.

The contraction is the Hermitian adjoint of the wedge, $`h(e_{\theta} x, y) = h(x, i_{\theta} y)`
({forward}`TauCeti.sesqComplexification_complexWedgeLeft`), and the two anticommute to the Gram
product:

$`e_{\theta} i_{\eta} + i_{\eta} e_{\theta} = h(\eta, \theta) \operatorname{Id}`

({forward}`TauCeti.complexWedgeLeft_comp_complexContraction_add`, and
{forward}`TauCeti.complexContraction_comp_complexWedgeLeft_zero` in degree $`0`, where
$`i_{\eta} e_{\theta}` alone is $`h (\eta, \theta)`). This is the complexification of the real
identity $`\varepsilon_u \iota_w + \iota_w \varepsilon_u = \langle w, u \rangle`
({name}`TauCeti.wedgeLeft_comp_koszulDifferential_add` with {name}`TauCeti.adjoint_wedgeLeft`).

For an orthogonal almost complex structure $`J`, a real vector $`v` splits as
$`1 \otimes v = v^{1,0} + v^{0,1}` ({name}`TauCeti.AlmostComplexStructure.holomorphicPart`,
{name}`TauCeti.AlmostComplexStructure.antiholomorphicPart`). The two parts are $`h`-orthogonal and
each has $`h(v^{0,1}, v^{0,1}) = h(v^{1,0}, v^{1,0}) = \|v\|^2 / 2`
({forward (full := TauCeti.AlmostComplexStructure.sesqComplexification_innerₗ_antiholomorphicPart_self)}`sesqComplexification_innerₗ_antiholomorphicPart_self`
and
{forward (full := TauCeti.AlmostComplexStructure.sesqComplexification_innerₗ_holomorphicPart_self)}`sesqComplexification_innerₗ_holomorphicPart_self`,
in the namespace {name}`TauCeti.AlmostComplexStructure`). So the anticommutators of wedge and
contraction by parts of the same type are Gram products, the mixed ones vanish, and

$`e_{\theta} i_{\theta} + i_{\theta} e_{\theta} = (\|v\|^2 / 2) \operatorname{Id}` for
$`\theta = v^{0,1}` and for $`\theta = v^{1,0}`

({forward (full := TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_self)}`complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_self`
and
{forward (full := TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self)}`complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self`,
in the namespace {name}`TauCeti.AlmostComplexStructure`, with the degree-$`0` forms
{forward (full := TauCeti.AlmostComplexStructure.complexContraction_comp_complexWedgeLeft_zero_antiholomorphicPart_self)}`complexContraction_comp_complexWedgeLeft_zero_antiholomorphicPart_self`
and
{forward (full := TauCeti.AlmostComplexStructure.complexContraction_comp_complexWedgeLeft_zero_holomorphicPart_self)}`complexContraction_comp_complexWedgeLeft_zero_holomorphicPart_self`).
More generally, eigenvectors of the complexification of a skew-adjoint endomorphism $`f` for
eigenvalues $`z`, $`w` with $`\operatorname{conj}(z) + w \ne 0` are Gram orthogonal, so the
corresponding wedge-contraction anticommutator vanishes
({forward}`TauCeti.complexWedgeLeft_comp_complexContraction_add_eq_zero`). On forms, read through
the metric, the principal symbols of $`\bar{\partial}` and of its formal adjoint at a real covector
$`\xi` are, up to the factors $`i` and $`-i`, wedge and contraction by a part of type $`(0,1)` or
$`(1,0)` of $`\xi`, so this is the pointwise identity behind the principal symbol
$`\sigma(\Delta_{\bar{\partial}})(\xi) = \frac{1}{2} |\xi|^2 \operatorname{Id}` of the Dolbeault
Laplacian, one half of that of the Hodge Laplacian.

## Main definitions

* {forward_lean (ns := TauCeti)}`complexWedgeLeft n θ`: exterior multiplication
  $`\mathbb{C} \otimes \bigwedge^n V \to \mathbb{C} \otimes \bigwedge^{n+1} V` by $`\theta`.
* {forward_lean (ns := TauCeti)}`complexContraction n θ`: its Hermitian adjoint
  $`\mathbb{C} \otimes \bigwedge^{n+1} V \to \mathbb{C} \otimes \bigwedge^n V`.

## Main results

* {forward}`TauCeti.sesqComplexification_complexWedgeLeft`:
  $`h(e_{\theta} x, y) = h(x, i_{\theta} y)`.
* {forward}`TauCeti.tmulConj_complexWedgeLeft`, {forward}`TauCeti.tmulConj_complexContraction`:
  conjugating the coefficients conjugates $`\theta` in both operations.
* {forward}`TauCeti.complexWedgeLeft_comp_complexContraction_add`:
  $`e_{\theta} i_{\eta} + i_{\eta} e_{\theta} = h(\eta, \theta) \operatorname{Id}`.
* {forward (full := TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart)}`complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart`,
  {forward (full := TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_holomorphicPart)}`complexWedgeLeft_comp_complexContraction_add_holomorphicPart`,
  in the namespace {name}`TauCeti.AlmostComplexStructure`: the anticommutators for parts of the same
  type, with the forms
  {forward (full := TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_self)}`complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_self`
  and
  {forward (full := TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self)}`complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self`
  for $`\theta` a part of $`v`:
  $`e_{\theta} i_{\theta} + i_{\theta} e_{\theta} = (\|v\|^2 / 2) \operatorname{Id}`.
* {forward (full := TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_holomorphicPart_antiholomorphicPart)}`complexWedgeLeft_comp_complexContraction_add_holomorphicPart_antiholomorphicPart`,
  {forward (full := TauCeti.AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_holomorphicPart)}`complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_holomorphicPart`,
  in the namespace {name}`TauCeti.AlmostComplexStructure`: the anticommutators for parts of
  different types vanish.
* {forward}`TauCeti.complexWedgeLeft_comp_complexContraction_add_eq_zero`: the anticommutator of
  wedge and contraction by eigenvectors of a skew-adjoint endomorphism with eigenvalues $`w`, $`z`
  such that $`\operatorname{conj}(z) + w \ne 0` vanishes.

## References

* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter VI, §5 and §7 (the
  Hermitian adjoints of $`\bar{\partial}` and the principal part of the Dolbeault Laplacian).
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, §6.1 (wedge and
  contraction on the exterior algebra of an inner product space).
-/

public section

noncomputable section

open Module
open scoped TensorProduct RealInnerProductSpace

namespace TauCeti

/-! ### Wedge by a complex vector -/

section Wedge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- *Exterior multiplication by a complex vector* $`e_{\theta} x = \theta \land x`, from
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^n V` to
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^{n+1} V`, complex-linear in
$`\theta \in \mathbb{C} \otimes_{\mathbb{R}} V`: on $`\theta = c \otimes u` it is $`c` times the
complexification of $`x \mapsto u \land x` ({forward}`TauCeti.complexWedgeLeft_tmul`). -/
def complexWedgeLeft (n : ℕ) :
    ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V :=
  TensorProduct.AlgebraTensorModule.lift <| LinearMap.toSpanSingleton ℂ _ <|
    LinearMap.baseChangeHom ℝ ℂ _ _ ∘ₗ ExteriorAlgebra.wedgeLeftₗ ℝ V n

/-- Wedge with $`c \otimes u` is {lean}`c` times the complexification of $`x \mapsto u \land x`. -/
@[simp]
theorem complexWedgeLeft_tmul (n : ℕ) (c : ℂ) (u : V) :
    complexWedgeLeft n (c ⊗ₜ u) = c • (ExteriorAlgebra.wedgeLeft u n).baseChange ℂ := by
  simp [complexWedgeLeft]

end Wedge

/-! ### Contraction by a complex vector -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Contraction by the complex-bilinear extension of the inner product: $`c \otimes u` acts as $`c`
times the complexification of the contraction by $`\langle u, \cdot \rangle`. -/
private def complexKoszulDifferential (n : ℕ) :
    ℂ ⊗[ℝ] V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V :=
  TensorProduct.AlgebraTensorModule.lift <| LinearMap.toSpanSingleton ℂ _ <|
    LinearMap.baseChangeHom ℝ ℂ _ _ ∘ₗ koszulDifferentialₗ ℝ V n ∘ₗ innerₗ V

/-- *Contraction by a complex vector* $`i_{\theta}`, from
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^{n+1} V` to
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^n V`, conjugate-linear in
$`\theta \in \mathbb{C} \otimes_{\mathbb{R}} V`: on $`\theta = c \otimes u` it is
$`\operatorname{conj}(c)` times the complexification of the contraction by
$`\langle u, \cdot \rangle` ({forward}`TauCeti.complexContraction_tmul`). It is the adjoint of
{forward_lean}`TauCeti.complexWedgeLeft n θ` for the Hermitian Gram metrics
({forward}`TauCeti.sesqComplexification_complexWedgeLeft`). -/
def complexContraction (n : ℕ) :
    ℂ ⊗[ℝ] V →ₗ⋆[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V :=
  (complexKoszulDifferential n).comp (tmulConj V)

/-- Contraction by $`c \otimes u` is $`\operatorname{conj}(c)` times the complexification of the
contraction by $`\langle u, \cdot \rangle`. -/
@[simp]
theorem complexContraction_tmul (n : ℕ) (c : ℂ) (u : V) :
    complexContraction n (c ⊗ₜ u) =
      starRingEnd ℂ c • (koszulDifferential (innerₗ V u) n).baseChange ℂ := by
  simp [complexContraction, complexKoszulDifferential, tmulConj_tmul]

/-- Conjugating the coefficients commutes with exterior multiplication:
$`\operatorname{conj}(\theta \land x) = \operatorname{conj}(\theta) \land \operatorname{conj}(x)`.
-/
@[simp]
theorem tmulConj_complexWedgeLeft (n : ℕ) (θ : ℂ ⊗[ℝ] V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^n V) :
    tmulConj _ (complexWedgeLeft n θ x) = complexWedgeLeft n (tmulConj V θ) (tmulConj _ x) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp [h, h']
  | tmul c u => simp

/-- Conjugating the coefficients commutes with contraction:
$`\operatorname{conj}(i_{\theta}(y)) = i_{\operatorname{conj}(\theta)}(\operatorname{conj}(y))`. -/
@[simp]
theorem tmulConj_complexContraction (n : ℕ) (θ : ℂ ⊗[ℝ] V) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V) :
    tmulConj _ (complexContraction n θ y) =
      complexContraction n (tmulConj V θ) (tmulConj _ y) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp [h, h']
  | tmul c u => simp

/-- *Contraction is adjoint to wedge* for the Hermitian Gram metrics:
$`h(\theta \wedge x, y) = h(x, i_{\theta} y)` for
$`x \in \mathbb{C} \otimes_{\mathbb{R}} \bigwedge^n V` and
$`y \in \mathbb{C} \otimes_{\mathbb{R}} \bigwedge^{n+1} V`. -/
theorem sesqComplexification_complexWedgeLeft [FiniteDimensional ℝ V] (n : ℕ) (θ : ℂ ⊗[ℝ] V)
    (x : ℂ ⊗[ℝ] ⋀[ℝ]^n V) (y : ℂ ⊗[ℝ] ⋀[ℝ]^(n + 1) V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^(n + 1) V))
        (complexWedgeLeft n θ x) y =
      LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^n V)) x
        (complexContraction n θ y) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul c u =>
    induction x using TensorProduct.inductionOn with
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul d x =>
      induction y using TensorProduct.inductionOn with
      | add y y' h h' => simp only [map_add, h, h']
      | tmul e y =>
        simp only [complexWedgeLeft_tmul, complexContraction_tmul, LinearMap.smul_apply,
          LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
          LinearMap.BilinForm.sesqComplexification_tmul_tmul, innerₗ_apply_apply,
          inner_wedgeLeft_eq_inner_koszulDifferential, map_mul]
        ring

/-- *Wedge and contraction anticommute to the Gram product*: on
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^{n+1} V`,
$`e_{\theta} i_{\eta} + i_{\eta} e_{\theta} = h(\eta, \theta) \operatorname{Id}`, where
$`e_{\theta}` is exterior multiplication by {lean}`θ`, $`i_{\eta}` the contraction by {lean}`η` and
$`h` the Hermitian Gram metric of {lean}`V`. -/
theorem complexWedgeLeft_comp_complexContraction_add (n : ℕ) (θ η : ℂ ⊗[ℝ] V) :
    complexWedgeLeft n θ ∘ₗ complexContraction n η +
        complexContraction (n + 1) η ∘ₗ complexWedgeLeft (n + 1) θ =
      LinearMap.BilinForm.sesqComplexification (innerₗ V) η θ • LinearMap.id := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, add_smul, ← h, ← h']
    abel
  | tmul c u =>
    induction η using TensorProduct.inductionOn with
    | add η η' h h' =>
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_apply, add_smul,
        ← h, ← h']
      abel
    | tmul d w =>
      -- the complexification of the real identity `ε_u ι_w + ι_w ε_u = ⟪w, u⟫`
      have key := congrArg (LinearMap.baseChange ℂ)
        (wedgeLeft_comp_koszulDifferential_add (innerₗ V w) u n)
      simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_smul,
        LinearMap.baseChange_id, innerₗ_apply_apply] at key
      simp only [complexWedgeLeft_tmul, complexContraction_tmul, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        innerₗ_apply_apply, smul_smul]
      rw [mul_comm c, ← smul_add, key]
      module

/-- In degree $`0`, contracting after wedging is multiplication by the Gram product:
$`i_{\eta} e_{\theta} = h(\eta, \theta) \operatorname{Id}` on
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^0 V`. -/
theorem complexContraction_comp_complexWedgeLeft_zero (θ η : ℂ ⊗[ℝ] V) :
    complexContraction 0 η ∘ₗ complexWedgeLeft 0 θ =
      LinearMap.BilinForm.sesqComplexification (innerₗ V) η θ • LinearMap.id := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' => simp only [map_add, LinearMap.comp_add, add_smul, h, h']
  | tmul c u =>
    induction η using TensorProduct.inductionOn with
    | add η η' h h' =>
      simp only [map_add, LinearMap.add_comp, LinearMap.add_apply, add_smul, h, h']
    | tmul d w =>
      have key := congrArg (LinearMap.baseChange ℂ)
        (koszulDifferential_comp_wedgeLeft_zero (innerₗ V w) u)
      simp only [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_id,
        innerₗ_apply_apply] at key
      simp only [complexWedgeLeft_tmul, complexContraction_tmul, LinearMap.smul_comp,
        LinearMap.comp_smul, key, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        innerₗ_apply_apply]
      module

/-! ### Parts of type $`(1,0)` and $`(0,1)` -/

namespace AlmostComplexStructure

variable (J : AlmostComplexStructure V)

/-- For an orthogonal almost complex structure {lean}`J`, the Hermitian Gram square of the
$`(0,1)`-part $`v^{0,1}` of a real vector {lean}`v` is $`\|v\|^2 / 2`. -/
theorem sesqComplexification_innerₗ_antiholomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v : V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ V) (J.antiholomorphicPart v)
        (J.antiholomorphicPart v) = ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [J.sesqComplexification_antiholomorphicPart_self ⟨fun v w ↦ real_inner_comm w v⟩
      (g := innerₗ V) hJ, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  push_cast
  ring

/-- For an orthogonal almost complex structure {lean}`J`, the Hermitian Gram square of the
$`(1,0)`-part $`v^{1,0}` of a real vector {lean}`v` is $`\|v\|^2 / 2`. -/
theorem sesqComplexification_innerₗ_holomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v : V) :
    LinearMap.BilinForm.sesqComplexification (innerₗ V) (J.holomorphicPart v)
        (J.holomorphicPart v) = ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [J.sesqComplexification_holomorphicPart_self ⟨fun v w ↦ real_inner_comm w v⟩
      (g := innerₗ V) hJ, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  push_cast
  ring

/-- *The anticommutator for $`(0,1)`-parts*: for an orthogonal almost complex structure {lean}`J`
and real vectors {lean}`v`, {lean}`w`, wedge with $`v^{0,1}` and contraction by $`w^{0,1}`
anticommute to $`h(w^{0,1}, v^{0,1}) = (\langle w, v \rangle + i \langle w, J(v) \rangle) / 2`. -/
theorem complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v w : V) :
    complexWedgeLeft n (J.antiholomorphicPart v) ∘ₗ
          complexContraction n (J.antiholomorphicPart w) +
        complexContraction (n + 1) (J.antiholomorphicPart w) ∘ₗ
          complexWedgeLeft (n + 1) (J.antiholomorphicPart v) =
      (2⁻¹ * ((⟪w, v⟫ : ℂ) + Complex.I * (⟪w, J v⟫ : ℂ))) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_antiholomorphicPart_antiholomorphicPart (g := innerₗ V) hJ,
    innerₗ_apply_apply, innerₗ_apply_apply]

/-- *The anticommutator for $`(1,0)`-parts*: for an orthogonal almost complex structure {lean}`J`
and real vectors {lean}`v`, {lean}`w`, wedge with $`v^{1,0}` and contraction by $`w^{1,0}`
anticommute to $`h(w^{1,0}, v^{1,0}) = (\langle w, v \rangle - i \langle w, J(v) \rangle) / 2`. -/
theorem complexWedgeLeft_comp_complexContraction_add_holomorphicPart
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v w : V) :
    complexWedgeLeft n (J.holomorphicPart v) ∘ₗ complexContraction n (J.holomorphicPart w) +
        complexContraction (n + 1) (J.holomorphicPart w) ∘ₗ
          complexWedgeLeft (n + 1) (J.holomorphicPart v) =
      (2⁻¹ * ((⟪w, v⟫ : ℂ) - Complex.I * (⟪w, J v⟫ : ℂ))) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_holomorphicPart_holomorphicPart (g := innerₗ V) hJ,
    innerₗ_apply_apply, innerₗ_apply_apply]

/-- *The pointwise Dolbeault symbol identity*: for an orthogonal almost complex structure {lean}`J`
and a real vector {lean}`v`, wedge and contraction by the $`(0,1)`-part $`v^{0,1}` anticommute to
$`\|v\|^2 / 2`. -/
theorem complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v : V) :
    complexWedgeLeft n (J.antiholomorphicPart v) ∘ₗ
          complexContraction n (J.antiholomorphicPart v) +
        complexContraction (n + 1) (J.antiholomorphicPart v) ∘ₗ
          complexWedgeLeft (n + 1) (J.antiholomorphicPart v) =
      (‖v‖ ^ 2 / 2 : ℝ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_innerₗ_antiholomorphicPart_self hJ]
  module

/-- For an orthogonal almost complex structure {lean}`J` and a real vector {lean}`v`, wedge and
contraction by the $`(1,0)`-part $`v^{1,0}` anticommute to $`\|v\|^2 / 2`. -/
theorem complexWedgeLeft_comp_complexContraction_add_holomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v : V) :
    complexWedgeLeft n (J.holomorphicPart v) ∘ₗ complexContraction n (J.holomorphicPart v) +
        complexContraction (n + 1) (J.holomorphicPart v) ∘ₗ
          complexWedgeLeft (n + 1) (J.holomorphicPart v) =
      (‖v‖ ^ 2 / 2 : ℝ) • LinearMap.id := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_innerₗ_holomorphicPart_self hJ]
  module

/-- In degree $`0`, contraction after wedge by the $`(0,1)`-part $`v^{0,1}` of a real vector
{lean}`v` is multiplication by $`\|v\|^2 / 2`, for an orthogonal almost complex structure {lean}`J`.
-/
theorem complexContraction_comp_complexWedgeLeft_zero_antiholomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v : V) :
    complexContraction 0 (J.antiholomorphicPart v) ∘ₗ
        complexWedgeLeft 0 (J.antiholomorphicPart v) =
      (‖v‖ ^ 2 / 2 : ℝ) • LinearMap.id := by
  rw [complexContraction_comp_complexWedgeLeft_zero,
    J.sesqComplexification_innerₗ_antiholomorphicPart_self hJ]
  module

/-- In degree $`0`, contraction after wedge by the $`(1,0)`-part $`v^{1,0}` of a real vector
{lean}`v` is multiplication by $`\|v\|^2 / 2`, for an orthogonal almost complex structure {lean}`J`.
-/
theorem complexContraction_comp_complexWedgeLeft_zero_holomorphicPart_self
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (v : V) :
    complexContraction 0 (J.holomorphicPart v) ∘ₗ complexWedgeLeft 0 (J.holomorphicPart v) =
      (‖v‖ ^ 2 / 2 : ℝ) • LinearMap.id := by
  rw [complexContraction_comp_complexWedgeLeft_zero,
    J.sesqComplexification_innerₗ_holomorphicPart_self hJ]
  module

/-- *Mixed anticommutators vanish*: for an orthogonal almost complex structure {lean}`J`, wedge with
a $`(1,0)`-part and contraction by a $`(0,1)`-part anticommute. -/
theorem complexWedgeLeft_comp_complexContraction_add_holomorphicPart_antiholomorphicPart
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v w : V) :
    complexWedgeLeft n (J.holomorphicPart v) ∘ₗ complexContraction n (J.antiholomorphicPart w) +
        complexContraction (n + 1) (J.antiholomorphicPart w) ∘ₗ
          complexWedgeLeft (n + 1) (J.holomorphicPart v) = 0 := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_antiholomorphicPart_holomorphicPart (g := innerₗ V) hJ, zero_smul]

/-- *Mixed anticommutators vanish*: for an orthogonal almost complex structure {lean}`J`, wedge with
a $`(0,1)`-part and contraction by a $`(1,0)`-part anticommute. -/
theorem complexWedgeLeft_comp_complexContraction_add_antiholomorphicPart_holomorphicPart
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (n : ℕ) (v w : V) :
    complexWedgeLeft n (J.antiholomorphicPart v) ∘ₗ complexContraction n (J.holomorphicPart w) +
        complexContraction (n + 1) (J.holomorphicPart w) ∘ₗ
          complexWedgeLeft (n + 1) (J.antiholomorphicPart v) = 0 := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    J.sesqComplexification_holomorphicPart_antiholomorphicPart (g := innerₗ V) hJ, zero_smul]

end AlmostComplexStructure

/-- *Mixed-type anticommutators vanish.* Let {lean}`f` be a skew-adjoint endomorphism of {lean}`V`,
such as an orthogonal complex structure $`J`. If {lean}`η` and {lean}`θ` are eigenvectors of the
complexification of {lean}`f` for eigenvalues {lean}`z` and {lean}`w` with
$`\operatorname{conj}(z) + w \ne 0`, they are Gram orthogonal, so
$`e_{\theta} i_{\eta} + i_{\eta} e_{\theta} = 0`. For $`J` this applies to {lean}`θ` of type
$`(1,0)` and {lean}`η` of type $`(0,1)` ($`z = -I`, $`w = I`), and to the reverse types. -/
theorem complexWedgeLeft_comp_complexContraction_add_eq_zero {f : V →ₗ[ℝ] V}
    (hf : ∀ v w, ⟪f v, w⟫ = -⟪v, f w⟫) (n : ℕ) {θ η : ℂ ⊗[ℝ] V} {z w : ℂ}
    (hzw : starRingEnd ℂ z + w ≠ 0) (hη : η ∈ Module.End.eigenspace (f.baseChange ℂ) z)
    (hθ : θ ∈ Module.End.eigenspace (f.baseChange ℂ) w) :
    complexWedgeLeft n θ ∘ₗ complexContraction n η +
        complexContraction (n + 1) η ∘ₗ complexWedgeLeft (n + 1) θ = 0 := by
  rw [complexWedgeLeft_comp_complexContraction_add,
    LinearMap.BilinForm.sesqComplexification_eq_zero_of_mem_eigenspace_of_skewAdjoint
      (B := innerₗ V) hf hzw hη hθ, zero_smul]

end TauCeti
