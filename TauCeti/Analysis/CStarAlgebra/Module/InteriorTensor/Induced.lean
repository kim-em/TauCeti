/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps induced on interior tensor products by adjointable maps of either factor

Let $`E` and $`E'` be right Hilbert $`B`-modules and $`(F, \varphi)` a Hilbert $`A`-module with a
left action $`\varphi`, a non-unital $`\star`-homomorphism of $`\mathbb{C}`-algebras from $`B` to
the adjointable maps of the Hilbert $`A`-module $`F`. An adjointable map $`T : E \to E'` induces an
adjointable map $`T \otimes 1 : E \otimes_B F \to E' \otimes_B F`,
$`x \otimes y \mapsto T x \otimes y`, with adjoint $`T^* \otimes 1` and $`\|T \otimes 1\| \le \|T\|`
(Raeburn–Williams, Chapter 2). The bound comes from the inequality
$`\langle (T \otimes 1) t, (T \otimes 1) t\rangle \le \|T\|^2 \langle t, t\rangle` on the algebraic
tensor product, proved by writing $`\|T\|^2 - T^* T = R^* R` in the C⋆-algebra of adjointable maps
of $`E`. For $`E = E'` this gives a unital $`\star`-homomorphism $`L_B(E) \to L_A(E \otimes_B F)`,
which makes $`E \otimes_B F` an $`A'`–$`A` correspondence whenever $`E` is an $`A'`–$`B`
correspondence.

In the second factor, an adjointable map $`S : F \to F'` of Hilbert $`A`-modules that intertwines
the left actions, $`S \varphi(b) = \varphi'(b) S`, induces
$`1 \otimes S : E \otimes_B F \to E \otimes_B F'` with adjoint $`1 \otimes S^*` and
$`\|1 \otimes S\| \le \|S\|`. Here $`\|S\|^2 - S^* S` commutes with $`\varphi(B)`, and so does its
square root $`R`, which makes
$`\langle t, (1 \otimes R^2) t\rangle = \langle(1 \otimes R) t, (1 \otimes R) t\rangle` positive.

## Main declarations

* {forward}`TauCeti.InteriorTensor.rTensor`,
  {forward (full := TauCeti.InteriorTensor.innerForm_rTensor_left)}`innerForm_rTensor_left`,
  {forward (full := TauCeti.InteriorTensor.innerForm_rTensor_rTensor_le)}`innerForm_rTensor_rTensor_le`:
  $`T \otimes 1` on the algebraic tensor product, its adjoint identity and the $`\|T\|^2` bound.
* {forward}`TauCeti.InteriorTensorProduct.mapOfAdjointPair`,
  {forward (full := TauCeti.InteriorTensorProduct.adjoint_mapOfAdjointPair)}`adjoint_mapOfAdjointPair`,
  {forward (full := TauCeti.InteriorTensorProduct.norm_mapOfAdjointPair_le)}`norm_mapOfAdjointPair_le`:
  a bounded adjoint pair of linear maps of algebraic tensor products extended to an adjointable map
  of interior tensor products.
* the map {forward}`TauCeti.InteriorTensorProduct.rTensor` applied to $`\varphi` and $`T`, an
  adjointable map of Hilbert $`A`-modules $`E \otimes_B F \to E' \otimes_B F`, with
  {forward (full := TauCeti.InteriorTensorProduct.rTensor_ofTensor)}`rTensor_ofTensor`,
  {forward (full := TauCeti.InteriorTensorProduct.rTensor_tmul)}`rTensor_tmul`,
  {forward (full := TauCeti.InteriorTensorProduct.adjoint_rTensor)}`adjoint_rTensor`,
  {forward (full := TauCeti.InteriorTensorProduct.norm_rTensor_le)}`norm_rTensor_le`,
  {forward (full := TauCeti.InteriorTensorProduct.rTensor_comp)}`rTensor_comp`,
  {forward (full := TauCeti.InteriorTensorProduct.rTensor_one)}`rTensor_one`,
  {forward (full := TauCeti.InteriorTensorProduct.rTensor_zero)}`rTensor_zero`,
  {forward (full := TauCeti.InteriorTensorProduct.rTensor_add)}`rTensor_add`,
  {forward (full := TauCeti.InteriorTensorProduct.rTensor_sub)}`rTensor_sub`,
  {forward (full := TauCeti.InteriorTensorProduct.rTensor_smul)}`rTensor_smul`.
* {forward}`TauCeti.InteriorTensor.lTensor`,
  {forward (full := TauCeti.InteriorTensor.innerForm_lTensor_left)}`innerForm_lTensor_left`,
  {forward (full := TauCeti.InteriorTensor.innerForm_lTensor_lTensor_le)}`innerForm_lTensor_lTensor_le`:
  $`1 \otimes S` on the algebraic tensor product for an intertwiner $`S`, its adjoint identity and
  the $`\|S\|^2` bound.
* the map {forward}`TauCeti.InteriorTensorProduct.lTensor` applied to $`E` and the intertwining
  hypothesis hS, an adjointable map of Hilbert $`A`-modules $`E \otimes_B F \to E \otimes_B F'`,
  with {forward (full := TauCeti.InteriorTensorProduct.lTensor_ofTensor)}`lTensor_ofTensor`,
  {forward (full := TauCeti.InteriorTensorProduct.lTensor_tmul)}`lTensor_tmul`,
  {forward (full := TauCeti.InteriorTensorProduct.adjoint_lTensor)}`adjoint_lTensor`,
  {forward (full := TauCeti.InteriorTensorProduct.norm_lTensor_le)}`norm_lTensor_le`,
  {forward (full := TauCeti.InteriorTensorProduct.lTensor_comp)}`lTensor_comp`,
  {forward (full := TauCeti.InteriorTensorProduct.lTensor_one)}`lTensor_one`,
  {forward (full := TauCeti.InteriorTensorProduct.lTensor_zero)}`lTensor_zero`,
  {forward (full := TauCeti.InteriorTensorProduct.lTensor_add)}`lTensor_add`,
  {forward (full := TauCeti.InteriorTensorProduct.lTensor_sub)}`lTensor_sub`,
  {forward (full := TauCeti.InteriorTensorProduct.lTensor_smul)}`lTensor_smul`.
* {forward}`TauCeti.InteriorTensorProduct.rTensorStarAlgHom`: the unital $`\star`-homomorphism
  of $`\mathbb{C}`-algebras from $`L_B(E)` to $`L_A(E \otimes_B F)`, $`T \mapsto T \otimes 1`.

## References

* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct UniformSpace

namespace TauCeti

namespace InteriorTensor

variable {A B E E' E'' F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul Bᵐᵒᵖ E''] [CStarModule Bᵐᵒᵖ E'']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

variable (F) in
/-- The map $`T \otimes 1 : E \otimes_{\mathbb{C}} F \to E' \otimes_{\mathbb{C}} F` induced by an
adjointable map $`T : E \to E'`. -/
noncomputable def rTensor (T : AdjointableMap Bᵐᵒᵖ E E') : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F :=
  T.toContinuousLinearMap.toLinearMap.rTensor F

@[simp] theorem rTensor_tmul (T : AdjointableMap Bᵐᵒᵖ E E') (x : E) (y : F) :
    rTensor F T (x ⊗ₜ y) = T x ⊗ₜ y := by
  simp [rTensor]

theorem rTensor_comp (S : AdjointableMap Bᵐᵒᵖ E' E'') (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor F (S.comp T) = rTensor F S ∘ₗ rTensor F T :=
  TensorProduct.ext' fun _ _ => by simp

@[simp] theorem rTensor_one :
    rTensor F (1 : AdjointableMap Bᵐᵒᵖ E E) = LinearMap.id :=
  TensorProduct.ext' fun _ _ => by simp

theorem rTensor_sub (S T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor F (S - T) = rTensor F S - rTensor F T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.sub_tmul]

theorem rTensor_smul (c : ℂ) (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor F (c • T) = c • rTensor F T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.smul_tmul']

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The adjoint identity $`\langle(T \otimes 1) t, t'\rangle = \langle t, (T^* \otimes 1) t'\rangle`
on the algebraic tensor product. -/
theorem innerForm_rTensor_left (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F)
    (t' : E' ⊗[ℂ] F) :
    innerForm φ (rTensor F T t) t' = innerForm φ t (rTensor F T.adjoint t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x' y' => simp [AdjointableMap.unop_adjoint_inner_right]

variable [StarOrderedRing A] [StarOrderedRing B] [CompleteSpace E]

/-- *The $`\|T\|^2` bound.* For an adjointable $`T : E \to E'`,
$`\langle (T \otimes 1) t, (T \otimes 1) t\rangle \le \|T\|^2 \langle t, t\rangle` on the algebraic
tensor product. -/
theorem innerForm_rTensor_rTensor_le (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    innerForm φ (rTensor F T t) (rTensor F T t) ≤ (‖T‖ ^ 2 : ℝ) • innerForm φ t t := by
  set Q : AdjointableMap Bᵐᵒᵖ E E := ((‖T‖ ^ 2 : ℝ) : ℂ) • 1 - T.adjoint.comp T with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ, sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact T.adjoint_comp_self_le_algebraMap_norm_sq
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ0
  have hRR : 0 ≤ innerForm φ t (rTensor F Q t) := by
    rw [hR, AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def, rTensor_comp,
      LinearMap.comp_apply, ← innerForm_rTensor_left]
    exact innerForm_self_nonneg φ _
  rw [hQ, rTensor_sub, rTensor_smul, rTensor_one, rTensor_comp] at hRR
  rw [← Complex.coe_smul]
  simpa [map_sub, innerForm_rTensor_left, sub_nonneg] using hRR

end InteriorTensor

namespace InteriorTensor

section LTensor

variable {A B E F F' : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']

variable (E) in
/-- The map $`1 \otimes S : E \otimes_{\mathbb{C}} F \to E \otimes_{\mathbb{C}} F'` induced by an
adjointable map $`S : F \to F'`. -/
noncomputable def lTensor (S : AdjointableMap A F F') : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F' :=
  S.toContinuousLinearMap.toLinearMap.lTensor E

@[simp] theorem lTensor_tmul (S : AdjointableMap A F F') (x : E) (y : F) :
    lTensor E S (x ⊗ₜ y) = x ⊗ₜ S y := by
  simp [lTensor]

theorem lTensor_comp {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul A F'']
    [CStarModule A F''] (S : AdjointableMap A F' F'') (T : AdjointableMap A F F') :
    lTensor E (S.comp T) = lTensor E S ∘ₗ lTensor E T :=
  TensorProduct.ext' fun _ _ => by simp

@[simp] theorem lTensor_one : lTensor E (1 : AdjointableMap A F F) = LinearMap.id :=
  TensorProduct.ext' fun _ _ => by simp

theorem lTensor_sub (S T : AdjointableMap A F F') :
    lTensor E (S - T) = lTensor E S - lTensor E T :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_sub]

theorem lTensor_smul (c : ℂ) (S : AdjointableMap A F F') :
    lTensor E (c • S) = c • lTensor E S :=
  TensorProduct.ext' fun _ _ => by simp [TensorProduct.tmul_smul]

variable {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} {φ' : B →⋆ₙₐ[ℂ] AdjointableMap A F' F'}

/-- The adjoint identity $`\langle(1 \otimes S) t, t'\rangle = \langle t, (1 \otimes S^*) t'\rangle`
for an intertwiner {lean}`S`. -/
theorem innerForm_lTensor_left {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) (t' : E ⊗[ℂ] F') :
    innerForm φ' (lTensor E S t) t' = innerForm φ t (lTensor E S.adjoint t') := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x' y' =>
      simp [← AdjointableMap.adjoint_inner_right, ← AdjointableMap.comp_apply,
        AdjointableMap.adjoint_comp_eq_comp_adjoint hS]

variable [StarOrderedRing A] [StarOrderedRing B] [CompleteSpace F]

/-- *The $`\|S\|^2` bound.* For an adjointable $`S : F \to F'` intertwining the left actions,
$`\langle (1 \otimes S) t, (1 \otimes S) t\rangle \le \|S\|^2 \langle t, t\rangle` on the algebraic
tensor product. -/
theorem innerForm_lTensor_lTensor_le {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) :
    innerForm φ' (lTensor E S t) (lTensor E S t) ≤ (‖S‖ ^ 2 : ℝ) • innerForm φ t t := by
  set Q : AdjointableMap A F F := ((‖S‖ ^ 2 : ℝ) : ℂ) • 1 - S.adjoint.comp S with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ, sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact S.adjoint_comp_self_le_algebraMap_norm_sq
  have hQc : ∀ b, Commute Q (φ b) := fun b => by
    refine ((Commute.one_left _).smul_left _).sub_left ?_
    rw [commute_iff_eq, AdjointableMap.mul_def, AdjointableMap.mul_def]
    calc (S.adjoint.comp S).comp (φ b) = S.adjoint.comp ((φ' b).comp S) := by
          rw [AdjointableMap.comp_assoc, hS]
      _ = (φ b).comp (S.adjoint.comp S) := by
          rw [← AdjointableMap.comp_assoc, AdjointableMap.adjoint_comp_eq_comp_adjoint hS,
            AdjointableMap.comp_assoc]
  set R := CFC.sqrt Q with hR
  have hRc : ∀ b, R.comp (φ b) = (φ b).comp R := fun b => by
    -- `CFC.sqrt` is `cfcₙ NNReal.sqrt` by definition (unfolded by its equation lemma).
    rw [← AdjointableMap.mul_def, ← AdjointableMap.mul_def, hR, CFC.sqrt]
    exact ((hQc b).cfcₙ_nnreal NNReal.sqrt).eq
  have hRR : R.adjoint.comp R = Q := by
    rw [← AdjointableMap.star_eq_adjoint, (CFC.sqrt_nonneg Q).isSelfAdjoint.star_eq,
      ← AdjointableMap.mul_def, hR, CFC.sqrt_mul_sqrt_self Q hQ0]
  have h0 : 0 ≤ innerForm φ t (lTensor E Q t) := by
    rw [← hRR, lTensor_comp, LinearMap.comp_apply, ← innerForm_lTensor_left hRc]
    exact innerForm_self_nonneg φ _
  rw [hQ, lTensor_sub, lTensor_smul, lTensor_one, lTensor_comp] at h0
  rw [← Complex.coe_smul]
  simpa [map_sub, innerForm_lTensor_left hS, sub_nonneg] using h0

end LTensor

end InteriorTensor

open InteriorTensor

namespace InteriorTensorProduct

section AdjointPair

variable {A B B' E E' F F' : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul B'ᵐᵒᵖ E'] [CStarModule B'ᵐᵒᵖ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F']
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} {ψ : B' →⋆ₙₐ[ℂ] AdjointableMap A F' F'}

/-- The bound $`\|f t\| \le |c| \|t\|` on the algebraic interior tensor product, for a linear map
{lean}`f` with $`\langle f t, f t\rangle \le c^2 \langle t, t\rangle`. -/
private theorem norm_pre_le {f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F'} {c : ℝ}
    (hf : ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t) (t : Pre E φ) :
    ‖(Pre.ofTensor (f t.toTensor) : Pre E' ψ)‖ ≤ |c| * ‖t‖ := by
  rw [PosSemidefCStarModule.norm_eq_sqrt_norm_inner_self (A := A),
    PosSemidefCStarModule.norm_eq_sqrt_norm_inner_self (A := A) t, Pre.inner_def, Pre.inner_def,
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ‖innerForm ψ (f t.toTensor) (f t.toTensor)‖
      ≤ ‖c ^ 2 • innerForm φ t.toTensor t.toTensor‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg (hf _) (innerForm_self_nonneg ψ _)
    _ = c ^ 2 * ‖innerForm φ t.toTensor t.toTensor‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]

/-- A linear map {lean}`f` with $`\langle f t, f t\rangle \le c^2 \langle t, t\rangle` as a
continuous linear map of algebraic interior tensor products. -/
private noncomputable def preMap (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
    (hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t) :
    Pre E φ →L[ℂ] Pre E' ψ :=
  LinearMap.mkContinuousOfExistsBound
    ((Pre.linearEquivTensor E' ψ).symm.toLinearMap ∘ₗ f ∘ₗ
      (Pre.linearEquivTensor E φ).toLinearMap)
    (hf.elim fun c hc => ⟨|c|, fun t => by simpa using norm_pre_le hc t⟩)

@[simp] private theorem preMap_ofTensor (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
    (hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t) (t : E ⊗[ℂ] F) :
    preMap f hf (Pre.ofTensor t) = Pre.ofTensor (f t) := by
  simp [preMap]

private theorem inner_mapCLM_preMap_left (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
    (g : E' ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] F) (hfg : ∀ t t', innerForm ψ (f t) t' = innerForm φ t (g t'))
    (hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t)
    (hg : ∃ c : ℝ, ∀ t', innerForm φ (g t') (g t') ≤ c ^ 2 • innerForm ψ t' t')
    (z : InteriorTensorProduct E φ) (w : InteriorTensorProduct E' ψ) :
    inner A (mapCLM (preMap f hf) z) w = inner A z (mapCLM (preMap g hg) w) := by
  have hc₁ := CStarModule.continuous_inner (A := A) (E := InteriorTensorProduct E' ψ)
  have hc₂ := CStarModule.continuous_inner (A := A) (E := InteriorTensorProduct E φ)
  refine induction_on z (isClosed_eq (hc₁.comp ((mapCLM _).continuous.prodMk
    continuous_const)) (hc₂.comp (continuous_id.prodMk continuous_const))) fun t => ?_
  refine induction_on w (isClosed_eq (hc₁.comp (continuous_const.prodMk continuous_id))
    (hc₂.comp (continuous_const.prodMk (mapCLM _).continuous))) fun t' => ?_
  simp [hfg]

/-- *A bounded adjoint pair on the algebraic tensor products extends.* A linear map
$`f : E \otimes_{\mathbb{C}} F \to E' \otimes_{\mathbb{C}} F'` with an adjoint {lean}`g` for
{name}`TauCeti.InteriorTensor.innerForm`, where both are bounded in the sense
$`\langle f t, f t\rangle \le c^2 \langle t, t\rangle`, induces an adjointable map
$`E \otimes_B F \to E' \otimes_{B'} F'`,
$`\operatorname{ofTensor}(t) \mapsto \operatorname{ofTensor}(f(t))`, with adjoint induced by
{lean}`g` ({forward}`adjoint_mapOfAdjointPair`). -/
noncomputable def mapOfAdjointPair (f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F')
    (g : E' ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] F) (hfg : ∀ t t', innerForm ψ (f t) t' = innerForm φ t (g t'))
    (hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t)
    (hg : ∃ c : ℝ, ∀ t', innerForm φ (g t') (g t') ≤ c ^ 2 • innerForm ψ t' t') :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' ψ) where
  toContinuousLinearMap := mapCLM (preMap f hf)
  adjoint' := mapCLM (preMap g hg)
  inner_map_eq' := inner_mapCLM_preMap_left f g hfg hf hg

variable {f : E ⊗[ℂ] F →ₗ[ℂ] E' ⊗[ℂ] F'} {g : E' ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] F}
  {hfg : ∀ t t', innerForm ψ (f t) t' = innerForm φ t (g t')}
  {hf : ∃ c : ℝ, ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t}
  {hg : ∃ c : ℝ, ∀ t', innerForm φ (g t') (g t') ≤ c ^ 2 • innerForm ψ t' t'}

@[simp] theorem mapOfAdjointPair_ofTensor (t : E ⊗[ℂ] F) :
    mapOfAdjointPair f g hfg hf hg (ofTensor E φ t) = ofTensor E' ψ (f t) :=
  (mapCLM_ofTensor _ t).trans (congrArg _ (congrArg Pre.toTensor (preMap_ofTensor f hf t)))

/-- The adjoint of the map induced by {lean}`f` is the map induced by its adjoint {lean}`g`. -/
@[simp] theorem adjoint_mapOfAdjointPair :
    (mapOfAdjointPair f g hfg hf hg).adjoint = mapOfAdjointPair g f
      (fun t' t => by rw [← star_innerForm, ← hfg, star_innerForm]) hg hf :=
  AdjointableMap.ext fun w => AdjointableMap.adjoint_mk_apply _ _ _ w

/-- The map induced by {lean}`f` has norm at most {lean}`c` when
$`\langle f t, f t\rangle \le c^2 \langle t, t\rangle`. -/
theorem norm_mapOfAdjointPair_le {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ t, innerForm ψ (f t) (f t) ≤ c ^ 2 • innerForm φ t t) :
    ‖mapOfAdjointPair f g hfg hf hg‖ ≤ c := by
  refine AdjointableMap.opNorm_le_bound _ hc fun z => ?_
  refine induction_on z (isClosed_le (map_continuous _).norm
    (continuous_const.mul continuous_norm)) fun t => ?_
  rw [mapOfAdjointPair_ofTensor, norm_ofTensor, norm_ofTensor, ← abs_of_nonneg hc]
  exact norm_pre_le hfc (Pre.ofTensor t)

end AdjointPair

section RTensor

variable {A B E E' E'' F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [SMul Bᵐᵒᵖ E''] [CStarModule Bᵐᵒᵖ E'']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

variable (φ) in
/-- *The induced map* $`T \otimes 1 : E \otimes_B F \to E' \otimes_B F`,
$`x \otimes y \mapsto T x \otimes y`, of an adjointable map $`T : E \to E'`; its adjoint is
$`T^* \otimes 1` ({forward}`adjoint_rTensor`). -/
noncomputable def rTensor (T : AdjointableMap Bᵐᵒᵖ E E') :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E' φ) :=
  mapOfAdjointPair (InteriorTensor.rTensor F T) (InteriorTensor.rTensor F T.adjoint)
    (innerForm_rTensor_left φ T) ⟨‖T‖, innerForm_rTensor_rTensor_le φ T⟩
    ⟨‖T.adjoint‖, innerForm_rTensor_rTensor_le φ T.adjoint⟩

@[simp] theorem rTensor_ofTensor (T : AdjointableMap Bᵐᵒᵖ E E') (t : E ⊗[ℂ] F) :
    rTensor φ T (ofTensor E φ t) = ofTensor E' φ (InteriorTensor.rTensor F T t) :=
  mapOfAdjointPair_ofTensor t

@[simp] theorem rTensor_tmul (T : AdjointableMap Bᵐᵒᵖ E E') (x : E) (y : F) :
    rTensor φ T (tmul E φ x y) = tmul E' φ (T x) y := by
  rw [← ofTensor_tmul, rTensor_ofTensor, InteriorTensor.rTensor_tmul, ofTensor_tmul]

/-- $`(T \otimes 1)^* = T^* \otimes 1`. -/
@[simp] theorem adjoint_rTensor (T : AdjointableMap Bᵐᵒᵖ E E') :
    (rTensor φ T).adjoint = rTensor φ T.adjoint := by
  simp only [rTensor, adjoint_mapOfAdjointPair, AdjointableMap.adjoint_adjoint]

/-- $`\|T \otimes 1\| \le \|T\|`. -/
theorem norm_rTensor_le (T : AdjointableMap Bᵐᵒᵖ E E') : ‖rTensor φ T‖ ≤ ‖T‖ :=
  norm_mapOfAdjointPair_le (norm_nonneg T) (innerForm_rTensor_rTensor_le φ T)

/-- $`(S T) \otimes 1 = (S \otimes 1) (T \otimes 1)`. -/
theorem rTensor_comp [CompleteSpace E''] (S : AdjointableMap Bᵐᵒᵖ E' E'')
    (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (S.comp T) = (rTensor φ S).comp (rTensor φ T) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- $`1 \otimes 1 = 1`. -/
@[simp] theorem rTensor_one :
    rTensor φ (1 : AdjointableMap Bᵐᵒᵖ E E) = 1 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- $`0 \otimes 1 = 0`. -/
@[simp] theorem rTensor_zero :
    rTensor φ (0 : AdjointableMap Bᵐᵒᵖ E E') = 0 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- $`(S + T) \otimes 1 = S \otimes 1 + T \otimes 1`. -/
theorem rTensor_add (S T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (S + T) = rTensor φ S + rTensor φ T :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [add_tmul]

/-- $`(S - T) \otimes 1 = S \otimes 1 - T \otimes 1`. -/
theorem rTensor_sub (S T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (S - T) = rTensor φ S - rTensor φ T :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [sub_tmul]

/-- $`(c T) \otimes 1 = c (T \otimes 1)`. -/
theorem rTensor_smul (c : ℂ) (T : AdjointableMap Bᵐᵒᵖ E E') :
    rTensor φ (c • T) = c • rTensor φ T :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [smul_tmul']

variable (E φ) in
/-- *The induced left action* $`L_B(E) \to L_A(E \otimes_B F)`, $`T \mapsto T \otimes 1`, a unital
$`\star`-homomorphism. Composed with the left action of an $`A'`–{lean}`B` correspondence {lean}`E`,
it makes $`E \otimes_B F` an $`A'`–{lean}`A` correspondence. -/
noncomputable def rTensorStarAlgHom :
    AdjointableMap Bᵐᵒᵖ E E →⋆ₐ[ℂ] AdjointableMap A (InteriorTensorProduct E φ)
      (InteriorTensorProduct E φ) where
  toFun := rTensor φ
  map_one' := rTensor_one
  map_mul' S T := rTensor_comp S T
  map_zero' := rTensor_zero
  map_add' := rTensor_add
  commutes' c := AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by
    simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
  map_star' T := (adjoint_rTensor T).symm

@[simp] theorem rTensorStarAlgHom_apply (T : AdjointableMap Bᵐᵒᵖ E E) :
    rTensorStarAlgHom E φ T = rTensor φ T :=
  (rfl)

end RTensor

section LTensor

variable {A B E F F' F'' : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul A F'] [CStarModule A F'] [CompleteSpace F']
  [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul A F''] [CStarModule A F'']
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F} {φ' : B →⋆ₙₐ[ℂ] AdjointableMap A F' F'}

variable (E) in
/-- *The induced map* $`1 \otimes S : E \otimes_B F \to E \otimes_B F'`,
$`x \otimes y \mapsto x \otimes S y`, of an adjointable map $`S : F \to F'` intertwining the left
actions, $`S \varphi(b) = \varphi'(b) S`; its adjoint is $`1 \otimes S^*`
({forward}`adjoint_lTensor`). -/
noncomputable def lTensor {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ') :=
  mapOfAdjointPair (InteriorTensor.lTensor E S) (InteriorTensor.lTensor E S.adjoint)
    (innerForm_lTensor_left hS) ⟨‖S‖, innerForm_lTensor_lTensor_le hS⟩
    ⟨‖S.adjoint‖,
      innerForm_lTensor_lTensor_le (AdjointableMap.adjoint_comp_eq_comp_adjoint hS)⟩

@[simp] theorem lTensor_ofTensor {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (t : E ⊗[ℂ] F) :
    lTensor E hS (ofTensor E φ t) = ofTensor E φ' (InteriorTensor.lTensor E S t) :=
  mapOfAdjointPair_ofTensor t

@[simp] theorem lTensor_tmul {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (x : E) (y : F) :
    lTensor E hS (tmul E φ x y) = tmul E φ' x (S y) := by
  rw [← ofTensor_tmul, lTensor_ofTensor, InteriorTensor.lTensor_tmul, ofTensor_tmul]

/-- $`(1 \otimes S)^* = 1 \otimes S^*`. -/
@[simp] theorem adjoint_lTensor {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) :
    (lTensor E hS).adjoint = lTensor E (AdjointableMap.adjoint_comp_eq_comp_adjoint hS) := by
  simp only [lTensor, adjoint_mapOfAdjointPair, AdjointableMap.adjoint_adjoint]

/-- $`\|1 \otimes S\| \le \|S\|`. -/
theorem norm_lTensor_le {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) : ‖lTensor E hS‖ ≤ ‖S‖ :=
  norm_mapOfAdjointPair_le (norm_nonneg S) (innerForm_lTensor_lTensor_le hS)

/-- $`1 \otimes (S' S) = (1 \otimes S') (1 \otimes S)`. -/
theorem lTensor_comp [CompleteSpace F''] {φ'' : B →⋆ₙₐ[ℂ] AdjointableMap A F'' F''}
    {S' : AdjointableMap A F' F''} {S : AdjointableMap A F F'}
    (hS' : ∀ b, S'.comp (φ' b) = (φ'' b).comp S') (hS : ∀ b, S.comp (φ b) = (φ' b).comp S)
    (hS'S : ∀ b, (S'.comp S).comp (φ b) = (φ'' b).comp (S'.comp S)) :
    lTensor E hS'S = (lTensor E hS').comp (lTensor E hS) :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- $`1 \otimes 1 = 1`. -/
@[simp] theorem lTensor_one (h : ∀ b, (1 : AdjointableMap A F F).comp (φ b) = (φ b).comp 1) :
    lTensor E h = 1 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- $`1 \otimes 0 = 0`. -/
@[simp] theorem lTensor_zero
    (h : ∀ b, (0 : AdjointableMap A F F').comp (φ b) = (φ' b).comp 0) :
    lTensor E h = 0 :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp

/-- $`1 \otimes (S + S') = 1 \otimes S + 1 \otimes S'`. -/
theorem lTensor_add {S S' : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (hS' : ∀ b, S'.comp (φ b) = (φ' b).comp S')
    (h : ∀ b, (S + S').comp (φ b) = (φ' b).comp (S + S')) :
    lTensor E h = lTensor E hS + lTensor E hS' :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [tmul_add]

/-- $`1 \otimes (S - S') = 1 \otimes S - 1 \otimes S'`. -/
theorem lTensor_sub {S S' : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (hS' : ∀ b, S'.comp (φ b) = (φ' b).comp S')
    (h : ∀ b, (S - S').comp (φ b) = (φ' b).comp (S - S')) :
    lTensor E h = lTensor E hS - lTensor E hS' :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [tmul_sub]

/-- $`1 \otimes (c S) = c (1 \otimes S)`. -/
theorem lTensor_smul (c : ℂ) {S : AdjointableMap A F F'}
    (hS : ∀ b, S.comp (φ b) = (φ' b).comp S) (h : ∀ b, (c • S).comp (φ b) = (φ' b).comp (c • S)) :
    lTensor E h = c • lTensor E hS :=
  AdjointableMap.toContinuousLinearMap_injective <| ext fun x y => by simp [tmul_smul]

end LTensor

end InteriorTensorProduct

end TauCeti
