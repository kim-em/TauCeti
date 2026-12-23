/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm
import TauCeti.Analysis.Normed.Operator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of the projective and injective tensor products

Bounded operators $`f`, a continuous $`\Bbbk`-linear map from $`E` to $`E'`, and $`g`, a continuous
$`\Bbbk`-linear map from $`F` to $`F'`, induce the operator $`x \otimes y \mapsto f(x) \otimes g(y)`
on algebraic tensor products. This file shows that it is bounded, with norm at most
$`\|f\| \cdot \|g\|`, for both the projective and the injective seminorm. Together with the values
on pure tensors over $`\mathbb{R}` and $`\mathbb{C}`, this says that both are uniform cross norms.
The induced operators {forward_lean (ns := TauCeti)}`ProjectiveTensor.mapL f g` and
{forward_lean (ns := TauCeti)}`InjectiveTensor.mapL f g` respect identities and composition, and
the contraction from the projective to the injective tensor product is natural with respect to
them. Composing the operator that the universal property
{name (full := TauCeti.ProjectiveTensor.liftIsometry)}`ProjectiveTensor.liftIsometry` attaches to a
bilinear map with {forward (full := TauCeti.ProjectiveTensor.mapL)}`ProjectiveTensor.mapL` applied
to $`f` and $`g` precomposes that bilinear map with $`f` and $`g`.

On the dual of $`E'`, the operator induced by {name}`TensorProduct.map` applied to $`f`, $`g` and
$`u` is $`g \circ \operatorname{contractStrongDual}(u) \circ f^*`, where $`f^*` is the adjoint
{name}`ContinuousLinearMap.precomp` over 𝕜 applied to $`f`
({forward}`TensorProduct.contractStrongDual_map`); with $`\|f\cdot\| \le \|f\|` this gives the
injective bound.

## Main definitions

* {forward}`TauCeti.ProjectiveTensor.mapL` and {forward}`TauCeti.InjectiveTensor.mapL`: the
  operators induced by a pair of bounded operators, with
  {forward (full := TauCeti.ProjectiveTensor.mapL)}`ProjectiveTensor.mapL` bundled bilinearly as
  {forward}`TauCeti.ProjectiveTensor.mapLBilinear`.

## Main results

* {forward}`TensorProduct.projectiveSeminorm_map_le` and
  {forward}`TensorProduct.injectiveSeminorm_map_le`: the seminorm of {name}`TensorProduct.map`
  applied to $`f`, $`g` and $`u` is at most $`\|f\| \cdot \|g\|` times the seminorm of $`u`.
* {forward}`TauCeti.ProjectiveTensor.norm_mapL_le` and
  {forward}`TauCeti.InjectiveTensor.norm_mapL_le`:
  $`\|\operatorname{mapL}(f, g)\| \le \|f\| \cdot \|g\|`.
* {forward}`TauCeti.ProjectiveTensor.mapL_comp` and {forward}`TauCeti.InjectiveTensor.mapL_comp`:
  functoriality.
* {forward}`TauCeti.ProjectiveTensor.mapL_id_comp_tmulL_flip` and
  {forward}`TauCeti.ProjectiveTensor.mapL_id_comp_tmulL`: $`f \otimes 1` and $`1 \otimes g` act on
  pure tensors through the factor they do not fix.
* {forward}`TauCeti.ProjectiveTensor.toInjectiveTensor_comp_mapL`: naturality of the contraction
  from the projective to the injective tensor product.

## References

* R. A. Ryan, _Introduction to Tensor Products of Banach Spaces_, Springer, 2002, §§2.1, 3.1.

The construction of {forward (full := TauCeti.ProjectiveTensor.mapL)}`ProjectiveTensor.mapL` follows
Mathlib's
{name (scope := "Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm")}`PiTensorProduct.mapL`
for the projective seminorm on finite-family tensor products.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- The linear map induced on algebraic tensors by {lean}`B.bilinearComp f g`, the bilinear map
{lean}`fun x y => B (f x) (g y)`, is the one induced by {lean}`B` evaluated on
{name}`TensorProduct.map` applied to $`f`, $`g` and $`u`. -/
theorem lift_bilinearComp {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (B : E' →L[𝕜] F' →L[𝕜] G) (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : E ⊗[𝕜] F) :
    lift (B.bilinearComp f g).toLinearMap₁₂ u =
      lift B.toLinearMap₁₂ (map f.toLinearMap g.toLinearMap u) :=
  (LinearMap.congr_fun (lift_comp_map B.toLinearMap₁₂ f.toLinearMap g.toLinearMap) u).symm

/-- The projective seminorm of {name}`TensorProduct.map` applied to $`f`, $`g` and $`u` is at most
$`\|f\| \cdot \|g\|` times that of {lean}`u`.
-/
theorem projectiveSeminorm_map_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : E ⊗[𝕜] F) :
    projectiveSeminorm 𝕜 E' F' (map f.toLinearMap g.toLinearMap u) ≤
      ‖f‖ * ‖g‖ * projectiveSeminorm 𝕜 E F u :=
  apply_le_mul_projectiveSeminorm (by positivity) (fun x y ↦
    calc projectiveSeminorm 𝕜 E' F' (map f.toLinearMap g.toLinearMap (x ⊗ₜ y))
        ≤ ‖f x‖ * ‖g y‖ := projectiveSeminorm_tmul_le (f x) (g y)
      _ ≤ (‖f‖ * ‖x‖) * (‖g‖ * ‖y‖) := by gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖f‖ * ‖g‖ * (‖x‖ * ‖y‖) := by ring) u

/-- The operator on the dual induced by {name}`TensorProduct.map` applied to $`f`, $`g` and $`u` is
$`g \circ \operatorname{contractStrongDual}(u) \circ f^*`, where $`f^*` is the adjoint of {lean}`f`.
-/
theorem contractStrongDual_map (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : E ⊗[𝕜] F) :
    contractStrongDual 𝕜 E' F' (map f.toLinearMap g.toLinearMap u) =
      g ∘L contractStrongDual 𝕜 E F u ∘L
        (ContinuousLinearMap.precomp 𝕜 f : StrongDual 𝕜 E' →L[𝕜] StrongDual 𝕜 E) := by
  induction u with
  | tmul x y => ext φ; simp
  | add u v hu hv => simp [hu, hv, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- The injective seminorm of {name}`TensorProduct.map` applied to $`f`, $`g` and $`u` is at most
$`\|f\| \cdot \|g\|` times that of {lean}`u`.
-/
theorem injectiveSeminorm_map_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : E ⊗[𝕜] F) :
    injectiveSeminorm 𝕜 E' F' (map f.toLinearMap g.toLinearMap u) ≤
      ‖f‖ * ‖g‖ * injectiveSeminorm 𝕜 E F u := by
  rw [injectiveSeminorm_apply, injectiveSeminorm_apply, contractStrongDual_map]
  calc ‖g ∘L contractStrongDual 𝕜 E F u ∘L
        (ContinuousLinearMap.precomp 𝕜 f : StrongDual 𝕜 E' →L[𝕜] StrongDual 𝕜 E)‖
      ≤ ‖g‖ * (‖contractStrongDual 𝕜 E F u‖ *
          ‖(ContinuousLinearMap.precomp 𝕜 f : StrongDual 𝕜 E' →L[𝕜] StrongDual 𝕜 E)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ‖g‖ * (‖contractStrongDual 𝕜 E F u‖ * ‖f‖) := by
        gcongr; exact ContinuousLinearMap.norm_precomp_le f
    _ = ‖f‖ * ‖g‖ * ‖contractStrongDual 𝕜 E F u‖ := by ring

end TensorProduct

namespace TauCeti

variable {𝕜 E E' E'' F F' F'' G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [SeminormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

namespace ProjectiveTensor

/-- The bounded operator $`x \otimes y \mapsto f(x) \otimes g(y)` between projective tensor products
induced by bounded operators {lean}`f` and {lean}`g`. -/
noncomputable def mapL (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    ProjectiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E' F' :=
  LinearMap.mkContinuous ((linearEquiv 𝕜 E' F').symm.toLinearMap ∘ₗ
      _root_.TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ (linearEquiv 𝕜 E F).toLinearMap)
    (‖f‖ * ‖g‖) fun u ↦ by
      simpa [norm_def] using TensorProduct.projectiveSeminorm_map_le f g u.toTensorProduct

/-- The induced operator acts on the underlying tensor by {name}`TensorProduct.map`. -/
@[simp]
theorem mapL_apply (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : ProjectiveTensor 𝕜 E F) :
    mapL f g u = ⟨_root_.TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := by
  simp [mapL]

/-- The induced operator sends {lean}`x ⊗ₜ[𝕜] y` to {lean}`f x ⊗ₜ[𝕜] g y`. -/
theorem mapL_tmul (f : E →L[𝕜] E') (g : F →L[𝕜] F') (x : E) (y : F) :
    mapL f g ⟨x ⊗ₜ y⟩ = ⟨f x ⊗ₜ g y⟩ := by
  simp

/-- The operator induced by {lean}`f` and {lean}`g` on projective tensor products has norm at most
$`\|f\| \cdot \|g\|`. -/
theorem norm_mapL_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') : ‖mapL f g‖ ≤ ‖f‖ * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The identity operators induce the identity of the projective tensor product. -/
@[simp]
theorem mapL_id :
    mapL (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (ProjectiveTensor 𝕜 E F) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- The operator induced on projective tensor products respects composition. -/
theorem mapL_comp (f₂ : E' →L[𝕜] E'') (f₁ : E →L[𝕜] E') (g₂ : F' →L[𝕜] F'') (g₁ : F →L[𝕜] F') :
    mapL (f₂ ∘L f₁) (g₂ ∘L g₁) = mapL f₂ g₂ ∘L mapL f₁ g₁ :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Composing the operator induced by a bilinear map {lean}`B` with {lean}`mapL f g` gives the
operator induced by {lean}`fun x y => B (f x) (g y)`. -/
theorem liftIsometry_comp_mapL (B : E' →L[𝕜] F' →L[𝕜] G) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    liftIsometry 𝕜 E' F' G B ∘L mapL f g = liftIsometry 𝕜 E F G (B.bilinearComp f g) :=
  continuousLinearMap_ext fun x y ↦ by simp

theorem mapL_add_left (f₁ f₂ : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL (f₁ + f₂) g = mapL f₁ g + mapL f₂ g :=
  continuousLinearMap_ext fun _ _ ↦ by simp [TensorProduct.add_tmul]

theorem mapL_add_right (f : E →L[𝕜] E') (g₁ g₂ : F →L[𝕜] F') :
    mapL f (g₁ + g₂) = mapL f g₁ + mapL f g₂ :=
  continuousLinearMap_ext fun _ _ ↦ by simp [TensorProduct.tmul_add]

theorem mapL_smul_left (a : 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL (a • f) g = a • mapL f g :=
  continuousLinearMap_ext fun _ _ ↦ by simp [← TensorProduct.smul_tmul']

theorem mapL_smul_right (a : 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapL f (a • g) = a • mapL f g :=
  continuousLinearMap_ext fun _ _ ↦ by simp [TensorProduct.tmul_smul]

@[simp] theorem mapL_zero_left (g : F →L[𝕜] F') : mapL (0 : E →L[𝕜] E') g = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem mapL_zero_right (f : E →L[𝕜] E') : mapL f (0 : F →L[𝕜] F') = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

variable (𝕜 E E' F F') in
/-- Bundled continuous bilinear operator sending $`(f, g)` to {name}`mapL` applied to $`f` and
$`g`. -/
noncomputable def mapLBilinear :
    (E →L[𝕜] E') →L[𝕜] (F →L[𝕜] F') →L[𝕜] ProjectiveTensor 𝕜 E F →L[𝕜] ProjectiveTensor 𝕜 E' F' :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 mapL mapL_add_left mapL_smul_left mapL_add_right mapL_smul_right)
    1 fun f g ↦ by simpa using norm_mapL_le f g

@[simp] theorem mapLBilinear_apply (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapLBilinear 𝕜 E E' F F' f g = mapL f g := (rfl)

/-- $`f \otimes 1` intertwines $`\cdot \otimes y` with {lean}`f`:
$`(f \otimes 1) (x \otimes y) = f x \otimes y`. -/
theorem mapL_id_comp_tmulL_flip (f : E →L[𝕜] E') (y : F) :
    mapL f (ContinuousLinearMap.id 𝕜 F) ∘L (tmulL 𝕜 E F).flip y = (tmulL 𝕜 E' F).flip y ∘L f := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, tmulL_apply,
    mapL_tmul, ContinuousLinearMap.id_apply]

/-- $`1 \otimes g` intertwines $`x \otimes \cdot` with {lean}`g`:
$`(1 \otimes g) (x \otimes y) = x \otimes g y`. -/
theorem mapL_id_comp_tmulL (g : F →L[𝕜] F') (x : E) :
    mapL (ContinuousLinearMap.id 𝕜 E) g ∘L tmulL 𝕜 E F x = tmulL 𝕜 E F' x ∘L g := by
  ext y
  simp only [ContinuousLinearMap.comp_apply, tmulL_apply, mapL_tmul, ContinuousLinearMap.id_apply]

end ProjectiveTensor

namespace InjectiveTensor

/-- The bounded operator $`x \otimes y \mapsto f(x) \otimes g(y)` between injective tensor products
induced by bounded operators {lean}`f` and {lean}`g`. -/
noncomputable def mapL (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    InjectiveTensor 𝕜 E F →L[𝕜] InjectiveTensor 𝕜 E' F' :=
  LinearMap.mkContinuous ((linearEquiv 𝕜 E' F').symm.toLinearMap ∘ₗ
      _root_.TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ (linearEquiv 𝕜 E F).toLinearMap)
    (‖f‖ * ‖g‖) fun u ↦ by
      simpa [norm_def] using TensorProduct.injectiveSeminorm_map_le f g u.toTensorProduct

/-- The induced operator acts on the underlying tensor by {name}`TensorProduct.map`. -/
@[simp]
theorem mapL_apply (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : InjectiveTensor 𝕜 E F) :
    mapL f g u = ⟨_root_.TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := by
  simp [mapL]

/-- The induced operator sends {lean}`x ⊗ₜ[𝕜] y` to {lean}`f x ⊗ₜ[𝕜] g y`. -/
theorem mapL_tmul (f : E →L[𝕜] E') (g : F →L[𝕜] F') (x : E) (y : F) :
    mapL f g ⟨x ⊗ₜ y⟩ = ⟨f x ⊗ₜ g y⟩ := by
  simp

/-- The operator induced by {lean}`f` and {lean}`g` on injective tensor products has norm at most
$`\|f\| \cdot \|g\|`. -/
theorem norm_mapL_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') : ‖mapL f g‖ ≤ ‖f‖ * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The identity operators induce the identity of the injective tensor product. -/
@[simp]
theorem mapL_id :
    mapL (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (InjectiveTensor 𝕜 E F) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- The operator induced on injective tensor products respects composition. -/
theorem mapL_comp (f₂ : E' →L[𝕜] E'') (f₁ : E →L[𝕜] E') (g₂ : F' →L[𝕜] F'') (g₁ : F →L[𝕜] F') :
    mapL (f₂ ∘L f₁) (g₂ ∘L g₁) = mapL f₂ g₂ ∘L mapL f₁ g₁ :=
  continuousLinearMap_ext fun _ _ ↦ by simp

end InjectiveTensor

/-- The contraction from the projective to the injective tensor product is natural: it
intertwines the operators induced by {lean}`f` and {lean}`g`. -/
theorem ProjectiveTensor.toInjectiveTensor_comp_mapL (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    ProjectiveTensor.toInjectiveTensor 𝕜 E' F' ∘L ProjectiveTensor.mapL f g =
      InjectiveTensor.mapL f g ∘L ProjectiveTensor.toInjectiveTensor 𝕜 E F :=
  ProjectiveTensor.continuousLinearMap_ext fun x y ↦ by simp

end TauCeti
