/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Volume on $`L^2` products: componentwise maps and Fubini's theorem

The volume of the $`L^2` product {forward_lean}`WithLp 2 (U × V)` of two finite-dimensional real
inner product spaces is the product of the volumes of the factors (Mathlib's
{name}`WithLp.volume_preserving_ofLp`). So the componentwise map $`(x, y) \mapsto (f x, g y)` of two
volume-preserving maps preserves volume ({forward}`MeasureTheory.MeasurePreserving.withLpProdMap`),
the measure-theoretic counterpart of Mathlib's {name}`Isometry.withLpProdMap`. A typical instance is
a map of {forward_lean}`WithLp 2 (ℝ × E)` that keeps the first coordinate and moves the second by a
volume-preserving map of $`E`.

The same identification of volumes transfers integrability between {forward_lean}`WithLp 2 (U × V)`
and the product measure on $`U \times V` ({forward}`MeasureTheory.integrable_comp_toLp_prod_iff`).
It gives Fubini's theorem on {forward_lean}`WithLp 2 (U × V)`: the integral of an integrable
function is the iterated integral over the two factors, in either order
({forward}`MeasureTheory.Integrable.integral_eq_integral_integral_toLp` and
{forward}`MeasureTheory.Integrable.integral_eq_integral_integral_toLp_symm`). A tensor product
$`(x, y) \mapsto g x \cdot f y` of almost everywhere strongly measurable functions is almost
everywhere strongly measurable on {forward_lean}`WithLp 2 (U × V)`
({forward}`MeasureTheory.AEStronglyMeasurable.withLp_prod_smul`).

Finally, the identification {name}`EuclideanSpace.finAddEquivProd` of $`\mathbb{R}^{n+m}` with
$`\mathbb{R}^n \times \mathbb{R}^m` preserves volume
({forward}`EuclideanSpace.volume_preserving_finAddEquivProd`).
-/

public section

namespace MeasureTheory.MeasurePreserving

variable {U V U' V' : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup U']
  [InnerProductSpace ℝ U'] [FiniteDimensional ℝ U'] [MeasurableSpace U'] [BorelSpace U']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [MeasurableSpace V']
  [BorelSpace V']

/-- On $`L^2` products of finite-dimensional real inner product spaces, the componentwise map
$`(x, y) \mapsto (f x, g y)` of two volume-preserving maps preserves volume. -/
theorem withLpProdMap {f : U → U'} {g : V → V'} (hf : MeasurePreserving f)
    (hg : MeasurePreserving g) : MeasurePreserving (WithLp.map 2 (Prod.map f g)) :=
  (WithLp.volume_preserving_toLp U' V').comp
    ((hf.prod hg).comp (WithLp.volume_preserving_ofLp U V))

end MeasureTheory.MeasurePreserving

namespace MeasureTheory

open WithLp

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
  {f : WithLp 2 (U × V) → W}

/-- A function on {lean}`WithLp 2 (U × V)` is integrable exactly when $`(x, y) \mapsto f (x, y)` is
integrable for the product of the volumes of the factors. -/
theorem integrable_comp_toLp_prod_iff :
    Integrable (fun q : U × V ↦ f (toLp 2 q)) (volume.prod volume) ↔ Integrable f :=
  (volume_preserving_toLp U V).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (U × V)).measurableEmbedding

namespace Integrable

/-- Pulling an integrable function on a product back along the additive equivalence from its
$`L^2` product preserves integrability. -/
theorem comp_withLp_addEquiv {g : U × V → W} (hg : Integrable g) :
    Integrable (g ∘ WithLp.addEquiv 2 (U × V)) := by
  simpa only [Function.comp_def, WithLp.addEquiv_apply] using
    (volume_preserving_ofLp U V).integrable_comp_of_integrable hg

/-- The integrability of {lean}`f` on {lean}`WithLp 2 (U × V)` gives that of
$`(x, y) \mapsto f (x, y)` for the product of the volumes of the factors. -/
theorem comp_toLp_prod (hf : Integrable f) :
    Integrable (fun q : U × V ↦ f (toLp 2 q)) (volume.prod volume) :=
  integrable_comp_toLp_prod_iff.mpr hf

variable [NormedSpace ℝ W]

/-- *Fubini's theorem on {lean}`WithLp 2 (U × V)`*, integrating in the second variable first:
$`\int f(z)\,dz = \int \left(\int f(x, y)\,dy\right) dx`. -/
theorem integral_eq_integral_integral_toLp (hf : Integrable f) :
    ∫ z, f z = ∫ x, ∫ y, f (toLp 2 (x, y)) := by
  rw [← (volume_preserving_toLp U V).integral_comp
    (MeasurableEquiv.toLp 2 (U × V)).measurableEmbedding, Measure.volume_eq_prod,
    integral_prod _ hf.comp_toLp_prod]

/-- *Fubini's theorem on {lean}`WithLp 2 (U × V)`*, integrating in the first variable first:
$`\int f(z)\,dz = \int \left(\int f(x, y)\,dx\right) dy`. -/
theorem integral_eq_integral_integral_toLp_symm (hf : Integrable f) :
    ∫ z, f z = ∫ y, ∫ x, f (toLp 2 (x, y)) := by
  rw [← (volume_preserving_toLp U V).integral_comp
    (MeasurableEquiv.toLp 2 (U × V)).measurableEmbedding, Measure.volume_eq_prod,
    integral_prod_symm _ hf.comp_toLp_prod]

end Integrable

end MeasureTheory

section Tensor

open MeasureTheory WithLp

variable {U V 𝕜 ε : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace 𝕜] [TopologicalSpace ε] [SMul 𝕜 ε] [ContinuousSMul 𝕜 ε]
  {g : U → 𝕜} {f : V → ε}

/-- The tensor product $`(x, y) \mapsto g x \cdot f y` of almost everywhere strongly measurable
functions is almost everywhere strongly measurable on {lean}`WithLp 2 (U × V)`. -/
theorem MeasureTheory.AEStronglyMeasurable.withLp_prod_smul (hg : AEStronglyMeasurable g volume)
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun z : WithLp 2 (U × V) ↦ g z.fst • f z.snd) volume :=
  by simpa only [Function.comp_def, Pi.smul_apply', WithLp.ofLp_fst, WithLp.ofLp_snd] using
    (hg.comp_fst.smul hf.comp_snd).comp_measurePreserving (volume_preserving_ofLp U V)

end Tensor

/-- The identification {name}`EuclideanSpace.finAddEquivProd` of $`\mathbb{R}^{n+m}` with
$`\mathbb{R}^n \times \mathbb{R}^m` preserves volume: it is a linear isometry onto the $`L^2`
product $`\operatorname{WithLp}(2, \mathbb{R}^n \times \mathbb{R}^m)`, whose volume is the product
of the volumes of the factors ({name}`WithLp.volume_preserving_ofLp`). -/
theorem EuclideanSpace.volume_preserving_finAddEquivProd {n m : ℕ} :
    MeasureTheory.MeasurePreserving (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)) :=
  (WithLp.volume_preserving_ofLp _ _).comp (LinearIsometryEquiv.measurePreserving
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 fun _ ↦ ℝ)))
