/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional
import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationChange
import TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Morse complex of a product manifold

Let $`f` be a Morse function on a compact boundaryless manifold $`M` and $`X` a Morse–Smale
pseudo-gradient adapted to $`f`, and likewise $`g`, $`Y` on $`N`. The mod-two Morse complex of the
separated sum $`f \circ \operatorname{fst} + g \circ \operatorname{snd}` on $`M \times N`, for the
product field $`(X, Y)`, is the tensor product of the mod-two Morse complexes
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseChainProdEquiv_comp_morseBoundary`). This
file proves the integral version, with its Koszul sign.

Orientation data $`\mathfrak{o}` for $`X` and $`\mathfrak{o}'` for $`Y`
({name}`TauCeti.MorseOrientation`) give product orientation data
$`\operatorname{prod}(\mathfrak{o}, \mathfrak{o}')` ({forward}`TauCeti.MorseOrientation.prod`): at
$`(p, q)` the product of the Morse charts, with the orientation of the unstable manifold of $`p`
followed by that of $`q` ({forward}`TauCeti.MorseChart.prodOrientation`). With homological grading
by the Morse index, the integral Morse boundary of the product is then

$`\partial (p \otimes q) = \partial p \otimes q + (-1)^{\operatorname{ind}(p)}\, p \otimes \partial q`

({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseChainProdEquiv_comp_signedMorseBoundary`),
over every commutative ring of coefficients. The boundary of the product squares to zero for every
pair of pseudo-gradients on one-dimensional manifolds, since both factors, and hence the product,
are then Morse–Smale
({forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one)}`signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one`
in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). Likewise it vanishes whenever the
boundaries of the factors do, and then for every choice of orientation data on the product, not only
the product orientation data
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeff_prod_eq_zero`).

The trajectories of index one of the product are those of $`X` with a constant second component and
those of $`Y` with a constant first component
({name}`TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice_prod_right`,
{name}`TauCeti.IsAdaptedPseudoGradient.morseTrajectorySlice_prod_left`). Their signs compare the
product orientation, transported by the unstable frame, with the direction of the flow followed by
the orientation at the end. The unstable frames and the normal coordinates of the product are the
products of those of the factors ({module}`TauCeti.Geometry.Manifold.Morse.Stable.Prod`), so the
comparison map of the product is built from those of the factors
({forward}`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison_prod`), here that of the moving
factor and the identity of the constant one:

* along a trajectory of $`X` from $`p` to $`p'`, it is the comparison map of $`X` followed by the
  coordinates at $`q`, and the sign is that of $`X`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySign_prod_right`);
* along a trajectory of $`Y` from $`q` to $`q'`, the direction of the flow must pass the
  $`\operatorname{ind}(p)` coordinates at $`p` to come first, and the sign is
  $`(-1)^{\operatorname{ind}(p)}` times that of $`Y`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySign_prod_left`).

## Main definitions

* {forward}`TauCeti.MorseChart.prodOrientation`: the product orientation of the coordinates of
  negative weight of a product of Morse charts.
* {forward}`TauCeti.MorseOrientation.prod`: orientation data on a product.

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySign_prod_right` and
  {forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySign_prod_left`: the signs of the trajectories
  of a product; {forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySign_prod_right_of_mem` and
  {forward}`TauCeti.IsAdaptedPseudoGradient.trajectorySign_prod_left_of_mem` state them for
  orientation data.
* {forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_prod_of_morseIndex_eq_add_one`:
  the boundary coefficients of a product as sums of the signs of its trajectories.
* {forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_prod_right`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_prod_left` and
  {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeff_prod_eq_zero_of_ne`:
  the boundary coefficients of a product along each factor, and between pairs differing in both
  components.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeff_prod`: the
  boundary coefficients of a product.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundaryCoeff_prod_eq_zero`: the
  integral Morse boundary of a product vanishes when those of the factors do.
* {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseChainProdEquiv_comp_signedMorseBoundary`:
  the integral Morse complex of a product is the tensor product complex, with the Koszul sign;
  {forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_morseChainProdEquiv_symm_tmul`
  states it on the chain corresponding to $`c \otimes d`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one)}`signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one`
  (in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`): the integral Morse boundary of a
  product of two one-dimensional manifolds squares to zero, for all pseudo-gradients.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the descending manifolds and the signs
  of flow lines) and §3, Exercise 2 (the Morse complex of a product).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-! ### Orientations of the coordinates of negative weight of a product of Morse charts -/

namespace MorseChart

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] {f : M → ℝ} {g : N → ℝ} {x : M}
  {y : N} (φ : MorseChart E f x) (ψ : MorseChart E' g y) [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E']

/-- *The product orientation of the coordinates of negative weight of a product of Morse charts*:
the orientation {lean}`op` of the coordinates of negative weight of {lean}`φ` followed by the
orientation {lean}`oq` of those of {lean}`ψ`. -/
noncomputable def prodOrientation
    (op : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (oq : Orientation ℝ ({j // ψ.weight j < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g y))) :
    Orientation ℝ ({i // (φ.prod ψ).weight i < 0} → ℝ)
      (Fin (manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y))) :=
  Orientation.map _ (φ.prodNegativeEquiv ψ).symm
    (Orientation.reindex ℝ _
      (finCongr (φ.manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd ψ).symm)
      (op.prod oq φ.finrank_negativeWeight_fun ψ.finrank_negativeWeight_fun))

variable {φ ψ}
  {op : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))}
  {oq : Orientation ℝ ({j // ψ.weight j < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g y))}

/-- The product orientation, read in the pairs of coordinates of negative weight of the two
charts, is the product of the two orientations. -/
theorem map_prodNegativeEquiv_prodOrientation :
    Orientation.map _ (φ.prodNegativeEquiv ψ) (φ.prodOrientation ψ op oq) =
      Orientation.reindex ℝ _
        (finCongr (φ.manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd ψ).symm)
        (op.prod oq φ.finrank_negativeWeight_fun ψ.finrank_negativeWeight_fun) := by
  rw [prodOrientation, ← Orientation.map_trans, LinearEquiv.symm_trans_self, Orientation.map_refl,
    Equiv.refl_apply]

/-- Reversing the orientation of the first factor reverses the product orientation. -/
@[simp]
theorem prodOrientation_neg_left : φ.prodOrientation ψ (-op) oq = -φ.prodOrientation ψ op oq := by
  rw [prodOrientation, Orientation.prod_neg_left, Orientation.reindex_neg, Orientation.map_neg,
    prodOrientation]

/-- Reversing the orientation of the second factor reverses the product orientation. -/
@[simp]
theorem prodOrientation_neg_right : φ.prodOrientation ψ op (-oq) = -φ.prodOrientation ψ op oq := by
  rw [prodOrientation, Orientation.prod_neg_right, Orientation.reindex_neg, Orientation.map_neg,
    prodOrientation]

end MorseChart

/-! ### Comparison maps along trajectories of a product -/

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y}

section Comparison

variable {p p' : M} {q q' : N} {φp : MorseChart E f p} {φp' : MorseChart E f p'}
  {ψq : MorseChart E' g q} {ψq' : MorseChart E' g q'}
  (hφp : ∀ z ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart z (X z)) =
    fun i ↦ -(φp.weight i * φp.coord (φp.toChart z) i))
  (hφp' : ∀ z ∈ φp'.toChart.source, φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart z (X z)) =
    fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart z) i))
  (hψq : ∀ z ∈ ψq.toChart.source, ψq.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψq.toChart z (Y z)) =
    fun i ↦ -(ψq.weight i * ψq.coord (ψq.toChart z) i))
  (hψq' : ∀ z ∈ ψq'.toChart.source, ψq'.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψq'.toChart z (Y z)) =
    fun i ↦ -(ψq'.weight i * ψq'.coord (ψq'.toChart z) i))
include hφp hφp' hψq hψq'

/-- *The comparison map of a product.* At a point $`(y_1, y_2)` of
$`(W^u(p) \cap W^s(p')) \times (W^u(q) \cap W^s(q'))`, the comparison map of the product charts
sends the pair $`(a, b)` of coordinates of negative weight to the sum of the derivative components
of the comparisons of {lean}`a` along {lean}`X` and of {lean}`b` along {lean}`Y`, together with the
pair of their normal coordinate components. -/
theorem trajectoryComparison_prod (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g) {y₁ : M}
    {y₂ : N} (hy₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet p')
    (hy₂ : y₂ ∈ hY.flow.unstableSet q ∩ hY.flow.stableSet q') (a : {i // φp.weight i < 0} → ℝ)
    (b : {j // ψq.weight j < 0} → ℝ) :
    (hX.prod hY).trajectoryComparison (φp.prod ψq) (φp'.prod ψq') (y₁, y₂)
        ((φp.prodNegativeEquiv ψq).symm (a, b)) =
      ((hX.trajectoryComparison φp φp' y₁ a).1 + (hY.trajectoryComparison ψq ψq' y₂ b).1,
        (φp'.prodNegativeEquiv ψq').symm
          ((hX.trajectoryComparison φp φp' y₁ a).2, (hY.trajectoryComparison ψq ψq' y₂ b).2)) := by
  have hF := unstableFrame_prod_prodNegativeEquiv_symm hφp hψq hf hg hy₁.1 hy₂.1 a b
  have hC := (hX.prod hY).trajectoryComparison_apply (φp.prod ψq) (φp'.prod ψq') (y₁, y₂)
    ((φp.prodNegativeEquiv ψq).symm (a, b))
  refine Prod.ext ?_ ?_
  · refine (congrArg Prod.fst hC).trans <|
      (congrArg (mvfderiv 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (y₁, y₂)) hF).trans ?_
    have hd := mvfderiv_comp_fst_add_comp_snd_apply (p := (y₁, y₂)) (hX.mdifferentiable y₁)
      (hY.mdifferentiable y₂) (hX.unstableFrame φp y₁ a, hY.unstableFrame ψq y₂ b)
    rw [← modelWithCornersSelf_prod] at hd
    refine hd.trans ?_
    rw [trajectoryComparison_apply, trajectoryComparison_apply]
  · refine (φp'.prodNegativeEquiv ψq').injective ?_
    refine (congrArg (fun c ↦ φp'.prodNegativeEquiv ψq' c.2) hC).trans <|
      (congrArg (fun v ↦ φp'.prodNegativeEquiv ψq'
        ((hX.prod hY).stableNormal (φp'.prod ψq') (y₁, y₂) v)) hF).trans ?_
    rw [prodNegativeEquiv_stableNormal_prod hφp' hψq' hy₁.2 hy₂.2, LinearEquiv.apply_symm_apply,
      trajectoryComparison_apply, trajectoryComparison_apply]

end Comparison

section SecondFactorConstant

variable {p p' : M} {q : N} {φp : MorseChart E f p} {φp' : MorseChart E f p'}
  {ψ : MorseChart E' g q}
  (hφp : ∀ z ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart z (X z)) =
    fun i ↦ -(φp.weight i * φp.coord (φp.toChart z) i))
  (hφp' : ∀ z ∈ φp'.toChart.source, φp'.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp'.toChart z (X z)) =
    fun i ↦ -(φp'.weight i * φp'.coord (φp'.toChart z) i))
  (hψ : ∀ z ∈ ψ.toChart.source, ψ.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.toChart z (Y z)) =
    fun i ↦ -(ψ.weight i * ψ.coord (ψ.toChart z) i))
include hφp hφp' hψ

/-- *The comparison map along a trajectory of the first factor.* At a point $`(y, q)` of a
trajectory of the product from $`(p, q)` to $`(p', q)`, with {lean}`q` a critical point of
{lean}`g`, the comparison map of the product charts sends the pair $`(a, b)` of coordinates of
negative weight to the comparison of {lean}`a` along the trajectory of {lean}`X` through {lean}`y`,
with {lean}`b` unchanged. -/
theorem trajectoryComparison_prod_right (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
    (hq : q ∈ criticalPoints 𝓘(ℝ, E') g) {y : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet p') (a : {i // φp.weight i < 0} → ℝ)
    (b : {j // ψ.weight j < 0} → ℝ) :
    (hX.prod hY).trajectoryComparison (φp.prod ψ) (φp'.prod ψ) (y, q)
        ((φp.prodNegativeEquiv ψ).symm (a, b)) =
      ((hX.trajectoryComparison φp φp' y a).1,
        (φp'.prodNegativeEquiv ψ).symm ((hX.trajectoryComparison φp φp' y a).2, b)) := by
  rw [trajectoryComparison_prod hφp hφp' hψ hψ hf hg hy
    (hY.mem_unstableSet_inter_stableSet_self (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq)) a b,
    hY.trajectoryComparison_apply ψ ψ q b, mem_criticalPoints.1 hq, zero_apply, add_zero,
    stableNormal_unstableFrame_self hψ]

/-- *The signs of the trajectories of the first factor.* Along a trajectory of the product from
$`(p, q)` to $`(p', q)` through $`(y, q)`, with {lean}`q` a critical point of {lean}`g`, the sign
for the product orientations is the sign of the trajectory of {lean}`X` through {lean}`y`: the
comparison map of the product is that of {lean}`X` times the identity of the coordinates of negative
weight at {lean}`q`, so it carries the product orientation to the product of the target orientation
of {lean}`X` with that at {lean}`q`. -/
theorem trajectorySign_prod_right (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
    (hq : q ∈ criticalPoints 𝓘(ℝ, E') g) {y : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet p')
    (hC : Bijective (hX.trajectoryComparison φp φp' y))
    {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))}
    {op' : Orientation ℝ ({i // φp'.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p'))}
    {oq : Orientation ℝ ({j // ψ.weight j < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g q))}
    (hpp' : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f p' + 1)
    (hPP' : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (p, q) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (p', q) + 1) :
    (hX.prod hY).trajectorySign (φp.prod ψ) (φp'.prod ψ) (φp.prodOrientation ψ op oq)
        (φp'.prodOrientation ψ op' oq) hPP' (y, q) =
      hX.trajectorySign φp φp' op op' hpp' y := by
  obtain ⟨u, hu, hmap⟩ :=
    exists_trajectorySign_eq_and_map_eq (op := op) (oq := op') (hpq := hpp') hC
  -- The comparison map of the product, as a composite of linear equivalences.
  set L := LinearEquiv.ofBijective _ hC
  set LP := (φp.prodNegativeEquiv ψ).trans ((L.prodCongr (LinearEquiv.refl ℝ _)).trans
    ((LinearEquiv.prodAssoc ℝ ℝ _ _).trans
      ((LinearEquiv.refl ℝ ℝ).prodCongr (φp'.prodNegativeEquiv ψ).symm))) with hLP_def
  have hLP (v) : LP v = (hX.prod hY).trajectoryComparison (φp.prod ψ) (φp'.prod ψ) (y, q) v := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (φp.prodNegativeEquiv ψ).symm.surjective v
    rw [trajectoryComparison_prod_right (hX := hX) (hY := hY) hφp hφp' hψ hf hg hq hy a b]
    simp only [LP, L, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.ofBijective_apply]
    -- The identity of `ℝ` acts on a value of the differential of `f`, a vector of the tangent
    -- space of `ℝ`, which `LinearEquiv.refl_apply` does not see as an element of `ℝ`.
    rfl
  rw [hu]
  refine trajectorySign_eq_of_map_eq LP hLP ?_
  -- Along the factor `L` of `LP`, the comparison map of `X` scales the orientation by `u`.
  simp only [hLP_def, Orientation.map_trans, MorseChart.map_prodNegativeEquiv_prodOrientation,
    Orientation.map_reindex, Orientation.map_prod, hmap, Orientation.map_refl, Equiv.refl_apply,
    Orientation.prod_units_smul_left, Orientation.reindex_units_smul, Orientation.map_units_smul]
  congr 1
  simp only [MorseChart.trajectoryTargetOrientation_def, MorseChart.prodOrientation,
    Orientation.prod_reindex_finCongr_left, Orientation.prod_reindex_finCongr_right,
    Orientation.map_reindex, Orientation.map_prodAssoc_prod, Orientation.map_prod,
    Orientation.map_refl, Equiv.refl_apply, Orientation.reindex_finCongr_reindex_finCongr]

end SecondFactorConstant

section FirstFactorConstant

variable {p : M} {q q' : N} {φ : MorseChart E f p} {ψq : MorseChart E' g q}
  {ψq' : MorseChart E' g q'}
  (hφ : ∀ z ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart z (X z)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart z) i))
  (hψq : ∀ z ∈ ψq.toChart.source, ψq.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψq.toChart z (Y z)) =
    fun i ↦ -(ψq.weight i * ψq.coord (ψq.toChart z) i))
  (hψq' : ∀ z ∈ ψq'.toChart.source, ψq'.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψq'.toChart z (Y z)) =
    fun i ↦ -(ψq'.weight i * ψq'.coord (ψq'.toChart z) i))
include hφ hψq hψq'

/-- *The comparison map along a trajectory of the second factor.* At a point $`(p, w)` of a
trajectory of the product from $`(p, q)` to $`(p, q')`, with {lean}`p` a critical point of
{lean}`f`, the comparison map of the product charts sends the pair $`(a, b)` of coordinates of
negative weight to the comparison of {lean}`b` along the trajectory of {lean}`Y` through {lean}`w`,
with {lean}`a` inserted after its derivative component. -/
theorem trajectoryComparison_prod_left (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) {w : N}
    (hw : w ∈ hY.flow.unstableSet q ∩ hY.flow.stableSet q') (a : {i // φ.weight i < 0} → ℝ)
    (b : {j // ψq.weight j < 0} → ℝ) :
    (hX.prod hY).trajectoryComparison (φ.prod ψq) (φ.prod ψq') (p, w)
        ((φ.prodNegativeEquiv ψq).symm (a, b)) =
      ((hY.trajectoryComparison ψq ψq' w b).1,
        (φ.prodNegativeEquiv ψq').symm (a, (hY.trajectoryComparison ψq ψq' w b).2)) := by
  rw [trajectoryComparison_prod hφ hφ hψq hψq' hf hg
    (hX.mem_unstableSet_inter_stableSet_self (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp)) hw a b,
    hX.trajectoryComparison_apply φ φ p a, mem_criticalPoints.1 hp, zero_apply, zero_add,
    stableNormal_unstableFrame_self hφ]

/-- *The signs of the trajectories of the second factor.* Along a trajectory of the product from
$`(p, q)` to $`(p, q')` through $`(p, w)`, with {lean}`p` a critical point of {lean}`f`, the sign
for the product orientations is $`(-1)^{\operatorname{ind}(p)}` times the sign of the trajectory of
{lean}`Y` through {lean}`w`: the direction of the flow, which comes first in the target orientation,
passes the $`\operatorname{ind}(p)` directions of the unstable manifold of {lean}`p`, which come
first in the product orientation. -/
theorem trajectorySign_prod_left (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) {w : N}
    (hw : w ∈ hY.flow.unstableSet q ∩ hY.flow.stableSet q')
    (hC : Bijective (hY.trajectoryComparison ψq ψq' w))
    {op : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))}
    {oq : Orientation ℝ ({j // ψq.weight j < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g q))}
    {oq' : Orientation ℝ ({j // ψq'.weight j < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E') g q'))}
    (hqq' : manifoldMorseIndex 𝓘(ℝ, E') g q = manifoldMorseIndex 𝓘(ℝ, E') g q' + 1)
    (hPP' : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (p, q) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (p, q') + 1) :
    (hX.prod hY).trajectorySign (φ.prod ψq) (φ.prod ψq') (φ.prodOrientation ψq op oq)
        (φ.prodOrientation ψq' op oq') hPP' (p, w) =
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p * hY.trajectorySign ψq ψq' oq oq' hqq' w := by
  obtain ⟨u, hu, hmap⟩ :=
    exists_trajectorySign_eq_and_map_eq (op := oq) (oq := oq') (hpq := hqq') hC
  -- The comparison map of the product, as a composite of linear equivalences.
  set L := LinearEquiv.ofBijective _ hC
  set LP := (φ.prodNegativeEquiv ψq).trans (((LinearEquiv.refl ℝ _).prodCongr L).trans
    ((LinearEquiv.prodAssoc ℝ _ ℝ _).symm.trans
      (((LinearEquiv.prodComm ℝ _ ℝ).prodCongr (LinearEquiv.refl ℝ _)).trans
        ((LinearEquiv.prodAssoc ℝ ℝ _ _).trans
          ((LinearEquiv.refl ℝ ℝ).prodCongr (φ.prodNegativeEquiv ψq').symm))))) with hLP_def
  have hLP (v) : LP v = (hX.prod hY).trajectoryComparison (φ.prod ψq) (φ.prod ψq') (p, w) v := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (φ.prodNegativeEquiv ψq).symm.surjective v
    rw [trajectoryComparison_prod_left (hX := hX) (hY := hY) hφ hψq hψq' hf hg hp hw a b]
    simp only [LP, L, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.ofBijective_apply]
    -- As in `trajectorySign_prod_right`, the identity of `ℝ` acts on a value of the differential
    -- of `g`, a vector of the tangent space of `ℝ`, which `LinearEquiv.refl_apply` does not see.
    rfl
  have hunit : ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p * hY.trajectorySign ψq ψq' oq oq' hqq' w) =
      (((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p * u : ℤˣ) : ℤ) := by
    rw [hu, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [hunit]
  refine trajectorySign_eq_of_map_eq LP hLP ?_
  -- Along the factor `L` of `LP`, the comparison map of `Y` scales the orientation by `u`.
  simp only [hLP_def, Orientation.map_trans, MorseChart.map_prodNegativeEquiv_prodOrientation,
    Orientation.map_reindex, Orientation.map_prod, hmap, Orientation.map_refl, Equiv.refl_apply,
    Orientation.prod_units_smul_right, Orientation.reindex_units_smul, Orientation.map_units_smul]
  rw [mul_comm ((-1 : ℤˣ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p) u, map_mul, mul_smul]
  congr 1
  -- The Koszul sign: exchanging the `ind p` directions of `W^u(p)` with the one direction of the
  -- flow multiplies the orientation by `(-1) ^ (ind p * 1)` (`Orientation.map_prodComm_prod`),
  -- while the reassociations preserve it (`Orientation.map_prodAssoc_prod`).
  have hk : Units.map (Int.castRingHom ℝ).toMonoidHom ((-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p) =
      (-1 : ℝˣ) ^ (manifoldMorseIndex 𝓘(ℝ, E) f p * 1) := by
    ext
    simp
  simp only [hk, MorseChart.trajectoryTargetOrientation_def, MorseChart.prodOrientation,
    Orientation.prod_reindex_finCongr_left, Orientation.prod_reindex_finCongr_right,
    Orientation.reindex_finCongr_reindex_finCongr, Orientation.map_reindex,
    Orientation.map_prodAssoc_symm_prod, Orientation.map_prodAssoc_prod, Orientation.map_prod,
    Orientation.map_prodComm_prod, Orientation.map_refl, Equiv.refl_apply,
    Orientation.prod_units_smul_left, Orientation.map_units_smul, Orientation.reindex_units_smul]

end FirstFactorConstant

end IsAdaptedPseudoGradient

/-! ### Orientation data on a product -/

namespace MorseOrientation

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
  (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) (hg : MDifferentiable 𝓘(ℝ, E') 𝓘(ℝ) g)

/-- *Orientation data on a product.* At the critical point $`(p, q)` of the separated sum, the
product of the Morse charts of {lean}`𝔬` at $`p` and of {lean}`𝔬'` at $`q`, in which the product
field is linear, with the orientation of {lean}`𝔬` at $`p` followed by that of {lean}`𝔬'` at $`q`:
the unstable manifold $`W^u(p) \times W^u(q)` is oriented by $`W^u(p)` followed by $`W^u(q)`. -/
-- The body is exposed: the type of `orientation` depends on `chart`, and stating
-- `prod_orientation` needs `(𝔬.prod 𝔬' hf hg).chart` to reduce to the product of charts.
@[expose]
noncomputable def prod :
    MorseOrientation (f ∘ Prod.fst + g ∘ Prod.snd) (Manifold.prodVectorField X Y) where
  chart P := (𝔬.chart (criticalPointsCompFstAddCompSndEquiv f g hf hg P).1).prod
    (𝔬'.chart (criticalPointsCompFstAddCompSndEquiv f g hf hg P).2)
  coord_mfderiv_chart P := MorseChart.forall_coord_mfderiv_prod _ _
    (𝔬.coord_mfderiv_chart (criticalPointsCompFstAddCompSndEquiv f g hf hg P).1)
    (𝔬'.coord_mfderiv_chart (criticalPointsCompFstAddCompSndEquiv f g hf hg P).2)
  orientation P := (𝔬.chart _).prodOrientation (𝔬'.chart _)
    (𝔬.orientation (criticalPointsCompFstAddCompSndEquiv f g hf hg P).1)
    (𝔬'.orientation (criticalPointsCompFstAddCompSndEquiv f g hf hg P).2)

/-- The Morse chart of the product orientation data at $`(p, q)` is the product of the charts. -/
@[simp]
theorem prod_chart (p : criticalPoints 𝓘(ℝ, E) f) (q : criticalPoints 𝓘(ℝ, E') g) :
    (𝔬.prod 𝔬' hf hg).chart ((criticalPointsCompFstAddCompSndEquiv f g hf hg).symm (p, q)) =
      (𝔬.chart p).prod (𝔬'.chart q) :=
  (rfl)

/-- The orientation of the product orientation data at $`(p, q)` is the product orientation. -/
@[simp]
theorem prod_orientation (p : criticalPoints 𝓘(ℝ, E) f) (q : criticalPoints 𝓘(ℝ, E') g) :
    (𝔬.prod 𝔬' hf hg).orientation ((criticalPointsCompFstAddCompSndEquiv f g hf hg).symm (p, q)) =
      (𝔬.chart p).prodOrientation (𝔬'.chart q) (𝔬.orientation p) (𝔬'.orientation q) :=
  (rfl)

end MorseOrientation

/-! ### The integral Morse boundary of a product -/

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} (hX : IsAdaptedPseudoGradient f X)
  (hY : IsAdaptedPseudoGradient g Y) (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
  (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)

/-- When the index drops by one from $`(p, q)` to $`(p', q')`, the coefficient of $`(p', q')` in the
integral Morse boundary of $`(p, q)` for the product orientation data is the sum of the signs of
the trajectories of the product, for the products of the charts and of the orientations. -/
theorem signedMorseBoundaryCoeff_prod_of_morseIndex_eq_add_one {p p' : criticalPoints 𝓘(ℝ, E) f}
    {q q' : criticalPoints 𝓘(ℝ, E') g}
    (hPQ : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) ((p : M), (q : N)) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) ((p' : M), (q' : N)) + 1) :
    (hX.prod hY).signedMorseBoundaryCoeff (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q))
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p', q')) =
      ∑ᶠ y ∈ (hX.prod hY).morseTrajectorySlice ((p : M), (q : N)) ((p' : M), (q' : N)),
        (hX.prod hY).trajectorySign ((𝔬.chart p).prod (𝔬'.chart q))
          ((𝔬.chart p').prod (𝔬'.chart q'))
          ((𝔬.chart p).prodOrientation (𝔬'.chart q) (𝔬.orientation p) (𝔬'.orientation q))
          ((𝔬.chart p').prodOrientation (𝔬'.chart q') (𝔬.orientation p') (𝔬'.orientation q'))
          hPQ y :=
  -- The product field has its tangent spaces for the model `𝓘(ℝ, E).prod 𝓘(ℝ, E')`, so `rw`
  -- cannot rewrite the coefficients and counts of the product; `Eq.trans` chains the formulas.
  (signedMorseBoundaryCoeff_of_morseIndex_eq_add_one (hX := hX.prod hY)
    (𝔬 := 𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable) hPQ).trans
    (signedTrajectoryCount_def ..)

include hf hg

/-- *The signs of the trajectories of the first factor, for orientation data.* For Morse–Smale
{lean}`X` and a trajectory {lean}`y` of {lean}`X` from {lean}`p` to {lean}`p'`, the sign of the
trajectory $`(y, q)` of the product from $`(p, q)` to $`(p', q)`, for the products of the charts and
of the orientations of {lean}`𝔬` and {lean}`𝔬'`, is the sign of {lean}`y`. This is
{name}`trajectorySign_prod_right` for the charts of {lean}`𝔬` and {lean}`𝔬'`. -/
theorem trajectorySign_prod_right_of_mem (hXs : hX.IsMorseSmale)
    {p p' : criticalPoints 𝓘(ℝ, E) f} {q : criticalPoints 𝓘(ℝ, E') g}
    (hpp' : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f p' + 1)
    (hPQ : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) ((p : M), (q : N)) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) ((p' : M), (q : N)) + 1)
    {y : M} (hy : y ∈ hX.morseTrajectorySlice p p') :
    (hX.prod hY).trajectorySign ((𝔬.chart p).prod (𝔬'.chart q)) ((𝔬.chart p').prod (𝔬'.chart q))
        ((𝔬.chart p).prodOrientation (𝔬'.chart q) (𝔬.orientation p) (𝔬'.orientation q))
        ((𝔬.chart p').prodOrientation (𝔬'.chart q) (𝔬.orientation p') (𝔬'.orientation q)) hPQ
        (y, q) =
      hX.trajectorySign (𝔬.chart p) (𝔬.chart p') (𝔬.orientation p) (𝔬.orientation p') hpp' y := by
  obtain ⟨hu, hs, -⟩ := hX.mem_morseTrajectorySlice.1 hy
  exact trajectorySign_prod_right (hY := hY) (𝔬.coord_mfderiv_chart p)
    (𝔬.coord_mfderiv_chart p') (𝔬'.coord_mfderiv_chart q) hf hg q.property ⟨hu, hs⟩
    (bijective_trajectoryComparison (𝔬.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart p') hXs hf
      hpp' ⟨hu, hs⟩) hpp' hPQ

/-- *The signs of the trajectories of the second factor, for orientation data.* For Morse–Smale
{lean}`Y` and a trajectory {lean}`w` of {lean}`Y` from {lean}`q` to {lean}`q'`, the sign of the
trajectory $`(p, w)` of the product from $`(p, q)` to $`(p, q')`, for the products of the charts and
of the orientations of {lean}`𝔬` and {lean}`𝔬'`, is $`(-1)^{\operatorname{ind}(p)}` times the sign
of {lean}`w`. This is {name}`trajectorySign_prod_left` for the charts of {lean}`𝔬` and {lean}`𝔬'`.
-/
theorem trajectorySign_prod_left_of_mem (hYs : hY.IsMorseSmale)
    {p : criticalPoints 𝓘(ℝ, E) f} {q q' : criticalPoints 𝓘(ℝ, E') g}
    (hqq' : manifoldMorseIndex 𝓘(ℝ, E') g q = manifoldMorseIndex 𝓘(ℝ, E') g q' + 1)
    (hPQ : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) ((p : M), (q : N)) =
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) ((p : M), (q' : N)) + 1)
    {w : N} (hw : w ∈ hY.morseTrajectorySlice q q') :
    (hX.prod hY).trajectorySign ((𝔬.chart p).prod (𝔬'.chart q)) ((𝔬.chart p).prod (𝔬'.chart q'))
        ((𝔬.chart p).prodOrientation (𝔬'.chart q) (𝔬.orientation p) (𝔬'.orientation q))
        ((𝔬.chart p).prodOrientation (𝔬'.chart q') (𝔬.orientation p) (𝔬'.orientation q')) hPQ
        ((p : M), w) =
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p *
        hY.trajectorySign (𝔬'.chart q) (𝔬'.chart q') (𝔬'.orientation q) (𝔬'.orientation q') hqq'
          w := by
  obtain ⟨hu, hs, -⟩ := hY.mem_morseTrajectorySlice.1 hw
  exact trajectorySign_prod_left (hX := hX) (𝔬.coord_mfderiv_chart p)
    (𝔬'.coord_mfderiv_chart q) (𝔬'.coord_mfderiv_chart q') hf hg p.property ⟨hu, hs⟩
    (bijective_trajectoryComparison (𝔬'.coord_mfderiv_chart q) (𝔬'.coord_mfderiv_chart q') hYs hg
      hqq' ⟨hu, hs⟩) hqq' hPQ

/-- *The boundary coefficients of a product along the second factor.* The coefficient of $`(p, q')`
in the integral Morse boundary of $`(p, q)` is the coefficient of {lean}`q'` in the boundary of
{lean}`q`, multiplied by the Koszul sign $`(-1)^{\operatorname{ind}(p)}`: the trajectories are those
of {lean}`Y`, and the direction of the flow passes the $`\operatorname{ind}(p)` directions of
$`W^u(p)` in the product orientation. -/
theorem signedMorseBoundaryCoeff_prod_left (hYs : hY.IsMorseSmale) (p : criticalPoints 𝓘(ℝ, E) f)
    (q q' : criticalPoints 𝓘(ℝ, E') g) :
    (hX.prod hY).signedMorseBoundaryCoeff (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q))
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q')) =
      (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p * hY.signedMorseBoundaryCoeff 𝔬' q q' := by
  set e := criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable
  have hindP := manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf := hX.mdifferentiable) (hg := hY.mdifferentiable)
    (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)) p q
  have hindQ := manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf := hX.mdifferentiable) (hg := hY.mdifferentiable)
    (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)) p q'
  by_cases hqq' : manifoldMorseIndex 𝓘(ℝ, E') g q = manifoldMorseIndex 𝓘(ℝ, E') g q' + 1
  swap
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hqq', mul_zero]
    exact signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (hX := hX.prod hY)
      (by rw [hindP, hindQ]; omega)
  have hPQ :
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (e.symm (p, q) : M × N) =
        manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (e.symm (p, q') : M × N) +
          1 := by
    rw [hindP, hindQ, hqq', add_assoc]
  have hS : (hX.prod hY).morseTrajectorySlice (e.symm (p, q) : M × N) (e.symm (p, q') : M × N) =
      (fun w ↦ ((p : M), w)) '' hY.morseTrajectorySlice q q' :=
    hX.morseTrajectorySlice_prod_left hY p.property q q'
  -- As in `signedMorseBoundaryCoeff_prod_of_morseIndex_eq_add_one`, `Eq.trans` chains the
  -- formulas for the product.
  refine (hX.signedMorseBoundaryCoeff_prod_of_morseIndex_eq_add_one hY 𝔬 𝔬' hPQ).trans <|
    (finsum_mem_congr hS fun _ _ ↦ rfl).trans <|
      (finsum_mem_image (Prod.mk_right_injective _).injOn).trans ?_
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hqq', signedTrajectoryCount_def,
    mul_finsum_mem]
  exact finsum_mem_congr rfl fun w hw ↦
    hX.trajectorySign_prod_left_of_mem hY hf hg 𝔬 𝔬' hYs hqq' hPQ hw

/-- *The boundary coefficients of a product along the first factor.* The coefficient of $`(p', q)`
in the integral Morse boundary of $`(p, q)` is the coefficient of {lean}`p'` in the boundary of
{lean}`p`: the trajectories are those of {lean}`X`, with the same signs. -/
theorem signedMorseBoundaryCoeff_prod_right (hXs : hX.IsMorseSmale)
    (p p' : criticalPoints 𝓘(ℝ, E) f)
    (q : criticalPoints 𝓘(ℝ, E') g) :
    (hX.prod hY).signedMorseBoundaryCoeff (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q))
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p', q)) =
      hX.signedMorseBoundaryCoeff 𝔬 p p' := by
  set e := criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable
  have hindP := manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf := hX.mdifferentiable) (hg := hY.mdifferentiable)
    (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)) p q
  have hindQ := manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf := hX.mdifferentiable) (hg := hY.mdifferentiable)
    (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)) p' q
  by_cases hpp' : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f p' + 1
  swap
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpp']
    exact signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (hX := hX.prod hY)
      (by rw [hindP, hindQ]; omega)
  have hPQ :
      manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (e.symm (p, q) : M × N) =
        manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (e.symm (p', q) : M × N) +
          1 := by
    rw [hindP, hindQ, hpp']
    ring
  have hS : (hX.prod hY).morseTrajectorySlice (e.symm (p, q) : M × N) (e.symm (p', q) : M × N) =
      (fun y ↦ (y, (q : N))) '' hX.morseTrajectorySlice p p' :=
    hX.morseTrajectorySlice_prod_right hY q.property p p'
  -- As in `signedMorseBoundaryCoeff_prod_left`, `Eq.trans` chains the formulas for the product.
  refine (hX.signedMorseBoundaryCoeff_prod_of_morseIndex_eq_add_one hY 𝔬 𝔬' hPQ).trans <|
    (finsum_mem_congr hS fun _ _ ↦ rfl).trans <|
      (finsum_mem_image (Prod.mk_left_injective _).injOn).trans ?_
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpp', signedTrajectoryCount_def]
  exact finsum_mem_congr rfl fun y hy ↦
    hX.trajectorySign_prod_right_of_mem hY hf hg 𝔬 𝔬' hXs hpp' hPQ hy

namespace IsMorseSmale

variable {hX hY}

/-- *No boundary coefficient of a product moves both components.* For $`p \ne p'` and $`q \ne q'`,
the coefficient of $`(p', q')` in the integral Morse boundary of $`(p, q)` vanishes: a trajectory
between them would lower the index of each factor by at least one. -/
theorem signedMorseBoundaryCoeff_prod_eq_zero_of_ne (hXs : hX.IsMorseSmale)
    (hYs : hY.IsMorseSmale)
    {p p' : criticalPoints 𝓘(ℝ, E) f}
    {q q' : criticalPoints 𝓘(ℝ, E') g} (hpp : p ≠ p') (hqq : q ≠ q') :
    (hX.prod hY).signedMorseBoundaryCoeff (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q))
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p', q')) = 0 := by
  have hindP := manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf := hX.mdifferentiable) (hg := hY.mdifferentiable)
    (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)) p q
  have hindQ := manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf := hX.mdifferentiable) (hg := hY.mdifferentiable)
    (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)) p' q'
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f p + manifoldMorseIndex 𝓘(ℝ, E') g q =
    manifoldMorseIndex 𝓘(ℝ, E) f p' + manifoldMorseIndex 𝓘(ℝ, E') g q' + 1
  · refine (signedMorseBoundaryCoeff_prod_of_morseIndex_eq_add_one hX hY 𝔬 𝔬'
      (hindP.trans <| hind.trans <| congrArg (· + 1) hindQ.symm)).trans <| (finsum_mem_congr
        (hXs.morseTrajectorySlice_prod_eq_empty hYs hf hg (fun h ↦ hpp (Subtype.ext h))
          (fun h ↦ hqq (Subtype.ext h)) hind.le) fun _ _ ↦ rfl).trans ?_
    exact finsum_mem_empty
  · exact signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (hX := hX.prod hY)
      (by rw [hindP, hindQ]; exact hind)

open scoped Classical in
/-- *The integral Morse boundary coefficients of a product.* For Morse–Smale pseudo-gradients
{lean}`X` and {lean}`Y` and the product orientation data, the coefficient of $`(p', q')` in the
integral Morse boundary of $`(p, q)` is $`(-1)^{\operatorname{ind}(p)}` times the coefficient of
{lean}`q'` in the boundary of {lean}`q` when $`p = p'`, plus the coefficient of {lean}`p'` in the
boundary of {lean}`p` when $`q = q'`. -/
theorem signedMorseBoundaryCoeff_prod (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale)
    (p p' : criticalPoints 𝓘(ℝ, E) f)
    (q q' : criticalPoints 𝓘(ℝ, E') g) :
    (hX.prod hY).signedMorseBoundaryCoeff (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p, q))
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (p', q')) =
      (if p = p' then
          (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p * hY.signedMorseBoundaryCoeff 𝔬' q q'
        else 0) +
        if q = q' then hX.signedMorseBoundaryCoeff 𝔬 p p' else 0 := by
  by_cases hpp : p = p'
  · subst hpp
    rw [ite_eq_left rfl, hX.signedMorseBoundaryCoeff_prod_left hY hf hg 𝔬 𝔬' hYs]
    split_ifs with hqq
    · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (hX := hX) (p := p) (q := p)
        (by omega), add_zero]
    · rw [add_zero]
  by_cases hqq : q = q'
  · subst hqq
    rw [ite_eq_right hpp, ite_eq_left rfl, zero_add,
      hX.signedMorseBoundaryCoeff_prod_right hY hf hg 𝔬 𝔬' hXs]
  · rw [ite_eq_right hpp, ite_eq_right hqq, add_zero,
      hXs.signedMorseBoundaryCoeff_prod_eq_zero_of_ne hf hg 𝔬 𝔬' hYs hpp hqq]

variable {𝔬 𝔬'} in
/-- *The integral Morse boundary of a product vanishes when those of the factors do.* For
Morse–Smale pseudo-gradients {lean}`X` and {lean}`Y`, if every coefficient of the integral Morse
boundary of $`(f, X)` for some orientation data {lean}`𝔬` vanishes, and likewise for $`(g, Y)` and
{lean}`𝔬'`, then every coefficient of the integral Morse boundary of the separated sum with the
product field vanishes, for every choice {lean}`𝔬P` of orientation data on the product. -/
theorem signedMorseBoundaryCoeff_prod_eq_zero (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale)
    (h𝔬 : ∀ p p', hX.signedMorseBoundaryCoeff 𝔬 p p' = 0)
    (h𝔬' : ∀ q q', hY.signedMorseBoundaryCoeff 𝔬' q q' = 0)
    (𝔬P : MorseOrientation (f ∘ Prod.fst + g ∘ Prod.snd) (Manifold.prodVectorField X Y))
    (P P' : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)) :
    (hX.prod hY).signedMorseBoundaryCoeff 𝔬P P P' = 0 := by
  set e := criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable
  -- Whether a coefficient vanishes does not depend on the orientation data, so it suffices to
  -- treat the product orientation data.
  rw [signedMorseBoundaryCoeff_eq_zero_iff_eq_zero
    (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable) 𝔬P
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg), ← e.symm_apply_apply P,
    ← e.symm_apply_apply P', hXs.signedMorseBoundaryCoeff_prod hf hg 𝔬 𝔬' hYs]
  simp [h𝔬, h𝔬']

/-- *The integral Morse complex of a product is the tensor product complex.* For Morse–Smale
pseudo-gradients {lean}`X` and {lean}`Y`, the product orientation data and any commutative ring
{lean}`R`, under the identification of the Morse chains of $`M \times N` with the tensor product of
the chains of {lean}`M` and of {lean}`N`, the Morse boundary of the product field $`(X, Y)` is
$`\partial \otimes 1 + \varepsilon \otimes \partial`, where $`\varepsilon` multiplies a critical
point $`p` by the Koszul sign $`(-1)^{\operatorname{ind}(p)}`: on chains,
$`\partial (p \otimes q) = \partial p \otimes q + (-1)^{\operatorname{ind}(p)}\, p \otimes \partial q`.
-/
theorem morseChainProdEquiv_comp_signedMorseBoundary (hXs : hX.IsMorseSmale)
    (hYs : hY.IsMorseSmale) (R : Type*) [CommRing R] :
    (morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).toLinearMap ∘ₗ
        (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R =
      ((hX.signedMorseBoundary 𝔬 hf R).rTensor (criticalPoints 𝓘(ℝ, E') g →₀ R) +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R
              fun p : criticalPoints 𝓘(ℝ, E) f ↦ (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p).toLinearMap
            (hY.signedMorseBoundary 𝔬' hg R)) ∘ₗ
        (morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).toLinearMap := by
  classical
  rw [morseChainProdEquiv_def]
  refine domLCongr_trans_finsuppTensorFinsupp'_symm_comp_eq_rTensor_add_map _ _ _ _ _
    fun p p' q q' ↦ ?_
  -- As in `signedMorseBoundaryCoeff_prod`, the coefficients of the product are rewritten through
  -- `Eq.trans` rather than `rw`.
  refine (signedMorseBoundary_single_apply (hX := hX.prod hY)
    (𝔬 := 𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) _ _ _).trans <|
    (one_mul _).trans <| (congrArg (Int.cast : ℤ → R)
      (hXs.signedMorseBoundaryCoeff_prod hf hg 𝔬 𝔬' hYs p p' q q')).trans ?_
  by_cases hpp : p = p' <;> by_cases hqq : q = q' <;>
    simp [hpp, hqq, signedMorseBoundary_single_apply]

open scoped TensorProduct in
/-- *The integral Morse boundary of a product on a cross product of chains.* For Morse–Smale
pseudo-gradients {lean}`X` and {lean}`Y`, the product orientation data and any commutative ring
{lean}`R`, the integral Morse boundary of the chain of the separated sum corresponding to
$`c \otimes d` corresponds to $`\partial c \otimes d + \varepsilon c \otimes \partial d`, where
$`\varepsilon` multiplies each critical point $`p` by the Koszul sign
$`(-1)^{\operatorname{ind}(p)}`. -/
theorem signedMorseBoundary_morseChainProdEquiv_symm_tmul (hXs : hX.IsMorseSmale)
    (hYs : hY.IsMorseSmale) (R : Type*) [CommRing R] (c : criticalPoints 𝓘(ℝ, E) f →₀ R)
    (d : criticalPoints 𝓘(ℝ, E') g →₀ R) :
    (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
        ((morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).symm (c ⊗ₜ d)) =
      (morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).symm
        (hX.signedMorseBoundary 𝔬 hf R c ⊗ₜ d +
          Finsupp.signEquiv (A := R) R (fun p : criticalPoints 𝓘(ℝ, E) f ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p) c ⊗ₜ hY.signedMorseBoundary 𝔬' hg R d) := by
  rw [LinearEquiv.eq_symm_apply]
  simpa using LinearMap.congr_fun
    (hXs.morseChainProdEquiv_comp_signedMorseBoundary hf hg 𝔬 𝔬' hYs R)
    ((morseChainProdEquiv f g R hX.mdifferentiable hY.mdifferentiable).symm (c ⊗ₜ d))

end IsMorseSmale

/-- *$`\partial^2 = 0` for a product of one-dimensional manifolds.* For Morse functions {lean}`f` on
{lean}`M` and {lean}`g` on {lean}`N`, with {lean}`M` and {lean}`N` of dimension one, every pair of
adapted pseudo-gradients and all orientation data, the integral Morse boundary of the separated sum
with the product field and the product orientation data squares to zero, with coefficients in every
commutative ring: both factors are Morse–Smale ({name}`isMorseSmale_of_finrank_eq_one`), so the
product is Morse–Smale ({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.prod`) and its boundary
squares to zero
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_comp_signedMorseBoundary`).
-/
theorem signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one
    (hE : Module.finrank ℝ E = 1) (hE' : Module.finrank ℝ E' = 1) (R : Type*) [CommRing R] :
    (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R ∘ₗ
      (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0 :=
  ((hX.isMorseSmale_of_finrank_eq_one hf hE).prod
    (hY.isMorseSmale_of_finrank_eq_one hg hE')).signedMorseBoundary_comp_signedMorseBoundary
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) _

end IsAdaptedPseudoGradient

end TauCeti
