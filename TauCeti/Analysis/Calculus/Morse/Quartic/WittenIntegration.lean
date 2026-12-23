/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Faces
public import TauCeti.Analysis.Calculus.WittenLaplacian.Integration
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Data.Finset.Update
import TauCeti.LinearAlgebra.ExtendByZero
import scripts.DocRoles

set_option doc.verso true

/-!
# The Witten integration map of the Euclidean quartic

Helffer and Sjöstrand compare the low-lying spectral subcomplex of the Witten Laplacian with the
Morse cochain complex through the integration map $`I_t(\varphi)(p) = \int_{D(p)} e^{tf} \varphi`
over the descending manifolds $`D(p)` of the critical points, and the first thing to know about it
is the cochain identity $`I_t \circ d_t = \delta \circ I_t` with the Morse coboundary $`\delta`. On
a coordinate plane, the local model of a descending manifold, the identity has no boundary terms
({name}`TauCeti.euclideanWittenIntegral_euclideanWittenExtDeriv`). This file proves it, with its
boundary terms, for the Euclidean quartic $`f = \sum_i (y_i^2 - 1)^2 / 4` on $`\mathbb{R}^{\iota}`
({name}`TauCeti.quarticWellSum`), whose closed descending cells in the invariant cube
$`[-1, 1]^{\iota}` are the faces of the cube.

*The descending cells.* The critical points of the quartic are the sign vectors
$`\sigma \in \{-1, 0, 1\}^{\iota}`, of Morse index the number of zero coordinates of $`\sigma`. In
the cube, the points flowing backward to $`\sigma` form the open face through $`\sigma`
({name}`TauCeti.tendsto_quarticWellSumFlow_atBot_iff`), so the closure of the descending cell of
$`\sigma` is the closed face $`\sigma + [-1, 1]^{\sigma^{-1}(0)}`
({forward}`TauCeti.closure_setOf_tendsto_quarticWellSumFlow_atBot`).

*The integration map.* For a form $`\varphi` on $`\mathbb{R}^{\iota}`, written in the coordinates of
the exterior basis as in {name}`TauCeti.euclideanWittenExtDeriv`, the cochain
{forward_lean}`TauCeti.quarticWittenIntegral t φ` sends $`\sigma` to the integral of the
$`dx^{\sigma^{-1}(0)}`-coefficient of $`e^{tf} \varphi` over this closed face, the cube integral
{name}`TauCeti.euclideanWittenCubeIntegral`.

*The coboundary.* The critical points of index one less joined to $`\sigma` by a trajectory are the
points $`\sigma[i \mapsto \pm1]` with $`\sigma i = 0` ({name}`TauCeti.quarticDescends_update`,
{name}`TauCeti.card_filter_update_eq_zero_add_one` and
{name}`TauCeti.exists_eq_update_of_quarticDescends`, in
{module}`TauCeti.Analysis.Calculus.Morse.Quartic.Faces`): the centres of the codimension-one faces
of the face of $`\sigma`. The coboundary {forward}`TauCeti.quarticCoboundary` weights
$`\sigma[i \mapsto \pm1]` by $`\pm\varepsilon(i, \sigma^{-1}(0))`, with $`\varepsilon(i, s)` the
shuffle sign $`\operatorname{basisEraseSign}(i, s)` of
$`dx^s = \varepsilon(i, s)\, dx_i \wedge dx^{s \setminus \{i\}}`. This is the incidence of the face
in the boundary of the cube with its outward-normal-first orientation, the outward normal at
$`\sigma[i \mapsto \pm1]` being $`\pm e_i`. It squares to zero
({forward}`TauCeti.quarticCoboundary_comp_quarticCoboundary`): the cellular cochain complex of the
cube.

*The cochain identity.* For a $`C^1` form $`\varphi`, $`I_t(d_t \varphi) = \delta(I_t \varphi)`
({forward}`TauCeti.quarticWittenIntegral_euclideanWittenExtDeriv`). Since
$`e^{tf} d_t \varphi = d (e^{tf} \varphi)`, this is Stokes' theorem on each closed face, in the form
of the cochain identity on a coordinate cube
({name}`TauCeti.euclideanWittenCubeIntegral_euclideanWittenExtDeriv`).

## Main definitions

* {forward}`TauCeti.quarticWittenIntegral`: the integration map $`I_t` of the Euclidean quartic.
* {forward}`TauCeti.quarticCoboundary`: the Morse coboundary of the Euclidean quartic.

## Main results

* {forward}`TauCeti.closure_setOf_tendsto_quarticWellSumFlow_atBot`: the closed descending cells are
  the faces of the cube.
* {forward}`TauCeti.quarticCoboundary_comp_quarticCoboundary`: $`\delta \circ \delta = 0`.
* {forward}`TauCeti.quarticWittenIntegral_euclideanWittenExtDeriv`: the cochain identity
  $`I_t \circ d_t = \delta \circ I_t`.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340 (the
  comparison of the low-lying spectral subcomplex with the Morse complex by integration over the
  descending manifolds).
-/

public section

noncomputable section

namespace TauCeti

open Filter Function Topology
open scoped Finset

variable {ι : Type*}

/-! ### The descending cells -/

/-- The cube $`\sigma + [-1, 1]^{\sigma^{-1}(0)}` through a critical point {lean}`σ` of the
Euclidean quartic is the closed face through {lean}`σ`: the coordinates $`i` with $`\sigma i = 0`
range over $`[-1, 1]` and the others are fixed at $`\sigma i`. -/
private theorem image_add_extendByZero_Icc [Fintype ι] (σ : ι → SignType) :
    (fun z : ({i | σ i = 0} : Finset ι) → ℝ ↦
        (fun i ↦ (σ i : ℝ)) + ExtendByZero.linearMap ℝ ℝ ((↑) : _ → ι) z) '' Set.Icc (-1) 1 =
      Set.univ.pi fun i ↦ if σ i = 0 then Set.Icc (-1) 1 else {(σ i : ℝ)} := by
  classical
  ext y
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    rw [Pi.add_apply, ExtendByZero.linearMap_val_apply]
    by_cases hσ : σ i = 0
    · have hi : i ∈ ({i | σ i = 0} : Finset ι) := by simpa using hσ
      simpa [hσ, hi] using And.intro (hz.1 ⟨i, hi⟩) (hz.2 ⟨i, hi⟩)
    · simp [hσ]
  · intro hy
    have hz : ∀ j : ({i | σ i = 0} : Finset ι), y j ∈ Set.Icc (-1) 1 := fun j ↦ by
      have h := hy j
      simpa [(Finset.mem_filter.1 j.property).2] using h
    refine ⟨fun j ↦ y j, ⟨fun j ↦ (hz j).1, fun j ↦ (hz j).2⟩, funext fun i ↦ ?_⟩
    rw [Pi.add_apply, ExtendByZero.linearMap_val_apply]
    by_cases hσ : σ i = 0
    · simp [hσ]
    · have h := hy i
      simp only [hσ, ↓reduceIte, Set.mem_singleton_iff] at h
      simp [hσ, h]

/-- *The descending cells of the Euclidean quartic.* The closure of the descending manifold of a
critical point $`\sigma \in \{-1, 0, 1\}^{\iota}` in the cube $`[-1, 1]^{\iota}` is the cube
$`\sigma + [-1, 1]^{\sigma^{-1}(0)}`, the closed face of $`[-1, 1]^{\iota}` through {lean}`σ`. This
is the domain of the integration map {forward}`TauCeti.quarticWittenIntegral`. -/
theorem closure_setOf_tendsto_quarticWellSumFlow_atBot [Fintype ι] (σ : ι → SignType) :
    closure {y | y ∈ Set.Icc (-1) 1 ∧
        Tendsto (fun s ↦ quarticWellSumFlow s y) atBot (𝓝 fun i ↦ (σ i : ℝ))} =
      (fun z : ({i | σ i = 0} : Finset ι) → ℝ ↦
        (fun i ↦ (σ i : ℝ)) + ExtendByZero.linearMap ℝ ℝ ((↑) : _ → ι) z) '' Set.Icc (-1) 1 := by
  have hset : {y | y ∈ Set.Icc (-1) 1 ∧
      Tendsto (fun s ↦ quarticWellSumFlow s y) atBot (𝓝 fun i ↦ (σ i : ℝ))} =
      Set.univ.pi fun i ↦ if σ i = 0 then Set.Ioo (-1) 1 else {(σ i : ℝ)} := by
    ext y
    rw [Set.mem_univ_pi]
    refine ⟨fun h ↦ (tendsto_quarticWellSumFlow_atBot_iff h.1 σ).1 h.2, fun h ↦ ?_⟩
    have hmem : ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
      have hi := h i
      split_ifs at hi
      · exact Set.Ioo_subset_Icc_self hi
      · rw [Set.mem_singleton_iff.1 hi]
        cases σ i <;> norm_num
    have hy : y ∈ Set.Icc (-1) 1 := ⟨fun i ↦ (hmem i).1, fun i ↦ (hmem i).2⟩
    exact ⟨hy, (tendsto_quarticWellSumFlow_atBot_iff hy σ).2 h⟩
  rw [hset, closure_pi_set, image_add_extendByZero_Icc]
  refine Set.pi_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact closure_Ioo (by norm_num)
  · exact closure_singleton

/-! ### The integration map and the cochain identity -/

variable [Fintype ι]

/-- *The Witten integration map of the Euclidean quartic*: for a form {lean}`φ` on
$`\mathbb{R}^{\iota}`, written in the coordinates of the exterior basis, the cochain on the critical
points $`\sigma \in \{-1, 0, 1\}^{\iota}` whose value at {lean}`σ` is
$`I_t(\varphi)(\sigma) = \int_{D(\sigma)} e^{t f} \varphi`, the integral of the
$`dx^{\sigma^{-1}(0)}`-coefficient of $`e^{t f} \varphi` over the closure
$`\sigma + [-1, 1]^{\sigma^{-1}(0)}` of the descending cell of {lean}`σ`
({name}`TauCeti.closure_setOf_tendsto_quarticWellSumFlow_atBot`), oriented by
$`dx^{\sigma^{-1}(0)}`. -/
def quarticWittenIntegral (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) (σ : ι → SignType) : ℝ :=
  euclideanWittenCubeIntegral quarticWellSum t (fun i ↦ (σ i : ℝ)) {i | σ i = 0} φ

theorem quarticWittenIntegral_def (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) (σ : ι → SignType) :
    quarticWittenIntegral t φ σ =
      euclideanWittenCubeIntegral quarticWellSum t (fun i ↦ (σ i : ℝ)) {i | σ i = 0} φ :=
  (rfl)

variable [LinearOrder ι]

/-- *The Morse coboundary of the Euclidean quartic*, on real cochains on the critical points
$`\{-1, 0, 1\}^{\iota}`:
$`\delta c (\sigma) = \sum_{\sigma i = 0} \varepsilon(i, \sigma^{-1}(0)) (c(\sigma[i \mapsto 1]) - c(\sigma[i \mapsto -1]))`,
with $`\varepsilon(i, s)` the shuffle sign {name}`ExteriorAlgebra.basisEraseSign` of $`i` and $`s`.
The critical points $`\sigma[i \mapsto \pm1]`, $`\sigma i = 0`, are those of index one less joined
to $`\sigma` by a trajectory ({name}`TauCeti.quarticDescends_update`,
{name}`TauCeti.exists_eq_update_of_quarticDescends`), and
$`\varepsilon(i, \sigma^{-1}(0)) \cdot (\pm1)` is the incidence of the face
$`\sigma[i \mapsto \pm1] + [-1, 1]^{\sigma^{-1}(0) \setminus \{i\}}` in the boundary of the cube
$`\sigma + [-1, 1]^{\sigma^{-1}(0)}`, both oriented by their coordinate forms. -/
def quarticCoboundary : ((ι → SignType) → ℝ) →ₗ[ℝ] (ι → SignType) → ℝ where
  toFun c σ := ∑ i ∈ ({i | σ i = 0} : Finset ι),
    ((ExteriorAlgebra.basisEraseSign i {j | σ j = 0} : ℤ) : ℝ) *
      (c (update σ i 1) - c (update σ i (-1)))
  map_add' c c' := funext fun σ ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  map_smul' a c := funext fun σ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem quarticCoboundary_apply (c : (ι → SignType) → ℝ) (σ : ι → SignType) :
    quarticCoboundary c σ = ∑ i ∈ ({i | σ i = 0} : Finset ι),
      ((ExteriorAlgebra.basisEraseSign i {j | σ j = 0} : ℤ) : ℝ) *
        (c (update σ i 1) - c (update σ i (-1))) :=
  (rfl)

/-- *The Morse coboundary of the Euclidean quartic squares to zero*: the two ways of reaching a
critical point of index two less, through $`\sigma[i \mapsto a]` or through $`\sigma[j \mapsto b]`,
carry opposite products of shuffle signs. -/
theorem quarticCoboundary_comp_quarticCoboundary :
    quarticCoboundary ∘ₗ quarticCoboundary =
      (0 : ((ι → SignType) → ℝ) →ₗ[ℝ] (ι → SignType) → ℝ) := by
  refine LinearMap.ext fun c ↦ funext fun σ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, quarticCoboundary_apply]
  set Z : Finset ι := {i | σ i = 0}
  let ε : ι → Finset ι → ℝ := fun i s ↦ ((ExteriorAlgebra.basisEraseSign i s : ℤ) : ℝ)
  -- The coefficient of `c (σ[i ↦ a][j ↦ b])` is `ε(i, Z) ε(j, Z ∖ {i}) a b`.
  let T : ι → ι → ℝ := fun i j ↦
    c (update (update σ i 1) j 1) - c (update (update σ i 1) j (-1)) -
      (c (update (update σ i (-1)) j 1) - c (update (update σ i (-1)) j (-1)))
  calc _ = ∑ i ∈ Z, ∑ j ∈ Z.erase i, ε i Z * ε j (Z.erase i) * T i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [quarticCoboundary_apply, quarticCoboundary_apply,
          Finset.filter_update_eq_zero _ _ _ one_ne_zero,
          Finset.filter_update_eq_zero _ _ _ (show (-1 : SignType) ≠ 0 by decide),
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by
        refine Finset.sum_sum_erase_eq_zero Z fun i hi j hj hij ↦ ?_
        have hε := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ))
          (ExteriorAlgebra.basisEraseSign_mul_basisEraseSign_erase hi hj hij)
        push_cast at hε
        have hT : T j i = T i j := by
          simp only [T, Function.update_comm hij]
          ring
        rw [hT]
        linear_combination T i j * hε

/-- *The cochain identity of the Witten integration map of the Euclidean quartic*,
$`I_t \circ d_t = \delta \circ I_t`: for a $`C^1` form {lean}`φ`, the integral of
$`e^{t f} d_t \varphi = d(e^{t f} \varphi)` over the closed descending cell of $`\sigma` is the
signed sum of the integrals of $`e^{t f} \varphi` over the closed descending cells of the critical
points of index one less on its boundary, with the incidences of the Morse coboundary
{name}`TauCeti.quarticCoboundary`. -/
theorem quarticWittenIntegral_euclideanWittenExtDeriv {φ : (ι → ℝ) → Finset ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    quarticWittenIntegral t (euclideanWittenExtDeriv quarticWellSum t φ) =
      quarticCoboundary (quarticWittenIntegral t φ) := by
  funext σ
  rw [quarticCoboundary_apply, quarticWittenIntegral_def,
    euclideanWittenCubeIntegral_euclideanWittenExtDeriv contDiff_quarticWellSum hφ]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hσ : σ i = 0 := (Finset.mem_filter.1 hi).2
  rw [quarticWittenIntegral_def, quarticWittenIntegral_def, SignType.coe_update_of_eq_zero hσ,
    SignType.coe_update_of_eq_zero hσ, Finset.filter_update_eq_zero _ _ _ one_ne_zero,
    Finset.filter_update_eq_zero _ _ _ (show (-1 : SignType) ≠ 0 by decide)]
  simp [sub_eq_add_neg, Pi.single_neg]

end TauCeti
