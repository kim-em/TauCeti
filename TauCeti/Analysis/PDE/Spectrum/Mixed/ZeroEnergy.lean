/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
public import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.Analysis.PDE.Neumann.Multiplicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero mixed eigenvalues of the Laplacian

For the Laplacian $`-\Delta` with energy
$`a(u, v) = \langle \nabla u, \nabla v \rangle_{L^2(\Omega)}`, the min–max values
$`\lambda_k(\Gamma)`, given by {name}`TauCeti.PDE.mixedEigenvalue` with coefficients $`1`, $`0`
and $`0`, are nonnegative with no hypothesis on $`\Omega` or $`\Gamma`
({name}`TauCeti.PDE.mixedEigenvalue_laplacian_nonneg`): every constant admissible in the min–max
is nonnegative ({name}`TauCeti.PDE.nonneg_of_mem_mixedEigenvalue_laplacian_set`).

Functions of $`H^1_{\Gamma}(\Omega)` with vanishing weak gradient have zero energy. If they span a
space of values of dimension at least $`k + 1`, that space is admissible with the constant $`0`, so
$`\lambda_0(\Gamma) = \cdots = \lambda_k(\Gamma) = 0`
({forward}`TauCeti.PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank`). On a nonempty bounded
$`\Omega` with $`\Gamma = \emptyset` the constants are such functions, so
$`\lambda_0(\emptyset) = 0` ({forward}`TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`). When the
zero-gradient functions of $`H^1_{\Gamma}(\Omega)` have values spanning at least two dimensions,
$`\lambda_0(\Gamma) = \lambda_1(\Gamma) = 0`, as on $`(0, 1) \cup (2, 3)` with $`\Gamma = \emptyset`
({module -checked}`TauCeti.Examples.Analysis.PDE.Neumann.TwoIntervals`). These vanishing results use
no Rellich property; among them only $`\lambda_0(\emptyset) = 0` needs $`\Omega` to be bounded and
nonempty.

Conversely, under the Rellich property, on a nonempty open set of finite measure with finitely many
connected components and for every $`\Gamma` missing $`\Omega`, $`\lambda_k(\Gamma) > 0` as soon as
$`k` is at least the number $`N` of components
({forward}`TauCeti.PDE.mixedEigenvalue_laplacian_pos_of_card_le`): the min–max value $`\lambda_k` is
attained, and a subspace of zero energy consists of functions with vanishing gradient, whose values
span $`N` dimensions ({name}`TauCeti.W1p.finrank_map_value_ker_gradient`). On a preconnected
$`\Omega` this gives $`\lambda_1(\Gamma) > 0`
({forward}`TauCeti.PDE.mixedEigenvalue_laplacian_one_pos`). When
$`H^1_{\emptyset}(\Omega) = H^1(\Omega)`, as on a bounded Lipschitz domain, the functions with
vanishing gradient are admissible for $`\Gamma = \emptyset`, and their values form the kernel of the
Neumann Laplacian ({name}`TauCeti.PDE.finrank_ker_mixedOperator_laplacian_empty`), so
$`\lambda_k(\emptyset) = 0` exactly for $`k < N`
({forward}`TauCeti.PDE.mixedEigenvalue_laplacian_empty_eq_zero_iff`): the eigenvalue $`0` of the
Neumann Laplacian occurs $`N` times in the min–max sequence.

## Main declarations

* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank`: $`\lambda_k(\Gamma) = 0`
  when the functions of some subspace of $`H^1_{\Gamma}(\Omega)` have vanishing gradient and values
  spanning at least $`k + 1` dimensions.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`: $`\lambda_0(\emptyset) = 0` on a
  nonempty bounded $`\Omega`.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_pos_of_card_le`: under the Rellich property,
  $`\lambda_k(\Gamma) > 0` when $`k` is at least the number of connected components of $`\Omega`.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_one_pos`: $`\lambda_1(\Gamma) > 0` on a
  preconnected domain.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_empty_eq_zero_iff`: under the Rellich property and
  $`H^1_{\emptyset}(\Omega) = H^1(\Omega)`, $`\lambda_k(\emptyset) = 0` if and only if $`k` is less
  than the number of components.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

/-- *Zero mixed eigenvalues of $`-\Delta` from functions of vanishing gradient.* If the functions of
a subspace {lean}`W` of $`H^1_{\Gamma}(\Omega)` have vanishing weak gradient and their values span a
subspace of $`L^2(\Omega)` of dimension at least $`k + 1`, then $`\lambda_k(\Gamma) = 0`: {lean}`W`
is admissible with the constant $`0`. -/
theorem mixedEigenvalue_laplacian_eq_zero_of_le_finrank {k : ℕ}
    (W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ))
    (hW : ∀ v ∈ W, W1p.gradient (v : W1p mu Omega 2) = 0)
    (hk : k + 1 ≤ Module.finrank ℝ
      (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap)) :
    mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k = 0 := by
  rw [mixedEigenvalue_def]
  refine IsLeast.csInf_eq ⟨⟨W, hk, fun v hv ↦ ?_⟩, fun _ hC ↦
    nonneg_of_mem_mixedEigenvalue_laplacian_set hC⟩
  rw [energyFormH1_one_zero_zero_eq_inner, hW v hv, inner_zero_left, zero_mul]

/-- *The least mixed eigenvalue of $`-\Delta` with $`\Gamma = \emptyset` is $`0`* (the Neumann
eigenvalue where $`H^1_{\emptyset}(\Omega) = H^1(\Omega)`). On a nonempty bounded open set,
$`\lambda_0(\emptyset) = 0`, with no Rellich property: the line of the constants is admissible with
the constant $`0`. -/
theorem mixedEigenvalue_laplacian_empty_zero
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    mixedEigenvalue mu Omega ∅ (fun _ ↦ 1) 0 0 0 = 0 := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let one : W1pVanishingOn mu Omega 2 ∅ :=
    ⟨W1p.const 1, W1p.const_mem_w1pVanishingOnSubmodule_empty (mu := mu) ENNReal.ofNat_ne_top hb 1⟩
  refine mixedEigenvalue_laplacian_eq_zero_of_le_finrank (ℝ ∙ one) (fun v hv ↦ ?_) ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp [one, W1p.gradient_const]
  · rw [Submodule.map_span, Set.image_singleton, finrank_span_singleton (by
      simpa [one] using W1p.value_const_ne_zero (mu := mu) (p := 2) hOmega one_ne_zero)]

/-- *The mixed eigenvalues of $`-\Delta` from the number of components on are positive.* On a
nonempty open set of finite measure with finitely many connected components and the Rellich
property, for every {lean}`Γ` missing $`\Omega`, $`\lambda_k(\Gamma) > 0` when {lean}`k` is at least
the number of components: the functions of zero energy have vanishing gradient, and their values
span at most as many dimensions as there are components. -/
theorem mixedEigenvalue_laplacian_pos_of_card_le [Nonempty ι]
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    [Finite (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι)))] (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) {k : ℕ}
    (hk : Nat.card (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι))) ≤ k) :
    0 < mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k := by
  refine (mixedEigenvalue_laplacian_nonneg k).lt_of_ne' fun h ↦ ?_
  obtain ⟨W, hW, hC⟩ := (isLeast_mixedEigenvalue _ isCoercive_mixedForm_laplacian_one hΓ
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK hOmega k).1
  -- A subspace on which `∫_Ω |∇v|² ≤ 0` consists of functions with vanishing gradient.
  have hle : W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)
      (Γ := Γ)).toLinearMap ≤ (LinearMap.ker
        (W1p.gradient : W1p mu Omega 2 →L[ℝ] _).toLinearMap).map
        (W1p.value : W1p mu Omega 2 →L[ℝ] _).toLinearMap := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := hC v hv
    rw [h, zero_mul, energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] at hv'
    have hg : W1p.gradient (v : W1p mu Omega 2) = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hv' (sq_nonneg _)))
    exact ⟨v, by simpa using hg, by simp⟩
  have hrank := (Submodule.finrank_mono hle).trans_eq
    (W1p.finrank_map_value_ker_gradient (mu := mu) (p := 2))
  omega

/-- *On a connected domain the second mixed eigenvalue of $`-\Delta` is positive.* On a nonempty
preconnected open set of finite measure with the Rellich property, for every {lean}`Γ` missing
$`\Omega`, $`\lambda_1(\Gamma) > 0`. In particular, for $`\Gamma = \emptyset` on a bounded
$`\Omega`, $`\lambda_0(\emptyset) = 0 < \lambda_1(\emptyset)`
({name}`TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`), so $`0` occurs once in the min–max
sequence. -/
theorem mixedEigenvalue_laplacian_one_pos [Nonempty ι]
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))] (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    0 < mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 1 := by
  have : PreconnectedSpace (Omega : Set (EuclideanSpace ℝ ι)) := Subtype.preconnectedSpace hconn
  have : Nonempty (Omega : Set (EuclideanSpace ℝ ι)) := hOmega.to_subtype
  exact mixedEigenvalue_laplacian_pos_of_card_le hΓ hK hOmega
    (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩).le

/-- *The multiplicity of the Neumann eigenvalue $`0` in the min–max sequence.* On a nonempty open
set of finite measure with finitely many connected components, the Rellich property and
$`H^1_{\emptyset}(\Omega) = H^1(\Omega)`, as on a nonempty bounded Lipschitz domain,
$`\lambda_k(\emptyset) = 0` if and only if {lean}`k` is less than the number of components. -/
theorem mixedEigenvalue_laplacian_empty_eq_zero_iff [Nonempty ι]
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    [Finite (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι)))]
    (htop : w1pVanishingOnSubmodule mu Omega 2 ∅ = ⊤)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (k : ℕ) :
    mixedEigenvalue mu Omega ∅ (fun _ ↦ 1) 0 0 k = 0 ↔
      k < Nat.card (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι))) := by
  refine ⟨fun h ↦ not_le.1 fun hk ↦ (mixedEigenvalue_laplacian_pos_of_card_le
    (Set.empty_disjoint _) hK hOmega hk).ne' h, fun hk ↦ ?_⟩
  -- The functions with vanishing gradient, as a subspace of `H¹_∅(Ω)`.
  let W : Submodule ℝ (W1pVanishingOn mu Omega 2 ∅) :=
    (LinearMap.ker (W1p.gradient : W1p mu Omega 2 →L[ℝ] _).toLinearMap).comap
      (W1pVanishingOn mu Omega 2 ∅).subtype
  refine mixedEigenvalue_laplacian_eq_zero_of_le_finrank W
    (fun v hv ↦ by simpa [W] using hv) ?_
  -- Their values form the kernel of the Neumann Laplacian, of dimension the number of components.
  rw [← ker_mixedOperator_laplacian_eq_map (Set.empty_disjoint _),
    finrank_ker_mixedOperator_laplacian_empty htop]
  omega

end PDE

end TauCeti
