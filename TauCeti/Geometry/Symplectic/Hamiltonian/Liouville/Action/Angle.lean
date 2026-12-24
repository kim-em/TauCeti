/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Action.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The angle map and its pullback of the symplectic form

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M`, and let
$`F : M \to (\iota \to \mathbb{R})` be a smooth family of pairwise Poisson-commuting functions with
complete Hamiltonian vector fields, with the conventions $`\iota_{X_f} \sigma = df` and
$`\{f, g\} = \sigma(X_f, X_g) = df(X_g)`. Their flows generate an action $`v \cdot y` of
$`\iota \to \mathbb{R}` on $`M` ({name}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction`).

## Moving a section by the flow action

For a section $`s` of $`F`, so that $`F \circ s = id`, moving $`s` by a map
$`h : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})` changes $`s^* \sigma` by the exact form
$`\sum_i dh_i \wedge dc_i`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_hamiltonianFlowAction_section`); the moved
map $`h \cdot s` is again a section. Choosing $`h` with $`\sum_i dh_i \wedge dc_i = -s^* \sigma`
therefore turns $`s` into an isotropic section, $`s^* \sigma = 0`, which is Lagrangian when $`M` has
dimension $`2 |\iota|`.

## The angle map

Let $`\lambda^{(i)}` be a family of periods along $`s`, $`\lambda^{(i)}(c) \cdot s(c) = s(c)`, and
let $`A` be action variables for it, $`dA_i = (2\pi)^{-1} \sum_j \lambda^{(i)}_j \, dc_j`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_isLocalDiffeomorphAt_action_of_isCompact`). The
*angle map* ({forward}`TauCeti.SmoothTwoForm.IsSymplectic.angleMap`) is

$`\Psi(\theta, c) = \left(\sum_i (\theta_i / 2\pi) \lambda^{(i)}(c)\right) \cdot s(c)`.

It maps $`(\theta, c)` into the level $`F^{-1}(c)`, and it is $`2\pi`-periodic in each angle
$`\theta_i`. More generally, the Hamiltonian flows translate the angles: moving $`\Psi(\theta, c)`
by $`\sum_i w_i \lambda^{(i)}(c)` adds $`2\pi w` to them. When the $`\lambda^{(i)}(c)` are a basis
of the period lattice of $`s(c)`, two angles have the same image exactly when they differ by
$`2\pi \mathbb{Z}^{\iota}`, so $`\theta \mapsto \Psi(\theta, c)` descends to an injective map from
the torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}`; for a section $`s`, points of different levels
never have the same image. Since the period one-forms $`\sum_j \lambda^{(i)}_j \, dc_j` are closed,
the pullback of $`\sigma` along $`\Psi` is

$`\Psi^* \sigma = \sum_i d\theta_i \wedge dA_i + s^* \sigma`

({forward}`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap`), and for an isotropic section
$`s` it is $`\Psi^* \sigma = \sum_i d\theta_i \wedge dA_i`. Reading this as the Liouville–Arnold
normal form $`\sigma = \sum_i d\theta_i \wedge dI_i` needs $`(\theta, c) \mapsto \Psi(\theta, c)` to
be a local diffeomorphism, so that $`(\theta, A)` are coordinates; this is proved in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Action.Chart`.

## Action-angle coordinates

Writing the values as $`c = g(I)` for a local right inverse $`g` of the action map $`A`, the map
$`(\theta, I) \mapsto \Psi(\theta, g I)` pulls $`\sigma` back to

$`\sum_i d\theta_i \wedge dI_i + (s \circ g)^* \sigma`

({forward}`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap_comp_prodMap`), which is
$`\sum_i d\theta_i \wedge dI_i` when $`s` is isotropic: in the parameters $`(\theta, I)` the
pullback of $`\sigma` is the standard form.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.angleMap`: the angle map
  $`(\theta, c) \mapsto \Psi(\theta, c)`.

## Main results

All in the namespace {name}`TauCeti.SmoothTwoForm.IsSymplectic`:

* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.apply_angleMap)}`apply_angleMap`,
  {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.contMDiffOn_angleMap)}`contMDiffOn_angleMap`,
  {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.mdifferentiableAt_angleMap)}`mdifferentiableAt_angleMap`:
  the angle map takes values in the levels of $`F`, it is smooth, and it is differentiable wherever
  $`s` and the $`\lambda^{(i)}` are.
* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.angleMap_add_two_pi_mul_intCast)}`angleMap_add_two_pi_mul_intCast`,
  {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.angleMap_eq_angleMap_iff)}`angleMap_eq_angleMap_iff`:
  the angle map is $`2\pi`-periodic in the angles, and injective modulo $`2\pi \mathbb{Z}^{\iota}`
  for a basis of periods.
* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction_apply_angleMap)}`hamiltonianFlowAction_apply_angleMap`,
  {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction_apply_angleMap_of_fderiv)}`hamiltonianFlowAction_apply_angleMap_of_fderiv`:
  the Hamiltonian flows act on the angles by translations.
* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.angleMap_eq_angleMap_iff_of_section)}`angleMap_eq_angleMap_iff_of_section`:
  for a section, the angle map is injective modulo $`2\pi \mathbb{Z}^{\iota}` across levels.
* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.range_angleMap)}`range_angleMap`: for a basis
  of periods, the angles sweep out the whole orbit of $`s(c)` under the Hamiltonian flow action.
* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap)}`eval₂_mfderiv_angleMap`:
  $`\Psi^* \sigma = \sum_i d\theta_i \wedge dA_i + s^* \sigma`.
* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap_of_eval₂_eq_zero)}`eval₂_mfderiv_angleMap_of_eval₂_eq_zero`:
  $`\Psi^* \sigma = \sum_i d\theta_i \wedge dA_i` for an isotropic section.
* {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap_comp_prodMap)}`eval₂_mfderiv_angleMap_comp_prodMap`:
  in the parameters $`(\theta, I)`, with $`c = g(I)` for a local right inverse $`g` of $`A`, the
  pullback of $`\sigma` is $`\sum_i d\theta_i \wedge dI_i + (s \circ g)^* \sigma`;
  {forward (full := TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap_comp_prodMap_of_eval₂_eq_zero)}`eval₂_mfderiv_angleMap_comp_prodMap_of_eval₂_eq_zero`:
  for an isotropic section, it is $`\sum_i d\theta_i \wedge dI_i`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (action-angle variables).
* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706 (Lagrangian sections and the symplectic form in action-angle coordinates).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.4.
-/

public section

open Set Filter Module Topology Function Real
open ContinuousLinearMap (proj)
open scoped Manifold ContDiff Matrix

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type*} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))

include hσ hF hcomm hc

/-! ### The angle map -/

/-- The *angle map* of a map $`s : (\iota \to \mathbb{R}) \to M` and a family of vectors
$`\lambda^{(i)}(c)`, $`i : \iota`, depending on $`c : \iota \to \mathbb{R}`:

$`(\theta, c) \mapsto \left(\sum_i (\theta_i / 2\pi) \lambda^{(i)}(c)\right) \cdot s(c)`.

When {lean}`s` is a section of {lean}`F` and the $`\lambda^{(i)}` are periods along it, this map is
$`2\pi`-periodic in each angle $`\theta_i`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.angleMap_add_two_pi_mul_intCast`), and it pulls
{lean}`σ` back to $`\sum_i d\theta_i \wedge dA_i + s^* \sigma` for action variables $`A`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap`). -/
noncomputable def angleMap (s : (ι → ℝ) → M) (p : ι → (ι → ℝ) → ι → ℝ) (q : (ι → ℝ) × (ι → ℝ)) :
    M :=
  (hσ.hamiltonianFlowAction hF hcomm hc (∑ i, ((2 * π)⁻¹ * q.1 i) • p i q.2)).toMul (s q.2)

variable {s : (ι → ℝ) → M} {p : ι → (ι → ℝ) → ι → ℝ} {c : ι → ℝ}

theorem angleMap_apply (q : (ι → ℝ) × (ι → ℝ)) :
    hσ.angleMap hF hcomm hc s p q =
      (hσ.hamiltonianFlowAction hF hcomm hc (∑ i, ((2 * π)⁻¹ * q.1 i) • p i q.2)).toMul (s q.2) :=
  (rfl)

/-- The angle map takes values in the levels of {lean}`F`: $`F(\Psi(\theta, c)) = F(s(c))`. In
particular, for a section {lean}`s` of {lean}`F` near $`c`, the angle map sends $`(\theta, c)` into
the level $`F^{-1}(c)`. -/
theorem apply_angleMap (q : (ι → ℝ) × (ι → ℝ)) :
    F (hσ.angleMap hF hcomm hc s p q) = F (s q.2) :=
  hσ.apply_hamiltonianFlowAction hF hcomm hc _ _

/-- *The angle map is $`2\pi`-periodic in the angles.* If the $`\lambda^{(i)}(c)` are periods of
{lean}`s c`, then shifting the angles by $`2\pi m`, $`m \in \mathbb{Z}^{\iota}`, does not change the
image. -/
theorem angleMap_add_two_pi_mul_intCast
    (hp : ∀ i, p i c ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c)) (θ : ι → ℝ)
    (m : ι → ℤ) :
    hσ.angleMap hF hcomm hc s p (θ + fun i ↦ 2 * π * m i, c) =
      hσ.angleMap hF hcomm hc s p (θ, c) := by
  have hsum : ∑ i, ((2 * π)⁻¹ * (θ + fun i ↦ 2 * π * m i) i) • p i c =
      ∑ i, ((2 * π)⁻¹ * θ i) • p i c + ∑ i, m i • p i c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, mul_add, add_smul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul, Int.cast_smul_eq_zsmul]
  have hmem : ∑ i, m i • p i c ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c) :=
    AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _ (hp i) _
  rw [angleMap_apply, angleMap_apply, hsum, hσ.hamiltonianFlowAction_add_apply hF hcomm hc,
    (hσ.mem_hamiltonianFlowStabilizer hF hcomm hc).1 hmem]

/-- *The Hamiltonian flows translate the angles.* Moving $`\Psi(\theta, c)` by the combination
$`\sum_i w_i \lambda^{(i)}(c)` of the vectors $`\lambda^{(i)}(c)` adds $`2\pi w` to the angles. -/
theorem hamiltonianFlowAction_apply_angleMap (θ w : ι → ℝ) :
    (hσ.hamiltonianFlowAction hF hcomm hc (∑ i, w i • p i c)).toMul
        (hσ.angleMap hF hcomm hc s p (θ, c)) =
      hσ.angleMap hF hcomm hc s p (θ + (2 * π) • w, c) := by
  have hsum : ∑ i, w i • p i c + ∑ i, ((2 * π)⁻¹ * θ i) • p i c =
      ∑ i, ((2 * π)⁻¹ * (θ + (2 * π) • w) i) • p i c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [angleMap_apply, angleMap_apply, ← hσ.hamiltonianFlowAction_add_apply hF hcomm hc, hsum]

/-- *The Hamiltonian flows in action-angle coordinates.* Let {lean}`A` be action variables at
{lean}`c`, $`dA_i = (2\pi)^{-1} \sum_j \lambda^{(i)}_j \, dc_j`. If
$`\sum_i u_i \, dA_i = v \cdot dc` at {lean}`c`, then moving $`\Psi(\theta, c)` by {lean}`v` adds
{lean}`u` to the angles.

For a Hamiltonian $`H = h \circ F`, whose Hamiltonian vector field is
$`\sum_j (\partial_j h) X_{F_j}`, the vector {lean}`v` is the gradient of $`h` at {lean}`c`. Writing
$`h = K \circ A`, the condition says that $`u_i = \partial K / \partial I_i`, so this is the
integrated form of $`X_H = \sum_i (\partial K / \partial I_i) \partial_{\theta_i}`.
-/
theorem hamiltonianFlowAction_apply_angleMap_of_fderiv {A : (ι → ℝ) → ι → ℝ}
    (hA : ∀ i, HasFDerivAt (fun c ↦ A c i)
      ((2 * π)⁻¹ • ∑ j, p i c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c)
    {u v : ι → ℝ} (huv : ∀ w, ∑ i, u i * fderiv ℝ (fun c ↦ A c i) c w = v ⬝ᵥ w) (θ : ι → ℝ) :
    (hσ.hamiltonianFlowAction hF hcomm hc v).toMul (hσ.angleMap hF hcomm hc s p (θ, c)) =
      hσ.angleMap hF hcomm hc s p (θ + u, c) := by
  classical
  -- The condition on `u` says that `v = ∑ᵢ (uᵢ / 2π) λ⁽ⁱ⁾(c)`.
  have hv : ∑ i, ((2 * π)⁻¹ * u i) • p i c = v := by
    refine funext fun k ↦ ?_
    have h := huv (Pi.single k 1)
    simp only [fun i ↦ fderiv_apply_eq_of_hasFDerivAt_action (hA i), dotProduct_single,
      mul_one] at h
    rw [Finset.sum_apply, ← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have hθ : θ + u = θ + (2 * π) • fun i ↦ (2 * π)⁻¹ * u i := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hθ, ← hσ.hamiltonianFlowAction_apply_angleMap hF hcomm hc, hv]

/-- *The angle map is injective modulo $`2\pi \mathbb{Z}^{\iota}`.* If the $`\lambda^{(i)}(c)` are
linearly independent and generate the period lattice of {lean}`s c`, then two angles have the same
image under the angle map exactly when they differ by $`2\pi m` for some
$`m \in \mathbb{Z}^{\iota}`. Thus $`\theta \mapsto \Psi(\theta, c)` descends to an injective map
from the torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}`. -/
theorem angleMap_eq_angleMap_iff (hli : LinearIndependent ℝ fun i ↦ p i c)
    (hcl : hσ.hamiltonianFlowStabilizer hF hcomm hc (s c) =
      AddSubgroup.closure (range fun i ↦ p i c)) {θ θ' : ι → ℝ} :
    hσ.angleMap hF hcomm hc s p (θ, c) = hσ.angleMap hF hcomm hc s p (θ', c) ↔
      ∃ m : ι → ℤ, θ' = θ + fun i ↦ 2 * π * m i := by
  have hdiff : -∑ i, ((2 * π)⁻¹ * θ i) • p i c + ∑ i, ((2 * π)⁻¹ * θ' i) • p i c =
      ∑ i, ((2 * π)⁻¹ * (θ' i - θ i)) • p i c := by
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    simp only [mul_sub, sub_smul]
  rw [angleMap_apply, angleMap_apply, hσ.hamiltonianFlowAction_apply_eq_iff hF hcomm hc, hcl,
    ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun, hdiff]
  have h2π : (2 * π) ≠ 0 := by positivity
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, funext fun i ↦ ?_⟩
    have key := Fintype.linearIndependent_iff.1 hli (fun i ↦ (m i : ℝ) - (2 * π)⁻¹ * (θ' i - θ i))
      (by simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul, hm, sub_self]) i
    rw [sub_eq_zero] at key
    rw [Pi.add_apply, key]
    field_simp
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨m, Finset.sum_congr rfl fun i _ ↦ ?_⟩
    rw [Pi.add_apply, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ h2π, one_mul,
      Int.cast_smul_eq_zsmul]

/-- *The angle map is injective modulo $`2\pi\mathbb{Z}^{\iota}` across levels.* Let {lean}`s c` and
{lean}`s c'` lie in the levels {lean}`c` and {lean}`c'` of {lean}`F`, and let the
$`\lambda^{(i)}(c)` be linearly independent and generate the period lattice of {lean}`s c`. Then
$`\Psi(\theta, c) = \Psi(\theta', c')` exactly when $`c' = c` and
$`\theta' - \theta \in 2\pi\mathbb{Z}^{\iota}`. -/
theorem angleMap_eq_angleMap_iff_of_section {c' : ι → ℝ} (hFc : F (s c) = c)
    (hFc' : F (s c') = c') (hli : LinearIndependent ℝ fun i ↦ p i c)
    (hcl : hσ.hamiltonianFlowStabilizer hF hcomm hc (s c) =
      AddSubgroup.closure (range fun i ↦ p i c)) {θ θ' : ι → ℝ} :
    hσ.angleMap hF hcomm hc s p (θ, c) = hσ.angleMap hF hcomm hc s p (θ', c') ↔
      c' = c ∧ ∃ m : ι → ℤ, θ' = θ + fun i ↦ 2 * π * m i := by
  constructor
  · intro h
    obtain rfl : c' = c := by
      have hF' := congrArg F h
      rwa [hσ.apply_angleMap hF hcomm hc, hσ.apply_angleMap hF hcomm hc, hFc, hFc', eq_comm]
        at hF'
    exact ⟨rfl, (hσ.angleMap_eq_angleMap_iff hF hcomm hc hli hcl).1 h⟩
  · rintro ⟨rfl, h⟩
    exact (hσ.angleMap_eq_angleMap_iff hF hcomm hc hli hcl).2 h

/-- *The angle map sweeps out the orbit.* If the $`\lambda^{(i)}(c)` are linearly independent, so a
basis of $`\iota \to \mathbb{R}`, then the angles $`\theta \mapsto \Psi(\theta, c)` reach every
point $`v \cdot s(c)` of the orbit of {lean}`s c` under the Hamiltonian flow action. -/
theorem range_angleMap (hli : LinearIndependent ℝ fun i ↦ p i c) :
    range (fun θ ↦ hσ.angleMap hF hcomm hc s p (θ, c)) =
      range fun v ↦ (hσ.hamiltonianFlowAction hF hcomm hc v).toMul (s c) := by
  refine subset_antisymm (range_subset_iff.2 fun θ ↦
    ⟨∑ i, ((2 * π)⁻¹ * θ i) • p i c, (angleMap_apply hσ hF hcomm hc (θ, c)).symm⟩)
    (range_subset_iff.2 fun v ↦ ?_)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    ((hli.span_eq_top_of_card_eq_finrank' (by simp)).symm ▸ Submodule.mem_top (x := v))
  refine ⟨fun i ↦ 2 * π * a i, ?_⟩
  have h2π : (2 * π) ≠ 0 := by positivity
  simp only [angleMap_apply, ← mul_assoc, inv_mul_cancel₀ h2π, one_mul, ha]

/-- *The angle map is smooth.* If {lean}`s` and the $`\lambda^{(i)}` are smooth on {lean}`t`, the
angle map is smooth on $`(\iota \to \mathbb{R}) \times t`. -/
theorem contMDiffOn_angleMap {t : Set (ι → ℝ)} (hs : ContMDiffOn 𝓘(ℝ, ι → ℝ) I ∞ s t)
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) t) :
    ContMDiffOn 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I ∞ (hσ.angleMap hF hcomm hc s p) (univ ×ˢ t) := by
  have ht : MapsTo Prod.snd (univ ×ˢ t : Set ((ι → ℝ) × (ι → ℝ))) t := fun q hq ↦ (mem_prod.1 hq).2
  have hu : ContDiffOn ℝ ∞
      (fun q : (ι → ℝ) × (ι → ℝ) ↦ ∑ i, ((2 * π)⁻¹ * q.1 i) • p i q.2) (univ ×ˢ t) :=
    ContDiffOn.sum fun i _ ↦
      (by fun_prop : ContDiff ℝ ∞ fun q : (ι → ℝ) × (ι → ℝ) ↦ (2 * π)⁻¹ * q.1 i).contDiffOn.fun_smul
        ((hp i).comp contDiffOn_snd ht)
  have hsn : ContMDiffOn 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I ∞ (s ∘ Prod.snd) (univ ×ˢ t) :=
    hs.comp contDiffOn_snd.contMDiffOn ht
  rw [show hσ.angleMap hF hcomm hc s p = _ from funext (hσ.angleMap_apply hF hcomm hc)]
  exact (hσ.contMDiff_hamiltonianFlowAction_uncurry hF hcomm hc).comp_contMDiffOn
    (hu.contMDiffOn.prodMk hsn)

/-- *The pullback of {lean}`σ` along the angle map.* Let {lean}`s` be a section of {lean}`F` near
{lean}`c`, differentiable at {lean}`c`, let the $`\lambda^{(i)}`, differentiable at {lean}`c`, be
periods along it near {lean}`c`, and let {lean}`A` be action variables for them at {lean}`c`,
$`dA_i = (2\pi)^{-1} \sum_j \lambda^{(i)}_j \, dc_j`. Then at $`(\theta, c)` the angle map pulls
{lean}`σ` back to

$`\Psi^* \sigma = \sum_i d\theta_i \wedge dA_i + s^* \sigma`.

The terms coming from the variation of the periods with {lean}`c` cancel because the period
one-forms $`\sum_j \lambda^{(i)}_j \, dc_j` are closed
({name}`TauCeti.SmoothTwoForm.IsSymplectic.fderiv_dotProduct_comm_of_mem_hamiltonianFlowStabilizer`).
-/
theorem eval₂_mfderiv_angleMap {A : (ι → ℝ) → ι → ℝ}
    (hs : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I s c) (hFs : ∀ᶠ c' in 𝓝 c, F (s c') = c')
    (hp : ∀ i, DifferentiableAt ℝ (p i) c)
    (hps : ∀ i, ∀ᶠ c' in 𝓝 c, p i c' ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c'))
    (hA : ∀ i, HasFDerivAt (fun c ↦ A c i)
      ((2 * π)⁻¹ • ∑ j, p i c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c)
    (θ a a' b b' : ι → ℝ) :
    SmoothBundleForm.eval₂ σ (hσ.angleMap hF hcomm hc s p (θ, c))
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p) (θ, c) (a, b))
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p) (θ, c) (a', b')) =
      ∑ i, (a i * fderiv ℝ (fun c ↦ A c i) c b' - a' i * fderiv ℝ (fun c ↦ A c i) c b) +
        SmoothBundleForm.eval₂ σ (s c) (mfderiv 𝓘(ℝ, ι → ℝ) I s c b)
          (mfderiv 𝓘(ℝ, ι → ℝ) I s c b') := by
  set u : (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun q ↦ ∑ i, ((2 * π)⁻¹ * q.1 i) • p i q.2
  -- The derivative of the vector `u (θ, c) = ∑ᵢ (θᵢ / 2π) λ⁽ⁱ⁾(c)` by which `s c` is moved.
  have hu : HasFDerivAt u (∑ i, (((2 * π)⁻¹ * θ i) •
      (fderiv ℝ (p i) c).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)) +
        ((2 * π)⁻¹ • ((proj i : (ι → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)))).smulRight (p i c))) (θ, c) :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((((proj i : (ι → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt).const_mul _).smul
        ((hp i).hasFDerivAt.comp (θ, c) hasFDerivAt_snd)
  have hdu (a b : ι → ℝ) : mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) 𝓘(ℝ, ι → ℝ) u (θ, c) (a, b) =
      ∑ i, ((2 * π)⁻¹ * θ i) • fderiv ℝ (p i) c b + ∑ i, ((2 * π)⁻¹ * a i) • p i c := by
    have h : fderiv ℝ u (θ, c) (a, b) =
        ∑ i, ((2 * π)⁻¹ * θ i) • fderiv ℝ (p i) c b + ∑ i, ((2 * π)⁻¹ * a i) • p i c := by
      rw [hu.fderiv, ← Finset.sum_add_distrib]
      simp [smul_eq_mul, mul_assoc]
    exact (congrArg (fun L ↦ L (a, b)) hu.differentiableAt.hasFDerivAt.hasMFDerivAt.mfderiv).trans h
  -- The moved map is `s ∘ Prod.snd`, and `F ∘ s ∘ Prod.snd = Prod.snd` near `(θ, c)`.
  have hsd : MDifferentiableAt 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (fun q ↦ s q.2) (θ, c) :=
    hs.comp (θ, c) differentiableAt_snd.mdifferentiableAt
  have hds (a b : ι → ℝ) :
      mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (fun q ↦ s q.2) (θ, c) (a, b) =
        mfderiv 𝓘(ℝ, ι → ℝ) I s c b := by
    have h := hs.hasMFDerivAt.comp (θ, c) (hasFDerivAt_snd :
      HasFDerivAt (Prod.snd : (ι → ℝ) × (ι → ℝ) → ι → ℝ) (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))
        (θ, c)).hasMFDerivAt
    exact congrArg (fun L ↦ L (a, b)) h.mfderiv
  have hdFs (a b : ι → ℝ) :
      mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) 𝓘(ℝ, ι → ℝ) (F ∘ fun q ↦ s q.2) (θ, c) (a, b) = b := by
    have hev : (F ∘ fun q : (ι → ℝ) × (ι → ℝ) ↦ s q.2) =ᶠ[𝓝 (θ, c)] Prod.snd :=
      (continuous_snd.tendsto (θ, c)).eventually hFs
    exact congrArg (fun L ↦ L (a, b)) ((hasFDerivAt_snd :
      HasFDerivAt (Prod.snd : (ι → ℝ) × (ι → ℝ) → ι → ℝ) (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))
        (θ, c)).congr_of_eventuallyEq hev).hasMFDerivAt.mfderiv
  -- The period one-forms are closed.
  have hsym (i : ι) : fderiv ℝ (p i) c b ⬝ᵥ b' = fderiv ℝ (p i) c b' ⬝ᵥ b :=
    hσ.fderiv_dotProduct_comm_of_mem_hamiltonianFlowStabilizer hF hcomm hc hs hFs (hp i) (hps i)
      b b'
  have hdA (i : ι) (w : ι → ℝ) : fderiv ℝ (fun c ↦ A c i) c w = (2 * π)⁻¹ * (p i c ⬝ᵥ w) :=
    fderiv_apply_eq_of_hasFDerivAt_action (hA i) w
  rw [show hσ.angleMap hF hcomm hc s p = fun q ↦
    (hσ.hamiltonianFlowAction hF hcomm hc (u q)).toMul (s q.2) from
      funext (hσ.angleMap_apply hF hcomm hc)]
  refine (hσ.eval₂_mfderiv_hamiltonianFlowAction_comp hF hcomm hc
    (hu.differentiableAt.mdifferentiableAt) hsd (a, b) (a', b')).trans ?_
  rw [hdu, hdu, hds, hds, hdFs, hdFs]
  simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hsym, hdA]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- *The angle map of an isotropic section.* If, in addition to the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap`, the section {lean}`s` is
isotropic at {lean}`c`, $`s^* \sigma = 0`, then the angle map pulls {lean}`σ` back to
$`\Psi^* \sigma = \sum_i d\theta_i \wedge dA_i` at $`(\theta, c)`. Since $`\Psi` is a local
diffeomorphism for independent periods
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Action.Chart")}`TauCeti.SmoothTwoForm.IsSymplectic.isLocalDiffeomorphAt_angleMap`),
$`(\theta, A)` are coordinates, and this gives the Liouville–Arnold normal form
$`\sigma = \sum_i d\theta_i \wedge dI_i` in the angles $`\theta_i` and the actions $`I_i = A_i`. -/
theorem eval₂_mfderiv_angleMap_of_eval₂_eq_zero {A : (ι → ℝ) → ι → ℝ}
    (hs : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I s c) (hFs : ∀ᶠ c' in 𝓝 c, F (s c') = c')
    (hL : ∀ b b', SmoothBundleForm.eval₂ σ (s c) (mfderiv 𝓘(ℝ, ι → ℝ) I s c b)
      (mfderiv 𝓘(ℝ, ι → ℝ) I s c b') = 0)
    (hp : ∀ i, DifferentiableAt ℝ (p i) c)
    (hps : ∀ i, ∀ᶠ c' in 𝓝 c, p i c' ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c'))
    (hA : ∀ i, HasFDerivAt (fun c ↦ A c i)
      ((2 * π)⁻¹ • ∑ j, p i c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c)
    (θ a a' b b' : ι → ℝ) :
    SmoothBundleForm.eval₂ σ (hσ.angleMap hF hcomm hc s p (θ, c))
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p) (θ, c) (a, b))
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p) (θ, c) (a', b')) =
      ∑ i, (a i * fderiv ℝ (fun c ↦ A c i) c b' - a' i * fderiv ℝ (fun c ↦ A c i) c b) := by
  rw [hσ.eval₂_mfderiv_angleMap hF hcomm hc hs hFs hp hps hA]
  exact add_eq_left.2 (hL b b')

/-- The angle map is differentiable at $`(\theta, c)` if {lean}`s` and the $`\lambda^{(i)}` are
differentiable at {lean}`c`. -/
theorem mdifferentiableAt_angleMap (hs : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I s c)
    (hp : ∀ i, DifferentiableAt ℝ (p i) c) (θ : ι → ℝ) :
    MDifferentiableAt 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p) (θ, c) := by
  have hu : DifferentiableAt ℝ
      (fun q : (ι → ℝ) × (ι → ℝ) ↦ ∑ i, ((2 * π)⁻¹ * q.1 i) • p i q.2) (θ, c) :=
    DifferentiableAt.fun_sum fun i _ ↦
      (by fun_prop : DifferentiableAt ℝ (fun q : (ι → ℝ) × (ι → ℝ) ↦ (2 * π)⁻¹ * q.1 i)
        (θ, c)).fun_smul ((hp i).comp (θ, c) differentiableAt_snd)
  rw [show hσ.angleMap hF hcomm hc s p = _ from funext (hσ.angleMap_apply hF hcomm hc)]
  exact ((hσ.contMDiff_hamiltonianFlowAction_uncurry hF hcomm hc).mdifferentiableAt (by simp)).comp
    (θ, c) (hu.mdifferentiableAt.prodMk (hs.comp (θ, c) differentiableAt_snd.mdifferentiableAt))

/-- *The pullback of {lean}`σ` in action-angle coordinates.* In the setting of
{name}`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap`, let {lean}`g` be a local right
inverse of the action map {lean}`A` near {lean}`y`, with derivative {lean}`G` at {lean}`y`. Then at
$`(\theta, y)` the map $`(\theta, I) \mapsto \Psi(\theta, g I)` pulls {lean}`σ` back to

$`\sum_i d\theta_i \wedge dI_i + (s \circ g)^* \sigma`. -/
theorem eval₂_mfderiv_angleMap_comp_prodMap {A g : (ι → ℝ) → ι → ℝ}
    {G : (ι → ℝ) →L[ℝ] ι → ℝ} {y : ι → ℝ} (hg : HasFDerivAt g G y)
    (hAg : ∀ᶠ y' in 𝓝 y, A (g y') = y') (hs : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I s (g y))
    (hFs : ∀ᶠ c' in 𝓝 (g y), F (s c') = c') (hp : ∀ i, DifferentiableAt ℝ (p i) (g y))
    (hps : ∀ i, ∀ᶠ c' in 𝓝 (g y), p i c' ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c'))
    (hA : ∀ i, HasFDerivAt (fun c ↦ A c i)
      ((2 * π)⁻¹ • ∑ j, p i (g y) j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) (g y))
    (θ a a' b b' : ι → ℝ) :
    SmoothBundleForm.eval₂ σ (hσ.angleMap hF hcomm hc s p (θ, g y))
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p ∘ Prod.map id g) (θ, y)
          (a, b))
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p ∘ Prod.map id g) (θ, y)
          (a', b')) =
      a ⬝ᵥ b' - a' ⬝ᵥ b +
        SmoothBundleForm.eval₂ σ (s (g y)) (mfderiv 𝓘(ℝ, ι → ℝ) I s (g y) (G b))
          (mfderiv 𝓘(ℝ, ι → ℝ) I s (g y) (G b')) := by
  -- The reparametrization `(θ, I) ↦ (θ, g I)` and the chain rule.
  have hk : HasFDerivAt (Prod.map id g)
      ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).prod
        (G.comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)))) (θ, y) :=
    hasFDerivAt_fst.prodMk (hg.comp (θ, y) hasFDerivAt_snd)
  have hR (u v : ι → ℝ) :
      mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p ∘ Prod.map id g) (θ, y)
          (u, v) =
        mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p) (θ, g y) (u, G v) :=
    congrArg (fun L ↦ L (u, v))
      ((hσ.mdifferentiableAt_angleMap hF hcomm hc hs hp θ).hasMFDerivAt.comp (θ, y)
        hk.hasMFDerivAt).mfderiv
  -- `dAᵢ ∘ G = dIᵢ`, since `A ∘ g` is the identity near `y`.
  have hAG (i : ι) (u : ι → ℝ) : fderiv ℝ (fun c ↦ A c i) (g y) (G u) = u i := by
    have h₁ : HasFDerivAt (fun y' ↦ A (g y') i) ((proj i : (ι → ℝ) →L[ℝ] ℝ)) y :=
      (proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.congr_of_eventuallyEq
        (hAg.mono fun y' h ↦ by simp [h])
    rw [(hA i).fderiv]
    exact congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ ↦ L u) (((hA i).comp y hg).unique h₁)
  rw [hR, hR, hσ.eval₂_mfderiv_angleMap hF hcomm hc hs hFs hp hps hA]
  simp only [hAG, dotProduct, Finset.sum_sub_distrib]

/-- *The pullback of {lean}`σ` in action-angle coordinates for an isotropic section.* If, in
addition to the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_angleMap_comp_prodMap`, the section
{lean}`s` is isotropic at {lean}`g y`, then at $`(\theta, y)` the map
$`(\theta, I) \mapsto \Psi(\theta, g I)` pulls {lean}`σ` back to the standard form
$`\sum_i d\theta_i \wedge dI_i`.
-/
theorem eval₂_mfderiv_angleMap_comp_prodMap_of_eval₂_eq_zero {A g : (ι → ℝ) → ι → ℝ}
    {G : (ι → ℝ) →L[ℝ] ι → ℝ} {y : ι → ℝ} (hg : HasFDerivAt g G y)
    (hAg : ∀ᶠ y' in 𝓝 y, A (g y') = y') (hs : MDifferentiableAt 𝓘(ℝ, ι → ℝ) I s (g y))
    (hFs : ∀ᶠ c' in 𝓝 (g y), F (s c') = c')
    (hL : ∀ b b', SmoothBundleForm.eval₂ σ (s (g y)) (mfderiv 𝓘(ℝ, ι → ℝ) I s (g y) b)
      (mfderiv 𝓘(ℝ, ι → ℝ) I s (g y) b') = 0)
    (hp : ∀ i, DifferentiableAt ℝ (p i) (g y))
    (hps : ∀ i, ∀ᶠ c' in 𝓝 (g y), p i c' ∈ hσ.hamiltonianFlowStabilizer hF hcomm hc (s c'))
    (hA : ∀ i, HasFDerivAt (fun c ↦ A c i)
      ((2 * π)⁻¹ • ∑ j, p i (g y) j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) (g y))
    (θ a a' b b' : ι → ℝ) :
    SmoothBundleForm.eval₂ σ (hσ.angleMap hF hcomm hc s p (θ, g y))
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p ∘ Prod.map id g) (θ, y)
          (a, b))
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) I (hσ.angleMap hF hcomm hc s p ∘ Prod.map id g) (θ, y)
          (a', b')) =
      a ⬝ᵥ b' - a' ⬝ᵥ b := by
  rw [hσ.eval₂_mfderiv_angleMap_comp_prodMap hF hcomm hc hg hAg hs hFs hp hps hA]
  exact add_eq_left.2 (hL (G b) (G b'))

end IsSymplectic

end SmoothTwoForm

end TauCeti
