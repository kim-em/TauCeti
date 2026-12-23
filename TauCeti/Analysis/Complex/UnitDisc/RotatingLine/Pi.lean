/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Isomorphism
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized real-boundary disc solver on $`\mathbb{C}^n`

Let $`D` be the open unit disc, $`0 < \alpha < 1` and $`\iota` a finite index type, so that
$`\iota \to \mathbb{C}` is a copy of $`\mathbb{C}^n`. For integers $`k : \iota \to \mathbb{Z}`, the
elements $`u` of $`C^{1,\alpha}(D, \iota \to \mathbb{C})` whose continuous extension to the closed
disc takes boundary values in the diagonal totally real subspaces
$`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`, that is

$`u(w, i) = w^{k(i)} \operatorname{conj}(u(w, i))` for every $`w` on the unit circle and every
coordinate $`i`,

form a closed real subspace $`X_k` of $`C^{1,\alpha}(D, \iota \to \mathbb{C})`
({forward}`TauCeti.rotatingLinePiSubspace`). It consists of the maps whose $`i`-th coordinate lies
in the rank-one subspace {name}`TauCeti.rotatingLineSubspace` for the
exponent $`k(i)`. For a constant $`k` the boundary
condition is $`e^{ik\theta/2} \mathbb{R}^{\iota}`. The augmented Cauchy–Riemann operator

$`u \mapsto (\partial u/\partial(\operatorname{conj}(z)), u(0), \partial_s u(0))`

of {name}`TauCeti.augmentedConjWirtingerDerivL` commutes with the coordinate projections, which are
complex linear, so it acts coordinatewise. The rank-one existence and uniqueness theorems of
{module}`TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Isomorphism` therefore give the same
statements on $`\mathbb{C}^{\iota}`: when every $`k i \ge 3` the augmented operator maps $`X_k` onto
$`C^{0,\alpha}(D, \iota \to \mathbb{C}) \times (\iota \to \mathbb{C}) \times (\iota \to \mathbb{C})`,
and for the normalization $`k = 3` it is injective on $`X_3`. By the open mapping theorem it is a
Banach isomorphism

a continuous $`\mathbb{R}`-linear equivalence from $`X_3` to
$`C^{0,\alpha}(D, \iota \to \mathbb{C}) \times (\iota \to \mathbb{C}) \times (\iota \to \mathbb{C})`

({forward}`TauCeti.rotatingLinePiAugmentedEquiv`), whose inverse gives the a priori estimate
$`\|u\|_{C^{1,\alpha}} \le C (\|\partial u/\partial(\operatorname{conj}(z))\|_{C^\alpha} + |u(0)| + |\partial_s u(0)|)`
on $`X_3`. This is the normalized real-boundary disc solver in the Hölder setting, for the boundary
condition $`e^{3i\theta/2} \mathbb{R}^n` of a disc with Maslov index $`3n`. Its inverse is the one
that a Neumann series perturbs to invert the operators
$`\partial u/\partial(\operatorname{conj}(z)) + A(z) \partial u/\partial z + B(z) u` with small
Hölder coefficients.

## Main declarations

* {forward}`TauCeti.rotatingLinePiSubspace`: the closed subspace $`X_k` of
  $`C^{1,\alpha}(D, \iota \to \mathbb{C})`, with {forward}`TauCeti.mem_rotatingLinePiSubspace_iff`.
* {forward}`TauCeti.rotatingLinePiSubspaceEquiv`: the coordinates, a continuous linear equivalence
  of $`X_k` with the product of the rank-one subspaces $`X_{k i}`.
* {forward}`TauCeti.exists_mem_rotatingLinePiSubspace_augmentedConjWirtingerDerivL_eq`: surjectivity
  on $`X_k` when every $`k i \ge 3`.
* {forward}`TauCeti.injOn_augmentedConjWirtingerDerivL_pi`: injectivity on $`X_3`.
* {forward}`TauCeti.rotatingLinePiAugmentedEquiv`: the Banach isomorphism a continuous
  $`\mathbb{R}`-linear equivalence from $`X_3` to
  $`C^{0,\alpha}(D, \iota \to \mathbb{C}) \times (\iota \to \mathbb{C}) \times (\iota \to \mathbb{C})`.
* {forward}`TauCeti.extend_rotatingLinePiAugmentedEquiv_symm_zero`: its inverse on zero forcing, the
  cubic $`a + b(z) + \operatorname{conj}(b, z^2) + \operatorname{conj}(a, z^3)` in every coordinate.
* {forward}`TauCeti.exists_norm_le_mul_norm_augmentedConjWirtingerDerivL_pi`: the a priori estimate.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix C (the boundary value problem on the disc).
-/

public section

noncomputable section

namespace TauCeti

open Complex Metric Set TopologicalSpace CkHolderSpaceOn
open scoped ComplexConjugate NNReal

variable {ι : Type*} [Fintype ι] {k : ι → ℤ} {α : ℝ≥0}

/-! ### The boundary subspace -/

variable (k α) in
/-- The closed subspace of $`C^{1,\alpha}(D, \iota \to \mathbb{C})`, for the open unit disc $`D`, of
the maps whose $`i`-th coordinate lies in {name}`TauCeti.rotatingLineSubspace` of $`k(i)` and
{lean}`α` for every $`i`: their continuous extension to the closed disc takes boundary values in
$`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`, that is
$`u(w, i) = w^{k(i)} \operatorname{conj}(u(w, i))` for $`w` on the unit circle
({forward}`TauCeti.mem_rotatingLinePiSubspace_iff`). -/
def rotatingLinePiSubspace : Submodule ℝ (CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)) :=
  ⨅ i : ι, (rotatingLineSubspace (k i) α).comap (compLeftL (k := 1) (α := α) (Ω := unitBallOpens ℂ)
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).restrictScalars ℝ)).toLinearMap

/-- An element of $`C^{1,\alpha}(D, \iota \to \mathbb{C})` lies in
{lean}`rotatingLinePiSubspace k α` exactly when its $`i`-th coordinate lies in
$`\operatorname{rotatingLineSubspace}(k(i), \alpha)` for every $`i`. -/
theorem mem_rotatingLinePiSubspace_iff_forall_compLeftL_mem
    {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)} :
    u ∈ rotatingLinePiSubspace k α ↔ ∀ i : ι,
      compLeftL ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).restrictScalars ℝ) u ∈
        rotatingLineSubspace (k i) α := by
  simp [rotatingLinePiSubspace, Submodule.mem_iInf]

/-- An element of $`C^{1,\alpha}(D, \iota \to \mathbb{C})` lies in
{lean}`rotatingLinePiSubspace k α` exactly when its extension to the closed disc satisfies
$`u(w, i) = w^{k(i)} \operatorname{conj}(u(w, i))` on the unit circle, for every coordinate $`i`. -/
theorem mem_rotatingLinePiSubspace_iff {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)} :
    u ∈ rotatingLinePiSubspace k α ↔ ∀ w ∈ sphere (0 : ℂ) 1, ∀ i : ι,
      u.closureExtend w i = w ^ k i * conj (u.closureExtend w i) := by
  have h {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (i : ι) :
      (compLeftL ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).restrictScalars ℝ)
        u).closureExtend w = u.closureExtend w i :=
    closureExtend_compLeftL (convex_unitBallOpens ℂ) _ u
      (closure_unitBallOpens ℂ ▸ sphere_subset_closedBall hw)
  simp only [mem_rotatingLinePiSubspace_iff_forall_compLeftL_mem, mem_rotatingLineSubspace_iff]
  exact ⟨fun H w hw i ↦ h hw i ▸ H i w hw, fun H i w hw ↦ (h hw i).symm ▸ H w hw i⟩

/-- The boundary condition $`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}` defines a closed subspace of
$`C^{1,\alpha}(D, \iota \to \mathbb{C})`. -/
theorem isClosed_rotatingLinePiSubspace (k : ι → ℤ) (α : ℝ≥0) :
    IsClosed (rotatingLinePiSubspace k α :
      Set (CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ))) := by
  rw [rotatingLinePiSubspace, Submodule.coe_iInf]
  exact isClosed_iInter fun i ↦
    (isClosed_rotatingLineSubspace (k i) α).preimage (compLeftL _).continuous

/-- The boundary subspace $`X_k` of $`C^{1,\alpha}(D, \iota \to \mathbb{C})` is a Banach space. -/
instance : CompleteSpace (rotatingLinePiSubspace k α) :=
  (isClosed_rotatingLinePiSubspace k α).completeSpace_coe

/-- Elements $`v(i)` of the rank-one subspaces {name}`TauCeti.rotatingLineSubspace` of $`k(i)` and
{lean}`α`, each put in its place as the $`i`-th coordinate, add up to an element of
{lean}`rotatingLinePiSubspace k α`. -/
theorem sum_compLeftL_single_mem_rotatingLinePiSubspace [DecidableEq ι]
    (v : ι → CkHolderSpaceOn 1 α (unitBallOpens ℂ) ℂ)
    (hv : ∀ i, v i ∈ rotatingLineSubspace (k i) α) :
    ∑ i, compLeftL (.single ℝ (fun _ ↦ ℂ) i) (v i) ∈ rotatingLinePiSubspace k α := by
  refine mem_rotatingLinePiSubspace_iff_forall_compLeftL_mem.2 fun i ↦ ?_
  rw [ContinuousLinearMap.restrictScalars_proj, compLeftL_proj_sum_compLeftL_single]
  exact hv i

/-- *Assembling coordinates.* Elements $`v(i)` of the rank-one subspaces
{name}`TauCeti.rotatingLineSubspace` of $`k(i)` and {lean}`α`, one for each coordinate $`i`, are the
coordinates of an element of {lean}`rotatingLinePiSubspace k α`. -/
theorem exists_mem_rotatingLinePiSubspace_compLeftL_eq
    (v : ι → CkHolderSpaceOn 1 α (unitBallOpens ℂ) ℂ)
    (hv : ∀ i, v i ∈ rotatingLineSubspace (k i) α) :
    ∃ u ∈ rotatingLinePiSubspace k α, ∀ i : ι, compLeftL
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).restrictScalars ℝ) u = v i := by
  classical
  refine ⟨_, sum_compLeftL_single_mem_rotatingLinePiSubspace v hv, fun i ↦ ?_⟩
  rw [ContinuousLinearMap.restrictScalars_proj, compLeftL_proj_sum_compLeftL_single]

variable (k α) in
/-- *Coordinates of the diagonal boundary subspace.* Taking coordinates is a continuous linear
equivalence from {lean}`rotatingLinePiSubspace k α` onto the product of the rank-one subspaces
{name}`TauCeti.rotatingLineSubspace` of $`k(i)` and {lean}`α`; its inverse puts the coordinates back
in their places. -/
def rotatingLinePiSubspaceEquiv [DecidableEq ι] :
    rotatingLinePiSubspace k α ≃L[ℝ] ∀ i, rotatingLineSubspace (k i) α where
  toFun u i := ⟨compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i) u, by
    rw [← ContinuousLinearMap.restrictScalars_proj (A := ℂ)]
    exact mem_rotatingLinePiSubspace_iff_forall_compLeftL_mem.1 u.property i⟩
  invFun v := ⟨∑ i, compLeftL (.single ℝ (fun _ ↦ ℂ) i) (v i).val,
    sum_compLeftL_single_mem_rotatingLinePiSubspace _ fun i ↦ (v i).property⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (map_add _ _ _)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (map_smul _ _ _)
  left_inv u := Subtype.ext (sum_compLeftL_single_compLeftL_proj u.val)
  right_inv v := funext fun i ↦
    Subtype.ext (compLeftL_proj_sum_compLeftL_single (fun j ↦ (v j).val) i)
  continuous_toFun := continuous_pi fun _ ↦
    ((compLeftL _).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_finsetSum _ fun i _ ↦
    (compLeftL _).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))).subtype_mk _

/-- The {lean}`i`-th component of {name}`TauCeti.rotatingLinePiSubspaceEquiv` is the {lean}`i`-th
coordinate. -/
@[simp]
theorem coe_rotatingLinePiSubspaceEquiv_apply [DecidableEq ι] (u : rotatingLinePiSubspace k α)
    (i : ι) :
    (rotatingLinePiSubspaceEquiv k α u i : CkHolderSpaceOn 1 α (unitBallOpens ℂ) ℂ) =
      compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i) u :=
  (rfl)

/-- The inverse of {name}`TauCeti.rotatingLinePiSubspaceEquiv` puts the coordinates back in their
places. -/
@[simp]
theorem coe_rotatingLinePiSubspaceEquiv_symm_apply [DecidableEq ι]
    (v : ∀ i, rotatingLineSubspace (k i) α) :
    ((rotatingLinePiSubspaceEquiv k α).symm v : CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)) =
      ∑ i, compLeftL (.single ℝ (fun _ ↦ ℂ) i) (v i).val :=
  (rfl)

/-! ### The augmented operator acts coordinatewise -/

/-- The augmented operator on $`C^{1,\alpha}(D, \iota \to \mathbb{C})` takes the value {lean}`y`
exactly when, for every coordinate $`i`, the augmented operator takes the $`i`-th coordinate of
{lean}`u` to the $`i`-th coordinate of {lean}`y`. -/
private theorem augmentedConjWirtingerDerivL_pi_eq_iff
    {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)}
    {y : HolderSpace α (unitBallOpens ℂ) (ι → ℂ) × (ι → ℂ) × (ι → ℂ)} :
    augmentedConjWirtingerDerivL α (ι → ℂ) u = y ↔ ∀ i : ι,
      augmentedConjWirtingerDerivL α ℂ
        (compLeftL ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).restrictScalars ℝ)
          u) =
        (HolderSpace.compLeftL
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).restrictScalars ℝ) y.1,
          y.2.1 i, y.2.2 i) := by
  obtain ⟨f, a, b⟩ := y
  simp only [augmentedConjWirtingerDerivL_compLeftL]
  simp only [augmentedConjWirtingerDerivL_apply, Prod.mk.injEq, ContinuousLinearMap.proj_apply]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩ i
    exact ⟨rfl, rfl, rfl⟩
  · intro h
    exact ⟨HolderSpace.ext_compLeftL_proj fun i ↦ (h i).1, funext fun i ↦ (h i).2.1,
      funext fun i ↦ (h i).2.2⟩

/-! ### Surjectivity and injectivity -/

/-- *Existence with prescribed centre value and first jet on $`\mathbb{C}^{\iota}`.* Let
$`k i \ge 3` for every $`i` and $`0 < \alpha < 1`. For every {lean}`α`-Hölder forcing $`f` on the
open unit disc with values in $`\iota \to \mathbb{C}` and all $`a b : \iota \to \mathbb{C}`, some
element $`u` of $`C^{1,\alpha}(D, \iota \to \mathbb{C})` with boundary values in
$`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}` has $`\partial u/\partial(\operatorname{conj}(z)) = f`,
$`u(0) = a` and $`\partial_s u(0) = b`. -/
theorem exists_mem_rotatingLinePiSubspace_augmentedConjWirtingerDerivL_eq (hk : ∀ i, 3 ≤ k i)
    (hα0 : 0 < α) (hα1 : α < 1)
    (y : HolderSpace α (unitBallOpens ℂ) (ι → ℂ) × (ι → ℂ) × (ι → ℂ)) :
    ∃ u ∈ rotatingLinePiSubspace k α, augmentedConjWirtingerDerivL α (ι → ℂ) u = y := by
  -- Solve the rank-one problem in each coordinate.
  choose v hv hLv using fun i : ι ↦
    exists_mem_rotatingLineSubspace_augmentedConjWirtingerDerivL_eq (hk i) hα0 hα1
      (HolderSpace.compLeftL
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).restrictScalars ℝ) y.1,
        y.2.1 i, y.2.2 i)
  obtain ⟨u, hu, hcoord⟩ := exists_mem_rotatingLinePiSubspace_compLeftL_eq v hv
  exact ⟨u, hu, augmentedConjWirtingerDerivL_pi_eq_iff.2 fun i ↦ by rw [hcoord i, hLv i]⟩

/-- *Uniqueness for the boundary condition $`e^{3i\theta/2} \mathbb{R}^{\iota}`.* On the elements of
$`C^{1,\alpha}(D, \iota \to \mathbb{C})` with boundary values in
$`e^{3i\theta/2} \mathbb{R}^{\iota}`, the augmented operator
$`u \mapsto (\partial u/\partial(\operatorname{conj}(z)), u(0), \partial_s u(0))` is injective. -/
theorem injOn_augmentedConjWirtingerDerivL_pi :
    InjOn (augmentedConjWirtingerDerivL α (ι → ℂ)) (rotatingLinePiSubspace (fun _ : ι ↦ 3) α) := by
  intro u hu v hv huv
  have h (i : ι) := injOn_augmentedConjWirtingerDerivL
    (mem_rotatingLinePiSubspace_iff_forall_compLeftL_mem.1 hu i)
    (mem_rotatingLinePiSubspace_iff_forall_compLeftL_mem.1 hv i)
    ((augmentedConjWirtingerDerivL_pi_eq_iff.1 huv i).trans
      (augmentedConjWirtingerDerivL_pi_eq_iff.1 rfl i).symm)
  exact ext_compLeftL_proj h

/-! ### The Banach isomorphism -/

/-- *The normalized real-boundary disc solver on $`\mathbb{C}^{\iota}`.* For $`0 < \alpha < 1`, the
augmented Cauchy–Riemann operator
$`u \mapsto (\partial u/\partial(\operatorname{conj}(z)), u(0), \partial_s u(0))` is a Banach
isomorphism from the elements of $`C^{1,\alpha}(D, \iota \to \mathbb{C})` with boundary values in
$`e^{3i\theta/2} \mathbb{R}^{\iota}` onto
$`C^{0,\alpha}(D, \iota \to \mathbb{C}) \times (\iota \to \mathbb{C}) \times (\iota \to \mathbb{C})`.
-/
def rotatingLinePiAugmentedEquiv (hα0 : 0 < α) (hα1 : α < 1) :
    rotatingLinePiSubspace (fun _ : ι ↦ 3) α ≃L[ℝ]
      HolderSpace α (unitBallOpens ℂ) (ι → ℂ) × (ι → ℂ) × (ι → ℂ) :=
  ContinuousLinearEquiv.ofBijective
    (augmentedConjWirtingerDerivL α (ι → ℂ) ∘L (rotatingLinePiSubspace (fun _ : ι ↦ 3) α).subtypeL)
    (LinearMap.ker_eq_bot.2 fun u v huv ↦ Subtype.ext
      (injOn_augmentedConjWirtingerDerivL_pi u.property v.property huv))
    (LinearMap.range_eq_top.2 fun y ↦ by
      obtain ⟨u, hu, rfl⟩ :=
        exists_mem_rotatingLinePiSubspace_augmentedConjWirtingerDerivL_eq (fun _ ↦ le_rfl) hα0
          hα1 y
      exact ⟨⟨u, hu⟩, rfl⟩)

/-- The isomorphism {name}`TauCeti.rotatingLinePiAugmentedEquiv` is the augmented operator. -/
@[simp]
theorem rotatingLinePiAugmentedEquiv_apply (hα0 : 0 < α) (hα1 : α < 1)
    (u : rotatingLinePiSubspace (fun _ : ι ↦ 3) α) :
    rotatingLinePiAugmentedEquiv hα0 hα1 u = augmentedConjWirtingerDerivL α (ι → ℂ) u :=
  (rfl)

/-- *The kernel of the normalized disc problem on $`\mathbb{C}^{\iota}`.* For $`0 < \alpha < 1` and
$`a b : \iota \to \mathbb{C}`, the solution $`u \in C^{1,\alpha}(D, \iota \to \mathbb{C})` with
boundary values in $`e^{3i\theta/2} \mathbb{R}^{\iota}`, zero forcing, centre value {lean}`a` and
first jet {lean}`b` is, in every coordinate {lean}`i`, the cubic
$`a(i) + b(i, z) + \operatorname{conj}(b(i), z^2) + \operatorname{conj}(a(i), z^3)` on the open
disc. -/
@[simp]
theorem extend_rotatingLinePiAugmentedEquiv_symm_zero (hα0 : 0 < α) (hα1 : α < 1)
    (a b : ι → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (i : ι) :
    ((rotatingLinePiAugmentedEquiv hα0 hα1).symm (0, a, b) :
        CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)).extend z i =
      a i + b i * z + conj (b i) * z ^ 2 + conj (a i) * z ^ 3 := by
  set u := (rotatingLinePiAugmentedEquiv hα0 hα1).symm (0, a, b)
  set L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i
  -- The `i`-th coordinate of `u` solves the rank-one problem with data `(0, a i, b i)`.
  have hmem := mem_rotatingLinePiSubspace_iff_forall_compLeftL_mem.1 u.property i
  have hu : augmentedConjWirtingerDerivL α (ι → ℂ) u = (0, a, b) := by
    rw [← rotatingLinePiAugmentedEquiv_apply hα0 hα1, ContinuousLinearEquiv.apply_symm_apply]
  rw [augmentedConjWirtingerDerivL_apply, Prod.mk.injEq, Prod.mk.injEq] at hu
  have hi : rotatingLineAugmentedEquiv hα0 hα1 ⟨_, hmem⟩ = (0, a i, b i) := by
    rw [rotatingLineAugmentedEquiv_apply, augmentedConjWirtingerDerivL_compLeftL L, hu.1, hu.2.1,
      hu.2.2]
    simp [L]
  have h := extend_rotatingLineAugmentedEquiv_symm_zero hα0 hα1 (a i) (b i) hz
  rw [← hi, ContinuousLinearEquiv.symm_apply_apply,
    (extend_compLeftL_eventuallyEq _ _ (mem_unitBallOpens_iff_mem_ball.2 hz)).eq_of_nhds] at h
  exact h

/-- *The Schauder estimate for the normalized disc problem on $`\mathbb{C}^{\iota}`.* For
$`0 < \alpha < 1` there is a constant $`C` such that every element $`u` of
$`C^{1,\alpha}(D, \iota \to \mathbb{C})` with boundary values in
$`e^{3i\theta/2} \mathbb{R}^{\iota}` satisfies
$`\|u\| \le C \|(\partial u/\partial(\operatorname{conj}(z)), u(0), \partial_s u(0))\|`. -/
theorem exists_norm_le_mul_norm_augmentedConjWirtingerDerivL_pi (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C, ∀ u ∈ rotatingLinePiSubspace (fun _ : ι ↦ 3) α,
      ‖u‖ ≤ C * ‖augmentedConjWirtingerDerivL α (ι → ℂ) u‖ := by
  set e := rotatingLinePiAugmentedEquiv (ι := ι) hα0 hα1
  refine ⟨‖e.symm.toContinuousLinearMap‖, fun u hu ↦ ?_⟩
  have h := e.symm.toContinuousLinearMap.le_opNorm (e ⟨u, hu⟩)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, rotatingLinePiAugmentedEquiv_apply] at h
  -- The norm on the subspace is the norm of `C^{1,α}(D, ι → ℂ)`.
  exact h

end TauCeti
