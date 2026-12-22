/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Vector
public import TauCeti.Algebra.Lie.Sl2.Spectrum
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Reflection
import TauCeti.LinearAlgebra.BilinearForm.Coroot
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathfrak{sl}_2` triple of a restricted root and integrality

Let $`\theta` be a Cartan involution of a Lie algebra $`\mathfrak{g}_0` over an ordered field $`K`,
$`\mathfrak{a}` a maximal abelian subspace of its $`-1`-eigenspace $`\mathfrak{p}`, and $`\lambda` a
restricted root of $`(\mathfrak{g}_0, \mathfrak{a})`. With $`H_{\lambda} \in \mathfrak{a}` the
vector representing $`\lambda` under the Killing form $`B` on $`\mathfrak{a}`
({name}`LieEquiv.IsCartanInvolution.killingEquivDual`), the _restricted coroot_ is
$`H'_{\lambda} = 2 H_{\lambda} / \lambda(H_{\lambda}) = 2 H_{\lambda} / B(H_{\lambda}, H_{\lambda})`,
so that $`\lambda(H'_{\lambda}) = 2`.

For nonzero $`E \in \mathfrak{g}_{\lambda}`, $`B(E, \theta E) < 0`,
$`[E, \theta E] = B(E, \theta E) H_{\lambda}`, and $`\theta E \in \mathfrak{g}_{-\lambda}`, so
$`(H'_{\lambda}, E, c\, \theta E)` with $`c = 2 / (B(E, \theta E) \lambda(H_{\lambda}))` is an
$`\mathfrak{sl}_2` triple ({forward}`LieEquiv.IsCartanInvolution.isSl2Triple_restrictedCoroot`).
Over $`\mathbb{R}`, rescaling $`E` to $`E' = \sqrt{-c} E` gives the triple
$`(H'_{\lambda}, E', -\theta E')` used to realize the reflection $`s_{\lambda}` inside $`K_{\theta}`
(Knapp, Ch. VI, Prop. 6.52; {forward}`LieEquiv.IsCartanInvolution.exists_isSl2Triple_neg_apply`).

The adjoint action of this triple on the finite-dimensional $`\mathfrak{g}_0` has integer
$`H'_{\lambda}`-eigenvalues, so $`\nu(H'_{\lambda}) \in \mathbb{Z}` whenever
$`\mathfrak{g}_{\nu} \ne 0`
({forward}`LieEquiv.IsCartanInvolution.exists_int_apply_restrictedCoroot`): the restricted roots are
crystallographic for the pairing with the coroots. Applying this to $`\lambda` and $`c\lambda` in
both directions, the multiples of a restricted root that are restricted roots are among
$`\pm\lambda/2`, $`\pm\lambda`, $`\pm 2\lambda`
({forward}`LieEquiv.IsCartanInvolution.mem_of_smul_mem_restrictedRoots`).

## Main definitions

* {forward}`LieEquiv.IsCartanInvolution.restrictedCoroot`: the coroot
  $`H'_{\lambda} = 2 H_{\lambda} / \lambda(H_{\lambda})` in $`\mathfrak{a}`.

## Main results

* {forward}`LieEquiv.IsCartanInvolution.apply_restrictedCoroot`: $`\lambda(H'_{\lambda}) = 2` for
  $`\lambda \ne 0`.
* {forward}`LieEquiv.IsCartanInvolution.restrictedCoroot_injective`: distinct functionals have
  distinct coroots.
* {forward}`LieEquiv.IsCartanInvolution.isSl2Triple_restrictedCoroot`:
  $`(H'_{\lambda}, E, c\, \theta E)` is an $`\mathfrak{sl}_2` triple for nonzero
  $`E \in \mathfrak{g}_{\lambda}`.
* {forward}`LieEquiv.IsCartanInvolution.exists_isSl2Triple_restrictedCoroot`: some
  $`F \in \mathfrak{g}_{-\lambda}` completes $`(H'_{\lambda}, E)` to an $`\mathfrak{sl}_2` triple.
* {forward}`LieEquiv.IsCartanInvolution.exists_isSl2Triple_neg_apply`: over $`\mathbb{R}`, a
  positive multiple $`E'` of $`E` gives the $`\mathfrak{sl}_2` triple
  $`(H'_{\lambda}, E', -\theta E')`.
* {forward}`LieEquiv.IsCartanInvolution.exists_int_apply_restrictedCoroot`:
  $`\nu(H'_{\lambda}) \in \mathbb{Z}` for every $`\nu` with $`\mathfrak{g}_{\nu} \ne 0`.
* {forward}`LieEquiv.IsCartanInvolution.mem_of_smul_mem_restrictedRoots`: if $`\lambda` and
  $`c\lambda` are restricted roots, then $`c \in \{\pm 1/2, \pm 1, \pm 2\}`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4, Proposition 6.52.
-/

public section

open LieAlgebra LieModule Module

namespace LieEquiv.IsCartanInvolution

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 : Submodule K L}

/-! ### The restricted coroot -/

section Coroot

variable (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)

/-- The *restricted coroot* $`H'_{\lambda} = 2 H_{\lambda} / \lambda(H_{\lambda})` of a functional
$`\lambda` on {lean}`𝔞`, where $`H_{\lambda} \in \mathfrak{a}` represents $`\lambda` under the
Killing form ({name}`LieEquiv.IsCartanInvolution.killingEquivDual`). Since
$`\lambda(H_{\lambda}) = B(H_{\lambda}, H_{\lambda})`, this is
$`2 H_{\lambda} / B(H_{\lambda}, H_{\lambda})`: the coroot {name}`LinearMap.BilinForm.coroot` of
$`\lambda` for the Killing form, which is positive definite on {lean}`𝔞`. -/
noncomputable def restrictedCoroot (μ : Dual K 𝔞) : 𝔞 :=
  have := hθ.finiteDimensional
  (killingForm K L).coroot (hθ.posDef_killingForm_restrict h𝔞).anisotropic μ

theorem restrictedCoroot_def (μ : Dual K 𝔞) :
    hθ.restrictedCoroot h𝔞 μ =
      (2 / μ ((hθ.killingEquivDual h𝔞).symm μ)) • (hθ.killingEquivDual h𝔞).symm μ := by
  have := hθ.finiteDimensional
  rw [restrictedCoroot, LinearMap.BilinForm.coroot_eq_of_forall_apply_eq _
    (hθ.killingForm_killingEquivDual_symm h𝔞 μ), killingForm_killingEquivDual_symm]

/-- *$`\lambda(H'_{\lambda}) = 2`* for $`\lambda \ne 0`. -/
@[simp]
theorem apply_restrictedCoroot {μ : Dual K 𝔞} (hμ : μ ≠ 0) :
    μ (hθ.restrictedCoroot h𝔞 μ) = 2 :=
  have := hθ.finiteDimensional
  LinearMap.BilinForm.apply_coroot hμ

/-- The reflection $`s_{\lambda}(\nu) = \nu - \nu(H'_{\lambda}) \lambda` is an involution of
$`\mathfrak{a}^*`: $`s_{\lambda}(s_{\lambda}(\nu)) = \nu`. This is Mathlib's
{name}`Module.involutive_reflection` for the reflection in $`\lambda` along evaluation at
$`H'_{\lambda}`. -/
theorem sub_smul_sub_smul_restrictedCoroot {μ : Dual K 𝔞} (hμ : μ ≠ 0) (ν : Dual K 𝔞) :
    (ν - ν (hθ.restrictedCoroot h𝔞 μ) • μ) -
        (ν - ν (hθ.restrictedCoroot h𝔞 μ) • μ) (hθ.restrictedCoroot h𝔞 μ) • μ = ν := by
  have h2 : Dual.eval K 𝔞 (hθ.restrictedCoroot h𝔞 μ) μ = 2 := by
    simpa only [Dual.eval_apply] using hθ.apply_restrictedCoroot h𝔞 hμ
  simpa only [reflection_apply, Dual.eval_apply] using involutive_reflection h2 ν

/-- The restricted coroot of a nonzero functional is nonzero. -/
theorem restrictedCoroot_ne_zero {μ : Dual K 𝔞} (hμ : μ ≠ 0) :
    hθ.restrictedCoroot h𝔞 μ ≠ 0 :=
  have := hθ.finiteDimensional
  LinearMap.BilinForm.coroot_ne_zero hμ

/-- The restricted coroot of $`c\lambda` is $`c^{-1} H'_{\lambda}`. -/
@[simp]
theorem restrictedCoroot_smul (μ : Dual K 𝔞) (c : K) :
    hθ.restrictedCoroot h𝔞 (c • μ) = c⁻¹ • hθ.restrictedCoroot h𝔞 μ :=
  have := hθ.finiteDimensional
  LinearMap.BilinForm.coroot_smul c μ

/-- The restricted coroot of $`-\lambda` is $`-H'_{\lambda}`. -/
@[simp]
theorem restrictedCoroot_neg (μ : Dual K 𝔞) :
    hθ.restrictedCoroot h𝔞 (-μ) = -hθ.restrictedCoroot h𝔞 μ :=
  have := hθ.finiteDimensional
  LinearMap.BilinForm.coroot_neg μ

/-- A functional is recovered from its coroot:
$`\lambda = (2 / B(H'_{\lambda}, H'_{\lambda})) B(H'_{\lambda}, \cdot)`. -/
theorem eq_smul_killingEquivDual_restrictedCoroot (μ : Dual K 𝔞) :
    μ = (2 / killingForm K L (hθ.restrictedCoroot h𝔞 μ) (hθ.restrictedCoroot h𝔞 μ)) •
      hθ.killingEquivDual h𝔞 (hθ.restrictedCoroot h𝔞 μ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [restrictedCoroot_def]
  have := hθ.finiteDimensional
  ext H
  rw [LinearMap.smul_apply, killingEquivDual_apply_apply, smul_eq_mul]
  exact LinearMap.BilinForm.apply_eq_div_mul_coroot hμ H

/-- *Distinct functionals have distinct coroots.* -/
theorem restrictedCoroot_injective : Function.Injective (hθ.restrictedCoroot h𝔞) :=
  fun μ ν h ↦ by
    rw [hθ.eq_smul_killingEquivDual_restrictedCoroot h𝔞 μ,
      hθ.eq_smul_killingEquivDual_restrictedCoroot h𝔞 ν, h]

/-- On the restricted root space $`\mathfrak{g}_{\nu}`, the coroot $`H'_{\lambda}` acts by
$`\nu(H'_{\lambda})`. -/
theorem restrictedCoroot_lie_eq_smul_of_mem_restrictedRootSpace {ν : Dual K 𝔞} (μ : Dual K 𝔞)
    {x : L} (hx : x ∈ 𝔞.restrictedRootSpace ν) :
    ⁅(hθ.restrictedCoroot h𝔞 μ : L), x⁆ =
      ν (hθ.restrictedCoroot h𝔞 μ) • x :=
  Submodule.mem_restrictedRootSpace.mp hx _

end Coroot

/-! ### The $`\mathfrak{sl}_2` triple of a restricted root -/

section Sl2

variable (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)

/-- *The $`\mathfrak{sl}_2` triple of a restricted root.* For a nonzero {lean}`E` in the root space
$`\mathfrak{g}_{\lambda}` of a nonzero $`\lambda`, $`(H'_{\lambda}, E, c\, \theta E)` with
$`c = 2 / (B(E, \theta E) \lambda(H_{\lambda}))` is an $`\mathfrak{sl}_2` triple (Knapp, Prop.
6.52). -/
theorem isSl2Triple_restrictedCoroot {μ : Dual K 𝔞} (hμ : μ ≠ 0) {E : L}
    (hE : E ∈ 𝔞.restrictedRootSpace μ) (hE0 : E ≠ 0) :
    IsSl2Triple (hθ.restrictedCoroot h𝔞.le_cartanP μ : L) E
      ((2 / (killingForm K L E (θ E) *
        μ ((hθ.killingEquivDual h𝔞.le_cartanP).symm μ))) • θ E) := by
  have hB := (hθ.killingForm_apply_apply_neg hE0).ne
  have hpos := (hθ.apply_killingEquivDual_symm_pos h𝔞.le_cartanP hμ).ne'
  have hθE := apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hE
  have h2 := hθ.apply_restrictedCoroot h𝔞.le_cartanP hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hθ.restrictedCoroot_ne_zero h𝔞.le_cartanP hμ
  · rw [lie_smul, hθ.lie_apply_eq_smul_killingEquivDual_symm h𝔞 hE, smul_smul,
      restrictedCoroot_def, Submodule.coe_smul]
    congr 1
    field_simp
  · rw [hθ.restrictedCoroot_lie_eq_smul_of_mem_restrictedRootSpace h𝔞.le_cartanP μ hE, h2,
      two_smul, two_nsmul]
  · rw [lie_smul,
      hθ.restrictedCoroot_lie_eq_smul_of_mem_restrictedRootSpace h𝔞.le_cartanP μ hθE]
    simp only [LinearMap.neg_apply, h2, two_nsmul]
    module

/-- For a nonzero {lean}`E` in the root space $`\mathfrak{g}_{\lambda}` of a nonzero $`\lambda`,
some $`F \in \mathfrak{g}_{-\lambda}` completes $`(H'_{\lambda}, E)` to an $`\mathfrak{sl}_2`
triple. -/
theorem exists_isSl2Triple_restrictedCoroot {μ : Dual K 𝔞} (hμ : μ ≠ 0) {E : L}
    (hE : E ∈ 𝔞.restrictedRootSpace μ) (hE0 : E ≠ 0) :
    ∃ F ∈ 𝔞.restrictedRootSpace (-μ),
      IsSl2Triple (hθ.restrictedCoroot h𝔞.le_cartanP μ : L) E F :=
  ⟨_, Submodule.smul_mem _ _ (apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hE),
    hθ.isSl2Triple_restrictedCoroot h𝔞 hμ hE hE0⟩

/-- *The symmetric $`\mathfrak{sl}_2` triple of a restricted root*, over $`\mathbb{R}`: for a
nonzero $`E \in \mathfrak{g}_{\lambda}`, $`\lambda \ne 0`, some positive multiple $`E'` of {lean}`E`
gives the $`\mathfrak{sl}_2` triple $`(H'_{\lambda}, E', -\theta E')` (Knapp, Prop. 6.52). -/
theorem exists_isSl2Triple_neg_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L} (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) {μ : Dual ℝ 𝔞} (hμ : μ ≠ 0) {E : L}
    (hE : E ∈ 𝔞.restrictedRootSpace μ) (hE0 : E ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      IsSl2Triple (hθ.restrictedCoroot h𝔞.le_cartanP μ : L) (c • E) (-θ (c • E)) := by
  set a := killingForm ℝ L E (θ E) * μ ((hθ.killingEquivDual h𝔞.le_cartanP).symm μ)
  have ha : a < 0 := mul_neg_of_neg_of_pos (hθ.killingForm_apply_apply_neg hE0)
    (hθ.apply_killingEquivDual_symm_pos h𝔞.le_cartanP hμ)
  have hpos : 0 < -2 / a := div_pos_of_neg_of_neg (by norm_num) ha
  set c := Real.sqrt (-2 / a)
  have hc : 0 < c := Real.sqrt_pos.mpr hpos
  have hsq : c * c = -2 / a := Real.mul_self_sqrt hpos.le
  have t := hθ.isSl2Triple_restrictedCoroot h𝔞 hμ (Submodule.smul_mem _ c hE)
    (smul_ne_zero hc.ne' hE0)
  have hcoef : 2 / (killingForm ℝ L (c • E) (θ (c • E)) *
      μ ((hθ.killingEquivDual h𝔞.le_cartanP).symm μ)) = -1 := by
    have : killingForm ℝ L (c • E) (θ (c • E)) *
        μ ((hθ.killingEquivDual h𝔞.le_cartanP).symm μ) = c * c * a := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, a]
      ring
    rw [this, hsq, div_mul_cancel₀ _ ha.ne]
    norm_num
  rw [hcoef, neg_one_smul] at t
  exact ⟨c, hc, t⟩

/-! ### Integrality -/

/-- *Integrality of restricted roots.* If $`\lambda` is a restricted root and
$`\mathfrak{g}_{\nu} \ne 0`, then $`\nu(H'_{\lambda})` is an integer: the
$`H'_{\lambda}`-eigenvalues of the adjoint action of the $`\mathfrak{sl}_2` triple of $`\lambda` on
the finite-dimensional $`\mathfrak{g}_0` are integers. -/
theorem exists_int_apply_restrictedCoroot {μ ν : Dual K 𝔞} (hμ : μ ∈ 𝔞.restrictedRoots)
    (hν : 𝔞.restrictedRootSpace ν ≠ ⊥) :
    ∃ z : ℤ, ν (hθ.restrictedCoroot h𝔞.le_cartanP μ) = z := by
  have := hθ.finiteDimensional
  obtain ⟨hμ0, hμsp⟩ := Submodule.mem_restrictedRoots.mp hμ
  obtain ⟨E, hE, hE0⟩ := (Submodule.ne_bot_iff _).mp hμsp
  obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).mp hν
  exact TauCeti.exists_int_of_lie_h_eq_smul (M := L)
    (hθ.isSl2Triple_restrictedCoroot h𝔞 hμ0 hE hE0)
    (hθ.restrictedCoroot_lie_eq_smul_of_mem_restrictedRootSpace h𝔞.le_cartanP μ hX) hX0

include hθ h𝔞 in
/-- *The multiples of a restricted root.* If $`\lambda` and $`c\lambda` are restricted roots, then
$`c \in \{\pm 1/2, \pm 1, \pm 2\}`: both $`(c\lambda)(H'_{\lambda}) = 2c` and
$`\lambda(H'_{c\lambda}) = 2/c` are integers. -/
theorem mem_of_smul_mem_restrictedRoots {μ : Dual K 𝔞} (hμ : μ ∈ 𝔞.restrictedRoots) {c : K}
    (hc : c • μ ∈ 𝔞.restrictedRoots) :
    c ∈ ({1 / 2, -(1 / 2), 1, -1, 2, -2} : Set K) := by
  have hμ0 := (Submodule.mem_restrictedRoots.mp hμ).1
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (Submodule.mem_restrictedRoots.mp hc).1 (zero_smul K μ)
  have hsp := (Submodule.mem_restrictedRoots.mp hμ).2
  have hcsp := (Submodule.mem_restrictedRoots.mp hc).2
  obtain ⟨a, ha⟩ := hθ.exists_int_apply_restrictedCoroot h𝔞 hμ hcsp
  obtain ⟨b, hb⟩ := hθ.exists_int_apply_restrictedCoroot h𝔞 hc hsp
  rw [LinearMap.smul_apply, hθ.apply_restrictedCoroot h𝔞.le_cartanP hμ0, smul_eq_mul] at ha
  rw [hθ.restrictedCoroot_smul h𝔞.le_cartanP μ c, map_smul,
    hθ.apply_restrictedCoroot h𝔞.le_cartanP hμ0, smul_eq_mul] at hb
  have hab : (a : K) * b = 4 := by
    rw [← ha, ← hb]
    field_simp
    norm_num
  have hab' : a * b = 4 := by exact_mod_cast hab
  have hdvd : a.natAbs ∣ 4 := by
    have := Int.natAbs_dvd_natAbs.mpr ⟨b, hab'.symm⟩
    simpa using this
  have hle : a.natAbs ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hcA : c = (a : K) / 2 := by rw [ha.symm]; ring
  have hcases : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 ∨ a = 4 ∨ a = -4 := by
    interval_cases h : a.natAbs <;> omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [hcA]

end Sl2

end LieEquiv.IsCartanInvolution
