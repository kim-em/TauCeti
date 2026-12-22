/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Gauge
import scripts.DocRoles

set_option doc.verso true

/-!
# Obstructions to removing the higher operations of a minimal $`A_\infty` algebra

Let $`m_{\mathcal{A}}` and $`m_{\mathcal{H}}` be the suspended Taylor maps of two $`A_\infty`
structures $`\mathcal{A}` and $`\mathcal{H}` on the same graded module. Their difference
$`D = m_{\mathcal{A}} - m_{\mathcal{H}}` satisfies the Maurer--Cartan equation

$`[m_{\mathcal{H}}, D] + D\{D\} = 0`

of the Hochschild complex of $`\mathcal{H}`, because both structures satisfy the brace equation
({forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_taylor_sub_taylor`). No division is
involved, so this holds over every commutative ring. Consequently, if $`\mathcal{A}` and
$`\mathcal{H}` agree on the words of length at most $`e`, the Hochschild differential
$`[m_{\mathcal{H}}, D]` vanishes on the words of length at most $`2 e`.

This is the cocycle half of Kadeishvili's obstruction theory. Let $`\mathcal{H}` be a graded
algebra, presented as a minimal $`A_\infty` algebra without operations above arity two, and let
$`\mathcal{A}` be a minimal $`A_\infty` structure with the same grading whose Taylor map agrees with
that of $`\mathcal{H}` on the words of length at most $`n`, for some $`n \ge 2`; equivalently
$`\mathcal{A}` has the binary operation of $`\mathcal{H}` and $`m_3 = \cdots = m_n = 0`. The
*obstruction* $`\operatorname{obstruction}(\mathcal{A}, \mathcal{H}, n + 1)`, the component of $`D`
on the words of length $`n + 1`, is then a Hochschild cocycle of $`\mathcal{H}` of degree one
({forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_obstruction`). In unsuspended terms it is
the operation $`m_{n+1}` of $`\mathcal{A}`, of internal degree $`1 - n`; the classical obstruction
class in $`HH^{n+1, 1-n}(H, H)` is its cohomology class. This file works with the cocycle itself.

The other half is the killing step. If the obstruction is a coboundary,
$`[m_{\mathcal{H}}, \varphi] = -D` on the words of length at most $`n + 1` for a degree-zero cochain
$`\varphi` vanishing on the words of length less than $`n`, then the gauge transformation of
$`\mathcal{A}` by $`\varphi` agrees with $`\mathcal{H}` on the words of length at most $`n + 1`
({forward}`TauCeti.AInfinityAlgebra.IsMinimal.taylor_gauge_apply_eq_of_hochschildDifferential`): the
gauge transformation adds $`[m_{\mathcal{A}}, \varphi]` to the Taylor map, and
$`[m_{\mathcal{A}}, \varphi]` agrees with $`[m_{\mathcal{H}}, \varphi]` there
({forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_eq_add_gerstenhaberBracket`).

## Main definitions

* {forward}`TauCeti.AInfinityAlgebra.obstruction`: the component on the words of a fixed length of
  the difference of the Taylor maps of two $`A_\infty` structures.

## Main results

* {forward}`TauCeti.AInfinityAlgebra.taylor_apply_eq_of_forall_m_eq`: two $`A_\infty` structures
  with the same grading and the same operations of arity at most $`n` have the same Taylor map on
  the words of length at most $`n`.
* {forward}`TauCeti.AInfinityAlgebra.obstruction_eq_zero_of_m_eq`: the obstruction in arity $`n`
  vanishes when the operations of arity $`n` agree.
* {forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_taylor_sub_taylor`: the Maurer--Cartan
  equation $`[m_{\mathcal{H}}, D] = -D\{D\}` for the difference of two $`A_\infty` structures.
* {forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_eq_add_gerstenhaberBracket`: the
  Hochschild differentials of two $`A_\infty` structures differ by the bracket with $`D`.
* {forward}`TauCeti.AInfinityAlgebra.IsMinimal.taylor_comp_lengthProj_two`: a graded algebra has its
  Taylor map concentrated on the words of length two.
* {forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_comp_lengthProj`: the Hochschild
  differential of a graded algebra raises the arity of a cochain concentrated in one arity by one.
* {forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_obstruction`: the first obstruction to
  the formality of a minimal $`A_\infty` structure on a graded algebra is a Hochschild cocycle.
* {forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_comp_lengthProj_eq`: the Hochschild
  differential of a graded algebra takes the component of length $`n + 1` of a cochain to the
  component of length $`n + 2` of its differential.
* {forward}`TauCeti.AInfinityAlgebra.hochschildDifferential_comp_lengthProj_eq_obstruction`: if
  $`m_{\mathcal{A}} - m_{\mathcal{H}}` is the degree-zero Hochschild differential of $`\chi` on the
  words of length $`n + 2`, the obstruction in arity $`n + 2` is the differential of the component
  of $`\chi` of length $`n + 1`.
* {forward}`TauCeti.AInfinityAlgebra.IsMinimal.taylor_gauge_apply_eq_of_hochschildDifferential`: a
  gauge transformation by a cochain bounding the obstruction removes it.

## References

* T. Kadeishvili, *The structure of the $`A(\infty)`-algebra, and the Hochschild and Harrison
  cohomologies*, Trudy Tbiliss. Mat. Inst. 91 (1988), 19--27, for the obstruction method.
* E. Getzler and J. D. S. Jones, _A-infinity algebras and the cyclic bar complex_, Sections 1--2,
  for braces and the Hochschild differential.
* B. Keller, _Introduction to A-infinity algebras and modules_, Sections 3.3 and 3.4.
-/

public section

universe uR uA

namespace TauCeti

namespace AInfinityAlgebra

open ReducedTensorWords

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  {𝒜 ℋ : AInfinityAlgebra R A}

/-! ### The difference of two $`A_\infty` structures -/

/-- Two $`A_\infty` structures with the same grading whose operations of positive arity at most
{lean}`n` agree have Taylor maps agreeing on the words of length at most {lean}`n`. -/
theorem taylor_apply_eq_of_forall_m_eq (hG : 𝒜.grading = ℋ.grading) {n : ℕ}
    (hm : ∀ k, 0 < k → k ≤ n → 𝒜.m k = ℋ.m k) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A n) :
    𝒜.taylor z = ℋ.taylor z := by
  have h : filtration R A n ≤ LinearMap.eqLocus 𝒜.taylor ℋ.taylor := by
    rw [filtration_le_iff]
    rintro k hk _ ⟨x, rfl⟩
    rw [LinearMap.mem_eqLocus]
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
        rw [map_smul, map_smul, map_smul, taylor_of_tprod, taylor_of_tprod, hG, hm k k.property hk]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  exact h hz

/-- *The difference of two $`A_\infty` structures is a Maurer--Cartan element* of the Hochschild
complex: for $`A_\infty` structures {lean}`𝒜` and {lean}`ℋ` on the same graded module, the
difference $`D = m_{\mathcal{A}} - m_{\mathcal{H}}` of their suspended Taylor maps satisfies
$`[m_{\mathcal{H}}, D] = -D\{D\}`. -/
theorem hochschildDifferential_taylor_sub_taylor (hG : 𝒜.grading = ℋ.grading) :
    ℋ.hochschildDifferential 1 (𝒜.taylor - ℋ.taylor) =
      -brace (ℋ.grading.shift 1) (𝒜.taylor - ℋ.taylor) (𝒜.taylor - ℋ.taylor) 1 := by
  obtain ⟨D, hD⟩ : ∃ D, 𝒜.taylor = ℋ.taylor + D := ⟨_, (add_sub_cancel ℋ.taylor 𝒜.taylor).symm⟩
  have h := 𝒜.brace_taylor_taylor
  rw [hG, hD, brace_add_left, brace_add_right, brace_add_right, ℋ.brace_taylor_taylor,
    zero_add] at h
  rw [hD, add_sub_cancel_left, hochschildDifferential_eq_brace_sub, negOnePowCast_one,
    neg_one_smul, sub_neg_eq_add]
  exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).trans h)

/-- If two $`A_\infty` structures agree on the words of length at most {lean}`e`, the Hochschild
differential of the difference of their Taylor maps vanishes on the words of length at most $`2 e`.
-/
theorem hochschildDifferential_taylor_sub_taylor_apply_eq_zero (hG : 𝒜.grading = ℋ.grading)
    {e : ℕ} (h : ∀ z ∈ filtration R A e, 𝒜.taylor z = ℋ.taylor z) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (2 * e)) :
    ℋ.hochschildDifferential 1 (𝒜.taylor - ℋ.taylor) z = 0 := by
  have hD : ∀ w ∈ filtration R A e, (𝒜.taylor - ℋ.taylor) w = 0 := fun w hw ↦ by
    rw [LinearMap.sub_apply, h w hw, sub_self]
  rw [hochschildDifferential_taylor_sub_taylor hG, LinearMap.neg_apply,
    brace_apply_eq_zero_of_mem_filtration _ _ hD hD (by rwa [← two_mul]), neg_zero]

/-- The Hochschild differentials of two $`A_\infty` structures on the same graded module differ by
the Gerstenhaber bracket with the difference of their Taylor maps:
$`[m_{\mathcal{A}}, F] = [m_{\mathcal{H}}, F] + [m_{\mathcal{A}} - m_{\mathcal{H}}, F]`. -/
theorem hochschildDifferential_eq_add_gerstenhaberBracket (hG : 𝒜.grading = ℋ.grading) (q : ℤ)
    (F : ReducedTensorWords R A →ₗ[R] A) :
    𝒜.hochschildDifferential q F = ℋ.hochschildDifferential q F +
      gerstenhaberBracket (ℋ.grading.shift 1) 1 q (𝒜.taylor - ℋ.taylor) F := by
  rw [hochschildDifferential_def, hochschildDifferential_def, hG, ← gerstenhaberBracket_add_left,
    add_sub_cancel]

/-! ### The obstruction cochain -/

variable (𝒜 ℋ) in
/-- The *obstruction cochain* of {lean}`𝒜` relative to {lean}`ℋ` in arity {lean}`n`: the component
on the words of length {lean}`n` of the difference $`m_{\mathcal{A}} - m_{\mathcal{H}}` of the
suspended Taylor maps. -/
noncomputable def obstruction (n : {n : ℕ // 0 < n}) : ReducedTensorWords R A →ₗ[R] A :=
  (𝒜.taylor - ℋ.taylor) ∘ₗ lengthProj R A n

variable (𝒜 ℋ) in
/-- Unfold the obstruction cochain as the difference of the Taylor maps after the projection onto
the words of length {lean}`n`. -/
theorem obstruction_def (n : {n : ℕ // 0 < n}) :
    𝒜.obstruction ℋ n = (𝒜.taylor - ℋ.taylor) ∘ₗ lengthProj R A n :=
  (rfl)

variable (𝒜 ℋ) in
/-- The obstruction cochain in arity {lean}`n` is concentrated on the words of length {lean}`n`. -/
@[simp]
theorem obstruction_comp_lengthProj (n : {n : ℕ // 0 < n}) :
    𝒜.obstruction ℋ n ∘ₗ lengthProj R A n = 𝒜.obstruction ℋ n :=
  LinearMap.ext fun z ↦ by
    simp only [obstruction_def, LinearMap.comp_apply, lengthProj_lengthProj]

/-- The obstruction cochain has degree one, like the Taylor maps whose difference it is. -/
theorem isHomogeneous_obstruction (hG : 𝒜.grading = ℋ.grading) (n : {n : ℕ // 0 < n}) :
    LinearMap.IsHomogeneous (𝒜.obstruction ℋ n) (gradedPiece (ℋ.grading.shift 1))
      (ℋ.grading.shift 1).piece 1 := by
  have h𝒜 := 𝒜.taylor_isSuspension.isHomogeneous 𝒜.m_degree
  rw [hG] at h𝒜
  simpa only [obstruction_def, zero_add] using
    (h𝒜.sub (ℋ.taylor_isSuspension.isHomogeneous ℋ.m_degree)).comp
      (isHomogeneous_lengthProj (ℋ.grading.shift 1) n)

/-- If {lean}`𝒜` and {lean}`ℋ` agree on the words of length at most {lean}`n`, the obstruction in
arity $`n + 1` is the difference of their Taylor maps on the words of length at most $`n + 1`. -/
theorem obstruction_apply_of_mem_filtration {n : ℕ}
    (h : ∀ z ∈ filtration R A n, 𝒜.taylor z = ℋ.taylor z) {z : ReducedTensorWords R A}
    (hz : z ∈ filtration R A (n + 1)) :
    𝒜.obstruction ℋ ⟨n + 1, n.succ_pos⟩ z = 𝒜.taylor z - ℋ.taylor z := by
  rw [obstruction_def, LinearMap.comp_apply,
    apply_lengthProj_of_mem_filtration R A (fun w hw ↦ by
      rw [LinearMap.sub_apply, h w hw, sub_self]) hz, LinearMap.sub_apply]

/-- If two $`A_\infty` structures with the same grading have the same operation of arity {lean}`n`,
the obstruction in arity {lean}`n` vanishes. -/
theorem obstruction_eq_zero_of_m_eq (hG : 𝒜.grading = ℋ.grading)
    {n : {n : ℕ // 0 < n}} (hm : 𝒜.m n.val = ℋ.m n.val) :
    𝒜.obstruction ℋ n = 0 := by
  have h : 𝒜.taylor ∘ₗ of R A n = ℋ.taylor ∘ₗ of R A n := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    rw [taylor_of_tprod, taylor_of_tprod, hG, hm]
  refine LinearMap.ext fun z ↦ ?_
  rw [obstruction_def, LinearMap.comp_apply, LinearMap.sub_apply, lengthProj_apply,
    ← LinearMap.comp_apply 𝒜.taylor, h, LinearMap.comp_apply, sub_self, LinearMap.zero_apply]

/-! ### The obstruction is a Hochschild cocycle -/

/-- The Taylor map of a minimal $`A_\infty` algebra without operations above arity two, that is of a
graded algebra, is concentrated on the words of length two. -/
theorem IsMinimal.taylor_comp_lengthProj_two (hℋ : ℋ.IsMinimal) (hm : ∀ k, 3 ≤ k → ℋ.m k = 0) :
    ℋ.taylor ∘ₗ lengthProj R A ⟨2, two_pos⟩ = ℋ.taylor := by
  refine linearMap_ext R A fun ⟨k, hk⟩ x ↦ ?_
  rw [LinearMap.comp_apply]
  by_cases h2 : k = 2
  · subst h2
    rw [lengthProj_of_self]
  rw [lengthProj_of_of_ne R A fun h ↦ h2 (Subtype.mk.inj h), map_zero]
  by_cases h1 : k = 1
  · subst h1
    exact (hℋ.taylor_apply_eq_zero_of_mem_filtration_one _
      (of_mem_filtration R A (k := ⟨1, hk⟩) le_rfl _)).symm
  · exact (LinearMap.congr_fun (ℋ.taylor_comp_of_eq_zero_of_m_eq_zero ⟨k, hk⟩
      (hm k (by omega))) (PiTensorProduct.tprod R x)).symm

/-- *The Hochschild differential of a graded algebra raises arity by one.* If the Taylor map of
{lean}`ℋ` is concentrated on the words of length two, the Hochschild differential of {lean}`ℋ` sends
a cochain concentrated on the words of length $`n + 1` to one concentrated on the words of length
$`n + 2`. -/
theorem hochschildDifferential_comp_lengthProj
    (ht : ℋ.taylor ∘ₗ lengthProj R A ⟨2, two_pos⟩ = ℋ.taylor) (q : ℤ) {n : ℕ}
    {F : ReducedTensorWords R A →ₗ[R] A} (hF : F ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩ = F) :
    ℋ.hochschildDifferential q F ∘ₗ lengthProj R A ⟨n + 2, by omega⟩ =
      ℋ.hochschildDifferential q F := by
  have h₁ := lengthProj_comp_gradedCoderiv (ℋ.grading.shift 1) q hF
    (j := ⟨2, two_pos⟩) (m := ⟨n + 2, by omega⟩) (by dsimp only; omega)
  have h₂ := lengthProj_comp_gradedCoderiv (ℋ.grading.shift 1) 1 ht
    (j := ⟨n + 1, n.succ_pos⟩) (m := ⟨n + 2, by omega⟩) rfl
  simp only [hochschildDifferential_eq_brace_sub, brace_def, LinearMap.sub_comp,
    LinearMap.smul_comp, LinearMap.comp_assoc, ← h₁, ← h₂]
  simp only [← LinearMap.comp_assoc, ht, hF]

/-- For a graded algebra {lean}`ℋ`, the Hochschild differential of a cochain without component of
length $`n + 1` vanishes on the words of length $`n + 2`: the differential of the component of
length $`j + 1` is concentrated on the words of length $`j + 2`. -/
private theorem hochschildDifferential_apply_lengthProj_eq_zero
    (ht : ℋ.taylor ∘ₗ lengthProj R A ⟨2, two_pos⟩ = ℋ.taylor) (q : ℤ) {n : ℕ}
    {ψ : ReducedTensorWords R A →ₗ[R] A} (hψ : ψ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩ = 0)
    (z : ReducedTensorWords R A) :
    ℋ.hochschildDifferential q ψ (lengthProj R A ⟨n + 2, by omega⟩ z) = 0 := by
  have hz := lengthProj_mem_filtration R A ⟨n + 2, by omega⟩ z
  -- A Taylor map concentrated on the words of length two vanishes on single letters.
  have hℋ : ℋ.IsMinimal := by
    rw [isMinimal_def, ← ℋ.taylor_comp_ofLetter, ← ht]
    refine LinearMap.ext fun a ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lengthProj_apply_eq_zero_of_mem_filtration R A
      (n := ⟨2, two_pos⟩) one_lt_two (ofLetter_mem_filtration R A a), map_zero,
      LinearMap.zero_apply]
  -- Remove the components of `ψ` of lengths `1, …, n` one at a time, from the shortest up; a
  -- cochain vanishing on the words of length at most `n + 1` has differential vanishing on those
  -- of length at most `n + 2`.
  suffices H : ∀ d j, j + d = n → ∀ ψ : ReducedTensorWords R A →ₗ[R] A,
      ψ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩ = 0 → (∀ w ∈ filtration R A j, ψ w = 0) →
      ℋ.hochschildDifferential q ψ (lengthProj R A ⟨n + 2, by omega⟩ z) = 0 from
    H n 0 (zero_add n) ψ hψ (apply_eq_zero_of_mem_filtration_zero R A ψ)
  intro d
  induction d with
  | zero =>
    intro j hj ψ hψ hψj
    obtain rfl : j = n := by omega
    refine hℋ.hochschildDifferential_apply_eq_zero_of_mem_filtration_add_one q (fun w hw ↦ ?_) hz
    rw [← apply_lengthProj_of_mem_filtration R A hψj hw, ← LinearMap.comp_apply, hψ,
      LinearMap.zero_apply]
  | succ d ih =>
    intro j hj ψ hψ hψj
    have hφ : (ψ ∘ₗ lengthProj R A ⟨j + 1, j.succ_pos⟩) ∘ₗ lengthProj R A ⟨j + 1, j.succ_pos⟩ =
        ψ ∘ₗ lengthProj R A ⟨j + 1, j.succ_pos⟩ := comp_lengthProj_comp_lengthProj R A ψ _
    rw [← sub_add_cancel ψ (ψ ∘ₗ lengthProj R A ⟨j + 1, j.succ_pos⟩), hochschildDifferential_add,
      LinearMap.add_apply,
      ← hochschildDifferential_comp_lengthProj ht q hφ, LinearMap.comp_apply,
      lengthProj_lengthProj_of_ne R A fun h ↦ absurd (congrArg Subtype.val h) (by dsimp; omega),
      map_zero, add_zero]
    refine ih (j + 1) (by omega) _ (LinearMap.ext fun w ↦ ?_) fun w hw ↦ ?_
    · rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        lengthProj_lengthProj_of_ne R A fun h ↦ absurd (congrArg Subtype.val h) (by dsimp; omega),
        map_zero, sub_zero, ← LinearMap.comp_apply, hψ, LinearMap.zero_apply]
    · rw [LinearMap.sub_apply, LinearMap.comp_apply, apply_lengthProj_of_mem_filtration R A hψj hw,
        sub_self]

/-- *The Hochschild differential of a graded algebra shifts lengths by one.* If the Taylor map of
{lean}`ℋ` is concentrated on the words of length two, the Hochschild differential of the component
of length $`n + 1` of a cochain {lean}`χ` is the component of length $`n + 2` of the Hochschild
differential of {lean}`χ`. -/
theorem hochschildDifferential_comp_lengthProj_eq
    (ht : ℋ.taylor ∘ₗ lengthProj R A ⟨2, two_pos⟩ = ℋ.taylor) (q : ℤ) (n : ℕ)
    (χ : ReducedTensorWords R A →ₗ[R] A) :
    ℋ.hochschildDifferential q (χ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩) =
      ℋ.hochschildDifferential q χ ∘ₗ lengthProj R A ⟨n + 2, by omega⟩ := by
  have hφ : (χ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩) ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩ =
      χ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩ := comp_lengthProj_comp_lengthProj R A χ _
  have hd : (χ - χ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩) ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩ =
      0 := by
    rw [LinearMap.sub_comp, hφ, sub_self]
  have hsplit : ℋ.hochschildDifferential q χ =
      ℋ.hochschildDifferential q (χ - χ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩) +
        ℋ.hochschildDifferential q (χ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩) := by
    rw [← hochschildDifferential_add, sub_add_cancel]
  refine LinearMap.ext fun z ↦ ?_
  rw [← hochschildDifferential_comp_lengthProj ht q hφ, LinearMap.comp_apply,
    LinearMap.comp_apply, hsplit, LinearMap.add_apply,
    hochschildDifferential_apply_lengthProj_eq_zero ht q hd z, zero_add]

/-- *The obstruction is a Hochschild cocycle.* Let {lean}`ℋ` be a graded algebra, presented as a
minimal $`A_\infty` algebra without operations above arity two, and let {lean}`𝒜` be an $`A_\infty`
structure with the same grading whose Taylor map agrees with that of {lean}`ℋ` on the words of
length at most {lean}`n`, for some $`n \ge 2`. Then the obstruction of {lean}`𝒜` in arity $`n + 1`,
the operation $`m_{n+1}` of {lean}`𝒜`, is a Hochschild cocycle of {lean}`ℋ`. -/
theorem hochschildDifferential_obstruction (hℋ : ℋ.IsMinimal) (hm : ∀ k, 3 ≤ k → ℋ.m k = 0)
    (hG : 𝒜.grading = ℋ.grading) {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ z ∈ filtration R A n, 𝒜.taylor z = ℋ.taylor z) :
    ℋ.hochschildDifferential 1 (𝒜.obstruction ℋ ⟨n + 1, n.succ_pos⟩) = 0 := by
  rw [obstruction_def,
    hochschildDifferential_comp_lengthProj_eq (hℋ.taylor_comp_lengthProj_two hm)]
  refine LinearMap.ext fun z ↦ ?_
  have hz : lengthProj R A ⟨n + 2, by omega⟩ z ∈ filtration R A (n + 2) :=
    lengthProj_mem_filtration R A ⟨n + 2, by omega⟩ z
  exact hochschildDifferential_taylor_sub_taylor_apply_eq_zero hG h
    (filtration_monotone R A (by omega) hz)

/-! ### The obstruction as a coboundary -/

/-- Let {lean}`ℋ` be a graded algebra and {lean}`χ` a cochain whose degree-zero Hochschild
differential is $`m_{\mathcal{A}} - m_{\mathcal{H}}` on the words of length $`n + 2`. Then the
obstruction of {lean}`𝒜` relative to {lean}`ℋ` in arity $`n + 2` is the degree-zero Hochschild
differential of the component of {lean}`χ` of length $`n + 1`. -/
theorem hochschildDifferential_comp_lengthProj_eq_obstruction (hℋ : ℋ.IsMinimal)
    (hm : ∀ k, 3 ≤ k → ℋ.m k = 0) {n : ℕ} {χ : ReducedTensorWords R A →ₗ[R] A}
    (hχ : ∀ z, 𝒜.taylor (lengthProj R A ⟨n + 2, by omega⟩ z) -
      ℋ.taylor (lengthProj R A ⟨n + 2, by omega⟩ z) =
        ℋ.hochschildDifferential 0 χ (lengthProj R A ⟨n + 2, by omega⟩ z)) :
    ℋ.hochschildDifferential 0 (χ ∘ₗ lengthProj R A ⟨n + 1, n.succ_pos⟩) =
      𝒜.obstruction ℋ ⟨n + 2, by omega⟩ :=
  LinearMap.ext fun z ↦ by
    rw [hochschildDifferential_comp_lengthProj_eq (hℋ.taylor_comp_lengthProj_two hm),
      LinearMap.comp_apply, obstruction_def,
      LinearMap.comp_apply, LinearMap.sub_apply, hχ z]

/-! ### Removing the obstruction by a gauge transformation -/

/-- *A gauge transformation removes a bounded obstruction.* Let {lean}`𝒜` be a minimal $`A_\infty`
structure whose Taylor map agrees with that of {lean}`ℋ`, which has the same grading, on the words
of length at most $`e + 1`. Let {lean}`φ` be a degree-zero cochain vanishing on the words of length
at most {lean}`e` whose Hochschild differential for {lean}`ℋ` is
$`m_{\mathcal{H}} - m_{\mathcal{A}}` on the words of length at most $`e + 2`. Then the gauge
transformation of {lean}`𝒜` by {lean}`φ` agrees with {lean}`ℋ` on the words of length at most
$`e + 2`. -/
theorem IsMinimal.taylor_gauge_apply_eq_of_hochschildDifferential (h𝒜 : 𝒜.IsMinimal)
    (hG : 𝒜.grading = ℋ.grading) {φ : ReducedTensorWords R A →ₗ[R] A}
    (hφ : LinearMap.IsHomogeneous φ (gradedPiece (𝒜.grading.shift 1)) (𝒜.grading.shift 1).piece 0)
    (hφ₁ : φ ∘ₗ ofLetter R A = 0) {e : ℕ}
    (h : ∀ z ∈ filtration R A (e + 1), 𝒜.taylor z = ℋ.taylor z)
    (hφe : ∀ z ∈ filtration R A e, φ z = 0)
    (hδ : ∀ z ∈ filtration R A (e + 2), ℋ.hochschildDifferential 0 φ z = ℋ.taylor z - 𝒜.taylor z)
    {z : ReducedTensorWords R A} (hz : z ∈ filtration R A (e + 2)) :
    (𝒜.gauge φ hφ hφ₁).taylor z = ℋ.taylor z := by
  have hD : ∀ w ∈ filtration R A (e + 1), (𝒜.taylor - ℋ.taylor) w = 0 := fun w hw ↦ by
    rw [LinearMap.sub_apply, h w hw, sub_self]
  -- `φ` also vanishes on the words of length at most `max e 1`, since it vanishes on letters.
  have hφm : ∀ z ∈ filtration R A (max e 1), φ z = 0 := fun w hw ↦ by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact apply_eq_zero_of_mem_filtration_one R A hφ₁ w (by simpa using hw)
    · exact hφe w (by rwa [max_eq_left he] at hw)
  -- The bracket `[m_𝒜 - m_ℋ, φ]` vanishes on the words of length at most `e + 2`.
  have hbracket : gerstenhaberBracket (ℋ.grading.shift 1) 1 0 (𝒜.taylor - ℋ.taylor) φ z = 0 := by
    rw [gerstenhaberBracket_def, LinearMap.sub_apply, LinearMap.smul_apply,
      brace_apply_eq_zero_of_mem_filtration _ _ hD hφm (filtration_monotone R A (by omega) hz),
      brace_apply_eq_zero_of_mem_filtration _ _ hφm hD (filtration_monotone R A (by omega) hz),
      smul_zero, sub_zero]
  rw [h𝒜.taylor_gauge_apply_of_mem_filtration hφ hφ₁ hφm (filtration_monotone R A (by omega) hz),
    hochschildDifferential_eq_add_gerstenhaberBracket hG, LinearMap.add_apply, hbracket, add_zero,
    hδ z hz, add_sub_cancel]

end AInfinityAlgebra

end TauCeti
