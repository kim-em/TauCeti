/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Analysis.Sobolev.Circle.SpectralPower
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# The self-adjoint Laplacian on the circle and its Green operator

On the circle $`\operatorname{AddCircle}(T)`, $`T \ne 0`, the Laplacian $`\Delta = -\partial^2`
multiplies the Fourier monomial $`e^{2\pi i n x/T}` by $`(2\pi n/T)^2`. This file realizes it as an
unbounded operator on the Fourier-coefficient space $`H^0` with domain $`H^2`
({forward}`TauCeti.CircleSobolev.laplacianRealization`), next to the realization
$`L = 1 - \partial^2` of {name}`TauCeti.CircleSobolev.oneAddLaplacian`: the two have the same domain
and $`\Delta = L - 1` ({forward}`TauCeti.CircleSobolev.laplacianRealization_apply_eq_sub`).

* $`\Delta` is self-adjoint ({forward}`TauCeti.CircleSobolev.isSelfAdjoint_laplacianRealization`)
  and has compact resolvent when the values lie in a finite-dimensional space
  ({forward}`TauCeti.CircleSobolev.hasCompactResolvent_laplacianRealization`, by Rellich's theorem
  for $`H^2 \to H^0`). Its kernel consists of the constants
  ({forward}`TauCeti.CircleSobolev.ker_laplacianRealization`).
* So the abstract *Green operator* $`G` of {name}`LinearPMap.greenOperator` is defined: the bounded
  operator vanishing on the kernel and inverting $`\Delta` on its orthogonal complement. It is the
  Fourier multiplier of {name}`TauCeti.CircleSobolev.greenOperator`, with symbol $`(T/(2\pi n))^2`
  for $`n \ne 0` and $`0` for $`n = 0`
  ({forward}`TauCeti.CircleSobolev.greenOperator_laplacianRealization_eq`). Thus
  $`\Delta G f = f - \Pi f`, where $`\Pi f` is the constant term of $`f`
  ({forward}`TauCeti.CircleSobolev.laplacianRealization_greenOperator`).

On the circle of length $`2\pi` the Green operator multiplies $`e^{ikx}` by $`1 / k^2`, read as $`0`
at $`k = 0` ({forward}`TauCeti.CircleSobolev.greenOperator_laplacianRealization_two_pi_single`).

## Main definitions

* {forward}`TauCeti.CircleSobolev.laplacianRealization` (with period $`T`): the operator
  $`-\partial^2` on $`H^0` with domain $`H^2`.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Springer GTM 94,
  §§6.8–6.10 (the Green operator of an elliptic self-adjoint operator).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4 (Sobolev
  spaces of the torus through Fourier series).
-/

public section

noncomputable section

open Complex Real

open scoped InnerProductSpace

namespace TauCeti.CircleSobolev

variable {T : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### The operator $`-\partial^2` on $`H^0` -/

variable (F) in
/-- *The Laplacian $`\Delta = -\partial^2` on $`H^0`*, an unbounded operator with domain $`H^2`: the
Fourier coefficients of $`\Delta u` are those of $`u` multiplied by $`(2\pi n/T)^2`
({forward}`CircleSobolev.coeff_laplacianRealization_apply`). It is the bounded operator
$`\Delta : H^2 \to H^0` read through the inclusion $`H^2 \to H^0`. -/
def laplacianRealization (T : ℝ) : CircleSobolev 0 F →ₗ.[ℂ] CircleSobolev 0 F :=
  LinearMap.domainOperator (inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2)).toLinearMap
    (laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2)).toLinearMap (inclusion_injective zero_le_two)

/-- $`-\partial^2` on $`H^0` is the bounded operator $`\Delta : H^2 \to H^0` read through the
inclusion $`H^2 \to H^0`. -/
theorem laplacianRealization_def :
    laplacianRealization F T =
      LinearMap.domainOperator (inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2)).toLinearMap
        (laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2)).toLinearMap
        (inclusion_injective zero_le_two) :=
  (rfl)

/-- The domain of $`-\partial^2` is $`H^2`. -/
theorem mem_domain_laplacianRealization_iff {f : CircleSobolev 0 F} :
    f ∈ (laplacianRealization F T).domain ↔ ∃ a : CircleSobolev 2 F, inclusion zero_le_two a = f :=
  LinearMap.mem_domain_domainOperator_iff _ _ _

/-- $`-\partial^2` and $`1 - \partial^2` have the same domain $`H^2`. -/
theorem domain_laplacianRealization :
    (laplacianRealization F T).domain = (oneAddLaplacian F T).domain := by
  rw [laplacianRealization_def, oneAddLaplacian_def, LinearMap.domain_domainOperator,
    LinearMap.domain_domainOperator]

/-- Every element of $`H^2` lies in the domain of $`-\partial^2`. -/
theorem inclusion_mem_domain_laplacianRealization (a : CircleSobolev 2 F) :
    inclusion zero_le_two a ∈ (laplacianRealization F T).domain :=
  mem_domain_laplacianRealization_iff.2 ⟨a, rfl⟩

/-- On $`H^2`, $`-\partial^2` is the Laplacian $`\Delta : H^2 \to H^0`. -/
@[simp]
theorem laplacianRealization_apply_inclusion (a : CircleSobolev 2 F)
    (ha : inclusion zero_le_two a ∈ (laplacianRealization F T).domain) :
    laplacianRealization F T ⟨inclusion zero_le_two a, ha⟩ = laplacian T (by norm_num) a :=
  LinearMap.domainOperator_apply_mk _ _ _ a ha

/-- $`-\partial^2` multiplies the {lean}`n`-th Fourier coefficient by $`(2\pi n/T)^2`. -/
@[simp]
theorem coeff_laplacianRealization_apply (u : (laplacianRealization F T).domain) (n : ℤ) :
    (laplacianRealization F T u).coeff n =
      (((2 * π * n / T) ^ 2 : ℝ) : ℂ) • (u : CircleSobolev 0 F).coeff n := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨a, rfl⟩ := mem_domain_laplacianRealization_iff.1 hu
  simp

/-- *$`\Delta = L - 1`*: on their common domain $`H^2`, $`-\partial^2` is $`(1 - \partial^2) - 1`.
-/
theorem laplacianRealization_apply_eq_sub (u : (laplacianRealization F T).domain) :
    laplacianRealization F T u =
      oneAddLaplacian F T ⟨u, domain_laplacianRealization (F := F) (T := T) ▸ u.property⟩ -
        (u : CircleSobolev 0 F) :=
  CircleSobolev.ext (funext fun n ↦ by simp [add_smul])

/-- Every Fourier monomial lies in the domain of $`-\partial^2`. -/
theorem single_mem_domain_laplacianRealization (n : ℤ) (x : F) :
    single n x ∈ (laplacianRealization F T).domain := by
  simpa using inclusion_mem_domain_laplacianRealization (T := T) (single n x)

/-- The Fourier monomial $`x e^{2\pi i n x/T}` is an eigenvector of $`-\partial^2` for the
eigenvalue $`(2\pi n/T)^2`. -/
theorem laplacianRealization_single (n : ℤ) (x : F) :
    laplacianRealization F T ⟨single n x, single_mem_domain_laplacianRealization n x⟩ =
      (((2 * π * n / T) ^ 2 : ℝ) : ℂ) • single n x :=
  CircleSobolev.ext (funext fun m ↦ by
    rcases eq_or_ne m n with rfl | hm
    · simp
    · simp [hm])

/-- *The kernel of $`-\partial^2` consists of the constants*: for $`T \ne 0`, the elements of $`H^0`
killed by $`-\partial^2` are the constant Fourier monomials {name}`single` applied to $`0` and $`x`.
-/
theorem ker_laplacianRealization (hT : T ≠ 0) :
    (laplacianRealization F T).ker = LinearMap.range (single (s := 0) (E := F) 0).toLinearMap := by
  ext f
  rw [LinearPMap.mem_ker_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨u, hu⟩, rfl, hu0⟩
    obtain ⟨a, rfl⟩ := mem_domain_laplacianRealization_iff.1 hu
    rw [laplacianRealization_apply_inclusion, laplacian_eq_zero_iff hT] at hu0
    refine ⟨a.coeff 0, ?_⟩
    rw [ContinuousLinearMap.coe_coe, ← inclusion_single zero_le_two, ← hu0]
  · rintro ⟨x, rfl⟩
    refine ⟨⟨single 0 x, single_mem_domain_laplacianRealization 0 x⟩, rfl, ?_⟩
    rw [laplacianRealization_single]
    simp

/-- For $`T \ne 0`, the shift $`-1 - \Delta : H^2 \to H^0` is invertible: it is $`-(1 + \Delta)`. -/
private theorem isInvertible_neg_one_smul_inclusion_sub_laplacian (hT : T ≠ 0) :
    ((-1 : ℂ) • inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2) -
      laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2)).IsInvertible := by
  have h : (-1 : ℂ) • inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2) -
      laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) =
        -((laplacianAddInclusionEquiv (E := F) T hT (by norm_num : (0 : ℝ) + 2 = 2) :
          CircleSobolev 2 F →L[ℂ] CircleSobolev 0 F)) := by
    ext1 a
    simp only [sub_apply, neg_apply, ContinuousLinearEquiv.coe_coe,
      laplacianAddInclusionEquiv_apply, neg_one_smul]
    abel
  rw [h, ContinuousLinearMap.isInvertible_neg_iff]
  exact ContinuousLinearMap.isInvertible_equiv

/-- *$`-\partial^2` is self-adjoint* on $`H^0` with domain $`H^2`, for $`T \ne 0`. -/
theorem isSelfAdjoint_laplacianRealization [CompleteSpace F] (hT : T ≠ 0) :
    IsSelfAdjoint (laplacianRealization F T) := by
  rw [laplacianRealization_def]
  exact ContinuousLinearMap.isSelfAdjoint_domainOperator
    (inner_laplacian_inclusion_comm T _ zero_le_two)
    (c := -1) (by simp) (isInvertible_neg_one_smul_inclusion_sub_laplacian hT).surjective

/-- *$`-\partial^2` has compact resolvent* on $`H^0` with domain $`H^2`, for $`T \ne 0` and
finite-dimensional values: its resolvent at $`-1` is $`-(1 - \partial^2)^{-1} : H^0 \to H^2`
followed by the compact inclusion $`H^2 \to H^0`. -/
theorem hasCompactResolvent_laplacianRealization [FiniteDimensional ℂ F] (hT : T ≠ 0) :
    (laplacianRealization F T).HasCompactResolvent := by
  rw [laplacianRealization_def]
  exact ContinuousLinearMap.hasCompactResolvent_domainOperator
    (isCompactOperator_inclusion (E := F) (by norm_num : (0 : ℝ) < 2))
    (isInvertible_neg_one_smul_inclusion_sub_laplacian hT)

/-! ### The Green operator -/

section Green

variable [CompleteSpace F] {hA : IsSelfAdjoint (laplacianRealization F T)}
  {h : (laplacianRealization F T).HasCompactResolvent}

/-- The Green operator of $`-\partial^2` multiplies the Fourier monomial $`x e^{2\pi i n x/T}` by
the inverse $`(2\pi n/T)^{-2}` of its eigenvalue, read as $`0` when the eigenvalue is $`0`. -/
theorem greenOperator_laplacianRealization_single (n : ℤ) (x : F) :
    (laplacianRealization F T).greenOperator hA h (single n x) =
      (((2 * π * n / T) ^ 2 : ℝ) : ℂ)⁻¹ • single n x := by
  rcases eq_or_ne (((2 * π * n / T) ^ 2 : ℝ) : ℂ) 0 with hμ | hμ
  · -- A zero eigenvalue: the monomial lies in the kernel, on which the Green operator vanishes.
    rw [hμ, inv_zero, zero_smul]
    refine (laplacianRealization F T).greenOperator_apply_of_mem_ker hA h ?_
    refine LinearPMap.mem_ker_iff.2 ⟨⟨single n x, single_mem_domain_laplacianRealization n x⟩,
      rfl, ?_⟩
    rw [laplacianRealization_single, hμ, zero_smul]
  · exact (laplacianRealization F T).greenOperator_apply_of_apply_eq_smul hA h
      ⟨single n x, single_mem_domain_laplacianRealization n x⟩ hμ (laplacianRealization_single n x)

/-- *The Green operator of $`-\partial^2` is the circle Green operator.* The abstract Green operator
of the self-adjoint operator $`-\partial^2`, vanishing on its kernel and inverting it on the
orthogonal complement, is the Fourier multiplier $`\operatorname{greenOperator}(T) : H^0 \to H^2`
with symbol $`(T/(2\pi n))^2` for $`n \ne 0` and $`0` for $`n = 0`, followed by the inclusion
$`H^2 \to H^0`. -/
theorem greenOperator_laplacianRealization_eq :
    (laplacianRealization F T).greenOperator hA h =
      (inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)).comp (greenOperator T) := by
  refine continuousLinearMap_ext_single fun n x ↦ ?_
  rw [greenOperator_laplacianRealization_single, ContinuousLinearMap.comp_apply,
    greenOperator_single, inclusion_single]
  simp [div_pow]

/-- The Green operator of $`-\partial^2` multiplies the {lean}`n`-th Fourier coefficient by
$`(T/(2\pi n))^2`, which is $`0` for $`n = 0`. -/
@[simp]
theorem coeff_greenOperator_laplacianRealization (f : CircleSobolev 0 F) (n : ℤ) :
    ((laplacianRealization F T).greenOperator hA h f).coeff n =
      (((T / (2 * π * n)) ^ 2 : ℝ) : ℂ) • f.coeff n := by
  rw [greenOperator_laplacianRealization_eq, ContinuousLinearMap.comp_apply, coeff_inclusion,
    coeff_greenOperator]

/-- *$`\Delta G = 1 - \Pi`* on the circle, with the projection $`\Pi` onto the kernel of
$`-\partial^2` given explicitly as the constant term: for $`T \ne 0`, $`\Delta G f` equals
{lean}`f - single 0 (f.coeff 0)`. -/
theorem laplacianRealization_greenOperator (hT : T ≠ 0) (f : CircleSobolev 0 F) :
    laplacianRealization F T
        ⟨(laplacianRealization F T).greenOperator hA h f,
          (laplacianRealization F T).greenOperator_mem_domain hA h f⟩ =
      f - single 0 (f.coeff 0) := by
  rw [← laplacian_greenOperator hT f]
  exact CircleSobolev.ext (funext fun n ↦ by simp)

/-- On the circle of length $`2\pi`, the Green operator of $`-\partial^2` multiplies $`x e^{ikx}` by
$`1 / k^2`, read as $`0` at the constant mode $`k = 0`. -/
theorem greenOperator_laplacianRealization_two_pi_single
    {hA : IsSelfAdjoint (laplacianRealization F (2 * π))}
    {h : (laplacianRealization F (2 * π)).HasCompactResolvent} (k : ℤ) (x : F) :
    (laplacianRealization F (2 * π)).greenOperator hA h (single k x) =
      ((k : ℂ) ^ 2)⁻¹ • single k x := by
  rw [greenOperator_laplacianRealization_single, mul_div_cancel_left₀ _ two_pi_pos.ne',
    ofReal_pow, ofReal_intCast]

end Green

end TauCeti.CircleSobolev
