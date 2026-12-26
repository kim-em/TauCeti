/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Completion
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GeneratingSeries
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MvPowerSeries
public import TauCeti.RingTheory.MvPowerSeries.HomogeneousComponentSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# The completion of the ring of symmetric functions

The ring $`\Lambda_R = \bigoplus_n \Lambda^n` of symmetric functions over a commutative semiring
$`R` only contains finite sums of homogeneous symmetric functions. Generating series such as
$`\Omega = \Sigma_n h_n` or $`\Sigma_n e_n` need infinitely many degrees at once. They live in the
*completion* $`\hat{\Lambda}_R`, the formal sums $`\Sigma_n f_n` with $`f_n` a symmetric function of
degree $`n`, multiplied by convolution: $`(f g)_n = \Sigma_{i + j = n} f_i g_j`, each product
computed in $`\Lambda_R`. This is the completion of the graded algebra $`\Lambda_R` along its
grading by the summands $`\Lambda^n`, so it is defined as {name}`TauCeti.gradedCompletion` of the
summand grading {name}`DirectSum.summand`: the power series over $`\Lambda_R` whose coefficient of
index $`n` lies in $`\Lambda^n`, with the Cauchy product. Its algebra structure is that of a
subalgebra. The generic comparison map {name}`TauCeti.toGradedCompletion` embeds $`\Lambda_R` in
$`\hat{\Lambda}_R` ({name}`TauCeti.toGradedCompletion_injective`), with image the sums with finitely
many nonzero terms ({name}`TauCeti.mem_range_toGradedCompletion_iff`).

As $`\Lambda_R` is the ring of symmetric power series of bounded degree in the variables
$`x_0, x_1, \ldots`, the completion is the ring of all symmetric power series. The formal sum
$`\Sigma_n f_n` goes to the power series whose homogeneous component of degree $`n` is the power
series of $`f_n`
({forward}`TauCeti.CompletedSymmetricFunction.homogeneousComponent_toMvPowerSeries`). This algebra
homomorphism extends that of $`\Lambda_R`, is injective, and its image is the subalgebra of all
power series that are invariant under every permutation of the variables, with no bound on the
degree ({forward}`TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`).

Over a commutative ring, an element of $`\hat{\Lambda}_R` is a unit exactly when its component of
degree $`0` is a unit of $`\Lambda_R`
({forward}`TauCeti.CompletedSymmetricFunction.isUnit_iff_isUnit_coeff_zero`). For instance, over a
nontrivial $`R`, $`1 - h_1 = 1 - x_0 - x_1 - \cdots` is not a unit of $`\Lambda_R`, since its
inverse power series $`\Sigma_n h_1^n` has unbounded degree, but it is a unit of $`\hat{\Lambda}_R`.

The operations on $`\Lambda_R` that preserve degrees extend to $`\hat{\Lambda}_R` degree by degree:
the change of coefficients along a ring homomorphism from $`R` to $`S` and, over a commutative ring,
the involution $`\omega`. Both are instances of the map of completions induced by a graded ring
homomorphism, {name}`GradedRingHom.mapGradedCompletion`. Setting the variables
$`x_d, x_{d+1}, \ldots` of the power series to zero gives the specialization from $`\hat{\Lambda}_R`
to $`R[[x_0, \ldots, x_{d-1}]]` (an $`R`-algebra homomorphism), which extends the specialization of
$`\Lambda_R` to $`d` variables and is computed degree by degree.

The series $`\Omega = \Sigma_n h_n` and $`\Sigma_n e_n` are exchanged by $`\omega`. The relation
$`\Sigma_{i + j = m} h_i (-1)^j e_j = \delta_{m_0}` says that
$`\Omega \cdot \Sigma_n (-1)^n e_n = 1`, so $`\Omega` is a unit of $`\hat{\Lambda}_R`. In $`d`
variables, $`\Sigma_n c^n e_n` becomes $`\prod_i (1 + c x_i)`: thus $`\Sigma_n e_n` becomes
$`\prod_i (1 + x_i)`, and $`\Omega` becomes the inverse of $`\prod_i (1 - x_i)`.

As power series over $`\Lambda_R`, $`\Omega` and $`\Sigma_n e_n` are the generating series
$`H(t) = \Sigma_n h_n t^n` and $`E(t) = \Sigma_n e_n t^n`. Over a $`\mathbb{Q}`-algebra, an element
$`g` of $`\hat{\Lambda}_R` without component of degree $`0` has an exponential
$`\exp g = \Sigma_k g^k / k!` in $`\hat{\Lambda}_R` ({name}`TauCeti.gradedCompletion.exp`, defined
for any graded completion), computed degree by degree: its component of degree $`n` is
$`\Sigma_{k \le n} (g^k)_n / k!`. It commutes with the change of coefficients and with $`\omega`.
The relations $`H(t) = \exp (\Sigma_{k \ge 1} p_k t^k / k)` and
$`E(t) = \exp (\Sigma_{k \ge 1} (-1)^{k - 1} p_k t^k / k)` then read
$`\Omega = \exp (\Sigma_{k \ge 1} p_k / k)` and
$`\Sigma_n e_n = \exp (\Sigma_{k \ge 1} (-1)^{k - 1} p_k / k)` in $`\hat{\Lambda}_R`.

## Main definitions

* {forward}`TauCeti.CompletedSymmetricFunction` $`R`: the completion $`\hat{\Lambda}_R`, the formal
  sums of symmetric functions of each degree. It is a commutative $`R`-algebra, and a commutative
  ring when $`R` is one.
* {forward}`TauCeti.CompletedSymmetricFunction.toMvPowerSeries` $`R`: the algebra homomorphism
  over $`R` from $`\hat{\Lambda}_R` to $`R[[x_0, x_1, \ldots]]`.
* {forward}`TauCeti.CompletedSymmetricFunction.mk`: the formal sum $`\Sigma_n f_n` of a family of
  symmetric functions $`f_n` of degree $`n`.
* {forward}`TauCeti.CompletedSymmetricFunction.hsymmSum` $`R`,
  {forward}`TauCeti.CompletedSymmetricFunction.esymmSum` $`R`: the series $`\Omega = \Sigma_n h_n`
  and $`\Sigma_n e_n`.
* {forward}`TauCeti.CompletedSymmetricFunction.specialization` $`R` $`d`: the specialization to
  $`d` variables, an algebra homomorphism over $`R` from $`\hat{\Lambda}_R` to
  $`R[[x_0, \ldots, x_{d-1}]]`.
* {forward}`TauCeti.CompletedSymmetricFunction.map` $`f`: the change of coefficients from
  $`\hat{\Lambda}_R` to $`\hat{\Lambda}_S`.
* {forward}`TauCeti.CompletedSymmetricFunction.omega` $`R`: the involution $`\omega` of
  $`\hat{\Lambda}_R`.

## Main results

* {forward}`TauCeti.CompletedSymmetricFunction.toMvPowerSeries_injective`,
  {forward}`TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`: $`\hat{\Lambda}_R` is
  isomorphic to the algebra of symmetric power series in the variables $`\mathbb{N}`.
* {forward}`TauCeti.CompletedSymmetricFunction.mk_eq_mk_mul_mk`: formal sums multiply by
  convolution, so an identity holding in each degree lifts to the completion.
* {forward}`TauCeti.CompletedSymmetricFunction.toMvPowerSeries_toGradedCompletion`: the power series
  map of $`\hat{\Lambda}_R` extends that of $`\Lambda_R`.
* {forward}`TauCeti.CompletedSymmetricFunction.isUnit_iff_isUnit_coeff_zero`: the unit criterion.
* {forward}`TauCeti.CompletedSymmetricFunction.killCompl_toMvPowerSeries`,
  {forward}`TauCeti.CompletedSymmetricFunction.specialization_toGradedCompletion`,
  {forward}`TauCeti.CompletedSymmetricFunction.homogeneousComponent_specialization`: the
  specialization to $`d` variables sets the other variables to zero, extends that of $`\Lambda_R`,
  and is computed degree by degree.
* {forward}`TauCeti.CompletedSymmetricFunction.homogeneousComponentSeries_specialization`: replacing
  every $`x_i` by $`x_i t` in the specialization of $`\Sigma_n f_n` gives the power series in $`t`
  whose coefficients are the specializations of the $`f_n`, and
  {forward}`TauCeti.CompletedSymmetricFunction.specialization_mk_mul_eq_iff` checks an identity
  between power series in $`d` variables on these series in $`t`.
* {forward}`TauCeti.CompletedSymmetricFunction.coeff_map`,
  {forward}`TauCeti.CompletedSymmetricFunction.coeff_omega`: the change of coefficients and
  $`\omega` act degree by degree.
* {forward}`TauCeti.CompletedSymmetricFunction.omega_hsymmSum`: $`\omega \Omega = \Sigma_n e_n`.
* {forward}`TauCeti.CompletedSymmetricFunction.hsymmSum_mul_mk_neg_one_pow_smul_stableEsymm`:
  $`\Omega \cdot \Sigma_n (-1)^n e_n = 1`.
* {forward}`TauCeti.CompletedSymmetricFunction.specialization_esymmSum`,
  {forward}`TauCeti.CompletedSymmetricFunction.specialization_hsymmSum_mul_prod_one_sub_X`: in $`d`
  variables, $`\Sigma_n e_n` is $`\prod_i (1 + x_i)` and $`\Omega` is the inverse of
  $`\prod_i (1 - x_i)`.
* {forward}`TauCeti.CompletedSymmetricFunction.coe_hsymmSum`,
  {forward}`TauCeti.CompletedSymmetricFunction.coe_esymmSum`: as power series over $`\Lambda_R`,
  $`\Omega` and $`\Sigma_n e_n` are $`H(t)` and $`E(t)`.
* {forward}`TauCeti.CompletedSymmetricFunction.map_exp`,
  {forward}`TauCeti.CompletedSymmetricFunction.omega_exp`: the change of coefficients and $`\omega`
  commute with the exponential.
* {forward}`TauCeti.CompletedSymmetricFunction.hsymmSum_eq_exp`:
  $`\Omega = \exp (\Sigma_{k \ge 1} p_k / k)` over a $`\mathbb{Q}`-algebra, and
  {forward}`TauCeti.CompletedSymmetricFunction.esymmSum_eq_exp`:
  $`\Sigma_n e_n = \exp (\Sigma_{k \ge 1} (-1)^{k - 1} p_k / k)`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2: the graded ring $`\Lambda` and its generating functions, infinite sums of homogeneous
  symmetric functions, and the logarithmic derivatives (2.10) and (2.10') of $`H(t)` and $`E(t)`,
  which integrate to $`\Omega = \exp (\Sigma_{k \ge 1} p_k / k)` and its image under $`\omega`.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, arXiv:1409.8356, Section 2.1:
  $`\Lambda` as the symmetric power series of bounded degree, inside the ring of all symmetric power
  series.
-/

public section

open DirectSum Finset

namespace TauCeti

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- *The completion of the ring of symmetric functions* $`\hat{\Lambda}_R`: the formal sums
$`\Sigma_n f_n` in which $`f_n` is a symmetric function of degree $`n`, multiplied by convolution.
It is the completion {name}`TauCeti.gradedCompletion` of $`\Lambda_R` along its grading by the
summands $`\Lambda^n`: the power series over $`\Lambda_R` whose coefficient of index $`n` lies in
$`\Lambda^n`, with the Cauchy product. It is the ring of all symmetric power series in the variables
$`\mathbb{N}` ({forward}`TauCeti.CompletedSymmetricFunction.range_toMvPowerSeries`). -/
abbrev CompletedSymmetricFunction : Type _ :=
  gradedCompletion (summand R fun n => stableSymmetricSubmodule R n)

namespace CompletedSymmetricFunction

variable {R}

/-! ### Formal sums -/

/-- *An element of the completion is determined by its components.* -/
theorem ext {f g : CompletedSymmetricFunction R}
    (h : ∀ n, PowerSeries.coeff n (f : PowerSeries (SymmetricFunction R)) =
      PowerSeries.coeff n (g : PowerSeries (SymmetricFunction R))) : f = g :=
  Subtype.ext (PowerSeries.ext h)

/-- *The formal sum $`\Sigma_n f_n`* of a family of symmetric functions $`f_n` of degree $`n`, as an
element of the completion. -/
noncomputable def mk (f : ∀ n, stableSymmetricSubmodule R n) : CompletedSymmetricFunction R :=
  ⟨PowerSeries.mk fun n => of _ n (f n), (mem_gradedCompletion_iff _).mpr fun n => by
    rw [PowerSeries.coeff_mk]
    exact of_mem_summand n _⟩

/-- The component of degree {lean}`n` of the formal sum $`\Sigma_n f_n` is $`f_n`. -/
@[simp]
theorem coeff_mk (f : ∀ n, stableSymmetricSubmodule R n) (n : ℕ) :
    PowerSeries.coeff n (mk f : PowerSeries (SymmetricFunction R)) = of _ n (f n) := by
  rw [mk, PowerSeries.coeff_mk]

/-- *Formal sums multiply by convolution*: if $`f_n = \Sigma_{i + j = n} g_i h_j` for every $`n`,
then $`\Sigma_n f_n = (\Sigma_n g_n) \cdot (\Sigma_n h_n)`. This lifts an identity of symmetric
functions holding in each degree to the completion. -/
theorem mk_eq_mk_mul_mk {f g h : ∀ n, stableSymmetricSubmodule R n}
    (hfgh : ∀ n, (of _ n (f n) : SymmetricFunction R) =
      ∑ p ∈ antidiagonal n, of _ p.1 (g p.1) * of _ p.2 (h p.2)) :
    mk f = mk g * mk h :=
  ext fun n => by
    rw [coeff_mk, Subalgebra.coe_mul, PowerSeries.coeff_mul, hfgh]
    exact sum_congr rfl fun p _ => by rw [coeff_mk, coeff_mk]

variable (R) in
/-- *The series $`\Omega = \Sigma_n h_n`* of all the complete homogeneous symmetric functions. Over
a commutative ring, in $`d` variables it is the inverse of $`\prod_i (1 - x_i)`
({forward}`TauCeti.CompletedSymmetricFunction.specialization_hsymmSum_mul_prod_one_sub_X`). -/
noncomputable def hsymmSum : CompletedSymmetricFunction R :=
  mk (stableHsymm R)

theorem hsymmSum_def : hsymmSum R = mk (stableHsymm R) :=
  (rfl)

/-- The component of degree {lean}`n` of $`\Omega` is $`h_n`. -/
@[simp]
theorem coeff_hsymmSum (n : ℕ) :
    PowerSeries.coeff n (hsymmSum R : PowerSeries (SymmetricFunction R)) =
      of _ n (stableHsymm R n) :=
  coeff_mk _ n

variable (R) in
/-- *The series $`\Sigma_n e_n`* of all the elementary symmetric functions. In $`d` variables it is
$`\prod_i (1 + x_i)` ({forward}`TauCeti.CompletedSymmetricFunction.specialization_esymmSum`). Over a
commutative ring it is the image $`\omega \Omega` of $`\Omega`
({forward}`TauCeti.CompletedSymmetricFunction.omega_hsymmSum`). -/
noncomputable def esymmSum : CompletedSymmetricFunction R :=
  mk (stableEsymm R)

theorem esymmSum_def : esymmSum R = mk (stableEsymm R) :=
  (rfl)

/-- The component of degree {lean}`n` of $`\Sigma_n e_n` is $`e_n`. -/
@[simp]
theorem coeff_esymmSum (n : ℕ) :
    PowerSeries.coeff n (esymmSum R : PowerSeries (SymmetricFunction R)) =
      of _ n (stableEsymm R n) :=
  coeff_mk _ n

variable (R) in
/-- *$`\Omega` is the generating series $`H(t) = \Sigma_n h_n t^n`*: as a power series over
$`\Lambda_R`, the formal sum $`\Sigma_n h_n` is {lean}`TauCeti.SymmetricFunction.hsymmSeries R`. -/
theorem coe_hsymmSum :
    (hsymmSum R : PowerSeries (SymmetricFunction R)) = SymmetricFunction.hsymmSeries R :=
  PowerSeries.ext fun n => by
    rw [coeff_hsymmSum, SymmetricFunction.coeff_hsymmSeries]

variable (R) in
/-- *$`\Sigma_n e_n` is the generating series $`E(t) = \Sigma_n e_n t^n`*: as a power series over
$`\Lambda_R`, the formal sum $`\Sigma_n e_n` is {lean}`TauCeti.SymmetricFunction.esymmSeries R`. -/
theorem coe_esymmSum :
    (esymmSum R : PowerSeries (SymmetricFunction R)) = SymmetricFunction.esymmSeries R :=
  PowerSeries.ext fun n => by
    rw [coeff_esymmSum, SymmetricFunction.coeff_esymmSeries]

/-! ### The power series of an element of the completion -/

/-- The power series of the component of degree {lean}`n` of an element of the completion has no
coefficient outside degree {lean}`n`. -/
private theorem coeff_toMvPowerSeries_coeff_of_degree_ne (f : CompletedSymmetricFunction R)
    {n : ℕ} {s : ℕ →₀ ℕ} (hs : s.degree ≠ n) : MvPowerSeries.coeff s
      (SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff n (f : PowerSeries _))) = 0 := by
  obtain ⟨y, hy⟩ := mem_summand.mp ((mem_gradedCompletion_iff _).mp f.property n)
  rw [← hy, SymmetricFunction.coeff_toMvPowerSeries_eq_of_degree, of_eq_of_ne _ _ _ hs,
    map_zero, map_zero, map_zero]

/-- Implementation of {forward}`TauCeti.CompletedSymmetricFunction.toMvPowerSeries`: the coefficient
at $`s` is that of the power series of the component of degree $`|s|`. -/
private noncomputable def toMvPowerSeriesFun (f : CompletedSymmetricFunction R) :
    MvPowerSeries ℕ R :=
  fun s => MvPowerSeries.coeff s
    (SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff s.degree (f : PowerSeries _)))

/-- A power series is a function on exponent vectors, and its coefficient at {lean}`s` is its value
at {lean}`s`, so the coefficients of {lean}`toMvPowerSeriesFun f` are its defining values. -/
private theorem coeff_toMvPowerSeriesFun (f : CompletedSymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeriesFun f) = MvPowerSeries.coeff s
      (SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff s.degree (f : PowerSeries _))) :=
  rfl

/-- The formal sum of the homogeneous components of a symmetric function has the same power
series. -/
private theorem toMvPowerSeriesFun_toGradedCompletion (x : SymmetricFunction R) :
    toMvPowerSeriesFun (toGradedCompletion _ x) = SymmetricFunction.toMvPowerSeries R x := by
  ext s
  rw [coeff_toMvPowerSeriesFun, coe_toGradedCompletion_apply, coeff_gradedComponentSeries,
    coe_decompose_summand, ← SymmetricFunction.coeff_toMvPowerSeries_eq_of_degree]

/-- The power series map turns the convolution into the product of power series: in the coefficient
at $`s` of the product, only the components of degrees $`|a|` and $`|b|` contribute to the term of
each splitting $`s = a + b`. -/
private theorem toMvPowerSeriesFun_mul (f g : CompletedSymmetricFunction R) :
    toMvPowerSeriesFun (f * g) = toMvPowerSeriesFun f * toMvPowerSeriesFun g := by
  classical
  ext s
  simp only [coeff_toMvPowerSeriesFun, Subalgebra.coe_mul, PowerSeries.coeff_mul, map_sum,
    map_mul, MvPowerSeries.coeff_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hdeg := congrArg Finsupp.degree (mem_antidiagonal.mp hq)
  rw [map_add] at hdeg
  refine Finset.sum_eq_single_of_mem (q.1.degree, q.2.degree) (mem_antidiagonal.mpr hdeg)
    fun p hp hne => ?_
  have hp1 : q.1.degree ≠ p.1 := fun h => hne <| by
    rw [mem_antidiagonal] at hp
    exact Prod.ext h.symm (by dsimp only; omega)
  rw [coeff_toMvPowerSeries_coeff_of_degree_ne f hp1, zero_mul]

variable (R) in
/-- *The power series of an element of the completion*: the algebra homomorphism from
$`\hat{\Lambda}_R` to the power series in the variables $`x_0, x_1, \ldots` whose homogeneous
component of degree $`n` is the power series of the component of degree $`n`
({forward}`TauCeti.CompletedSymmetricFunction.homogeneousComponent_toMvPowerSeries`). -/
noncomputable def toMvPowerSeries : CompletedSymmetricFunction R →ₐ[R] MvPowerSeries ℕ R where
  toFun := toMvPowerSeriesFun
  map_one' := by
    rw [← map_one (toGradedCompletion (summand R fun n => stableSymmetricSubmodule R n)),
      toMvPowerSeriesFun_toGradedCompletion, map_one]
  map_mul' := toMvPowerSeriesFun_mul
  map_zero' := by
    ext s
    rw [coeff_toMvPowerSeriesFun, ZeroMemClass.coe_zero, map_zero, map_zero, map_zero]
  map_add' f g := by
    ext s
    simp only [coeff_toMvPowerSeriesFun, Subalgebra.coe_add, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (toGradedCompletion (summand R fun n => stableSymmetricSubmodule R n)),
      toMvPowerSeriesFun_toGradedCompletion, AlgHom.commutes]

/-- *The coefficients of the power series of an element of the completion*: the coefficient at
{lean}`s` is that of the power series of the component of degree $`|s|`. -/
theorem coeff_toMvPowerSeries (f : CompletedSymmetricFunction R) (s : ℕ →₀ ℕ) :
    MvPowerSeries.coeff s (toMvPowerSeries R f) = MvPowerSeries.coeff s
      (SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff s.degree (f : PowerSeries _))) :=
  coeff_toMvPowerSeriesFun f s

/-- *The homogeneous components of the power series of an element of the completion* are the
power series of its components. -/
@[simp]
theorem homogeneousComponent_toMvPowerSeries (n : ℕ) (f : CompletedSymmetricFunction R) :
    MvPowerSeries.homogeneousComponent n (toMvPowerSeries R f) =
      SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff n (f : PowerSeries _)) := by
  ext s
  rw [MvPowerSeries.coeff_homogeneousComponent, coeff_toMvPowerSeries]
  split_ifs with h
  · rw [h]
  · exact (coeff_toMvPowerSeries_coeff_of_degree_ne f h).symm

/-- *An element of the completion is determined by its power series.* -/
theorem toMvPowerSeries_injective : Function.Injective (toMvPowerSeries R) := fun f g h =>
  ext fun n => SymmetricFunction.toMvPowerSeries_injective <| by
    rw [← homogeneousComponent_toMvPowerSeries, h, homogeneousComponent_toMvPowerSeries]

/-- *The power series map of the completion extends that of $`\Lambda_R`.* -/
@[simp]
theorem toMvPowerSeries_toGradedCompletion (x : SymmetricFunction R) :
    toMvPowerSeries R (toGradedCompletion _ x) = SymmetricFunction.toMvPowerSeries R x :=
  toMvPowerSeriesFun_toGradedCompletion x

/-- *The power series of an element of the completion is symmetric*: it is invariant under every
permutation of the variables $`x_0, x_1, \ldots`. -/
theorem isSymmetric_toMvPowerSeries (f : CompletedSymmetricFunction R) :
    (toMvPowerSeries R f).IsSymmetric := by
  rw [MvPowerSeries.isSymmetric_iff_coeff_mapDomain]
  intro e s
  rw [coeff_toMvPowerSeries, coeff_toMvPowerSeries, Finsupp.degree_mapDomain]
  exact MvPowerSeries.isSymmetric_iff_coeff_mapDomain.mp
    (SymmetricFunction.isSymmetric_toMvPowerSeries _) e s

/-- *The completion is the algebra of symmetric power series*: the image of the power series map
is the subalgebra of the power series in the variables $`\mathbb{N}` that are invariant under every
permutation of the variables. Unlike for $`\Lambda_R`, there is no bound on the degree. -/
theorem range_toMvPowerSeries :
    (toMvPowerSeries R).range = MvPowerSeries.symmetricSubalgebra ℕ R := by
  refine le_antisymm (fun F hF => ?_) fun F hF => ?_
  · obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).mp hF
    exact (MvPowerSeries.mem_symmetricSubalgebra _).mpr (isSymmetric_toMvPowerSeries f)
  -- Each homogeneous component of `F` is symmetric of bounded degree, so it comes from `Λ_R`.
  have h (n : ℕ) : MvPowerSeries.homogeneousComponent n F ∈
      (SymmetricFunction.toMvPowerSeries R).range :=
    SymmetricFunction.mem_range_toMvPowerSeries_iff.mpr
      ⟨((MvPowerSeries.mem_symmetricSubalgebra F).mp hF).homogeneousComponent n, n,
        fun s hs => by rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_right hs.ne']⟩
  choose x hx using fun n => (AlgHom.mem_range _).mp (h n)
  refine (AlgHom.mem_range _).mpr ⟨mk fun n => x n n, MvPowerSeries.ext fun s => ?_⟩
  rw [coeff_toMvPowerSeries, coeff_mk,
    ← SymmetricFunction.homogeneousComponent_toMvPowerSeries, hx,
    MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_homogeneousComponent,
    ite_eq_left rfl, ite_eq_left rfl]

/-! ### Specialization to finitely many variables -/

variable (R) in
/-- *The specialization of the completion to {lean}`d` variables*: the algebra homomorphism
$`\hat{\Lambda}_R \to R[[x_0, \ldots, x_{d-1}]]` sending an element to its power series with the
variables $`x_d, x_{d+1}, \ldots` set to zero
({forward}`TauCeti.CompletedSymmetricFunction.killCompl_toMvPowerSeries`). It extends the
specialization of $`\Lambda_R`
({forward}`TauCeti.CompletedSymmetricFunction.specialization_toGradedCompletion`), and is computed
degree by degree
({forward}`TauCeti.CompletedSymmetricFunction.homogeneousComponent_specialization`). -/
noncomputable def specialization (d : ℕ) :
    CompletedSymmetricFunction R →ₐ[R] MvPowerSeries (Fin d) R :=
  (MvPowerSeries.killCompl Fin.valEmbedding).comp (toMvPowerSeries R)

/-- *The specialization to {lean}`d` variables is the power series with the variables
$`x_d, x_{d+1}, \ldots` set to zero.* -/
theorem killCompl_toMvPowerSeries (d : ℕ) (f : CompletedSymmetricFunction R) :
    MvPowerSeries.killCompl Fin.valEmbedding (toMvPowerSeries R f) = specialization R d f := by
  rw [specialization, AlgHom.comp_apply]

/-- *The specialization of the completion extends that of $`\Lambda_R`.* -/
@[simp]
theorem specialization_toGradedCompletion (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (toGradedCompletion _ x) =
      (SymmetricFunction.specialization R d x : MvPowerSeries (Fin d) R) := by
  rw [← killCompl_toMvPowerSeries, toMvPowerSeries_toGradedCompletion,
    SymmetricFunction.killCompl_toMvPowerSeries]

/-- *The specialization to {lean}`d` variables is computed degree by degree*: the homogeneous
component of degree {lean}`n` of the specialization of {lean}`f` is the specialization of the
component of {lean}`f` of degree {lean}`n`. -/
theorem homogeneousComponent_specialization (n d : ℕ) (f : CompletedSymmetricFunction R) :
    MvPowerSeries.homogeneousComponent n (specialization R d f) =
      (SymmetricFunction.specialization R d (PowerSeries.coeff n (f : PowerSeries _)) :
        MvPowerSeries (Fin d) R) := by
  rw [← killCompl_toMvPowerSeries, ← SymmetricFunction.killCompl_toMvPowerSeries,
    ← homogeneousComponent_toMvPowerSeries, MvPowerSeries.killCompl_homogeneousComponent]

/-- *The specialization to {lean}`d` variables, with the degree recorded by a variable $`t`*:
replacing every $`x_i` by $`x_i t` in the specialization of $`f = \Sigma_n f_n` gives the power
series in $`t` whose coefficient of index $`n` is the specialization of $`f_n`. -/
theorem homogeneousComponentSeries_specialization (d : ℕ) (f : CompletedSymmetricFunction R) :
    MvPowerSeries.homogeneousComponentSeries (Fin d) R (specialization R d f) =
      PowerSeries.mk fun n =>
        (SymmetricFunction.specialization R d (PowerSeries.coeff n (f : PowerSeries _)) :
          MvPowerSeries (Fin d) R) := by
  ext1 n
  rw [MvPowerSeries.coeff_homogeneousComponentSeries, homogeneousComponent_specialization,
    PowerSeries.coeff_mk]

/-- *A criterion for the product of the specialization of a formal sum with a power series*: in
{lean}`d` variables, $`\Sigma_n a_n` specializes to a power series whose product with {lean}`P` is
{lean}`Q` exactly when this holds with the degree recorded by a variable $`t`, that is, when the
product of $`\Sigma_n a_n t^n` and $`\Sigma_n P_n t^n` is $`\Sigma_n Q_n t^n`, for $`P_n` and $`Q_n`
the homogeneous components. -/
theorem specialization_mk_mul_eq_iff {d : ℕ} {a : ∀ n, stableSymmetricSubmodule R n}
    {P Q : MvPowerSeries (Fin d) R} :
    specialization R d (mk a) * P = Q ↔
      PowerSeries.mk (fun n =>
        ((stableSymmetricProj R n d (a n) : MvPolynomial (Fin d) R) : MvPowerSeries (Fin d) R)) *
          MvPowerSeries.homogeneousComponentSeries (Fin d) R P =
        MvPowerSeries.homogeneousComponentSeries (Fin d) R Q := by
  rw [← MvPowerSeries.homogeneousComponentSeries_injective.eq_iff, map_mul,
    homogeneousComponentSeries_specialization]
  simp only [coeff_mk, SymmetricFunction.specialization_of]

/-- *A criterion for the specialization of a formal sum*: if, in {lean}`d` variables, each $`f_n` is
the homogeneous component of degree $`n` of a polynomial {lean}`p`, then $`\Sigma_n f_n` specializes
to {lean}`p`. -/
theorem specialization_mk_eq_coe {d : ℕ} {f : ∀ n, stableSymmetricSubmodule R n}
    {p : MvPolynomial (Fin d) R}
    (h : ∀ n, (stableSymmetricProj R n d (f n) : MvPolynomial (Fin d) R) =
      MvPolynomial.homogeneousComponent n p) :
    specialization R d (mk f) = p := by
  ext t
  have key := congrArg (MvPowerSeries.coeff t)
    (homogeneousComponent_specialization t.degree d (mk f))
  rw [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left rfl, coeff_mk,
    SymmetricFunction.specialization_of, h] at key
  rw [key, MvPolynomial.coeff_coe, MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl,
    MvPolynomial.coeff_coe]

/-- *The specialization of $`\Sigma_n c^n e_n` to {lean}`d` variables is $`\prod_i (1 + c x_i)`.* -/
theorem specialization_mk_pow_smul_stableEsymm (d : ℕ) (c : R) :
    specialization R d (mk fun n => c ^ n • stableEsymm R n) =
      ((∏ i : Fin d, (1 + MvPolynomial.C c * MvPolynomial.X i) : MvPolynomial (Fin d) R) :
        MvPowerSeries (Fin d) R) := by
  refine specialization_mk_eq_coe fun n => ?_
  -- Expand the product as `∑_(k ≤ d) cᵏ eₖ` and keep the homogeneous term of degree `n`.
  have hprod : ∏ i : Fin d, (1 + MvPolynomial.C c * MvPolynomial.X i) =
      ∑ k ∈ range (d + 1), c ^ k • MvPolynomial.esymm (Fin d) R k := by
    rw [prod_one_add_mul_eq_sum_esymm, Fintype.card_fin]
    refine sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, mul_comm, map_pow]
    -- Evaluating `eₖ` at the variables themselves gives back `eₖ`.
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      ← MvPolynomial.esymm_eq_multiset_esymm]
  rw [hprod, map_sum]
  by_cases hn : n < d + 1
  · simp [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_esymm _), hn]
  · simp [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_esymm _), hn,
      MvPolynomial.esymm_eq_zero_of_card_lt (σ := Fin d) (R := R) (k := n) (by simp; omega)]

/-- *The specialization of $`\Sigma_n e_n` to {lean}`d` variables is $`\prod_i (1 + x_i)`.* -/
theorem specialization_esymmSum (d : ℕ) :
    specialization R d (esymmSum R) =
      ((∏ i : Fin d, (1 + MvPolynomial.X i) : MvPolynomial (Fin d) R) :
        MvPowerSeries (Fin d) R) := by
  simpa [esymmSum_def] using specialization_mk_pow_smul_stableEsymm (R := R) d 1

end CompletedSymmetricFunction

end CommSemiring

/-! ### Change of coefficients -/

namespace CompletedSymmetricFunction

section Map

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] (f : R →+* S)
  (g : S →+* T)

/-- Changing coefficients preserves degrees, as a graded ring homomorphism of $`\Lambda`. -/
private noncomputable def mapGradedRingHom :
    summand R (fun n => stableSymmetricSubmodule R n) →+*ᵍ
      summand S (fun n => stableSymmetricSubmodule S n) where
  toRingHom := SymmetricFunction.map f
  map_mem {n x} hx := by
    obtain ⟨y, rfl⟩ := mem_summand.mp hx
    rw [SymmetricFunction.map_of]
    exact of_mem_summand n _

private theorem mapGradedRingHom_apply (x : SymmetricFunction R) :
    mapGradedRingHom f x = SymmetricFunction.map f x := by
  rw [mapGradedRingHom, GradedRingHom.coe_mk]

/-- *Change of coefficients on the completion*: the ring homomorphism from $`\hat{\Lambda}_R` to
$`\hat{\Lambda}_S` changing the coefficients of each component
({forward}`TauCeti.CompletedSymmetricFunction.coeff_map`). -/
noncomputable def map : CompletedSymmetricFunction R →+* CompletedSymmetricFunction S :=
  (mapGradedRingHom f).mapGradedCompletion

/-- *Change of coefficients acts degree by degree.* -/
@[simp]
theorem coeff_map (x : CompletedSymmetricFunction R) (n : ℕ) :
    PowerSeries.coeff n (map f x : PowerSeries (SymmetricFunction S)) =
      SymmetricFunction.map f (PowerSeries.coeff n (x : PowerSeries (SymmetricFunction R))) := by
  simp [map, mapGradedRingHom_apply]

/-- *Change of coefficients on the completion extends that of $`\Lambda_R`.* -/
@[simp]
theorem map_toGradedCompletion (x : SymmetricFunction R) :
    map f (toGradedCompletion _ x) = toGradedCompletion _ (SymmetricFunction.map f x) := by
  rw [map, GradedRingHom.mapGradedCompletion_toGradedCompletion, mapGradedRingHom_apply]

/-- Changing coefficients along the identity is the identity. -/
@[simp]
theorem map_id : map (RingHom.id R) = RingHom.id (CompletedSymmetricFunction R) := by
  have h : mapGradedRingHom (RingHom.id R) = GradedRingHom.id _ :=
    GradedRingHom.ext fun x => by
      rw [mapGradedRingHom_apply, SymmetricFunction.map_id, RingHom.id_apply,
        GradedRingHom.id_apply]
  rw [map, h, GradedRingHom.mapGradedCompletion_id]

/-- Changing coefficients along {lean}`f` and then along {lean}`g` is changing them along
{lean}`g.comp f`. -/
@[simp]
theorem map_map (x : CompletedSymmetricFunction R) : map g (map f x) = map (g.comp f) x := by
  have h : mapGradedRingHom (g.comp f) = (mapGradedRingHom g).comp (mapGradedRingHom f) :=
    GradedRingHom.ext fun x => by
      rw [GradedRingHom.comp_apply, mapGradedRingHom_apply, mapGradedRingHom_apply,
        mapGradedRingHom_apply, SymmetricFunction.map_map]
  simp only [map, h, GradedRingHom.mapGradedCompletion_comp, RingHom.comp_apply]

/-- *Change of coefficients of a formal sum* changes the coefficients of each term. -/
@[simp]
theorem map_mk (x : ∀ n, stableSymmetricSubmodule R n) :
    map f (mk x) = mk fun n => stableSymmetricMap f n (x n) :=
  ext fun n => by
    rw [coeff_map, coeff_mk, coeff_mk, SymmetricFunction.map_of]

/-- *Changing coefficients fixes $`\Omega`.* -/
@[simp]
theorem map_hsymmSum : map f (hsymmSum R) = hsymmSum S := by
  simp [hsymmSum_def, stableSymmetricMap_stableHsymm]

/-- *Changing coefficients fixes $`\Sigma_n e_n`.* -/
@[simp]
theorem map_esymmSum : map f (esymmSum R) = esymmSum S := by
  simp [esymmSum_def, stableSymmetricMap_stableEsymm]

/-- *The power series of an element of the completion is natural in the coefficients.* -/
@[simp]
theorem toMvPowerSeries_map (x : CompletedSymmetricFunction R) :
    toMvPowerSeries S (map f x) = MvPowerSeries.map f (toMvPowerSeries R x) := by
  ext s
  rw [MvPowerSeries.coeff_map, coeff_toMvPowerSeries, coeff_toMvPowerSeries, coeff_map,
    SymmetricFunction.toMvPowerSeries_map, MvPowerSeries.coeff_map]

/-- *The specialization of the completion is natural in the coefficients.* -/
@[simp]
theorem specialization_map (d : ℕ) (x : CompletedSymmetricFunction R) :
    specialization S d (map f x) = MvPowerSeries.map f (specialization R d x) := by
  rw [← killCompl_toMvPowerSeries, toMvPowerSeries_map, MvPowerSeries.killCompl_map,
    killCompl_toMvPowerSeries]

end Map

/-! ### The involution $`\omega` and the inverse of $`\Omega` -/

section Omega

variable {R : Type*} [CommRing R]

variable (R) in
/-- The involution $`\omega` preserves degrees, as a graded ring homomorphism of $`\Lambda`. -/
private noncomputable def omegaGradedRingHom :
    summand R (fun n => stableSymmetricSubmodule R n) →+*ᵍ
      summand R (fun n => stableSymmetricSubmodule R n) where
  toRingHom := (SymmetricFunction.omega R : SymmetricFunction R →+* SymmetricFunction R)
  map_mem {n x} hx := by
    obtain ⟨y, rfl⟩ := mem_summand.mp hx
    rw [RingHom.coe_coe, SymmetricFunction.omega_of]
    exact of_mem_summand n _

private theorem omegaGradedRingHom_apply (x : SymmetricFunction R) :
    omegaGradedRingHom R x = SymmetricFunction.omega R x := by
  rw [omegaGradedRingHom, GradedRingHom.coe_mk, RingHom.coe_coe]

private theorem mapGradedCompletion_omegaGradedRingHom_comp_self :
    (omegaGradedRingHom R).mapGradedCompletion.comp (omegaGradedRingHom R).mapGradedCompletion =
      RingHom.id (CompletedSymmetricFunction R) := by
  have h : (omegaGradedRingHom R).comp (omegaGradedRingHom R) = GradedRingHom.id _ :=
    GradedRingHom.ext fun x => by
      rw [GradedRingHom.comp_apply, omegaGradedRingHom_apply, omegaGradedRingHom_apply,
        SymmetricFunction.omega_omega, GradedRingHom.id_apply]
  rw [← GradedRingHom.mapGradedCompletion_comp, h, GradedRingHom.mapGradedCompletion_id]

variable (R) in
/-- *The involution $`\omega` of the completion*: the algebra automorphism of $`\hat{\Lambda}_R`
applying the involution $`\omega` of $`\Lambda_R` to each component
({forward}`TauCeti.CompletedSymmetricFunction.coeff_omega`). It exchanges $`\Omega = \Sigma_n h_n`
and $`\Sigma_n e_n` ({forward}`TauCeti.CompletedSymmetricFunction.omega_hsymmSum`). -/
noncomputable def omega : CompletedSymmetricFunction R ≃ₐ[R] CompletedSymmetricFunction R :=
  AlgEquiv.ofCommutes (RingEquiv.ofRingHom (omegaGradedRingHom R).mapGradedCompletion
    (omegaGradedRingHom R).mapGradedCompletion
    mapGradedCompletion_omegaGradedRingHom_comp_self
    mapGradedCompletion_omegaGradedRingHom_comp_self) fun r => by
  rw [RingEquiv.ofRingHom_apply, ← AlgHom.commutes (toGradedCompletion _),
    GradedRingHom.mapGradedCompletion_toGradedCompletion, omegaGradedRingHom_apply,
    AlgEquiv.commutes]

/-- *The involution $`\omega` acts degree by degree.* -/
@[simp]
theorem coeff_omega (f : CompletedSymmetricFunction R) (n : ℕ) :
    PowerSeries.coeff n (omega R f : PowerSeries (SymmetricFunction R)) =
      SymmetricFunction.omega R (PowerSeries.coeff n (f : PowerSeries (SymmetricFunction R))) := by
  simp [omega, omegaGradedRingHom_apply]

/-- *The involution $`\omega` of the completion extends that of $`\Lambda_R`.* -/
@[simp]
theorem omega_toGradedCompletion (x : SymmetricFunction R) :
    omega R (toGradedCompletion _ x) = toGradedCompletion _ (SymmetricFunction.omega R x) := by
  rw [omega, AlgEquiv.ofCommutes_apply, RingEquiv.ofRingHom_apply,
    GradedRingHom.mapGradedCompletion_toGradedCompletion, omegaGradedRingHom_apply]

/-- *$`\omega` is an involution of the completion.* -/
@[simp]
theorem omega_omega (f : CompletedSymmetricFunction R) : omega R (omega R f) = f :=
  ext fun n => by
    rw [coeff_omega, coeff_omega, SymmetricFunction.omega_omega]

/-- *$`\omega` of the completion is its own inverse.* -/
@[simp]
theorem omega_symm : (omega R).symm = omega R :=
  AlgEquiv.ext fun f => (AlgEquiv.symm_apply_eq _).mpr (omega_omega f).symm

/-- *$`\omega` of a formal sum* applies $`\omega` to each term. -/
@[simp]
theorem omega_mk (f : ∀ n, stableSymmetricSubmodule R n) :
    omega R (mk f) = mk fun n => stableOmega R n (f n) :=
  ext fun n => by
    rw [coeff_omega, coeff_mk, coeff_mk, SymmetricFunction.omega_of]

/-- *$`\omega \Omega = \Sigma_n e_n`.* -/
@[simp]
theorem omega_hsymmSum : omega R (hsymmSum R) = esymmSum R := by
  simp [hsymmSum_def, esymmSum_def]

/-- *$`\omega(\Sigma_n e_n) = \Omega`.* -/
@[simp]
theorem omega_esymmSum : omega R (esymmSum R) = hsymmSum R := by
  rw [← omega_hsymmSum, omega_omega]

/-- *Changing coefficients commutes with the involution $`\omega` of the completion.* -/
@[simp]
theorem map_omega {S : Type*} [CommRing S] (f : R →+* S) (x : CompletedSymmetricFunction R) :
    map f (omega R x) = omega S (map f x) :=
  ext fun n => by
    rw [coeff_map, coeff_omega, coeff_omega, coeff_map, SymmetricFunction.map_omega]

/-- *$`\Omega \cdot \Sigma_n (-1)^n e_n = 1`* in the completion: in degree $`m` this is the relation
$`\Sigma_{i + j = m} h_i (-1)^j e_j = \delta_{m_0}`. In particular $`\Omega` is a unit. -/
theorem hsymmSum_mul_mk_neg_one_pow_smul_stableEsymm :
    hsymmSum R * mk (fun n => (-1 : R) ^ n • stableEsymm R n) = 1 :=
  ext fun m => by
    rw [Subalgebra.coe_mul, PowerSeries.coeff_mul, Subalgebra.coe_one, PowerSeries.coeff_one,
      ← SymmetricFunction.sum_antidiagonal_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm]
    refine sum_congr rfl fun p _ => ?_
    simp [DirectSum.of_smul, Algebra.smul_def]

/-- *In {lean}`d` variables, $`\Omega` is the inverse of $`\prod_i (1 - x_i)`.* -/
theorem specialization_hsymmSum_mul_prod_one_sub_X (d : ℕ) :
    specialization R d (hsymmSum R) *
      ((∏ i : Fin d, (1 - MvPolynomial.X i) : MvPolynomial (Fin d) R) :
        MvPowerSeries (Fin d) R) = 1 := by
  have h := congrArg (specialization R d) (hsymmSum_mul_mk_neg_one_pow_smul_stableEsymm (R := R))
  rw [map_mul, map_one, specialization_mk_pow_smul_stableEsymm] at h
  simpa [sub_eq_add_neg] using h

end Omega

end CompletedSymmetricFunction

section CommRing

variable {R : Type*} [CommRing R]

namespace CompletedSymmetricFunction

/-- *The unit criterion through the power series*: an element of the completion is a unit
exactly when the constant term of its power series is a unit. -/
theorem isUnit_iff_isUnit_constantCoeff {f : CompletedSymmetricFunction R} :
    IsUnit f ↔ IsUnit (MvPowerSeries.constantCoeff (toMvPowerSeries R f)) := by
  refine ⟨fun h => (h.map (toMvPowerSeries R)).map MvPowerSeries.constantCoeff, fun h => ?_⟩
  obtain ⟨u, hu⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr h
  -- The inverse power series is symmetric, so it comes from the completion.
  have hinv : (↑u⁻¹ : MvPowerSeries ℕ R) ∈ (toMvPowerSeries R).range := by
    rw [range_toMvPowerSeries, MvPowerSeries.mem_symmetricSubalgebra]
    have hf := isSymmetric_toMvPowerSeries f
    rw [← hu] at hf
    exact hf.of_mul_eq_one u.mul_inv
  obtain ⟨g, hg⟩ := (AlgHom.mem_range _).mp hinv
  refine IsUnit.of_mul_eq_one g (toMvPowerSeries_injective ?_)
  rw [map_mul, hg, ← hu, u.mul_inv, map_one]

/-- *The unit criterion*: an element of the completion is a unit exactly when its component of
degree $`0` is a unit of $`\Lambda_R`. -/
theorem isUnit_iff_isUnit_coeff_zero {f : CompletedSymmetricFunction R} :
    IsUnit f ↔ IsUnit (PowerSeries.coeff 0 (f : PowerSeries (SymmetricFunction R))) := by
  have h : SymmetricFunction.toMvPowerSeries R (PowerSeries.coeff 0 (f : PowerSeries _)) =
      MvPowerSeries.C (MvPowerSeries.constantCoeff (toMvPowerSeries R f)) := by
    rw [← homogeneousComponent_toMvPowerSeries, MvPowerSeries.homogeneousComponent_zero]
  rw [isUnit_iff_isUnit_constantCoeff]
  refine ⟨fun hc => ?_, fun hu => ?_⟩
  · have hof : PowerSeries.coeff 0 (f : PowerSeries (SymmetricFunction R)) =
        algebraMap R _ (MvPowerSeries.constantCoeff (toMvPowerSeries R f)) :=
      SymmetricFunction.toMvPowerSeries_injective <| by
        rw [h, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap]
    rw [hof]
    exact hc.map _
  · simpa only [h, MvPowerSeries.constantCoeff_C] using
      (hu.map (SymmetricFunction.toMvPowerSeries R)).map MvPowerSeries.constantCoeff

/-! ### The exponential -/

/-- As a power series over $`\Lambda_R`, the formal sum $`\Sigma_{k \ge 1} c_k p_k` is
$`\Sigma_{k \ge 1} c_k p_k t^k`, the form in which the exponential relations for $`H(t)` and $`E(t)`
are stated. -/
private theorem coe_mk_smul_stablePsum (c : ℕ → R) :
    (mk (fun k => if hk : k = 0 then 0 else c k • stablePsum R hk) :
        PowerSeries (SymmetricFunction R)) =
      PowerSeries.mk fun k => c k • SymmetricFunction.psumOrZero R k :=
  PowerSeries.ext fun k => by
    rw [coeff_mk, PowerSeries.coeff_mk]
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*, DirectSum.of_smul]

/-- Change of coefficients keeps an element substitutable. -/
theorem hasSubst_map {S : Type*} [CommRing S] (f : R →+* S) {g : CompletedSymmetricFunction R}
    (hg : PowerSeries.HasSubst (g : PowerSeries (SymmetricFunction R))) :
    PowerSeries.HasSubst (map f g : PowerSeries (SymmetricFunction S)) :=
  GradedRingHom.hasSubst_mapGradedCompletion _ hg

/-- The involution $`\omega` keeps an element substitutable. -/
theorem hasSubst_omega {g : CompletedSymmetricFunction R}
    (hg : PowerSeries.HasSubst (g : PowerSeries (SymmetricFunction R))) :
    PowerSeries.HasSubst (omega R g : PowerSeries (SymmetricFunction R)) :=
  GradedRingHom.hasSubst_mapGradedCompletion _ hg

variable [Algebra ℚ R]

/-- *Change of coefficients commutes with the exponential.* -/
@[simp]
theorem map_exp {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (g : CompletedSymmetricFunction R)
    (hg : PowerSeries.HasSubst (g : PowerSeries (SymmetricFunction R))) :
    map f (gradedCompletion.exp g hg) = gradedCompletion.exp (map f g) (hasSubst_map f hg) :=
  GradedRingHom.mapGradedCompletion_exp _ g hg

/-- *The involution $`\omega` commutes with the exponential.* -/
@[simp]
theorem omega_exp (g : CompletedSymmetricFunction R)
    (hg : PowerSeries.HasSubst (g : PowerSeries (SymmetricFunction R))) :
    omega R (gradedCompletion.exp g hg) = gradedCompletion.exp (omega R g) (hasSubst_omega hg) :=
  GradedRingHom.mapGradedCompletion_exp _ g hg

/-- *$`\Omega = \exp (\Sigma_{k \ge 1} p_k / k)`* in the completion over a $`\mathbb{Q}`-algebra. -/
theorem hsymmSum_eq_exp :
    hsymmSum R = gradedCompletion.exp (mk fun k => if hk : k = 0 then 0 else
      algebraMap ℚ R (k : ℚ)⁻¹ • stablePsum R hk) (.of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp)) :=
  Subtype.ext <| by
    rw [coe_hsymmSum, gradedCompletion.coe_exp, coe_mk_smul_stablePsum,
      SymmetricFunction.hsymmSeries_eq_subst_exp]

/-- *$`\omega \Omega = \Sigma_n e_n = \exp (\Sigma_{k \ge 1} (-1)^{k - 1} p_k / k)`* in the
completion over a $`\mathbb{Q}`-algebra. -/
theorem esymmSum_eq_exp :
    esymmSum R = gradedCompletion.exp (mk fun k => if hk : k = 0 then 0 else
      algebraMap ℚ R ((-1) ^ (k + 1) / k) • stablePsum R hk) (.of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp)) :=
  Subtype.ext <| by
    rw [coe_esymmSum, gradedCompletion.coe_exp, coe_mk_smul_stablePsum,
      SymmetricFunction.esymmSeries_eq_subst_exp]

end CompletedSymmetricFunction

end CommRing

end TauCeti
