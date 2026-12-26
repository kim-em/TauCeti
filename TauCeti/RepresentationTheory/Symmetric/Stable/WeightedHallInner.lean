/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
import scripts.DocRoles

set_option doc.verso true

/-!
# Deformations of the Hall inner product by power-sum weights

Over a $`\mathbb{Q}`-algebra $`R` the power-sum products $`p_{\mu}`, over all partitions $`\mu` of
all degrees, form a basis of the ring $`\Lambda_R` of symmetric functions
({name}`TauCeti.SymmetricFunction.psumPartBasis`), and the Hall inner product is diagonal in it,
$`\langle p_\mu, p_\nu\rangle = \delta_{\mu\nu} z_\mu`
({name}`TauCeti.SymmetricFunction.hallInner_psumPartBasis`). For a weight $`c : \mathbb{N} \to R` on
the part sizes, {forward}`TauCeti.SymmetricFunction.weightedHallInner` applied to $`R` and $`c` is
the symmetric bilinear form on $`\Lambda_R` with

$`\langle p_\mu, p_\nu\rangle_c = \delta_{\mu\nu} z_\mu \prod_i c(\mu_i)`.

It is the weighted bilinear form {name}`Module.Basis.weightedToDual` of the power-sum basis, and
depends only on the weights $`c(r)` of the positive part sizes $`r`. The constant weight $`1` gives
back the Hall inner product, and symmetric functions of different degrees stay orthogonal. If every
weight $`c(r)`, $`r \ge 1`, is a non-zero-divisor the form is nondegenerate, and over a linearly
ordered ring it is positive definite when the weights are positive.

Two weights give the scalar products of Macdonald's theory:

* {forward}`TauCeti.SymmetricFunction.macdonaldHallInner` applied to $`F`, $`q` and $`t`, over a
  field $`F` of characteristic zero, for $`c(r) = (1 - q^r) / (1 - t^r)` (when $`t^r = 1` the
  convention $`x / 0 = 0` makes the weight $`c(r)` zero). For generic $`q` and $`t`, for instance
  over $`\mathbb{Q}(q, t)`, it is Macdonald's scalar product
  $`\langle p_\lambda, p_\mu\rangle_{q,t}`, for which the Macdonald functions $`P_\lambda(q, t)` are
  orthogonal. It is nondegenerate when neither $`q` nor $`t` is a root of unity, it is the Hall
  inner product for $`q = t` when $`q` is not a root of unity, and over a linearly ordered field it
  is positive definite when $`|q| < 1` and $`|t| < 1`.
* {forward}`TauCeti.SymmetricFunction.jackHallInner` applied to $`R` and $`\alpha`, for the
  constant weight $`c(r) = \alpha`:
  $`\langle p_\lambda, p_\mu\rangle_\alpha = \delta_{\lambda\mu} z_\lambda \alpha^{\ell(\lambda)}`.
  For generic $`\alpha`, for instance over $`\mathbb{Q}(\alpha)`, the Jack functions
  $`P_\lambda^{(\alpha)}` are orthogonal for it. It is nondegenerate when $`\alpha` is a
  non-zero-divisor and positive definite for $`\alpha > 0`.

In the {tactic}`simp` normal form the power-sum products are written
$`of_n(\operatorname{stablePsumPart}(R, \mu))`, and the values of the forms on them are given by
{forward}`TauCeti.SymmetricFunction.weightedHallInner_of_stablePsumPart_of_stablePsumPart` in a
single degree and by {forward}`TauCeti.SymmetricFunction.weightedHallInner_of_of_of_ne` across
different degrees.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.weightedHallInner` applied to $`R` and $`c`: the form
  $`\langle p_\mu, p_\nu\rangle_c = \delta_{\mu\nu} z_\mu \prod_i c(\mu_i)`.
* {forward}`TauCeti.SymmetricFunction.macdonaldHallInner` applied to $`F`, $`q` and $`t`: the
  $`(q, t)`-scalar product.
* {forward}`TauCeti.SymmetricFunction.jackHallInner` applied to $`R` and $`\alpha`: the
  $`\alpha`-scalar product.

## Main results

* {forward}`TauCeti.SymmetricFunction.weightedHallInner_psumPartBasis`,
  {forward}`TauCeti.SymmetricFunction.weightedHallInner_of_stablePsumPart_of_stablePsumPart`: the
  power sums are orthogonal, with $`\langle p_\mu, p_\mu\rangle_c = z_\mu \prod_i c(\mu_i)`.
* {forward}`TauCeti.SymmetricFunction.weightedHallInner_of_of_of_ne`: symmetric functions of
  different degrees are orthogonal.
* {forward}`TauCeti.SymmetricFunction.weightedHallInner_of_stablePsum_of_stablePsum`:
  $`\langle p_m, p_n\rangle_c = \delta_{mn} n c(n)`.
* {forward}`TauCeti.SymmetricFunction.weightedHallInner_congr`: the form depends only on the weights
  of positive part sizes.
* {forward}`TauCeti.SymmetricFunction.weightedHallInner_one`: the weight $`1` gives the Hall inner
  product.
* {forward}`TauCeti.SymmetricFunction.isSymm_weightedHallInner`,
  {forward}`TauCeti.SymmetricFunction.nondegenerate_weightedHallInner`,
  {forward}`TauCeti.SymmetricFunction.posDef_toQuadraticMap_weightedHallInner`: the form is
  symmetric, nondegenerate for non-zero-divisor weights, and positive definite for positive weights.
* {forward}`TauCeti.SymmetricFunction.macdonaldHallInner_of_stablePsumPart_of_stablePsumPart`,
  {forward}`TauCeti.SymmetricFunction.macdonaldHallInner_of_of_of_ne`:
  $`\langle p_\lambda, p_\mu\rangle_{q,t} = \delta_{\lambda\mu} z_\lambda \prod_i (1 - q^{\lambda_i}) / (1 - t^{\lambda_i})`,
  and different degrees are orthogonal.
* {forward}`TauCeti.SymmetricFunction.macdonaldHallInner_eq_hallInner`:
  $`\langle\cdot, \cdot\rangle_{q,q}` is the Hall inner product when $`q` is not a root of unity.
* {forward}`TauCeti.SymmetricFunction.isSymm_macdonaldHallInner`,
  {forward}`TauCeti.SymmetricFunction.nondegenerate_macdonaldHallInner`,
  {forward}`TauCeti.SymmetricFunction.posDef_toQuadraticMap_macdonaldHallInner`: the
  $`(q, t)`-scalar product is symmetric, nondegenerate when neither $`q` nor $`t` is a root of
  unity, and positive definite for $`|q| < 1` and $`|t| < 1`.
* {forward}`TauCeti.SymmetricFunction.jackHallInner_of_stablePsumPart_of_stablePsumPart`,
  {forward}`TauCeti.SymmetricFunction.jackHallInner_of_of_of_ne`,
  {forward}`TauCeti.SymmetricFunction.jackHallInner_one`:
  $`\langle p_\lambda, p_\mu\rangle_\alpha = \delta_{\lambda\mu} z_\lambda \alpha^{\ell(\lambda)}`,
  different degrees are orthogonal, and the value $`\alpha = 1` is the Hall inner product.
* {forward}`TauCeti.SymmetricFunction.isSymm_jackHallInner`,
  {forward}`TauCeti.SymmetricFunction.nondegenerate_jackHallInner`,
  {forward}`TauCeti.SymmetricFunction.posDef_toQuadraticMap_jackHallInner`: the $`\alpha`-scalar
  product is symmetric, nondegenerate when $`\alpha` is a non-zero-divisor, and positive definite
  for $`\alpha > 0`.

## Implementation notes

The form is {name}`Module.Basis.weightedToDual` of {name}`TauCeti.SymmetricFunction.psumPartBasis`
$`R` for the weights $`\mu \mapsto z_\mu \prod_i c(\mu_i)`, so its symmetry, nondegeneracy and
positivity are those of {name}`Module.Basis.weightedToDual`; what is specific to the symmetric
functions is that these weights are non-zero-divisors or positive. The pairing of single power sums
follows {name}`TauCeti.SymmetricFunction.hallInner_of_stablePsum_of_stablePsum`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter VI,
  Section 1: the scalar product
  $`\langle p_\lambda, p_\mu\rangle_{q,t} = \delta_{\lambda\mu} z_\lambda \prod_i (1 - q^{\lambda_i}) / (1 - t^{\lambda_i})`
  and its specialization $`q = t` to the Hall inner product; Section 10: the scalar product
  $`\langle p_\lambda, p_\mu\rangle_\alpha = \delta_{\lambda\mu} z_\lambda \alpha^{\ell(\lambda)}`
  of the Jack functions.
-/

public section

namespace TauCeti

namespace SymmetricFunction

open DirectSum

/-! ### The form for a general weight -/

section Weighted

variable (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- *The Hall inner product with power-sum weights {lean}`c`*: the bilinear form on $`\Lambda_R` in
which the power-sum products are orthogonal with
$`\langle p_\mu, p_\mu\rangle_c = z_\mu \prod_i c(\mu_i)`
({forward}`TauCeti.SymmetricFunction.weightedHallInner_psumPartBasis`). The weight $`1` gives the
Hall inner product ({forward}`TauCeti.SymmetricFunction.weightedHallInner_one`). -/
noncomputable def weightedHallInner (c : ℕ → R) : LinearMap.BilinForm R (SymmetricFunction R) :=
  (psumPartBasis R).weightedToDual fun μ => (zPart μ.2 : R) * (μ.2.parts.map c).prod

/-- The weighted Hall inner product is the weighted bilinear form of the power-sum basis, for the
weights $`\mu \mapsto z_\mu \prod_i c(\mu_i)`. -/
theorem weightedHallInner_def (c : ℕ → R) :
    weightedHallInner R c =
      (psumPartBasis R).weightedToDual fun μ => (zPart μ.2 : R) * (μ.2.parts.map c).prod :=
  (rfl)

variable {R}

/-- *Pairing with a power-sum product on the right reads off a weighted power-sum coordinate*:
$`\langle x, p_\nu\rangle_c = z_\nu \prod_i c(\nu_i) x_\nu`, where $`x_{\nu}` is the coordinate of
{lean}`x` at $`p_{\nu}`. -/
theorem weightedHallInner_psumPartBasis_right (c : ℕ → R) (x : SymmetricFunction R)
    (ν : Σ n : ℕ, n.Partition) :
    weightedHallInner R c x (psumPartBasis R ν) =
      (zPart ν.2 : R) * (ν.2.parts.map c).prod * (psumPartBasis R).repr x ν :=
  (psumPartBasis R).weightedToDual_apply_left _ x ν

/-- *The power-sum basis is orthogonal for the weighted form*:
$`\langle p_\mu, p_\nu\rangle_c = \delta_{\mu\nu} z_\mu \prod_i c(\mu_i)`. It is not a
{tactic}`simp` lemma, since {name}`TauCeti.SymmetricFunction.psumPartBasis_apply` rewrites its left
side; the {tactic}`simp` form is
{forward}`TauCeti.SymmetricFunction.weightedHallInner_of_stablePsumPart_of_stablePsumPart`. -/
theorem weightedHallInner_psumPartBasis (c : ℕ → R) (μ ν : Σ n : ℕ, n.Partition) :
    weightedHallInner R c (psumPartBasis R μ) (psumPartBasis R ν) =
      if μ = ν then (zPart μ.2 : R) * (μ.2.parts.map c).prod else 0 :=
  (psumPartBasis R).weightedToDual_apply _ μ ν

/-- *The power sums of degree {lean}`n` are orthogonal for the weighted form*:
$`\langle p_\mu, p_\nu\rangle_c = \delta_{\mu\nu} z_\mu \prod_i c(\mu_i)` for partitions {lean}`μ`
and {lean}`ν` of {lean}`n`. -/
@[simp]
theorem weightedHallInner_of_stablePsumPart_of_stablePsumPart (c : ℕ → R) (μ ν : n.Partition) :
    weightedHallInner R c (of _ n (stablePsumPart R μ)) (of _ n (stablePsumPart R ν)) =
      if μ = ν then (zPart μ : R) * (μ.parts.map c).prod else 0 := by
  simpa using weightedHallInner_psumPartBasis c ⟨n, μ⟩ ⟨n, ν⟩

/-- *The weighted form is symmetric*: $`\langle x, y\rangle_c = \langle y, x\rangle_c`. -/
theorem weightedHallInner_comm (c : ℕ → R) (x y : SymmetricFunction R) :
    weightedHallInner R c x y = weightedHallInner R c y x :=
  (psumPartBasis R).weightedToDual_comm _ x y

/-- *The weighted form is a symmetric bilinear form.* -/
theorem isSymm_weightedHallInner (c : ℕ → R) : (weightedHallInner R c).IsSymm :=
  (psumPartBasis R).isSymm_weightedToDual _

/-- *The weighted form depends only on the weights of positive part sizes*: the parts of a
partition are positive, so the value {lean}`c 0` is never used. -/
theorem weightedHallInner_congr {c c' : ℕ → R} (h : ∀ r, 0 < r → c r = c' r) :
    weightedHallInner R c = weightedHallInner R c' := by
  simp only [weightedHallInner_def]
  refine congrArg _ (funext fun μ => ?_)
  rw [Multiset.map_congr rfl fun r hr => h r (μ.2.parts_pos hr)]

/-- *The weight $`1` gives the Hall inner product*: both forms have
$`\langle p_\mu, p_\nu\rangle = \delta_{\mu\nu} z_\mu`. -/
@[simp]
theorem weightedHallInner_one : weightedHallInner R (fun _ => 1) = hallInner R :=
  LinearMap.BilinForm.ext_basis (psumPartBasis R) fun μ ν => by
    rw [weightedHallInner_psumPartBasis, hallInner_psumPartBasis]
    simp

/-- *Symmetric functions of different degrees are orthogonal for the weighted form.* -/
@[simp]
theorem weightedHallInner_of_of_of_ne (c : ℕ → R) {m : ℕ} (h : n ≠ m)
    (f : stableSymmetricSubmodule R n) (g : stableSymmetricSubmodule R m) :
    weightedHallInner R c (of _ n f) (of _ m g) = 0 := by
  have key (μ : n.Partition) (ν : m.Partition) : weightedHallInner R c
      (lof R ℕ _ n (stablePsumPart R μ)) (lof R ℕ _ m (stablePsumPart R ν)) = 0 := by
    have hμν : (⟨n, μ⟩ : Σ n : ℕ, n.Partition) ≠ ⟨m, ν⟩ := fun e => h (congrArg Sigma.fst e)
    simpa [ite_eq_right hμν, lof_eq_of] using weightedHallInner_psumPartBasis c ⟨n, μ⟩ ⟨m, ν⟩
  rw [eq_sum_smul_stablePsumPart f, eq_sum_smul_stablePsumPart g, ← lof_eq_of R, ← lof_eq_of R]
  simp [key]

/-- *The single power sums are orthogonal for the weighted form*:
$`\langle p_m, p_n\rangle_c = \delta_{mn} n c(n)` for positive {lean}`m` and {lean}`n`, since
$`z_{(n)} = n`. -/
theorem weightedHallInner_of_stablePsum_of_stablePsum (c : ℕ → R) {m : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) :
    weightedHallInner R c (of _ m (stablePsum R hm)) (of _ n (stablePsum R hn)) =
      if m = n then (n : R) * c n else 0 := by
  split_ifs with h
  · subst h
    rw [← stablePsumPart_indiscrete R hm, weightedHallInner_of_stablePsumPart_of_stablePsumPart,
      ite_eq_left rfl, zPart_indiscrete hm, Nat.Partition.indiscrete_parts hm,
      Multiset.map_singleton, Multiset.prod_singleton]
  · exact weightedHallInner_of_of_of_ne c h _ _

/-- *The weighted form is nondegenerate when the weights are non-zero-divisors*: if $`c(r)` is a
non-zero-divisor for every $`r \ge 1`, then so is every $`z_\mu \prod_i c(\mu_i)`, since $`z_{\mu}`
is a unit in the $`\mathbb{Q}`-algebra {lean}`R`. -/
theorem nondegenerate_weightedHallInner {c : ℕ → R} (hc : ∀ r, 0 < r → c r ∈ nonZeroDivisors R) :
    (weightedHallInner R c).Nondegenerate := by
  refine (psumPartBasis R).nondegenerate_weightedToDual fun ν => mul_mem ?_ ?_
  · have hu : IsUnit (algebraMap ℚ R (zPart ν.2 : ℚ)) :=
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (zPart_pos ν.2).ne')).map _
    rw [map_natCast] at hu
    exact hu.mem_nonZeroDivisors
  · refine Submonoid.multiset_prod_mem _ _ fun a ha => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    exact hc r (ν.2.parts_pos hr)

/-- *The weighted form is positive definite when the weights are positive*: over a linearly ordered
$`\mathbb{Q}`-algebra, if $`c(r) > 0` for every $`r \ge 1`, then $`\langle x, x\rangle_c > 0` for
every $`x \ne 0`. -/
theorem posDef_toQuadraticMap_weightedHallInner [LinearOrder R] [IsStrictOrderedRing R]
    {c : ℕ → R} (hc : ∀ r, 0 < r → 0 < c r) :
    (LinearMap.BilinMap.toQuadraticMap (weightedHallInner R c)).PosDef :=
  (psumPartBasis R).posDef_toQuadraticMap_weightedToDual fun ν =>
    mul_pos (Nat.cast_pos.mpr (zPart_pos ν.2)) <| Multiset.prod_pos fun a ha => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
      exact hc r (ν.2.parts_pos hr)

end Weighted

/-! ### The $`\alpha`-scalar product of the Jack functions -/

section Jack

variable (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- *The {lean}`α`-scalar product*: the bilinear form on $`\Lambda_R` with
$`\langle p_\lambda, p_\mu\rangle_\alpha = \delta_{\lambda\mu} z_\lambda \alpha^{\ell(\lambda)}`
({forward}`TauCeti.SymmetricFunction.jackHallInner_of_stablePsumPart_of_stablePsumPart`). It is the
weighted Hall inner product for the constant weight {lean}`α`. For generic {lean}`α`, for instance
over $`\mathbb{Q}(\alpha)`, it is Macdonald's {lean}`α`-scalar product (Chapter VI, (10.1)), for
which the Jack functions $`P_\lambda^{(\alpha)}` are orthogonal. -/
noncomputable def jackHallInner (α : R) : LinearMap.BilinForm R (SymmetricFunction R) :=
  weightedHallInner R fun _ => α

/-- The {lean}`α`-scalar product is the weighted Hall inner product for the constant weight
{lean}`α`. -/
theorem jackHallInner_def (α : R) : jackHallInner R α = weightedHallInner R fun _ => α :=
  (rfl)

variable {R}

/-- *The power sums are orthogonal for the {lean}`α`-scalar product*:
$`\langle p_\lambda, p_\mu\rangle_\alpha = \delta_{\lambda\mu} z_\lambda \alpha^{\ell(\lambda)}`,
where $`\ell(\lambda)` is the number of parts of $`\lambda`. -/
@[simp]
theorem jackHallInner_of_stablePsumPart_of_stablePsumPart (α : R) (μ ν : n.Partition) :
    jackHallInner R α (of _ n (stablePsumPart R μ)) (of _ n (stablePsumPart R ν)) =
      if μ = ν then (zPart μ : R) * α ^ μ.parts.card else 0 := by
  simp [jackHallInner_def]

/-- *Symmetric functions of different degrees are orthogonal for the {lean}`α`-scalar product.* -/
@[simp]
theorem jackHallInner_of_of_of_ne (α : R) {m : ℕ} (h : n ≠ m) (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) : jackHallInner R α (of _ n f) (of _ m g) = 0 :=
  weightedHallInner_of_of_of_ne _ h f g

/-- *The $`\alpha`-scalar product at $`\alpha = 1` is the Hall inner product.* -/
@[simp]
theorem jackHallInner_one : jackHallInner R 1 = hallInner R :=
  weightedHallInner_one

/-- *The {lean}`α`-scalar product is a symmetric bilinear form.* -/
theorem isSymm_jackHallInner (α : R) : (jackHallInner R α).IsSymm :=
  isSymm_weightedHallInner _

/-- *The {lean}`α`-scalar product is nondegenerate when {lean}`α` is a non-zero-divisor.* -/
theorem nondegenerate_jackHallInner {α : R} (hα : α ∈ nonZeroDivisors R) :
    (jackHallInner R α).Nondegenerate :=
  nondegenerate_weightedHallInner fun _ _ => hα

/-- *The {lean}`α`-scalar product is positive definite for $`\alpha > 0`*, over a linearly ordered
$`\mathbb{Q}`-algebra. -/
theorem posDef_toQuadraticMap_jackHallInner [LinearOrder R] [IsStrictOrderedRing R] {α : R}
    (hα : 0 < α) : (LinearMap.BilinMap.toQuadraticMap (jackHallInner R α)).PosDef :=
  posDef_toQuadraticMap_weightedHallInner fun _ _ => hα

end Jack

/-! ### The $`(q, t)`-scalar product of the Macdonald functions -/

section Macdonald

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

/-- *The $`(q, t)`-scalar product*: the bilinear form on $`\Lambda_F` with
$`\langle p_\lambda, p_\mu\rangle_{q,t} = \delta_{\lambda\mu} z_\lambda \prod_i (1 - q^{\lambda_i}) / (1 - t^{\lambda_i})`
({forward}`TauCeti.SymmetricFunction.macdonaldHallInner_of_stablePsumPart_of_stablePsumPart`). It is
the weighted Hall inner product for the weight $`c(r) = (1 - q^r) / (1 - t^r)`; when $`t^r = 1`, the
convention $`x / 0 = 0` makes the weight $`c(r)` zero. For generic {lean}`q` and {lean}`t`, for
instance over $`\mathbb{Q}(q, t)`, it is Macdonald's scalar product (Chapter VI, (1.4)), for which
the Macdonald functions $`P_\lambda(q, t)` are orthogonal. -/
noncomputable def macdonaldHallInner (q t : F) : LinearMap.BilinForm F (SymmetricFunction F) :=
  weightedHallInner F fun r => (1 - q ^ r) / (1 - t ^ r)

/-- The $`(q, t)`-scalar product is the weighted Hall inner product for the weight
$`c(r) = (1 - q^r) / (1 - t^r)`. -/
theorem macdonaldHallInner_def (q t : F) :
    macdonaldHallInner F q t = weightedHallInner F fun r => (1 - q ^ r) / (1 - t ^ r) :=
  (rfl)

variable {F}

/-- *The power sums are orthogonal for the $`(q, t)`-scalar product*:
$`\langle p_\lambda, p_\mu\rangle_{q,t} = \delta_{\lambda\mu} z_\lambda \prod_i (1 - q^{\lambda_i}) / (1 - t^{\lambda_i})`.
-/
@[simp]
theorem macdonaldHallInner_of_stablePsumPart_of_stablePsumPart (q t : F) (μ ν : n.Partition) :
    macdonaldHallInner F q t (of _ n (stablePsumPart F μ)) (of _ n (stablePsumPart F ν)) =
      if μ = ν then (zPart μ : F) * (μ.parts.map fun r => (1 - q ^ r) / (1 - t ^ r)).prod
      else 0 :=
  weightedHallInner_of_stablePsumPart_of_stablePsumPart _ μ ν

/-- *Symmetric functions of different degrees are orthogonal for the $`(q, t)`-scalar product.* -/
@[simp]
theorem macdonaldHallInner_of_of_of_ne (q t : F) {m : ℕ} (h : n ≠ m)
    (f : stableSymmetricSubmodule F n) (g : stableSymmetricSubmodule F m) :
    macdonaldHallInner F q t (of _ n f) (of _ m g) = 0 :=
  weightedHallInner_of_of_of_ne _ h f g

/-- *The $`(q, t)`-scalar product is a symmetric bilinear form.* -/
theorem isSymm_macdonaldHallInner (q t : F) : (macdonaldHallInner F q t).IsSymm :=
  isSymm_weightedHallInner _

/-- *The $`(q, t)`-scalar product is nondegenerate when neither {lean}`q` nor {lean}`t` is a root of
unity*: every weight $`(1 - q^r) / (1 - t^r)`, $`r \ge 1`, is then nonzero. -/
theorem nondegenerate_macdonaldHallInner {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) : (macdonaldHallInner F q t).Nondegenerate :=
  nondegenerate_weightedHallInner fun r hr => mem_nonZeroDivisors_of_ne_zero <|
    div_ne_zero (sub_ne_zero.mpr (hq r hr).symm) (sub_ne_zero.mpr (ht r hr).symm)

/-- *The $`(q, q)`-scalar product is the Hall inner product* when {lean}`q` is not a root of unity,
since then every weight $`(1 - q^r) / (1 - q^r)`, $`r \ge 1`, is $`1`. -/
theorem macdonaldHallInner_eq_hallInner {q : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1) :
    macdonaldHallInner F q q = hallInner F := by
  rw [← weightedHallInner_one, macdonaldHallInner_def]
  exact weightedHallInner_congr fun r hr => div_self (sub_ne_zero.mpr (hq r hr).symm)

/-- *The $`(q, t)`-scalar product is positive definite for $`|q| < 1` and $`|t| < 1`*, over a
linearly ordered field: every weight $`(1 - q^r) / (1 - t^r)`, $`r \ge 1`, is then positive. -/
theorem posDef_toQuadraticMap_macdonaldHallInner [LinearOrder F] [IsStrictOrderedRing F]
    {q t : F} (hq : |q| < 1) (ht : |t| < 1) :
    (LinearMap.BilinMap.toQuadraticMap (macdonaldHallInner F q t)).PosDef := by
  have h {s : F} (hs : |s| < 1) {r : ℕ} (hr : 0 < r) : 0 < 1 - s ^ r :=
    sub_pos.mpr <| (le_abs_self _).trans_lt <| (abs_pow s r).symm ▸
      pow_lt_one₀ (abs_nonneg s) hs hr.ne'
  exact posDef_toQuadraticMap_weightedHallInner fun r hr => div_pos (h hq hr) (h ht hr)

end Macdonald

end SymmetricFunction

end TauCeti
