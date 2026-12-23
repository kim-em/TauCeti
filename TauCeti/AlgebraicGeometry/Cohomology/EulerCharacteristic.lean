/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Length
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic of a sheaf of modules on a scheme

For a scheme $`X` over a field $`k`, the cohomology $`H^i(X, M)` of a sheaf of modules is a
$`k`-vector space, so the alternating sum of its dimensions can be formed. This file introduces
that alternating sum, truncated at a degree $`n`, and proves that it is additive on short exact
sequences as soon as the truncation degree is one past the last nonvanishing degree.

## Main declarations

* {forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow)}`Scheme.Modules.eulerCharBelow`
  applied to $`k`, $`X`, $`M` and $`n`, the alternating sum $`\sum_{i < n} (-1)^i \dim_k H^i(X, M)`.
  For a sheaf whose cohomology is finite-dimensional in degrees $`< n` and vanishes in degrees
  $`\ge n` this is the Euler characteristic $`\chi(X, M)`;
* {forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_sub_sub)}`Scheme.Modules.eulerCharBelow_sub_sub`,
  the exact defect of additivity: the failure of
  {forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow)}`eulerCharBelow` to be additive
  on a short exact sequence
  $`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` is, up to sign,
  the dimension of the image of the last connecting map that the truncation cuts off;
* {forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_add_of_cohomologyδ_eq_zero)}`Scheme.Modules.eulerCharBelow_eq_add_of_cohomologyδ_eq_zero`,
  the additivity itself, under the vanishing of the connecting map the truncation cuts off, and
  {forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_add)}`Scheme.Modules.eulerCharBelow_eq_add`,
  the form in which that vanishing comes from the vanishing of $`H^n(X, M_1)`;
* {forward (full := AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add)}`Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add`,
  the shape of the additivity on a curve, where cohomology vanishes above degree one so that
  $`\chi(X, M) = \dim H^0(X, M) - \dim H^1(X, M)`;
* {forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr)}`Scheme.Modules.eulerCharBelow_congr`,
  the invariance of the truncated Euler characteristic under isomorphism, and
  {forward (full := AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections)}`Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections`,
  the identification of $`\dim H^0(X, M)` with the dimension of the space of global sections.

Over a commutative ring $`R` that is not a field, the same count works with $`R`-lengths in place of
dimensions, and the defect formula is proved once, for lengths
({forward (full := AlgebraicGeometry.Scheme.Modules.sum_range_length_cohomology_sub_sub)}`Scheme.Modules.sum_range_length_cohomology_sub_sub`);
over a field, lengths are dimensions, and
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_sub_sub)}`eulerCharBelow_sub_sub`
is derived from it. Exactness gives $`H^i(X, M_3)` finite length when $`H^i(X, M_2)` and
$`H^{i+1}(X, M_1)` have it
({forward (full := AlgebraicGeometry.Scheme.Modules.isFiniteLength_cohomology_X₃)}`Scheme.Modules.isFiniteLength_cohomology_X₃`),
{forward (full := AlgebraicGeometry.Scheme.Modules.length_cohomology_X₂_le_add)}`Scheme.Modules.length_cohomology_X₂_le_add`
bounds the length of $`H^i(X, M_2)`, and
{forward (full := AlgebraicGeometry.Scheme.Modules.length_cohomology_add_eq_add)}`Scheme.Modules.length_cohomology_add_eq_add`
is the additivity of $`\mathcal{l} H^0 - \mathcal{l} H^1` on a curve, written without subtraction
and without finiteness hypotheses. When the cohomology groups are vector spaces over a quotient
field of $`R` through which $`R` acts, as for sheaves on a closed subscheme of the special fibre of
a scheme over a local ring, their $`R`-lengths are their dimensions
({forward (full := AlgebraicGeometry.Scheme.Modules.length_cohomology_eq_of_surjective)}`Scheme.Modules.length_cohomology_eq_of_surjective`).

## Junk values

No finiteness assumption is built into
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow)}`eulerCharBelow`, exactly as none
is built into Mathlib's
{name (scope := "Mathlib.Algebra.Homology.EulerCharacteristic")}`HomologicalComplex.eulerChar`:
{name}`Module.finrank` is $`0` on an infinite-dimensional space, so a degree $`i < n` in which
$`H^i(X, M)` is infinite-dimensional contributes $`0` to the sum instead of making it meaningless.
The alternating sum is therefore read as an Euler characteristic when the cohomology is
finite-dimensional in the degrees $`< n` it sums over: accordingly the statements that read it that
way,
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_sub_sub)}`eulerCharBelow_sub_sub`,
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_add_of_cohomologyδ_eq_zero)}`eulerCharBelow_eq_add_of_cohomologyδ_eq_zero`,
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_add)}`eulerCharBelow_eq_add`
and
{forward (full := AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add)}`finrank_cohomology_zero_sub_one_eq_add`,
assume that finite-dimensionality — but only where the dimension count really needs it. For the
middle term of the sequence that is the degrees below the truncation; for the first term only the
positive ones among them, since the degree-zero contribution of $`M_1` is computed by an
injectivity; and for the third term nothing at all, since exactness makes $`H^i(X, M_3)`
finite-dimensional as soon as $`H^i(X, M_2)` and $`H^{i+1}(X, M_1)` are — only
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_sub_sub)}`eulerCharBelow_sub_sub`,
whose defect term lives in the top degree the truncation reads, still assumes it there. So the curve
statement
{forward (full := AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add)}`finrank_cohomology_zero_sub_one_eq_add`
assumes finite-dimensionality of $`H^i(X, M_2)` in degrees $`0` and $`1` and of $`H^1(X, M_1)`, and
of nothing else — while
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_zero)}`eulerCharBelow_zero`,
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_succ)}`eulerCharBelow_succ`,
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_two)}`eulerCharBelow_two` and
{forward (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr)}`eulerCharBelow_congr` are
identities of the alternating sum as it stands and need no such hypothesis.

The proof is the usual length count in the long exact cohomology sequence: rank-nullity for
length turns each of the three cohomology lengths in degree $`i` into a sum of the lengths of two
images of maps of the sequence, and the alternating sum telescopes down to the single length left
over at the truncation degree.

Additivity of the Euler characteristic is what makes the degree of a line bundle on a curve,
$`\deg L := \chi(L) - \chi(\mathcal{O}_X)`, behave additively, and it is the step from which
Riemann-Roch is proved by induction on a divisor.

No formalization is vendored. The alternating-sum bookkeeping reuses
{name}`LinearMap.length_toNat_eq_length_ker_toNat_add_length_range_toNat` and Mathlib's
{name}`Function.Exact.linearMap_ker_eq`. Dimensions are turned into lengths by
{name}`Module.toNat_length_eq_finrank` ({module}`TauCeti.RingTheory.Length.Free`), and the finite
length of a finite-dimensional cohomology group comes from {name}`TauCeti.isFiniteLength_of_finite`
({module}`TauCeti.RingTheory.Artinian.FiniteLength`); the long exact sequence and the linearity of
its maps are {module}`TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence`.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open Module (finrank)

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace Scheme.Modules

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The alternating sum $`\sum_{i < n} (-1)^i \dim_k H^i(X, M)` of the dimensions of the cohomology
of a sheaf of modules on a scheme over a field, truncated at degree {lean}`n`.

No finiteness assumption is imposed, just as none is imposed on Mathlib's
{name (scope := "Mathlib.Algebra.Homology.EulerCharacteristic")}`HomologicalComplex.eulerChar`: a
degree $`i < n` in which $`H^i(X, M)` is infinite-dimensional contributes the junk value
$`\operatorname{finrank}(k, H^i(X, M)) = 0`. For this sum to be the Euler characteristic
$`\chi(X, M)` it is enough that the cohomology be finite-dimensional in degrees $`< n` and vanish in
degrees $`\ge n`; that is a sufficient condition and not a necessary one, since a truncation that
cuts off finite-dimensional cohomology whose own alternating sum vanishes computes $`\chi(X, M)`
just as well. On a curve, the relevant truncation is $`n = 2`. -/
def _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow (M : X.Modules) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (-1) ^ i * (finrank k (Cohomology M i) : ℤ)

variable {X}

/-- The truncated Euler characteristic as its defining alternating sum. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_def (M : X.Modules) (n : ℕ) :
    eulerCharBelow k X M n = ∑ i ∈ Finset.range n, (-1) ^ i * (finrank k (Cohomology M i) : ℤ) :=
  (rfl)

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_zero (M : X.Modules) :
    eulerCharBelow k X M 0 = 0 :=
  Finset.sum_range_zero _

@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_succ (M : X.Modules) (n : ℕ) :
    eulerCharBelow k X M (n + 1) =
      eulerCharBelow k X M n + (-1) ^ n * (finrank k (Cohomology M n) : ℤ) :=
  Finset.sum_range_succ _ _

lemma _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_two (M : X.Modules) :
    eulerCharBelow k X M 2 =
      (finrank k (Cohomology M 0) : ℤ) - (finrank k (Cohomology M 1) : ℤ) := by
  rw [eulerCharBelow_succ, eulerCharBelow_succ, eulerCharBelow_zero]
  ring

/-- The dimension of $`H^0(X, M)` is the dimension of the space of global sections of {lean}`M`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections
    (M : X.Modules) :
    finrank k (Cohomology M 0) = finrank k Γ(M, ⊤) :=
  (cohomologyZeroBaseLinearEquiv k X M).finrank_eq

/-- Isomorphic sheaves of modules have the same cohomology dimensions. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_congr {M N : X.Modules}
    (e : M ≅ N) (i : ℕ) :
    finrank k (Cohomology M i) = finrank k (Cohomology N i) :=
  (cohomologyBaseLinearEquivOfIso k e i).finrank_eq

/-- Isomorphic sheaves of modules have finite-dimensional cohomology in the same degrees. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_congr
    {M N : X.Modules} (e : M ≅ N) (i : ℕ) :
    FiniteDimensional k (Cohomology M i) ↔ FiniteDimensional k (Cohomology N i) :=
  ⟨fun _ ↦ Module.Finite.equiv (cohomologyBaseLinearEquivOfIso k e i),
    fun _ ↦ Module.Finite.equiv (cohomologyBaseLinearEquivOfIso k e i).symm⟩

/-- The truncated Euler characteristic only depends on the isomorphism class of the sheaf. This is
what makes an invariant such as the degree $`\chi(L) - \chi(\mathcal{O}_X)` of a line bundle well
defined on the Picard group. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr {M N : X.Modules}
    (e : M ≅ N) (n : ℕ) :
    eulerCharBelow k X M n = eulerCharBelow k X N n :=
  Finset.sum_congr rfl fun i _ ↦ by rw [finrank_cohomology_congr k e i]

section LengthDefect

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {S : ShortComplex X.Modules} (hS : S.ShortExact)

include hS

/-- $`H^{n0}(X, M_3)` lies between $`H^{n0}(X, M_2)` and $`H^{n1}(X, M_1)` in the long exact
sequence, so it has finite length over {lean}`R` as soon as those two do. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLength_cohomology_X₃ (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) (h₂ : IsFiniteLength R (Cohomology S.X₂ n₀))
    (h₁ : IsFiniteLength R (Cohomology S.X₁ n₁)) :
    IsFiniteLength R (Cohomology S.X₃ n₀) := by
  subst h
  rw [← Module.length_ne_top_iff] at h₁ h₂ ⊢
  exact ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨h₂, h₁⟩)
    (length_le_add_of_exact (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS n₀))

/-- In degree zero, $`H^0(X, M_1) \to H^0(X, M_2)` is injective, so its image has the length of
$`H^0(X, M_1)`. -/
private lemma length_X₁_zero :
    ((Module.length R (Cohomology S.X₁ 0)).toNat : ℤ) =
      (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.f 0))).toNat := by
  have := hS.mono_f
  have hinj : Function.Injective (cohomologyMapBaseLinear R X S.f 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  rw [(LinearEquiv.ofInjective _ hinj).length_eq]

/-- Rank-nullity in positive degrees for the first term: the kernel of
$`H^{i+1}(X, M_1) \to H^{i+1}(X, M_2)` is the image of the connecting map out of $`H^i(X, M_3)`. -/
private lemma length_X₁_succ (i : ℕ) (h : IsFiniteLength R (Cohomology S.X₁ (i + 1))) :
    ((Module.length R (Cohomology S.X₁ (i + 1))).toNat : ℤ) =
      (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.f (i + 1)))).toNat +
        (Module.length R (LinearMap.range (cohomologyδBaseLinear R X hS i (i + 1) rfl))).toNat := by
  have hex : Function.Exact (cohomologyδBaseLinear R X hS i (i + 1) rfl)
      (cohomologyMapBaseLinear R X S.f (i + 1)) := by
    simpa only [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear] using
      exact_cohomologyδ_cohomologyMap hS i (i + 1) rfl
  rw [LinearMap.length_toNat_eq_length_ker_toNat_add_length_range_toNat
    (cohomologyMapBaseLinear R X S.f (i + 1)) (Module.length_ne_top_iff.mpr h),
    hex.linearMap_ker_eq]
  push_cast
  ring

/-- Rank-nullity for the middle term: the kernel of $`H^i(X, M_2) \to H^i(X, M_3)` is the image of
$`H^i(X, M_1) \to H^i(X, M_2)`. -/
private lemma length_X₂ (i : ℕ) (h : IsFiniteLength R (Cohomology S.X₂ i)) :
    ((Module.length R (Cohomology S.X₂ i)).toNat : ℤ) =
      (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.g i))).toNat +
        (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.f i))).toNat := by
  have hex : Function.Exact (cohomologyMapBaseLinear R X S.f i)
      (cohomologyMapBaseLinear R X S.g i) := by
    simpa only [coe_cohomologyMapBaseLinear] using exact_cohomologyMap_cohomologyMap hS i
  rw [(cohomologyMapBaseLinear R X S.g i).length_toNat_eq_length_ker_toNat_add_length_range_toNat
    (Module.length_ne_top_iff.mpr h), hex.linearMap_ker_eq]
  push_cast
  ring

/-- Rank-nullity for the last term: the kernel of the connecting map out of $`H^i(X, M_3)` is the
image of $`H^i(X, M_2) \to H^i(X, M_3)`. -/
private lemma length_X₃ (i : ℕ) (h : IsFiniteLength R (Cohomology S.X₃ i)) :
    ((Module.length R (Cohomology S.X₃ i)).toNat : ℤ) =
      (Module.length R (LinearMap.range (cohomologyδBaseLinear R X hS i (i + 1) rfl))).toNat +
        (Module.length R (LinearMap.range (cohomologyMapBaseLinear R X S.g i))).toNat := by
  rw [LinearMap.length_toNat_eq_length_ker_toNat_add_length_range_toNat
    (cohomologyδBaseLinear R X hS i (i + 1) rfl) (Module.length_ne_top_iff.mpr h),
    (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS i).linearMap_ker_eq]
  push_cast
  ring

/-- *The defect of additivity of truncated alternating sums of lengths.* For a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of sheaves of
modules on a scheme over a commutative ring {lean}`R`, the failure of the alternating sums
$`\sum_{i < n + 1} (-1)^i \mathcal{l}_R H^i(X, M)` to be additive is, up to sign, the length of the
image of the connecting map $`H^n(X, M_3) \to H^{n+1}(X, M_1)` that the truncation cuts off. Over a
field this is {forward}`Scheme.Modules.eulerCharBelow_sub_sub`.

Finite length is only assumed in the degrees the truncation reads, and for the first term only in
the positive ones, since the degree-zero contribution of $`M_1` is computed by the injectivity of
$`H^0(X, M_1) \to H^0(X, M_2)`; for the third term it is only assumed in the top degree {lean}`n`,
since exactness supplies it in the lower ones. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.sum_range_length_cohomology_sub_sub (n : ℕ)
    (h₁ : ∀ i < n + 1, 0 < i → IsFiniteLength R (Cohomology S.X₁ i))
    (h₂ : ∀ i < n + 1, IsFiniteLength R (Cohomology S.X₂ i))
    (h₃ : IsFiniteLength R (Cohomology S.X₃ n)) :
    ∑ i ∈ Finset.range (n + 1), (-1) ^ i * ((Module.length R (Cohomology S.X₂ i)).toNat : ℤ) -
        ∑ i ∈ Finset.range (n + 1), (-1) ^ i * ((Module.length R (Cohomology S.X₁ i)).toNat : ℤ) -
        ∑ i ∈ Finset.range (n + 1), (-1) ^ i * ((Module.length R (Cohomology S.X₃ i)).toNat : ℤ) =
      (-1) ^ (n + 1) *
        ((Module.length R (LinearMap.range (cohomologyδBaseLinear R X hS n (n + 1) rfl))).toNat :
          ℤ) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
    rw [length_X₁_zero R hS, length_X₂ R hS 0 (h₂ 0 (by omega)), length_X₃ R hS 0 h₃]
    ring
  | succ n ih =>
    have ih := ih (fun i hi ↦ h₁ i (by omega)) (fun i hi ↦ h₂ i (by omega))
      (isFiniteLength_cohomology_X₃ R hS n (n + 1) rfl (h₂ n (by omega))
        (h₁ (n + 1) (by omega) (by omega)))
    simp only [Finset.sum_range_succ _ (n + 1)] at ih ⊢
    rw [length_X₁_succ R hS n (h₁ (n + 1) (by omega) (by omega)),
      length_X₂ R hS (n + 1) (h₂ (n + 1) (by omega)), length_X₃ R hS (n + 1) h₃]
    linear_combination ih

end LengthDefect

section ShortExact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

include hS

/-- When the connecting map out of $`H^n(X, M_3)` vanishes, $`H^n(X, M_2) \to H^n(X, M_3)` is onto,
so $`H^n(X, M_3)` is finite-dimensional as soon as $`H^n(X, M_2)` is. -/
private lemma finiteDimensional_X₃_of_cohomologyδ_eq_zero (n : ℕ)
    [FiniteDimensional k (Cohomology S.X₂ n)]
    (hδ : cohomologyδBaseLinear k X hS n (n + 1) rfl = 0) :
    FiniteDimensional k (Cohomology S.X₃ n) :=
  Module.Finite.of_surjective (cohomologyMapBaseLinear k X S.g n) fun x ↦
    (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hS n x).1 (by simp [hδ])

/-- The defect of additivity of the truncated Euler characteristic on a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` is, up to sign,
the dimension of the image of the connecting map $`H^n(X, M_3) \to H^{n+1}(X, M_1)` that the
truncation cuts off.

Finite-dimensionality is only assumed in the degrees the truncation reads, that is in the
degrees $`< n + 1` summed over — and for the first term of the sequence only in the positive
ones, since the degree-zero contribution of $`M_1` is computed by the injectivity of
$`H^0(X, M_1) \to H^0(X, M_2)` rather than by rank-nullity, and for the third term only in the top
degree {lean}`n`, since exactness supplies it in the lower ones. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_sub_sub (n : ℕ)
    (h₁ : ∀ i < n + 1, 0 < i → FiniteDimensional k (Cohomology S.X₁ i))
    (h₂ : ∀ i < n + 1, FiniteDimensional k (Cohomology S.X₂ i))
    (h₃ : FiniteDimensional k (Cohomology S.X₃ n)) :
    eulerCharBelow k X S.X₂ (n + 1) - eulerCharBelow k X S.X₁ (n + 1) -
        eulerCharBelow k X S.X₃ (n + 1) =
      (-1) ^ (n + 1) *
        (finrank k (LinearMap.range (cohomologyδBaseLinear k X hS n (n + 1) rfl)) : ℤ) := by
  simpa only [eulerCharBelow_def, Module.toNat_length_eq_finrank] using
    sum_range_length_cohomology_sub_sub k hS n
      (fun i hi hi₀ ↦ have := h₁ i hi hi₀; isFiniteLength_of_finite k _)
      (fun i hi ↦ have := h₂ i hi; isFiniteLength_of_finite k _) (isFiniteLength_of_finite k _)

/-- *Additivity of the Euler characteristic.* If
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` is a short exact
sequence of sheaves of modules whose first two terms have finite-dimensional cohomology in the
degrees $`< n + 1` that the truncation reads, and the connecting map
$`H^n(X, M_3) \to H^{n+1}(X, M_1)` that the truncation cuts off vanishes, then the Euler
characteristics truncated at $`n + 1` add up. The third term needs no hypothesis: exactness makes
its cohomology finite-dimensional in those degrees too.

This is the exact hypothesis the defect formula {name}`eulerCharBelow_sub_sub` asks for; the usual
sufficient condition, the vanishing of the whole target $`H^{n+1}(X, M_1)`, is
{forward}`eulerCharBelow_eq_add`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_add_of_cohomologyδ_eq_zero
    (n : ℕ)
    (h₁ : ∀ i < n + 1, 0 < i → FiniteDimensional k (Cohomology S.X₁ i))
    (h₂ : ∀ i < n + 1, FiniteDimensional k (Cohomology S.X₂ i))
    (hδ : cohomologyδBaseLinear k X hS n (n + 1) rfl = 0) :
    eulerCharBelow k X S.X₂ (n + 1) =
      eulerCharBelow k X S.X₁ (n + 1) + eulerCharBelow k X S.X₃ (n + 1) := by
  have hfd₂ := h₂ n (by omega)
  have h := eulerCharBelow_sub_sub k hS n h₁ h₂
    (finiteDimensional_X₃_of_cohomologyδ_eq_zero k hS n hδ)
  rw [hδ, LinearMap.range_zero, finrank_bot, Nat.cast_zero, mul_zero] at h
  linarith

/-- *Additivity of the Euler characteristic under a vanishing target.* If
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` is a short exact
sequence of sheaves of modules whose first two terms have finite-dimensional cohomology in the
degrees $`< n` that the truncation reads, and $`H^n(X, M_1)` vanishes, then the Euler
characteristics truncated at {lean}`n` add up. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_add (n : ℕ)
    (h₁ : ∀ i < n, 0 < i → FiniteDimensional k (Cohomology S.X₁ i))
    (h₂ : ∀ i < n, FiniteDimensional k (Cohomology S.X₂ i))
    (hvan : Subsingleton (Cohomology S.X₁ n)) :
    eulerCharBelow k X S.X₂ n = eulerCharBelow k X S.X₁ n + eulerCharBelow k X S.X₃ n := by
  cases n with
  | zero => simp
  | succ n =>
    exact eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k hS n h₁ h₂
      (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- *Additivity of the Euler characteristic on a curve.* For a short exact sequence of sheaves
of modules whose first two terms have finite-dimensional cohomology in degrees $`0` and $`1` and
with $`H^2(X, M_1)` vanishing, as it does on a curve, the Euler characteristics
$`\chi(X, M) = \dim H^0(X, M) - \dim H^1(X, M)` add up. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add
    (h₁ : ∀ i < 2, 0 < i → FiniteDimensional k (Cohomology S.X₁ i))
    (h₂ : ∀ i < 2, FiniteDimensional k (Cohomology S.X₂ i))
    (hvan : Subsingleton (Cohomology S.X₁ 2)) :
    (finrank k (Cohomology S.X₂ 0) : ℤ) - (finrank k (Cohomology S.X₂ 1) : ℤ) =
      ((finrank k (Cohomology S.X₁ 0) : ℤ) - (finrank k (Cohomology S.X₁ 1) : ℤ)) +
        ((finrank k (Cohomology S.X₃ 0) : ℤ) - (finrank k (Cohomology S.X₃ 1) : ℤ)) := by
  simpa only [eulerCharBelow_two] using eulerCharBelow_eq_add k hS 2 h₁ h₂ hvan

end ShortExact

section Length

/-- *Lengths over a quotient of the base ring.* If a scheme lies over $`\operatorname{Spec} S` and
over $`\operatorname{Spec} R` compatibly with a surjective ring map $`R \to S`, then {lean}`R` acts
on cohomology through {lean}`S`, so the {lean}`R`-length and the {lean}`S`-length of the cohomology
of a sheaf of modules agree. This applies to a closed subscheme of the special fibre of a scheme
over a local ring, which lies over the residue field. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.length_cohomology_eq_of_surjective
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [X.Over (Spec (.of S))]
    (h : (X ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = (X ↘ Spec (.of R)))
    (hRS : Function.Surjective (algebraMap R S)) (M : X.Modules) (i : ℕ) :
    Module.length R (Cohomology M i) = Module.length S (Cohomology M i) :=
  have := isScalarTower_cohomology_of_comp_eq h M i
  Module.length_eq_of_surjective hRS

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {S : ShortComplex X.Modules} (hS : S.ShortExact)

include hS

/-- In a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of sheaves of
modules on a scheme over a commutative ring {lean}`R`, the {lean}`R`-length of $`H^i(X, M_2)` is at
most the sum of the {lean}`R`-lengths of $`H^i(X, M_1)` and $`H^i(X, M_3)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.length_cohomology_X₂_le_add (i : ℕ) :
    Module.length R (Cohomology S.X₂ i) ≤
      Module.length R (Cohomology S.X₁ i) + Module.length R (Cohomology S.X₃ i) :=
  TauCeti.length_le_add_of_exact (f := cohomologyMapBaseLinear R X S.f i)
    (g := cohomologyMapBaseLinear R X S.g i)
    (by simpa only [coe_cohomologyMapBaseLinear] using exact_cohomologyMap_cohomologyMap hS i)

/-- *Additivity of the length Euler characteristic on a curve.* For a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of sheaves of
modules on a scheme over a commutative ring {lean}`R` with $`H^2(X, M_1) = 0`, as on a curve, the
{lean}`R`-lengths of the cohomology groups satisfy
$`\mathcal{l} H^0(M_1) + \mathcal{l} H^0(M_3) + \mathcal{l} H^1(M_2) = \mathcal{l} H^0(M_2) + \mathcal{l} H^1(M_1) + \mathcal{l} H^1(M_3)`,
so that $`\chi = \mathcal{l} H^0 - \mathcal{l} H^1` is additive when these lengths are finite. No
finiteness is assumed. Over a field $`k` this is
{name}`Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add`; lengths over {lean}`R` also apply
when the cohomology groups are vector spaces over a residue field of {lean}`R` that {lean}`X` itself
does not lie over, such as for sheaves supported on the special fibre of a scheme over a local ring.
-/
theorem _root_.AlgebraicGeometry.Scheme.Modules.length_cohomology_add_eq_add
    (hvan : Subsingleton (Cohomology S.X₁ 2)) :
    Module.length R (Cohomology S.X₁ 0) + Module.length R (Cohomology S.X₃ 0) +
        Module.length R (Cohomology S.X₂ 1) =
      Module.length R (Cohomology S.X₂ 0) + Module.length R (Cohomology S.X₁ 1) +
        Module.length R (Cohomology S.X₃ 1) := by
  have := hS.mono_f
  refine TauCeti.length_add_length_add_length_eq_of_exact
    (f₀ := cohomologyMapBaseLinear R X S.f 0) (g₀ := cohomologyMapBaseLinear R X S.g 0)
    (δ := cohomologyδBaseLinear R X hS 0 1 rfl) (f₁ := cohomologyMapBaseLinear R X S.f 1)
    (g₁ := cohomologyMapBaseLinear R X S.g 1) ?_ ?_
    (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS 0) ?_ ?_ ?_ <;>
  simp only [coe_cohomologyMapBaseLinear, coe_cohomologyδBaseLinear]
  · exact cohomologyMap_injective S.f
  · exact exact_cohomologyMap_cohomologyMap hS 0
  · exact exact_cohomologyδ_cohomologyMap hS 0 1 rfl
  · exact exact_cohomologyMap_cohomologyMap hS 1
  · exact cohomologyMap_surjective hS 1 2 rfl hvan

end Length

end Scheme.Modules

end

end AlgebraicGeometry

end TauCeti
