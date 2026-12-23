/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.Spec
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# The length Euler characteristic of a sheaf of modules on a scheme

For a scheme $`X` over a commutative ring $`R`, the cohomology groups $`H^i(X, M)` of a sheaf of
modules are $`R`-modules, and when they have finite length over $`R` and vanish in large degrees
the alternating sum

$`\chi_R(X, M) = \sum_i (-1)^i \ell_R H^i(X, M)`

is an integer. Over a field this is the usual Euler characteristic, the alternating sum of
dimensions
{name (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow)}`Scheme.Modules.eulerCharBelow`
({forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_eulerCharBelow)}`Scheme.Modules.lengthEulerChar_eq_eulerCharBelow`).
Over a ring such as a complete discrete valuation ring $`A`, it is the Euler degree of a scheme
proper over $`\operatorname{Spf} A`: the cohomology of a coherent module on such a scheme is killed
by a power of the maximal ideal and so has finite length, although the scheme need not lie over a
field.

This file defines
{forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar)}`Scheme.Modules.lengthEulerChar`
applied to $`R` and $`M` as the {name}`finsum` of the terms $`(-1)^i \mathcal{l}_R H^i(X, M)`, and
proves that it is additive on short exact sequences
({forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_add)}`Scheme.Modules.lengthEulerChar_eq_add`),
the property through which an Euler characteristic induces a homomorphism on a Grothendieck group of
coherent modules. It is the finite alternating sum as soon as the cohomology vanishes in large
degrees
({forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_sum_range)}`Scheme.Modules.lengthEulerChar_eq_sum_range`),
which on a quasi-compact quasi-separated scheme happens in a range independent of the quasi-coherent
module
({forward (full := AlgebraicGeometry.Scheme.Modules.exists_lengthEulerChar_eq_sum_range)}`Scheme.Modules.exists_lengthEulerChar_eq_sum_range`).
It is unchanged by direct image along a closed immersion
({forward (full := AlgebraicGeometry.Scheme.Hom.lengthEulerChar_pushforward)}`Scheme.Hom.lengthEulerChar_pushforward`)
and by replacing $`R` by a quotient ring over which $`X` also lies
({forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_of_surjective)}`Scheme.Modules.lengthEulerChar_eq_of_surjective`).
On an affine scheme it is the length of the global sections
({forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_length_of_isAffine)}`Scheme.Modules.lengthEulerChar_eq_length_of_isAffine`).

## Junk values

As for
{name (full := AlgebraicGeometry.Scheme.Modules.eulerCharBelow)}`Scheme.Modules.eulerCharBelow`, no
finiteness is built into the definition. A degree in which the cohomology has infinite length
contributes $`0`, since {lean}`(⊤ : ℕ∞).toNat = 0`, and if infinitely many terms are nonzero the
{name}`finsum` is $`0`. The statements that read
{forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar)}`lengthEulerChar` as an Euler
characteristic assume the finiteness they use.

## Main declarations

* {forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar)}`Scheme.Modules.lengthEulerChar`
  applied to $`R` and $`M`: the Euler characteristic $`\sum_i (-1)^i \ell_R H^i(X, M)`.
* {forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_add)}`Scheme.Modules.lengthEulerChar_eq_add`:
  additivity on short exact sequences.
* {forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_eq_eulerCharBelow)}`Scheme.Modules.lengthEulerChar_eq_eulerCharBelow`:
  over a field, the alternating sum of dimensions.
* {forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_trivial_spec)}`Scheme.Modules.lengthEulerChar_trivial_spec`:
  the structure sheaf of $`\operatorname{Spec} B` has Euler characteristic $`\mathcal{l}_R B`; over
  a discrete valuation ring $`A` with maximal ideal $`\mathfrak{m}`, the structure sheaf of
  $`\operatorname{Spec} (A / \mathfrak{m}^n)` has Euler characteristic $`n`
  ({forward (full := AlgebraicGeometry.Scheme.Modules.lengthEulerChar_trivial_spec_quotient_pow_maximalIdeal)}`Scheme.Modules.lengthEulerChar_trivial_spec_quotient_pow_maximalIdeal`).

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Exercise III.5.1.
* W. Zhang, _Weil representation and arithmetic fundamental lemma_, Ann. of Math. 193 (2021),
  Appendix B.1, for the Euler degree over a complete discrete valuation ring.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

noncomputable section

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The *length Euler characteristic* $`\chi_R(X, M) = \sum_i (-1)^i \ell_R H^i(X, M)` of a sheaf of
modules on a scheme over a commutative ring {lean}`R`, where $`\mathcal{l}_R` is the length over
{lean}`R`.

It is the Euler characteristic when the cohomology has finite length over {lean}`R` in every degree
and vanishes in large degrees ({forward}`Scheme.Modules.lengthEulerChar_eq_sum_range`). Otherwise it
takes junk values: a degree of infinite length contributes $`0`, and the {name}`finsum` is $`0` if
infinitely many terms are nonzero. -/
def lengthEulerChar (M : X.Modules) : ℤ :=
  ∑ᶠ i : ℕ, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ)

theorem lengthEulerChar_def (M : X.Modules) :
    lengthEulerChar R M = ∑ᶠ i : ℕ, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ) :=
  (rfl)

/-- If the cohomology of {lean}`M` vanishes in degrees $`\ge n`, its length Euler characteristic is
the finite alternating sum of the lengths of $`H^i(X, M)` for $`i < n`. -/
theorem lengthEulerChar_eq_sum_range (M : X.Modules) {n : ℕ}
    (h : ∀ i, n ≤ i → Subsingleton (Cohomology M i)) :
    lengthEulerChar R M =
      ∑ i ∈ Finset.range n, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  by_contra hn
  have := h i (by simpa using hn)
  simp [Module.length_eq_zero] at hi

/-- Over a field {lean}`k`, the length Euler characteristic of a sheaf of modules whose cohomology
vanishes in degrees $`\ge n` is the alternating sum of dimensions
{name}`Scheme.Modules.eulerCharBelow` truncated at {lean}`n`, since over a field length is
dimension. -/
theorem lengthEulerChar_eq_eulerCharBelow (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (M : X.Modules) {n : ℕ} (h : ∀ i, n ≤ i → Subsingleton (Cohomology M i)) :
    lengthEulerChar k M = eulerCharBelow k X M n := by
  simp [lengthEulerChar_eq_sum_range k M h, eulerCharBelow_def, Module.toNat_length_eq_finrank]

/-- On a quasi-compact and quasi-separated scheme there is a degree $`N` such that the length Euler
characteristic of every quasi-coherent module is the alternating sum of the lengths of its
cohomology in degrees $`< N`. -/
theorem exists_lengthEulerChar_eq_sum_range (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ (M : X.Modules) [M.IsQuasicoherent], lengthEulerChar R M =
      ∑ i ∈ Finset.range N, (-1) ^ i * ((Module.length R (Cohomology M i)).toNat : ℤ) := by
  obtain ⟨N, hN⟩ := exists_subsingleton_cohomology X
  exact ⟨N, fun M _ ↦ lengthEulerChar_eq_sum_range R M fun i hi ↦ hN M i hi⟩

/-- Isomorphic sheaves of modules have the same length Euler characteristic. -/
theorem lengthEulerChar_congr {M N : X.Modules} (e : M ≅ N) :
    lengthEulerChar R M = lengthEulerChar R N :=
  finsum_congr fun i ↦ by rw [(cohomologyBaseLinearEquivOfIso R e i).length_eq]

/-- *The Euler characteristic over a quotient ring.* If {lean}`X` lies over $`\operatorname{Spec} S`
and over $`\operatorname{Spec} R` compatibly with a surjective ring map $`R \to S`, then the length
Euler characteristics over {lean}`R` and over {lean}`S` agree: {lean}`R` acts on cohomology through
{lean}`S`. -/
theorem lengthEulerChar_eq_of_surjective {S : Type u} [CommRing S] [Algebra R S]
    [X.Over (Spec (.of S))]
    (h : (X ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = X ↘ Spec (.of R))
    (hRS : Function.Surjective (algebraMap R S)) (M : X.Modules) :
    lengthEulerChar R M = lengthEulerChar S M :=
  finsum_congr fun i ↦ by rw [length_cohomology_eq_of_surjective h hRS M i]

/-- On an affine scheme, the length Euler characteristic of a quasi-coherent module is the length
of its module of global sections, since its higher cohomology vanishes. -/
theorem lengthEulerChar_eq_length_of_isAffine [IsAffine X] (M : X.Modules) [M.IsQuasicoherent] :
    lengthEulerChar R M = (Module.length R Γ(M, ⊤)).toNat := by
  rw [lengthEulerChar_eq_sum_range R M (n := 1) fun i hi ↦ ?_]
  · simp [(cohomologyZeroBaseLinearEquiv R X M).length_eq]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  infer_instance

/-- The structure sheaf of {lean}`Spec B`, for an {lean}`R`-algebra {lean}`B`, has length Euler
characteristic the length of {lean}`B` over {lean}`R`. -/
theorem lengthEulerChar_trivial_spec (B : CommRingCat.{u}) [Algebra R B] :
    lengthEulerChar R (InvertibleSheaf.trivial (Spec B)).obj = (Module.length R B).toNat := by
  rw [lengthEulerChar_eq_length_of_isAffine, ← (cohomologyZeroBaseLinearEquiv R _ _).length_eq,
    (cohomologyZeroTrivialSpecLinearEquiv R B).length_eq]

/-- Over a discrete valuation ring {lean}`A` with maximal ideal $`\mathfrak{m}`, the structure sheaf
of $`\operatorname{Spec} (A / \mathfrak{m}^n)` has length Euler characteristic {lean}`n`. -/
theorem lengthEulerChar_trivial_spec_quotient_pow_maximalIdeal (A : Type u) [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] (n : ℕ) :
    lengthEulerChar A
      (InvertibleSheaf.trivial (Spec (.of (A ⧸ IsLocalRing.maximalIdeal A ^ n)))).obj = n := by
  rw [lengthEulerChar_trivial_spec]
  have h := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := A) n
  exact_mod_cast congrArg ENat.toNat h

/-! ### Additivity -/

section ShortExact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

include hS

/-- *Additivity of the length Euler characteristic.* Let
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` be a short exact
sequence of sheaves of modules on a scheme over {lean}`R`, such that the cohomology of $`M_1` and of
$`M_2` has finite length over {lean}`R` in every degree and vanishes in degrees $`\ge n`. Then
$`\chi_R(X, M_2) = \chi_R(X, M_1) + \chi_R(X, M_3)`. The third term needs no hypothesis: the long
exact sequence gives its cohomology finite length, and makes it vanish in degrees $`\ge n`. -/
theorem lengthEulerChar_eq_add (h₁ : ∀ i, IsFiniteLength R (Cohomology S.X₁ i))
    (h₂ : ∀ i, IsFiniteLength R (Cohomology S.X₂ i)) {n : ℕ}
    (hv₁ : ∀ i, n ≤ i → Subsingleton (Cohomology S.X₁ i))
    (hv₂ : ∀ i, n ≤ i → Subsingleton (Cohomology S.X₂ i)) :
    lengthEulerChar R S.X₂ = lengthEulerChar R S.X₁ + lengthEulerChar R S.X₃ := by
  have h₃ : ∀ i, IsFiniteLength R (Cohomology S.X₃ i) := fun i ↦
    isFiniteLength_cohomology_X₃ R hS i (i + 1) rfl (h₂ i) (h₁ (i + 1))
  have hv₃ : ∀ i, n ≤ i → Subsingleton (Cohomology S.X₃ i) := fun i hi ↦
    subsingleton_cohomology_X₃ hS i (i + 1) rfl (hv₂ i hi) (hv₁ (i + 1) (by omega))
  -- The connecting map that the truncation at `n + 1` cuts off starts at `Hⁿ(X, M₃) = 0`.
  have hδ : cohomologyδBaseLinear R X hS n (n + 1) rfl = 0 := by
    have := hv₃ n le_rfl
    ext x
    simp [Subsingleton.elim x 0]
  have h := sum_range_length_cohomology_sub_sub R hS n (fun i _ _ ↦ h₁ i) (fun i _ ↦ h₂ i) (h₃ n)
  -- `simp` alone cannot remove the defect term: it would look for a `Subsingleton` instance on
  -- the image of the connecting map, and that search times out.
  rw [hδ, LinearMap.range_zero, Module.length_bot] at h
  simp at h
  rw [lengthEulerChar_eq_sum_range R S.X₁ (n := n + 1) fun i hi ↦ hv₁ i (by omega),
    lengthEulerChar_eq_sum_range R S.X₂ (n := n + 1) fun i hi ↦ hv₂ i (by omega),
    lengthEulerChar_eq_sum_range R S.X₃ (n := n + 1) fun i hi ↦ hv₃ i (by omega)]
  linarith

end ShortExact

end

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [IsClosedImmersion f] [f.IsOver (Spec (.of R))]

/-- Direct image along a closed immersion over {lean}`R` preserves the length Euler characteristic,
since it preserves cohomology as an {lean}`R`-module. -/
@[simp]
theorem lengthEulerChar_pushforward (M : X.Modules) :
    Modules.lengthEulerChar R ((Modules.pushforward f).obj M) = Modules.lengthEulerChar R M :=
  finsum_congr fun i ↦ by rw [(f.cohomologyPushforwardBaseLinearEquiv R M i).length_eq]

end AlgebraicGeometry.Scheme.Hom
