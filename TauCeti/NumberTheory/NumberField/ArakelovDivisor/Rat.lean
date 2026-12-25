/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Basic

import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# Hermitian $`\mathbb{Q}`-lines: the rational compactified Picard group

The _hermitian $`\mathbb{Q}`-lines_ over the ring of integers $`\mathcal{O} K` of a number field
$`K` are the elements of the rationalization
$`\operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}} = \mathbb{Q} \otimes_{\mathbb{Z}} \operatorname{Pic}^{\mathcal{O} K}`
of the compactified Picard group, which in Gillet–Soulé's language is
$`\widehat{\operatorname{CH}}^1(\operatorname{Spec} \mathcal{O} K)_{\mathbb{Q}}`. The Arakelov
degree extends to a $`\mathbb{Q}`-linear map
$`\deg^{\wedge} : \operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}} \to \mathbb{R}`, with
$`\deg^{q \otimes [D]} = q \cdot \deg^D`; on the classes $`1 \otimes [D]` it is the degree of
$`\operatorname{Pic}^{\mathcal{O} K}`. Rational coefficients allow division: half the class of a
hermitian line is a hermitian $`\mathbb{Q}`-line of half its degree.

Rationalization is not injective: the class $`1 \otimes P` of
$`P \in \operatorname{Pic}^{\mathcal{O} K}` vanishes exactly when $`P` has finite order
({name}`TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder`). In particular it forgets the ideal class
group: since $`\operatorname{Cl}(K)` is finite, every hermitian $`\mathbb{Q}`-line is represented by
a divisor $`(\mathcal{O} K, \lambda)` supported at the infinite places, and such a divisor gives the
zero $`\mathbb{Q}`-line exactly when $`\lambda` lies in the $`\mathbb{Q}`-span of the weighted
logarithms $`(\operatorname{mult}(v) \log |u|_v)_v` of the units. This is the isomorphism
$`\operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}} \simeq \mathbb{R}^{\operatorname{InfinitePlace}(K)} / \mathbb{Q} \cdot \log |(\mathcal{O} K)^\times|`,
the rationalization of the exact sequence
$`0 \to \mathbb{R}^{\operatorname{InfinitePlace}(K)} / \log |(\mathcal{O} K)^\times| \to \operatorname{Pic}^{\mathcal{O} K} \to \operatorname{Cl}(K) \to 0`.

## Main definitions

* {forward}`TauCeti.RatArakelovPicardGroup` of $`K`: the rational compactified Picard group
  $`\mathbb{Q} \otimes_{\mathbb{Z}} \operatorname{Pic}^{\mathcal{O} K}`, the group of hermitian
  $`\mathbb{Q}`-lines over $`\mathcal{O} K`.
* {forward}`TauCeti.RatArakelovPicardGroup.degree`: the $`\mathbb{Q}`-linear Arakelov degree on it.
* {forward}`TauCeti.RatArakelovPicardGroup.ofInfinitePart`: the $`\mathbb{Q}`-linear map
  $`\lambda \mapsto 1 \otimes [(\mathcal{O} K, \lambda)]` from
  $`\mathbb{R}^{\operatorname{InfinitePlace}(K)}`.
* {forward}`TauCeti.RatArakelovPicardGroup.ofInfinitePartQuotientEquiv`: the isomorphism
  $`\mathbb{R}^{\operatorname{InfinitePlace}(K)} / \mathbb{Q} \cdot \log |(\mathcal{O} K)^\times| \simeq \operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}}`
  of $`\mathbb{Q}`-vector spaces.

## Main results

* {forward}`TauCeti.RatArakelovPicardGroup.degree_tmul`: $`\deg^{q \otimes P} = q \cdot \deg^P`; in
  particular {forward}`TauCeti.RatArakelovPicardGroup.degree_one_tmul`: the $`\mathbb{Q}`-linear
  degree restricts to the degree of $`\operatorname{Pic}^{\mathcal{O} K}`.
* {forward}`TauCeti.RatArakelovPicardGroup.ofInfinitePart_surjective`: every hermitian
  $`\mathbb{Q}`-line is the class of a divisor supported at the infinite places.
* {forward}`TauCeti.RatArakelovPicardGroup.ker_ofInfinitePart`: such a divisor
  $`(\mathcal{O} K, \lambda)` gives the zero $`\mathbb{Q}`-line exactly when $`\lambda` lies in the
  $`\mathbb{Q}`-span of the unit lattice; pointwise,
  {forward}`TauCeti.RatArakelovPicardGroup.ofInfinitePart_eq_zero_iff`.

## References

* H. Gillet, C. Soulé, _Arithmetic intersection theory_, Publ. Math. IHÉS 72 (1990), §3.4.3.
* L. Szpiro, _Degrés, intersections, hauteurs_, Astérisque 127 (1985), §1.1–1.2.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace
open scoped TensorProduct

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K]

/-- The *rational compactified Picard group*
$`\operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}} = \mathbb{Q} \otimes_{\mathbb{Z}} \operatorname{Pic}^{\mathcal{O} K}`
of a number field {lean}`K`, the group of _hermitian $`\mathbb{Q}`-lines_ over {lean}`𝓞 K`. In
Gillet–Soulé's language this is
$`\widehat{\operatorname{CH}}^1(\operatorname{Spec} \mathcal{O} K)_{\mathbb{Q}}`. -/
abbrev RatArakelovPicardGroup : Type _ := ℚ ⊗[ℤ] ArakelovPicardGroup K

namespace RatArakelovPicardGroup

/-- The *$`\mathbb{Q}`-linear Arakelov degree*
$`\deg^{\wedge} : \operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}} \to \mathbb{R}`, the
$`\mathbb{Q}`-linear extension $`q \otimes P \mapsto q \cdot \deg^P` of the Arakelov degree of
$`\operatorname{Pic}^{\mathcal{O} K}`. -/
def degree : RatArakelovPicardGroup K →ₗ[ℚ] ℝ :=
  (ArakelovPicardGroup.degree K).toIntLinearMap.liftBaseChange ℚ

variable {K}

/-- The $`\mathbb{Q}`-linear degree of $`q \otimes P` is $`q \cdot \deg^P`. -/
@[simp]
theorem degree_tmul (q : ℚ) (P : ArakelovPicardGroup K) :
    degree K (q ⊗ₜ P) = q * ArakelovPicardGroup.degree K P := by
  simp [degree, Rat.smul_def]

/-- *The $`\mathbb{Q}`-linear degree restricts to the Arakelov degree*:
$`\deg^{1 \otimes P} = \deg^P` for $`P \in \operatorname{Pic}^{\mathcal{O} K}`. -/
theorem degree_one_tmul (P : ArakelovPicardGroup K) :
    degree K (1 ⊗ₜ P) = ArakelovPicardGroup.degree K P := by
  simp

variable (K)

/-- The $`\mathbb{Q}`-linear map
$`\mathbb{R}^{\operatorname{InfinitePlace}(K)} \to \operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}}`,
$`\lambda \mapsto 1 \otimes [(\mathcal{O} K, \lambda)]`, sending an archimedean coefficient vector
to the hermitian $`\mathbb{Q}`-line of the divisor supported at infinity. -/
def ofInfinitePart : (InfinitePlace K → ℝ) →ₗ[ℚ] RatArakelovPicardGroup K :=
  ((TensorProduct.mk ℤ ℚ (ArakelovPicardGroup K) 1).toAddMonoidHom.comp
    (ArakelovPicardGroup.ofInfinitePart K)).toRatLinearMap

variable {K}

/-- The hermitian $`\mathbb{Q}`-line of the archimedean vector $`\lambda` is
$`1 \otimes [(\mathcal{O} K, \lambda)]`. -/
@[simp]
theorem ofInfinitePart_apply (l : InfinitePlace K → ℝ) :
    ofInfinitePart K l = 1 ⊗ₜ ArakelovPicardGroup.ofInfinitePart K l := (rfl)

/-- The hermitian $`\mathbb{Q}`-line of $`(\mathcal{O} K, \lambda)` has degree $`\sum_v \lambda_v`.
-/
theorem degree_ofInfinitePart (l : InfinitePlace K → ℝ) :
    degree K (ofInfinitePart K l) = ∑ v, l v := by
  simp

/-- The class $`1 \otimes P` of any $`P \in \operatorname{Pic}^{\mathcal{O} K}` is the class of a
divisor supported at infinity: a multiple $`n \cdot P` has trivial ideal class, since the class
group is finite. -/
private theorem one_tmul_mem_range_ofInfinitePart (P : ArakelovPicardGroup K) :
    1 ⊗ₜ P ∈ LinearMap.range (ofInfinitePart K) := by
  obtain ⟨n, hn, hP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (isOfFinAddOrder_of_finite (ArakelovPicardGroup.toClassGroup K P))
  rw [← map_nsmul] at hP
  obtain ⟨l, hl⟩ := (ArakelovPicardGroup.exact_ofInfinitePart_toClassGroup (n • P)).mp hP
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (Submodule.smul_mem_iff _ hn').mp ⟨l, ?_⟩
  simp [hl, Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul]

/-- *Every hermitian $`\mathbb{Q}`-line is the class of a divisor supported at the infinite places.*
Rationalization kills the ideal class group, which is finite. -/
theorem ofInfinitePart_surjective : Function.Surjective (ofInfinitePart K) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  induction x using TensorProduct.inductionOn with
  | tmul q P =>
    rw [← mul_one q, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ q (one_tmul_mem_range_ofInfinitePart P)
  | add x y hx hy => exact add_mem hx hy

/-- *The kernel at infinity is the rational unit lattice.* The divisor $`(\mathcal{O} K, \lambda)`
supported at infinity gives the zero hermitian $`\mathbb{Q}`-line exactly when $`\lambda` lies in
the $`\mathbb{Q}`-span of the weighted logarithms $`(\operatorname{mult}(v) \log |u|_v)_v` of the
units $`u` of {lean}`𝓞 K`. -/
theorem ker_ofInfinitePart :
    LinearMap.ker (ofInfinitePart K) =
      Submodule.span ℚ (unitLogSubgroup K : Set (InfinitePlace K → ℝ)) := by
  refine le_antisymm (fun l hl ↦ ?_) (Submodule.span_le.mpr fun l hl ↦ ?_)
  · rw [LinearMap.mem_ker, ofInfinitePart_apply, one_tmul_eq_zero_iff_isOfFinAddOrder,
      isOfFinAddOrder_iff_nsmul_eq_zero] at hl
    obtain ⟨n, hn, hl⟩ := hl
    rw [← map_nsmul, ArakelovPicardGroup.ofInfinitePart_eq_zero_iff] at hl
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact (Submodule.smul_mem_iff _ hn').mp
      (by simpa [Nat.cast_smul_eq_nsmul] using Submodule.subset_span hl)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, ofInfinitePart_apply,
      ArakelovPicardGroup.ofInfinitePart_eq_zero_iff.mpr hl, TensorProduct.tmul_zero]

/-- The hermitian $`\mathbb{Q}`-line of $`(\mathcal{O} K, \lambda)` vanishes exactly when $`\lambda`
lies in the $`\mathbb{Q}`-span of the unit lattice. -/
theorem ofInfinitePart_eq_zero_iff {l : InfinitePlace K → ℝ} :
    ofInfinitePart K l = 0 ↔
      l ∈ Submodule.span ℚ (unitLogSubgroup K : Set (InfinitePlace K → ℝ)) := by
  rw [← LinearMap.mem_ker, ker_ofInfinitePart]

/-- The class $`1 \otimes [(\mathcal{O} K, \lambda)]` vanishes in
$`\operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}}` exactly when $`\lambda` lies in the
$`\mathbb{Q}`-span of the unit lattice; the simp normal form of
{name}`TauCeti.RatArakelovPicardGroup.ofInfinitePart_eq_zero_iff`. -/
@[simp]
theorem one_tmul_ofInfinitePart_eq_zero_iff {l : InfinitePlace K → ℝ} :
    (1 : ℚ) ⊗ₜ[ℤ] ArakelovPicardGroup.ofInfinitePart K l = 0 ↔
      l ∈ Submodule.span ℚ (unitLogSubgroup K : Set (InfinitePlace K → ℝ)) := by
  rw [← ofInfinitePart_apply, ofInfinitePart_eq_zero_iff]

variable (K)

/-- The isomorphism
$`\mathbb{R}^{\operatorname{InfinitePlace}(K)} / \mathbb{Q} \cdot \log |(\mathcal{O} K)^\times| \simeq \operatorname{Pic}^{\mathcal{O} K}_{\mathbb{Q}}`
of $`\mathbb{Q}`-vector spaces induced by {name}`TauCeti.RatArakelovPicardGroup.ofInfinitePart`: the
hermitian $`\mathbb{Q}`-lines are the archimedean coefficient vectors modulo the $`\mathbb{Q}`-span
of the unit lattice. -/
def ofInfinitePartQuotientEquiv :
    ((InfinitePlace K → ℝ) ⧸ Submodule.span ℚ (unitLogSubgroup K : Set (InfinitePlace K → ℝ))) ≃ₗ[ℚ]
      RatArakelovPicardGroup K :=
  (Submodule.quotEquivOfEq _ _ ker_ofInfinitePart.symm).trans
    ((ofInfinitePart K).quotKerEquivOfSurjective ofInfinitePart_surjective)

variable {K}

/-- The isomorphism {name}`TauCeti.RatArakelovPicardGroup.ofInfinitePartQuotientEquiv` sends the
class of $`\lambda` to the hermitian $`\mathbb{Q}`-line of $`(\mathcal{O} K, \lambda)`. -/
@[simp]
theorem ofInfinitePartQuotientEquiv_mk (l : InfinitePlace K → ℝ) :
    ofInfinitePartQuotientEquiv K (Submodule.Quotient.mk l) = ofInfinitePart K l := by
  rw [ofInfinitePartQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end RatArakelovPicardGroup

end TauCeti
