/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Affinoid.PowerBounded
public import TauCeti.RingTheory.Affinoid.LaurentFraction.Basic
public import TauCeti.RingTheory.Affinoid.Subdomain.Basic

import TauCeti.RingTheory.Affinoid.QuotientNorm

import TauCeti.RingTheory.Affinoid.Restricted.PointNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Laurent domains of affinoid algebras

Let $`A` be an affinoid algebra over a complete nonarchimedean field $`K`, and let
$`f = (f_1, \ldots, f_r)` and $`g = (g_1, \ldots, g_s)` be families in $`A`. The Laurent domain

$`L(f, g^{-1}) = \{x \in \operatorname{Sp} A : |f_i(x)| \le 1 \text{ and } |g_j(x)| \ge 1 \text{ for all } i, j\}`

is a set of classical points, that is, of maximal ideals of $`A`. This file proves the universal
property of the Laurent fraction algebra
$`A\langle f, g^{-1}\rangle = A\langle X, Y\rangle / (X_i - f_i, g_j Y_j - 1)` in terms of classical
points: for an affinoid algebra $`B` with a complete ultrametric algebra norm, a $`K`-algebra map
$`\varphi : A \to B` factors through $`A\langle f, g^{-1}\rangle` if and only if the induced map
$`\operatorname{Sp} B \to \operatorname{Sp} A` takes values in $`L(f, g^{-1})`, and the
factorisation is then unique. In particular every classical point of $`A\langle f, g^{-1}\rangle`
lies over a point of $`L(f, g^{-1})`. The structure map represents this set as an affinoid subdomain
({forward (full := TauCeti.LaurentFraction.isAffinoidSubdomainMap)}`LaurentFraction.isAffinoidSubdomainMap`),
with no norm or topology required on the test algebras in that universal property. This file also
handles intersections of Laurent domains and iterated Laurent presentations.

The universal property is the point-free one of {name}`TauCeti.LaurentFraction.existsUnique_algHom`
(each $`\varphi f_i` is power-bounded, each $`\varphi g_j` is a unit with power-bounded inverse),
translated by the pointwise descriptions of power-bounded elements
({name}`TauCeti.IsAffinoidAlgebra.isPowerBounded_iff_forall_pointNorm_le_one`) and of units with
power-bounded inverse ({name}`TauCeti.IsAffinoidAlgebra.isUnit_and_isPowerBounded_inverse_iff`) in
$`B`.

## Main definitions

* {forward}`TauCeti.laurentDomain` applied to $`K`, $`f` and $`g`: the Laurent domain
  $`L(f, g^{-1}) \subseteq \operatorname{Sp} A`.

## Main results

* {forward}`TauCeti.laurentDomain_smul_one_sub_eq_basicOpen`: the clopen Zariski domain $`D(e)` of
  an idempotent $`e` is a Weierstrass domain.
* {forward}`TauCeti.laurentDomain_append`: concatenating two families of Laurent inequalities gives
  the intersection of their Laurent domains.
* {forward}`TauCeti.IsAffinoidSubdomainMap.image_laurentDomain`: under a map representing the first
  Laurent domain, the image of the second Laurent domain is the concatenated Laurent domain.
* {forward}`TauCeti.IsAffinoidAlgebra.range_maximalSpectrumComap_subset_laurentDomain_iff`:
  $`\operatorname{Sp} B \to \operatorname{Sp} A` lands in $`L(f, g^{-1})` if and only if every
  $`\varphi f_i` is power-bounded and every $`\varphi g_j` is a unit with power-bounded inverse.
* {forward}`TauCeti.LaurentFraction.existsUnique_algHom_iff_range_subset`: the universal property of
  $`A\langle f, g^{-1}\rangle` in terms of classical points.
* {forward}`TauCeti.LaurentFraction.pointNorm_algebraMap_le_one` and
  {forward}`TauCeti.LaurentFraction.one_le_pointNorm_algebraMap`: $`|f_i| \le 1` and $`|g_j| \ge 1`
  at every classical point of $`A\langle f, g^{-1}\rangle`.
* {forward}`TauCeti.LaurentFraction.isAffinoidSubdomainMap`: the Laurent fraction algebra represents
  the Laurent domain as an affinoid subdomain, including empty domains and nonreduced algebras.
* {forward}`TauCeti.LaurentFraction.isAffinoidSubdomainMap_iterate`: successively imposing Laurent
  inequalities represents the concatenated Laurent domain via the composite structure map.
* {forward}`TauCeti.LaurentFraction.maximalSpectrumComap_mem_laurentDomain`: the map
  $`\operatorname{Sp} A\langle f, g^{-1}\rangle \to \operatorname{Sp} A` takes values in
  $`L(f, g^{-1})`.
* {forward}`TauCeti.IsAffinoidSubdomainMap.surjective_restrictedLift`: the coordinate ring of the
  Weierstrass domain $`\{|f_i| \le 1\}` is generated over $`A` by the images of the $`f_i`.

## References

* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §§7.2.2 and
  7.2.3.
-/

public section

namespace TauCeti

universe u

variable {K : Type*} [NontriviallyNormedField K]

section LaurentDomain

variable {A : Type*} [CommRing A] [Algebra K A] {r s : ℕ}

variable (K) in
/-- *The Laurent domain*
$`L(f, g^{-1}) = \{x \in \operatorname{Sp} A : |f_i(x)| \le 1, |g_j(x)| \ge 1 \text{ for all } i, j\}`
of classical points of {lean}`A`, with absolute values computed by {name}`TauCeti.pointNorm`. When
{lean}`A` is affinoid, maps factoring through the Laurent fraction algebra
$`A\langle f, g^{-1}\rangle` are exactly those whose classical points land in it
({forward}`TauCeti.LaurentFraction.existsUnique_algHom_iff_range_subset`). -/
def laurentDomain (f : Fin r → A) (g : Fin s → A) : Set (MaximalSpectrum A) :=
  {x | (∀ i, pointNorm K x (f i) ≤ 1) ∧ ∀ j, 1 ≤ pointNorm K x (g j)}

@[simp]
theorem mem_laurentDomain {f : Fin r → A} {g : Fin s → A} {x : MaximalSpectrum A} :
    x ∈ laurentDomain K f g ↔ (∀ i, pointNorm K x (f i) ≤ 1) ∧ ∀ j, 1 ≤ pointNorm K x (g j) :=
  Iff.rfl

/-- Concatenating Laurent inequalities takes the intersection of the two Laurent domains. -/
@[simp]
theorem laurentDomain_append {r' s' : ℕ} (f : Fin r → A) (g : Fin s → A)
    (f' : Fin r' → A) (g' : Fin s' → A) :
    laurentDomain K (Fin.append f f') (Fin.append g g') =
      laurentDomain K f g ∩ laurentDomain K f' g' := by
  ext x
  simp only [mem_laurentDomain, Set.mem_inter_iff, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right]
  tauto

/-- *Clopen Zariski domains are Weierstrass domains.* For an idempotent {lean}`e` and $`c \in K`
with $`1 < \|c\|`, the Weierstrass domain $`\{x \in \operatorname{Sp} A : |c (1 - e)(x)| \le 1\}` is
$`D(e)`. -/
theorem laurentDomain_smul_one_sub_eq_basicOpen {e : A} (he : IsIdempotentElem e) {c : K}
    (hc : 1 < ‖c‖) :
    laurentDomain K ![c • (1 - e)] ![] = MaximalSpectrum.basicOpen e := by
  ext x
  simp only [mem_laurentDomain, Fin.forall_fin_one, Matrix.cons_val_zero, IsEmpty.forall_iff,
    and_true, SetLike.mem_coe, MaximalSpectrum.mem_basicOpen]
  refine ⟨fun h hex ↦ ?_, fun hex ↦ ?_⟩
  · -- On the zero set of `e`, `c (1 - e)` takes the value `c`.
    have hsub : c • (1 - e) - algebraMap K A c ∈ x.asIdeal := by
      have : c • (1 - e) - algebraMap K A c = -(algebraMap K A c * e) := by
        rw [Algebra.smul_def]; ring
      exact this ▸ x.asIdeal.neg_mem (x.asIdeal.mul_mem_left _ hex)
    rw [pointNorm_eq_of_sub_mem hsub, pointNorm_algebraMap] at h
    linarith
  · -- Off the zero set of `e`, `1 - e` vanishes, since `e (1 - e) = 0`.
    have h1 : 1 - e ∈ x.asIdeal :=
      (x.isMaximal.isPrime.mem_or_mem (he.mul_one_sub_self ▸ x.asIdeal.zero_mem)).resolve_left hex
    rw [pointNorm_eq_of_sub_mem (g := 0) (by simpa using x.asIdeal.smul_of_tower_mem c h1),
      pointNorm_zero]
    exact zero_le_one

end LaurentDomain

variable [IsUltrametricDist K] [CompleteSpace K]

namespace IsAffinoidAlgebra

variable {A : Type*} [CommRing A] [Algebra K A] {r s : ℕ}
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

/-- *Maps landing in a Laurent domain.* For a {lean}`K`-algebra map $`\varphi : A \to B` into an
affinoid algebra with a complete ultrametric algebra norm, the induced map
$`\operatorname{Sp} B \to \operatorname{Sp} A` takes values in the Laurent domain $`L(f, g^{-1})` if
and only if every $`\varphi f_i` is power-bounded and every $`\varphi g_j` is a unit of {lean}`B`
with power-bounded inverse. -/
theorem range_maximalSpectrumComap_subset_laurentDomain_iff (hB : IsAffinoidAlgebra K B)
    (φ : A →ₐ[K] B) {f : Fin r → A} {g : Fin s → A} :
    Set.range (hB.maximalSpectrumComap φ) ⊆ laurentDomain K f g ↔
      (∀ i, Huber.IsPowerBounded (φ (f i))) ∧
        ∀ j, IsUnit (φ (g j)) ∧ Huber.IsPowerBounded (Ring.inverse (φ (g j))) := by
  simp_rw [hB.isUnit_and_isPowerBounded_inverse_iff, hB.isPowerBounded_iff_forall_pointNorm_le_one,
    Set.range_subset_iff, mem_laurentDomain, pointNorm_maximalSpectrumComap]
  exact ⟨fun h ↦ ⟨fun i y ↦ (h y).1 i, fun j y ↦ (h y).2 j⟩,
    fun ⟨hf, hg⟩ y ↦ ⟨fun i ↦ hf i y, fun j ↦ hg j y⟩⟩

end IsAffinoidAlgebra

namespace IsAffinoidSubdomainMap

variable {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {r s r' s' : ℕ} {f : Fin r → A} {g : Fin s → A} {φ : A →ₐ[K] B}

/-- The image of the Laurent domain defined by a second family is the Laurent domain defined
by concatenating both families. This is a statement on classical points, with the first
Laurent domain represented by {lean}`φ`. -/
theorem image_laurentDomain (hφ : IsAffinoidSubdomainMap φ (laurentDomain K f g))
    (hA : IsAffinoidAlgebra K A) (f' : Fin r' → A) (g' : Fin s' → A) :
    hφ.isAffinoidAlgebra.maximalSpectrumComap φ ''
      laurentDomain K (φ ∘ f') (φ ∘ g') =
        laurentDomain K (Fin.append f f') (Fin.append g g') := by
  rw [laurentDomain_append]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hφ.range_maximalSpectrumComap_subset ⟨y, rfl⟩, ?_⟩
    simpa only [mem_laurentDomain, Function.comp_apply,
      IsAffinoidAlgebra.pointNorm_maximalSpectrumComap] using hy
  · rintro ⟨hx₁, hx₂⟩
    obtain ⟨y, rfl⟩ := (hφ.range_maximalSpectrumComap hA).symm ▸ hx₁
    refine ⟨y, ?_, rfl⟩
    simpa only [mem_laurentDomain, Function.comp_apply,
      IsAffinoidAlgebra.pointNorm_maximalSpectrumComap] using hx₂

end IsAffinoidSubdomainMap

namespace LaurentFraction

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A]
  (hA : IsAffinoidAlgebra K A) {r s : ℕ} {f : Fin r → A} {g : Fin s → A}
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
  (hB : IsAffinoidAlgebra K B)

include hA hB in
/-- *The universal property of $`A\langle f, g^{-1}\rangle` in terms of classical points.* Let
{lean}`A` and {lean}`B` be affinoid algebras with complete ultrametric algebra norms. A
{lean}`K`-algebra map $`\varphi : A \to B` extends to a {lean}`K`-algebra map
$`A\langle f, g^{-1}\rangle \to B` if and only if the induced map
$`\operatorname{Sp} B \to \operatorname{Sp} A` takes values in the Laurent domain $`L(f, g^{-1})`,
and the extension is then unique. -/
theorem existsUnique_algHom_iff_range_subset (φ : A →ₐ[K] B) :
    (∃! ψ : LaurentFraction f g →ₐ[K] B, ∀ a, ψ (algebraMap A _ a) = φ a) ↔
      Set.range (hB.maximalSpectrumComap φ) ⊆ laurentDomain K f g := by
  rw [existsUnique_algHom hA hB, hB.range_maximalSpectrumComap_subset_laurentDomain_iff]

include hA in
/-- Each $`f_i` has absolute value at most one at every classical point of
$`A\langle f, g^{-1}\rangle`. -/
theorem pointNorm_algebraMap_le_one (x : MaximalSpectrum (LaurentFraction f g)) (i : Fin r) :
    pointNorm K x (algebraMap A (LaurentFraction f g) (f i)) ≤ 1 :=
  mk_X_castAdd (g := g) i ▸ hA.pointNorm_quotientMk_X_le_one x _

include hA in
/-- Each $`g_j` has absolute value at least one at every classical point of
$`A\langle f, g^{-1}\rangle`. -/
theorem one_le_pointNorm_algebraMap (x : MaximalSpectrum (LaurentFraction f g)) (j : Fin s) :
    1 ≤ pointNorm K x (algebraMap A (LaurentFraction f g) (g j)) := by
  -- `|gⱼ(x)| · |gⱼ⁻¹(x)| = 1` with `|gⱼ⁻¹(x)| ≤ 1`.
  have h := congrArg (pointNorm K x) (algebraMap_mul_inverse_algebraMap (f := f) (g := g) j)
  rw [(isAffinoidAlgebra hA f g).pointNorm_mul, pointNorm_one] at h
  exact h.ge.trans (mul_le_of_le_one_right (pointNorm_nonneg _)
    (mk_X_natAdd (f := f) j ▸ hA.pointNorm_quotientMk_X_le_one x _))

include hA in
/-- Every classical point of $`A\langle f, g^{-1}\rangle` lies over a point of the Laurent domain
$`L(f, g^{-1})`. -/
theorem maximalSpectrumComap_mem_laurentDomain (x : MaximalSpectrum (LaurentFraction f g)) :
    (isAffinoidAlgebra hA f g).maximalSpectrumComap (IsScalarTower.toAlgHom K A _) x ∈
      laurentDomain K f g := by
  simp only [mem_laurentDomain, IsAffinoidAlgebra.pointNorm_maximalSpectrumComap,
    IsScalarTower.coe_toAlgHom']
  exact ⟨pointNorm_algebraMap_le_one hA x, one_le_pointNorm_algebraMap hA x⟩

include hA in
/-- *Laurent domains are affinoid subdomains.* The structure map $`A \to A\langle f, g^{-1}\rangle`
represents $`L(f, g^{-1})` among all affinoid test algebras, without choosing norms on those test
algebras. No unit-ideal condition on {lean}`f` and {lean}`g` is required. -/
theorem isAffinoidSubdomainMap :
    IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K A (LaurentFraction f g))
      (laurentDomain K f g) where
  isAffinoidAlgebra := isAffinoidAlgebra hA f g
  range_maximalSpectrumComap_subset :=
    Set.range_subset_iff.mpr (maximalSpectrumComap_mem_laurentDomain hA)
  existsUnique_algHom {C} _ _ hC ψ hψ := by
    -- The predicate is algebraic; equip the test algebra with a residue norm only here.
    let := hC.residueNormedCommRing
    let := hC.residueNormedAlgebra
    have := hC.isUltrametricDist_residueNormedCommRing
    have := hC.completeSpace_residueNormedCommRing
    obtain ⟨χ, hχ, huniq⟩ := (existsUnique_algHom_iff_range_subset hA hC ψ).mpr hψ
    exact ⟨χ, AlgHom.ext hχ, fun θ hθ ↦ huniq θ (AlgHom.congr_fun hθ)⟩

section Iterate

variable {A B : Type u} [CommRing A] [Algebra K A]
  [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
  {r s r' s' : ℕ} {f : Fin r → A} {g : Fin s → A} {φ : A →ₐ[K] B}

/-- Successively imposing Laurent inequalities represents the concatenated Laurent domain,
compatibly with the composite structure map from {lean}`A`. -/
theorem isAffinoidSubdomainMap_iterate
    (hφ : IsAffinoidSubdomainMap φ (laurentDomain K f g)) (hA : IsAffinoidAlgebra K A)
    (f' : Fin r' → A) (g' : Fin s' → A) :
    IsAffinoidSubdomainMap
      ((IsScalarTower.toAlgHom K B (LaurentFraction (φ ∘ f') (φ ∘ g'))).comp φ)
      (laurentDomain K (Fin.append f f') (Fin.append g g')) := by
  rw [← hφ.image_laurentDomain hA f' g']
  exact hφ.comp hA (isAffinoidSubdomainMap hφ.isAffinoidAlgebra)

end Iterate

end LaurentFraction

namespace IsAffinoidSubdomainMap

variable {A : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] {W : Type u} [NormedCommRing W] [NormedAlgebra K W] [IsUltrametricDist W]
  [CompleteSpace W] {k : ℕ} {f : Fin k → A} {ι : A →ₐ[K] W}

/-- *Weierstrass domains are generated by their defining functions.* Let $`\iota : A \to W`
represent the Weierstrass domain
$`\{x \in \operatorname{Sp} A : |f_1(x)|, \ldots, |f_k(x)| \le 1\}`, for affinoid algebras {lean}`A`
and {lean}`W` with complete ultrametric algebra norms. Then the extension
$`A\langle X_1, \ldots, X_k\rangle \to W` of {lean}`ι` sending $`X_i` to $`\iota f_i` is surjective:
it is the quotient map onto the Weierstrass fraction algebra
$`A\langle f\rangle = A\langle X\rangle / (X_i - f_i)` followed by the isomorphism
$`A\langle f\rangle \simeq W` ({name}`algEquiv`). -/
theorem surjective_restrictedLift (hA : IsAffinoidAlgebra K A)
    (h : IsAffinoidSubdomainMap ι (laurentDomain K f ![]))
    (hf : ∀ i, Huber.IsPowerBounded (ι (f i))) :
    Function.Surjective (hA.restrictedLift h.isAffinoidAlgebra ι hf) := by
  let e := (LaurentFraction.isAffinoidSubdomainMap (g := (![] : Fin 0 → A)) hA).algEquiv h
  rw [LaurentFraction.restrictedLift_eq_comp_mkₐ hA h.isAffinoidAlgebra hf e.toAlgHom
    (algEquiv_apply _ h)]
  exact e.surjective.comp Ideal.Quotient.mk_surjective

end IsAffinoidSubdomainMap

end TauCeti
