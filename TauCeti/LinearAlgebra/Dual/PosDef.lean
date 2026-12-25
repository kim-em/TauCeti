/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting a positive definite map $`V^* \to V` along an injective map

Let $`V` and $`W` be vector spaces over a partially ordered field $`\mathbb{k}`, such as
$`\mathbb{R}`, and let $`K : V^* \to V` be a linear map which is symmetric,
$`\nu(K(\nu')) = \nu'(K(\nu))`, and positive definite, $`0 < \nu(K(\nu))` for $`\nu \ne 0`. Over
$`\mathbb{R}` and in finite dimension it is the inverse of an inner product on $`V`, and
$`\nu \mapsto \nu(K(\nu))` is the dual norm square on $`V^*`; this is how norm squares of moment
maps are written. Let $`\Phi : W \to V` be an injective linear map, such as the inclusion of a
subspace or the differential of the inclusion of a Lie subgroup.

* A positive definite $`K` is injective ({forward}`LinearMap.injective_of_posDef`). A right inverse
  $`K` of a symmetric positive definite form $`B` on $`V`, $`B(K(\nu)) = \nu`, is a two-sided
  inverse and is itself symmetric and positive definite
  ({forward}`LinearMap.BilinForm.leftInverse_and_symm_and_posDef_of_rightInverse`).
* A covector $`\nu` with $`K \nu` in the image of $`\Phi` is determined by its restriction
  $`\nu \circ \Phi` ({forward}`LinearMap.injOn_comp_setOf_apply_mem_range`): for two such covectors,
  $`d = \nu - \nu'` has $`K d = \Phi w`, so $`d(K(d)) = (d \circ \Phi)(w)`, which vanishes when the
  restrictions agree.
* Restricting the symmetric positive definite form $`\langle K^{-1} \cdot, \cdot\rangle` of $`V` to
  $`W` along $`\Phi` and inverting gives a symmetric positive definite $`L : W^* \to W` with
  $`L (\nu \circ \Phi) = w` whenever $`K \nu = \Phi w`
  ({forward}`LinearMap.exists_symm_posDef_apply_comp_eq`). So the norm square defined by $`L` on
  $`W^*` agrees with that of $`K` on the covectors $`\nu` with $`K \nu \in \Phi(W)`:
  $`(\nu \circ \Phi)(L(\nu \circ \Phi)) = \nu(K(\nu))`.
* When $`K` inverts a form $`B` on $`V`, $`K(B(a)) = a`, the map $`\Phi \circ L` identifies $`W^*`
  with the image $`t` of $`\Phi`, inverting $`q \mapsto B q \circ \Phi`, and carries
  $`l \mapsto l(L(l))` to $`q \mapsto B q q`. So a closest point to the origin of a convex hull in
  $`W^*` for $`L` is the restriction of a closest point to the origin of the corresponding convex
  hull in $`t` for $`B` ({forward}`LinearMap.mem_convexHull_and_isMinOn_setOf_comp_mem`).

These are used to pass from the norm square of the moment map of a compact Lie group to that of
its maximal torus.
-/

public section

open Module

namespace LinearMap

section CommRing

variable {𝕜 V W : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] (K : Dual 𝕜 V →ₗ[𝕜] V) {Φ : W →ₗ[𝕜] V}

/-- *A covector is determined by its restriction.* Let $`K : V^* \to V` be positive definite and
$`\Phi : W \to V` linear. A covector $`\nu` with $`K \nu` in the image of {lean}`Φ` is determined by
its restriction $`\nu \circ \Phi` to {lean}`W`. -/
theorem injOn_comp_setOf_apply_mem_range (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν)) :
    Set.InjOn (fun ν : Dual 𝕜 V ↦ ν ∘ₗ Φ) {ν | K ν ∈ LinearMap.range Φ} := by
  rintro ν ⟨w, hw⟩ ν' ⟨w', hw'⟩ hνν'
  by_contra hne
  have hd := hKpos (ν - ν') (sub_ne_zero.2 hne)
  have h0 : ν (Φ (w - w')) = ν' (Φ (w - w')) := LinearMap.congr_fun hνν' (w - w')
  rw [map_sub K, ← hw, ← hw', ← map_sub, LinearMap.sub_apply] at hd
  exact (sub_self (ν' (Φ (w - w')))).not_gt (h0 ▸ hd)

/-- *A positive definite map $`V^* \to V` is injective.* If $`0 < \nu(K(\nu))` for every covector
$`\nu \ne 0`, then {lean}`K` is injective. -/
theorem injective_of_posDef (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν)) :
    Function.Injective K := by
  refine (injective_iff_map_eq_zero K).2 fun ν hν ↦ ?_
  by_contra hne
  simpa [hν] using hKpos ν hne

/-- *The inverse of a symmetric positive definite form.* Let {lean}`B` be a symmetric positive
definite form on {lean}`V` and $`K : V^* \to V` a right inverse of {lean}`B`, $`B(K(\nu)) = \nu`.
Then {lean}`K` is also a left inverse, $`K(B(a)) = a`, and {lean}`K` is symmetric and positive
definite.
-/
theorem BilinForm.leftInverse_and_symm_and_posDef_of_rightInverse (B : LinearMap.BilinForm 𝕜 V)
    {K : Dual 𝕜 V →ₗ[𝕜] V} (hBs : BilinForm.IsSymm B) (hpos : ∀ a, a ≠ 0 → 0 < B a a)
    (hBK : ∀ ν, B (K ν) = ν) :
    (∀ a, K (B a) = a) ∧ (∀ ν ν' : Dual 𝕜 V, ν (K ν') = ν' (K ν)) ∧
      ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν) := by
  have hKB (a) : K (B a) = a := by
    by_contra hne
    have h0 := hpos _ (sub_ne_zero.2 hne)
    simp [hBK] at h0
  refine ⟨hKB, fun ν ν' ↦ ?_, fun ν hν ↦ ?_⟩
  · calc ν (K ν') = B (K ν) (K ν') := by rw [hBK]
      _ = B (K ν') (K ν) := hBs.eq _ _
      _ = ν' (K ν) := by rw [hBK]
  · rw [← hBK ν, hKB]
    exact hpos _ fun h0 ↦ hν (by rw [← hBK ν, h0, map_zero])

end CommRing

section Field

variable {𝕜 V W : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] (K : Dual 𝕜 V →ₗ[𝕜] V) {Φ : W →ₗ[𝕜] V}

/-- *Restricting a positive definite map $`V^* \to V` along an injective map.* Let $`K : V^* \to V`
be symmetric and positive definite and $`\Phi : W \to V` injective, in finite dimension. Then some
symmetric positive definite $`L : W^* \to W` sends the restriction $`\nu \circ \Phi` of a covector
$`\nu` with $`K \nu = \Phi w` to $`w`. -/
theorem exists_symm_posDef_apply_comp_eq [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
    (hK : ∀ ν ν' : Dual 𝕜 V, ν (K ν') = ν' (K ν)) (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν))
    (hΦ : Function.Injective Φ) :
    ∃ L : Dual 𝕜 W →ₗ[𝕜] W, (∀ l l' : Dual 𝕜 W, l (L l') = l' (L l)) ∧
      (∀ l : Dual 𝕜 W, l ≠ 0 → 0 < l (L l)) ∧
      ∀ (ν : Dual 𝕜 V) (w : W), K ν = Φ w → L (ν ∘ₗ Φ) = w := by
  have hKinj : Function.Injective K := K.injective_of_posDef hKpos
  let eK := K.linearEquivOfInjective hKinj Subspace.dual_finrank_eq
  have heK (ν : Dual 𝕜 V) : eK ν = K ν := K.linearEquivOfInjective_apply hKinj _ ν
  -- `P w = (K⁻¹ (Φ w)) ∘ Φ` is the restriction to `W` of the inner product `⟨K⁻¹ ·, ·⟩`.
  let P : W →ₗ[𝕜] Dual 𝕜 W := Φ.dualMap ∘ₗ eK.symm.toLinearMap ∘ₗ Φ
  have hP (w u : W) : P w u = eK.symm (Φ w) (Φ u) := by simp [P, LinearMap.dualMap_apply]
  have hKΦ (w : W) : K (eK.symm (Φ w)) = Φ w := by rw [← heK, eK.apply_symm_apply]
  have hsymm (w u : W) : eK.symm (Φ w) (Φ u) = eK.symm (Φ u) (Φ w) := by
    simpa only [hKΦ] using hK (eK.symm (Φ w)) (eK.symm (Φ u))
  have hPinj : Function.Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun w hw ↦ ?_
    have h0 : eK.symm (Φ w) = 0 := by
      by_contra hne
      have := hKpos _ hne
      rw [hKΦ, ← hP, hw, LinearMap.zero_apply] at this
      exact lt_irrefl _ this
    exact hΦ (by rw [map_zero, ← hKΦ w, h0, map_zero])
  let eP := P.linearEquivOfInjective hPinj Subspace.dual_finrank_eq.symm
  have heP (l : Dual 𝕜 W) (u : W) : l u = eK.symm (Φ (eP.symm l)) (Φ u) := by
    rw [← hP]
    exact congrArg (· u) (eP.apply_symm_apply l).symm
  refine ⟨eP.symm.toLinearMap, fun l l' ↦ ?_, fun l hl ↦ ?_, fun ν w hν ↦ ?_⟩
  · simp only [LinearEquiv.coe_toLinearMap]
    rw [heP l, heP l', hsymm]
  · simp only [LinearEquiv.coe_toLinearMap]
    have hne : eK.symm (Φ (eP.symm l)) ≠ 0 := by
      intro h0
      refine hl (eP.symm.injective ?_)
      rw [map_zero]
      exact hΦ (by rw [map_zero, ← hKΦ, h0, map_zero])
    simpa only [heP l, hKΦ] using hKpos _ hne
  · -- `ν = K⁻¹ (Φ w)`, so `ν ∘ Φ = P w`.
    have hν' : ν = eK.symm (Φ w) := by rw [← hν, ← heK, eK.symm_apply_apply]
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hν',
      P.linearEquivOfInjective_apply hPinj]
    ext u
    exact (hP w u).symm

end Field

end LinearMap

namespace LinearMap

section Convex

variable {𝕜 V W : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] {B : LinearMap.BilinForm 𝕜 V} {K : Dual 𝕜 V →ₗ[𝕜] V}
  {Φ : W →ₗ[𝕜] V} {t : Submodule 𝕜 V} {L : Dual 𝕜 W →ₗ[𝕜] W}

/-- *Closest points along a restriction.* Let $`K : V^* \to V` invert a form {lean}`B` on {lean}`V`,
$`K(B(a)) = a`, let $`\Phi : W \to V` be a linear map with image {lean}`t`, and let $`L : W^* \to W`
be injective with $`L (\nu \circ \Phi) = w` whenever $`K \nu = \Phi w`, as for the positive definite
{lean}`L` that {name}`LinearMap.exists_symm_posDef_apply_comp_eq` provides. If the restriction
{lean}`B p ∘ Φ` of the covector of a point $`p \in t` lies in the convex hull of a set
$`S \subseteq W^*` and minimizes $`l \mapsto l(L(l))` there, then {lean}`p` lies in the convex hull
of the points $`q \in t` with $`B q \circ \Phi \in S` and minimizes $`q \mapsto B q q` there. -/
theorem mem_convexHull_and_isMinOn_setOf_comp_mem (hKB : ∀ a, K (B a) = a)
    (hΦ : LinearMap.range Φ = t) (hLinj : Function.Injective L)
    (hL : ∀ (ν : Dual 𝕜 V) (w : W), K ν = Φ w → L (ν ∘ₗ Φ) = w) {S : Set (Dual 𝕜 W)} {p : t}
    (hp : B p ∘ₗ Φ ∈ convexHull 𝕜 S)
    (hmin : IsMinOn (fun l ↦ l (L l)) (convexHull 𝕜 S) (B p ∘ₗ Φ)) :
    p ∈ convexHull 𝕜 {q : t | B q ∘ₗ Φ ∈ S} ∧
      IsMinOn (fun q : t ↦ B q q) (convexHull 𝕜 {q : t | B q ∘ₗ Φ ∈ S}) p := by
  -- `Λ = Φ ∘ L : W* → t` and `A : q ↦ B q ∘ Φ` are inverse to each other.
  let Λ : Dual 𝕜 W →ₗ[𝕜] t :=
    (Φ ∘ₗ L).codRestrict t fun l ↦ hΦ ▸ LinearMap.mem_range_self Φ (L l)
  let A : t →ₗ[𝕜] Dual 𝕜 W := Φ.dualMap ∘ₗ B ∘ₗ t.subtype
  have hA (q : t) : A q = B q ∘ₗ Φ := LinearMap.dualMap_apply' _ _
  have hΛ (l : Dual 𝕜 W) : (Λ l : V) = Φ (L l) := LinearMap.codRestrict_apply _ _ l
  have hAΛ (l : Dual 𝕜 W) : A (Λ l) = l := by
    rw [hA]
    exact hLinj (hL _ _ (by rw [hKB, hΛ]))
  have hΛA (q : t) : Λ (A q) = q := by
    obtain ⟨w, hw⟩ : (q : V) ∈ LinearMap.range Φ := hΦ ▸ q.property
    refine Subtype.ext ?_
    simp only [Λ, LinearMap.codRestrict_apply, LinearMap.comp_apply, hA, hL _ w (by rw [hKB, hw])]
    exact hw
  -- The closest-point problem in `t` is that in `W*`, transported by `Λ`.
  have hconv : convexHull 𝕜 {q : t | B q ∘ₗ Φ ∈ S} = Λ '' convexHull 𝕜 S := by
    rw [LinearMap.image_convexHull]
    congr 1
    ext q
    refine ⟨fun hq ↦ ⟨A q, (hA q).symm ▸ hq, hΛA q⟩, ?_⟩
    rintro ⟨l, hl, rfl⟩
    rwa [Set.mem_ofPred_eq, ← hA, hAΛ]
  rw [hconv, ← hΛA p]
  refine ⟨Set.mem_image_of_mem _ ((hA p).symm ▸ hp), ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  have hsq (l : Dual 𝕜 W) : B (Λ l) (Λ l) = l (L l) := by
    rw [← LinearMap.congr_fun (hAΛ l) (L l), hA, LinearMap.comp_apply, hΛ]
  simpa only [Set.mem_ofPred_eq, hsq, hA] using hmin hl

end Convex

end LinearMap
