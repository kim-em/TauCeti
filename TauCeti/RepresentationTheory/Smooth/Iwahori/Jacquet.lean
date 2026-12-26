/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Iwahori.UOperatorBijective

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Localization
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import scripts.DocRoles

set_option doc.verso true

/-!
# Pro-$`p` Iwahori invariants and the unnormalised Jacquet module

Let $`K` be a valued field with valuation subring $`\mathcal{O}` (the
{name}`Valuation.valuationSubring` of {name}`Valued.v` on $`K`) and let
$`I_1 \subseteq \operatorname{GL}_m(K)` be the image of the pro-$`p` Iwahori subgroup
$`\operatorname{iwahoriOne}(m, \mathcal{O})`, assumed compact with invertible pro-order over a
commutative ring $`R` ($`\operatorname{HasUnitProOrder}(R, I_1)`). Let $`\mathcal{N}` (given by
{name}`TauCeti.upperUnitriangularGroup` for $`m` and $`K`) be the upper-unitriangular subgroup,
$`\mathcal{T}` the diagonal torus $`m \to K^x` embedded via
{name}`Matrix.GeneralLinearGroup.diagonal`, and
$`\mathcal{T}_1 := \operatorname{diagonal}^{-1}(I_1)` the subgroup of diagonal matrices congruent to
$`1` modulo the maximal ideal of $`\mathcal{O}`.

For any smooth $`R`-linear representation $`\rho` of $`\operatorname{GL}_m(K)` on an $`R`-module
$`V`, the unnormalised Jacquet module is the coinvariants module
$`V_{\mathcal{N}} = \operatorname{Coinvariants}(\rho|_{\mathcal{N}})` with projection
$`pr_{\mathcal{N}}`, the map {name}`Representation.Coinvariants.mk` of the restriction of $`\rho` to
$`\mathcal{N}`. Since $`\mathcal{T}` normalises $`\mathcal{N}`, $`\rho` descends to a torus
representation $`\rho_{\mathcal{N}}` (that is, {name}`Representation.jacquetRep` of $`\rho`) on
$`V_{\mathcal{N}}`.

## Main definitions

* {forward}`Representation.iwahoriInvariantsToJacquetInvariants`: the restriction of
  $`pr_{\mathcal{N}}` to a linear map from $`V^{I_1}` into $`(V_{\mathcal{N}})^{\mathcal{T}_1}`.
* {forward}`Representation.iwahoriInvariantsEquivJacquetInvariants`: the $`R`-linear equivalence
  from $`V^{I_1}` to $`(V_{\mathcal{N}})^{\mathcal{T}_1}` for {forward_lean}`m = Fin N` when
  $`\mathcal{O}` has a uniformizer and multiplicatively Archimedean value group.

## Main results

* {forward}`Representation.coinvariantsMk_uOperator_iwahoriOne`:
  $`pr_{\mathcal{N}}(U_t x) = \rho_{\mathcal{N}}(t)(pr_{\mathcal{N}}(x))` for $`x \in V^{I_1}` and
  every dominant $`t`.
* {forward}`Representation.coinvariantsMk_doubleCosetOperator_diagGL`: $`pr_{\mathcal{N}}`
  intertwines the double-coset operator of $`I_1 \cdot \operatorname{diagonal}(t) \cdot I_1` with
  $`\deg(t) \cdot \rho_{\mathcal{N}} t`.
* {forward}`Representation.coe_iwahoriInvariantsToJacquetInvariants_apply` and
  {forward}`Representation.coe_iwahoriInvariantsEquivJacquetInvariants_apply`: underlying value of
  the map and equivalence on $`V^{I_1}`.
* {forward}`Representation.eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer`: for
  $`y` in the {name}`Representation.Coinvariants.ker` of the restriction of $`\rho` to
  $`\mathcal{N}`, $`e_{I_1}(\rho(\operatorname{diagonal}(t^k))(y)) = 0` for large $`k`.
* {forward}`Representation.iwahoriInvariantsToJacquetInvariants_injective`,
  {forward}`Representation.iwahoriInvariantsToJacquetInvariants_surjective`, and
  {forward}`Representation.iwahoriInvariantsToJacquetInvariants_bijective`: $`pr_{\mathcal{N}}` maps
  $`V^{I_1}` bijectively onto $`(V_{\mathcal{N}})^{\mathcal{T}_1}`.
* {forward}`Representation.forall_uOperator_eq_smul_iff_jacquetRep_eq_smul` and
  {forward}`Representation.ne_zero_and_forall_uOperator_eq_smul_iff`: a (nonzero) vector
  $`x \in V^{I_1}` is a joint eigenvector of the dominant $`U_t` operators for $`\xi` if and only if
  $`pr_{\mathcal{N}} x` is a (nonzero) $`\xi`-eigenvector of $`\rho_{\mathcal{N}}` on the whole
  torus $`\mathcal{T}`.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups I_, Compositio Math. *40*
  (1980), Propositions 2.4–2.5.
* Adapted from src/Lib/LocalGL/Iwahori/ in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Representation

section Intertwining

variable {R K Γ₀ m V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V]

private theorem coinvariantsMk_apply_of_eq_mul_mul {R K m V : Type*} [CommRing R] [Ring K]
    [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V] (ρ : Representation R (GL m K) V)
    {g u d l : GL m K} (hu : u ∈ TauCeti.upperUnitriangularGroup m K) (hfac : g = u * d * l)
    {v : V} (hl : ρ l v = v) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) (ρ g v) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) (ρ d v) := by
  have hact : ρ g v = ρ u (ρ d v) := by
    rw [hfac, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hl]
  rw [hact]
  exact Coinvariants.mk_self_apply (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
    ⟨u, hu⟩ (ρ d v)

/-- On pro-$`p` Iwahori invariants $`V^{I_1}`, the projection $`pr_{\mathcal{N}}` to the
unnormalised Jacquet module intertwines every dominant $`U_t` operator with the torus action
$`\rho_{\mathcal{N}}(t)`. -/
theorem coinvariantsMk_uOperator_iwahoriOne (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) x) =
      ρ.jacquetRep t
        (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
  rw [uOperator_apply, jacquetRep_apply_mk]
  refine σ.map_smoothAverage_of_forall_apply_eq hI pr fun c ↦ ?_
  obtain ⟨u, hu_ut, hu_mem, hlow⟩ :=
    𝒪.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul c.prop
  have hl_conj : (GeneralLinearGroup.diagonal t)⁻¹ * (u⁻¹ * c.val) *
      GeneralLinearGroup.diagonal t ∈ I₁ :=
    TauCeti.diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular 𝒪 ht
      (mul_mem (inv_mem hu_mem) c.prop) hlow
  have hfac : c.val * GeneralLinearGroup.diagonal t =
      u * GeneralLinearGroup.diagonal t * ((GeneralLinearGroup.diagonal t)⁻¹ * (u⁻¹ * c.val) *
          GeneralLinearGroup.diagonal t) := by
    group
  have hact : σ c (ρ (GeneralLinearGroup.diagonal t) x) = ρ (c.val *
      GeneralLinearGroup.diagonal t) x := by
    simp [σ, map_mul]
  rw [hact]
  exact coinvariantsMk_apply_of_eq_mul_mul ρ hu_ut hfac (hx ⟨_, hl_conj⟩)

/-- On $`V^{I_1}`, the projection $`pr_{\mathcal{N}}` intertwines the pro-$`p` Iwahori double-coset
operator of $`I_1 \cdot \operatorname{diagonal}(t) \cdot I_1` with
$`\deg(t) \cdot \rho_{\mathcal{N}}(t)`.
-/
theorem coinvariantsMk_doubleCosetOperator_diagGL (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ.doubleCosetOperator
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K)))
          (GeneralLinearGroup.diagonal t) x) =
      (∏ p : {p : m × m // p.1 < p.2},
        ((Valued.v (R := K)).valuationSubring.valuation.leAddSubgroup
          ((Valued.v (R := K)).valuationSubring.valuation
            ((t p.val.1 : K) / t p.val.2))).relIndex
          (Valued.v (R := K)).valuationSubring.toSubring.toAddSubgroup) •
        ρ.jacquetRep t
          (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x) := by
  rw [doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator ρ hI ht hx,
    map_nsmul, coinvariantsMk_uOperator_iwahoriOne ρ hI ht hx]

/-- The restriction of the $`R`-linear projection $`pr_{\mathcal{N}} : V \to V_{\mathcal{N}}` to
pro-$`p` Iwahori invariants $`V^{I_1}`, landing in the $`\mathcal{T}_1`-invariants
$`(V_{\mathcal{N}})^{\mathcal{T}_1}` where $`\mathcal{T}_1` is the
{name}`Subgroup.comap` of $`I_1` along {name}`Matrix.GeneralLinearGroup.diagonal`. -/
noncomputable def iwahoriInvariantsToJacquetInvariants (ρ : Representation R (GL m K) V) :
    invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) →ₗ[R]
    invariants (ρ.jacquetRep.comp
      (((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (GeneralLinearGroup.diagonal (R := K) (n := m))).subtype)
    where
  toFun x :=
    ⟨Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x.val, fun t ↦ by
      have hx_t : ρ (GeneralLinearGroup.diagonal t.val) x.val = x.val :=
          x.prop ⟨GeneralLinearGroup.diagonal t.val, t.prop⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, jacquetRep_apply_mk, hx_t]⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' r x := Subtype.ext (map_smul _ r x.val)

/-- Underlying value of {name}`iwahoriInvariantsToJacquetInvariants`. -/
@[simp]
theorem coe_iwahoriInvariantsToJacquetInvariants_apply (ρ : Representation R (GL m K) V)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.iwahoriInvariantsToJacquetInvariants x :
        Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x.val := by
  simp only [iwahoriInvariantsToJacquetInvariants, LinearMap.coe_mk, AddHom.coe_mk]

end Intertwining

section Bijectivity

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V]

/-- Every element {lean}`y` of the coinvariant kernel $`\operatorname{ker}(\rho|_{\mathcal{N}})`
({name}`Representation.Coinvariants.ker` of the restriction of {lean}`ρ` to $`\mathcal{N}`) is
eventually annihilated by $`e_{I_1} \circ \rho(\operatorname{diagonal}(t^k))` for any strictly
dominant {lean}`t`. -/
theorem eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer
    {m : Type*} [Fintype m] [LinearOrder m] [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : StrictMono fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {y : V} (hy : y ∈ Coinvariants.ker (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      Representation.smoothAverage (σ := ρ.comp
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (GeneralLinearGroup.diagonal (t ^ k)) y) = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  have : MulArchimedean 𝒪.ValueGroupˣ :=
    (Valued.v (R := K)).mulArchimedean_valueGroup_units_valuationSubring
  rw [Coinvariants.ker] at hy
  refine Submodule.span_induction (p := fun y _ ↦ ∀ᶠ k : ℕ in Filter.atTop,
      σ.smoothAverage hI (ρ (GeneralLinearGroup.diagonal (t ^ k)) y) = 0)
    (fun z hz ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by
      filter_upwards [h₁, h₂] with k hk₁ hk₂; rw [map_add, map_add, hk₁, hk₂, add_zero])
    (fun r _ _ h₁ ↦ by
      filter_upwards [h₁] with k hk₁; rw [map_smul, map_smul, hk₁, smul_zero]) hy
  obtain ⟨⟨u, v⟩, rfl⟩ := hz
  have hu_ut := (Matrix.isUpperUnitriangular_iff _).mp
    (TauCeti.UpperUnitriangularGroup.mem_iff.mp u.prop)
  filter_upwards [𝒪.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne ht hu_ut.1
    (fun i ↦ by rw [hu_ut.2 i, sub_self, map_zero]; exact zero_lt_one)] with k hconj_mem
  have heq : ρ (GeneralLinearGroup.diagonal (t ^ k))
      ((ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) u v - v) =
      ρ (GeneralLinearGroup.diagonal (t ^ k) * u.val * (GeneralLinearGroup.diagonal (t ^ k))⁻¹)
        (ρ (GeneralLinearGroup.diagonal (t ^ k)) v) - ρ
            (GeneralLinearGroup.diagonal (t ^ k)) v := by
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_sub]
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; simp [mul_assoc]
  have hdrop : σ.smoothAverage hI (ρ (GeneralLinearGroup.diagonal (t ^ k) * u.val *
      (GeneralLinearGroup.diagonal (t ^ k))⁻¹)
      (ρ (GeneralLinearGroup.diagonal (t ^ k)) v)) = σ.smoothAverage hI
          (ρ (GeneralLinearGroup.diagonal (t ^ k)) v) :=
    σ.smoothAverage_apply_apply hI ⟨_, hconj_mem⟩ _
  rw [heq, map_sub, hdrop, sub_self]

/-- *Injectivity of $`pr_{\mathcal{N}}` on $`V^{I_1}`.* For $`\operatorname{GL}_N(K)` over a valued
field with a uniformizer and multiplicatively Archimedean value group,
$`pr_{\mathcal{N}} : V^{I_1} \to (V_{\mathcal{N}})^{\mathcal{T}_1}` is injective for every smooth
representation {lean}`ρ` over {lean}`R` such that $`I_1` is compact with pro-order invertible in
{lean}`R`. -/
theorem iwahoriInvariantsToJacquetInvariants_injective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Injective ρ.iwahoriInvariantsToJacquetInvariants := by
  obtain ⟨t, ht_strict, ht_bij⟩ :=
    exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  rw [injective_iff_map_eq_zero]; intro x hx
  have hker : x.val ∈ Coinvariants.ker
      (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) :=
    (Coinvariants.mk_eq_zero _).mp (congrArg Subtype.val hx)
  obtain ⟨k, hk⟩ :=
    (eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer ρ hI ht_strict hker).exists
  have hUk_zero : ((ρ.iwahoriUOperatorHom hI
      ⟨GeneralLinearGroup.diagonal t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k) x = 0 := by
    apply Subtype.ext
    rw [← map_pow, coe_iwahoriUOperatorHom_apply, uOperator_apply, SubmonoidClass.coe_pow,
      ← map_pow]
    exact hk
  have hpow_inj : Function.Injective ((ρ.iwahoriUOperatorHom hI
      ⟨GeneralLinearGroup.diagonal t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k) := by
    simpa only [FunLike.coe_pow_eq_iterate] using ht_bij.1.iterate k
  exact hpow_inj (hUk_zero.trans (map_zero _).symm)

/-- If $`pr_{\mathcal{N}} v` is $`\mathcal{T}_1`-invariant and
$`\operatorname{diagonal}(s)^{-1} \, l_0 \, \operatorname{diagonal}(s)` fixes {lean}`v` for every
lower-unitriangular $`l_0 \in I_1`, then
$`pr_{\mathcal{N}}(e_{I_1}(\rho(\operatorname{diagonal}(s))(v))) = \rho_{\mathcal{N}}(s)(pr_{\mathcal{N}}(v))`.
-/
private theorem coinvariantsMk_smoothAverage_diagGL_eq {m : Type*} [Fintype m] [LinearOrder m]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {s : m → Kˣ} {v : V}
    (hw : Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v ∈
      invariants (ρ.jacquetRep.comp
        (((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).comap
            (GeneralLinearGroup.diagonal (R := K) (n := m))).subtype))
    (hfix : ∀ l₀ ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)),
      (l₀ : Matrix m m K).IsLowerTriangular → (∀ i, l₀ i i = 1) →
      ρ ((GeneralLinearGroup.diagonal s)⁻¹ * l₀ * GeneralLinearGroup.diagonal s) v = v) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
                (ρ (GeneralLinearGroup.diagonal s) v)) =
      ρ.jacquetRep s
        (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
  have hconst (c : I₁) : pr (σ c (ρ (GeneralLinearGroup.diagonal s) v)) = ρ.jacquetRep s (pr v) :=
      by
    obtain ⟨u, δ, l₀, hu_ut, _, hδ_mem, hl₀_mem, hl₀_low, hl₀_diag, hc_eq⟩ :=
      TauCeti.exists_iwahoriOne_factor_upper_diag_lower c.prop
    have hfac : c.val * GeneralLinearGroup.diagonal s = u * GeneralLinearGroup.diagonal (s * δ) *
        ((GeneralLinearGroup.diagonal s)⁻¹ * l₀ * GeneralLinearGroup.diagonal s) := by
      have hcomm : GeneralLinearGroup.diagonal δ * GeneralLinearGroup.diagonal s =
          GeneralLinearGroup.diagonal (s * δ) := by
        rw [← map_mul, mul_comm]
      calc c.val * GeneralLinearGroup.diagonal s
          = u * (GeneralLinearGroup.diagonal δ * GeneralLinearGroup.diagonal s) *
              ((GeneralLinearGroup.diagonal s)⁻¹ * l₀ *
                  GeneralLinearGroup.diagonal s) := by rw [hc_eq]; group
        _ = _ := by rw [hcomm]
    have hact : σ c (ρ (GeneralLinearGroup.diagonal s) v) = ρ (c.val *
        GeneralLinearGroup.diagonal s) v := by
      simp [σ, map_mul]
    have hw_fix : ρ.jacquetRep δ (pr v) = pr v := hw ⟨δ, hδ_mem⟩
    rw [hact, coinvariantsMk_apply_of_eq_mul_mul ρ hu_ut hfac (hfix l₀ hl₀_mem hl₀_low hl₀_diag),
      ← jacquetRep_apply_mk, map_mul, mul_apply_eq_comp, hw_fix]
  have havg := σ.map_smoothAverage_of_forall_apply_eq hI pr fun c ↦ by
    rw [hconst c, ← hconst 1]; simp
  exact havg.trans (by simpa only [map_one, one_apply_eq_self] using hconst 1)

/-- *Surjectivity of $`pr_{\mathcal{N}}` onto $`(V_{\mathcal{N}})^{\mathcal{T}_1}`.* For
$`\operatorname{GL}_N(K)` over a valued field with a uniformizer and multiplicatively Archimedean
value group, $`pr_{\mathcal{N}} : V^{I_1} \to (V_{\mathcal{N}})^{\mathcal{T}_1}` is surjective for
every smooth representation {lean}`ρ` over {lean}`R` such that $`I_1` is compact with pro-order
invertible in {lean}`R`. -/
theorem iwahoriInvariantsToJacquetInvariants_surjective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Surjective ρ.iwahoriInvariantsToJacquetInvariants := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne (Fin N) 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
  obtain ⟨t, ht_strict, ht_bij⟩ :=
    exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  intro w
  obtain ⟨v, hv⟩ := Coinvariants.mk_surjective _ w.val
  obtain ⟨k, hk⟩ := (TauCeti.eventually_diagGL_pow_inv_mul_mul_mem_of_mem_nhds_one ht_strict
    ((IsSmooth.isOpen_stabilizer v).mem_nhds (ρ.stabilizer v).one_mem)).exists
  let y : invariants σ :=
    ⟨σ.smoothAverage hI (ρ (GeneralLinearGroup.diagonal (t ^ k)) v),
        σ.smoothAverage_apply_mem_invariants hI _⟩
  have hy_pr : pr y.val = ρ.jacquetRep (t ^ k) w.val := by
    simpa only [y, hv] using coinvariantsMk_smoothAverage_diagGL_eq ρ hI (hv.symm ▸ w.prop) hk
  obtain ⟨x, hx⟩ := (by simpa only [FunLike.coe_pow_eq_iterate] using ht_bij.2.iterate k :
    Function.Surjective ((ρ.iwahoriUOperatorHom hI
      ⟨GeneralLinearGroup.diagonal t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k)) y
  refine ⟨x, Subtype.ext ?_⟩
  have htk_mono : Monotone fun i ↦ 𝒪.valuation ((t ^ k) i : K) := fun i j hij ↦ by
    simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] using
      ht_strict.monotone.pow_const k hij
  have hx_eq : ρ.jacquetRep (t ^ k) (pr x.val) = ρ.jacquetRep (t ^ k) w.val := by
    rw [← hy_pr, ← hx, ← map_pow, coe_iwahoriUOperatorHom_apply]
    simpa only [SubmonoidClass.coe_pow, ← map_pow] using
      (coinvariantsMk_uOperator_iwahoriOne ρ hI htk_mono x.prop).symm
  exact (ρ.jacquetRep.apply_bijective (t ^ k)).1 hx_eq

/-- *Bijectivity of $`pr_{\mathcal{N}} : V^{I_1} \to (V_{\mathcal{N}})^{\mathcal{T}_1}`.* -/
theorem iwahoriInvariantsToJacquetInvariants_bijective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Bijective ρ.iwahoriInvariantsToJacquetInvariants :=
  ⟨iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max,
    iwahoriInvariantsToJacquetInvariants_surjective ρ hI hϖ hϖ_max⟩

/-- The canonical {lean}`R`-linear equivalence from $`V^{I_1}` to
$`(V_{\mathcal{N}})^{\mathcal{T}_1}` induced by $`pr_{\mathcal{N}}`. -/
noncomputable def iwahoriInvariantsEquivJacquetInvariants {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) ≃ₗ[R]
    invariants (ρ.jacquetRep.comp
      (((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (GeneralLinearGroup.diagonal (R := K) (n := Fin N))).subtype) :=
  LinearEquiv.ofBijective ρ.iwahoriInvariantsToJacquetInvariants
    (iwahoriInvariantsToJacquetInvariants_bijective ρ hI hϖ hϖ_max)

/-- Underlying value of {name}`iwahoriInvariantsEquivJacquetInvariants`. -/
@[simp]
theorem coe_iwahoriInvariantsEquivJacquetInvariants_apply {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.iwahoriInvariantsEquivJacquetInvariants hI hϖ hϖ_max x :
        Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val := by
  simp only [iwahoriInvariantsEquivJacquetInvariants, LinearEquiv.ofBijective_apply,
    coe_iwahoriInvariantsToJacquetInvariants_apply]

/-- *Iwahori eigenvectors and Jacquet eigenvectors.* A vector $`x \in V^{I_1}` satisfies
$`U_t x = \xi t \cdot x` for all dominant $`t` if and only if $`pr_{\mathcal{N}} x` satisfies
$`\rho_{\mathcal{N}}(t)(pr_{\mathcal{N}}(x)) = \xi(t) \cdot pr_{\mathcal{N}}(x)` for all
$`t \colon \operatorname{Fin}(N) \to K^\times`. -/
theorem forall_uOperator_eq_smul_iff_jacquetRep_eq_smul {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (ξ : (Fin N → Kˣ) →* Rˣ)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (∀ t : Fin N → Kˣ,
        (Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)) →
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) x.val = (ξ t : R) • x.val) ↔
      (∀ t : Fin N → Kˣ,
        ρ.jacquetRep t
          (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val) =
          (ξ t : R) •
            Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
              x.val) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
  have hinj := iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max
  obtain ⟨s, hs_strict, _⟩ := exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  have hs_strict_v : StrictMono fun i ↦ Valued.v (s i : K) := fun i j hij ↦
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_iff_lt.mpr (hs_strict hij)
  refine ⟨fun hU t ↦ ?_, fun hJ t ht ↦ ?_⟩
  · obtain ⟨k, hk⟩ :=
      (Valuation.eventually_pow_mul_mem_dominantTorus (Valued.v (R := K)) hs_strict_v t).exists
    have hsk_mono : Monotone fun i ↦ 𝒪.valuation ((s ^ k) i : K) := fun i j hij ↦ by
      simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] using
        hs_strict.monotone.pow_const k hij
    have hskt_mono : Monotone fun i ↦ 𝒪.valuation ((s ^ k * t) i : K) := fun i j hij ↦
      (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_iff_le.mp
        ((TauCeti.mem_dominantTorus_iff (Fin N) (Valued.v (R := K))).mp hk hij)
    have h1 : ρ.jacquetRep (s ^ k) (pr x.val) = (ξ (s ^ k) : R) • pr x.val := by
      rw [← coinvariantsMk_uOperator_iwahoriOne ρ hI hsk_mono x.prop,
        hU (s ^ k) hsk_mono, map_smul]
    have h2 : ρ.jacquetRep (s ^ k * t) (pr x.val) =
        (ξ (s ^ k * t) : R) • pr x.val := by
      rw [← coinvariantsMk_uOperator_iwahoriOne ρ hI hskt_mono x.prop,
        hU (s ^ k * t) hskt_mono, map_smul]
    have hcancel : (ξ (s ^ k) : R) • ρ.jacquetRep t (pr x.val) =
        (ξ (s ^ k) : R) • ((ξ t : R) • pr x.val) := by
      rw [← map_smul, ← h1, ← mul_apply_eq_comp, ← map_mul, mul_comm t (s ^ k), h2,
        map_mul, Units.val_mul, mul_smul]
    have hinv := congrArg (((ξ (s ^ k))⁻¹ : Rˣ) • ·) hcancel
    simpa only [← Units.smul_def, inv_smul_smul] using hinv
  · let lhs : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) 𝒪).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K))).subtype) :=
      ⟨ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) x.val,
          ρ.uOperator_apply_mem_invariants _ hI _ _⟩
    let rhs : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) 𝒪).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K))).subtype) :=
      (ξ t : R) • x
    have heq : lhs = rhs := hinj (Subtype.ext (by
      rw [coe_iwahoriInvariantsToJacquetInvariants_apply,
        coe_iwahoriInvariantsToJacquetInvariants_apply]
      exact (coinvariantsMk_uOperator_iwahoriOne ρ hI ht x.prop).trans
        ((hJ t).trans (map_smul pr (ξ t : R) x.val).symm)))
    exact congrArg Subtype.val heq

/-- *Nonzero Iwahori eigenvectors and nonzero Jacquet eigenvectors.* A vector $`x \in V^{I_1}` is
nonzero and satisfies $`U_t x = \xi t \cdot x` for all dominant $`t` if and only if
$`pr_{\mathcal{N}} x` is nonzero and satisfies
$`\rho_{\mathcal{N}}(t)(pr_{\mathcal{N}}(x)) = \xi(t) \cdot pr_{\mathcal{N}}(x)` for all
$`t \colon \operatorname{Fin}(N) \to K^\times`. -/
theorem ne_zero_and_forall_uOperator_eq_smul_iff {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (ξ : (Fin N → Kˣ) →* Rˣ)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (x.val ≠ 0 ∧ ∀ t : Fin N → Kˣ,
        (Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)) →
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) x.val = (ξ t : R) • x.val) ↔
      (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val ≠ 0 ∧
        ∀ t : Fin N → Kˣ,
          ρ.jacquetRep t
            (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val) =
            (ξ t : R) •
              Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
                x.val) := by
  have hne : x.val ≠ 0 ↔
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val ≠ 0 := by
    have hinj := iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max
    rw [not_iff_not]
    constructor
    · intro hx; rw [hx, map_zero]
    · intro hpr
      exact congrArg Subtype.val (hinj (a₁ := x) (a₂ := 0) (Subtype.ext (by simpa using hpr)))
  exact and_congr hne (forall_uOperator_eq_smul_iff_jacquetRep_eq_smul ρ hI hϖ hϖ_max ξ x)

end Bijectivity

end Representation
