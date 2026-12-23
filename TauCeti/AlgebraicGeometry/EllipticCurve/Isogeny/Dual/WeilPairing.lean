/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.DivisorPullback
-- Proof-only: every isogeny is a separable one after a Frobenius power, Frobenius acts on points
-- by the `p ^ r`-power map of the field, `E[N]` does not grow under that map, the pairing is
-- functorial under change of field, a morphism acts additively on points, and the `p ^ r`-power
-- map raises a unit to its `p ^ r`-th power.
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weil pairing and the dual isogeny

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a separably closed field $`F`,
and $`N` a positive integer invertible in $`F`. The dual $`\hat{\varphi} : W_2 \to W_1` is adjoint
to $`\varphi` for the Weil pairing (Silverman III.8.2):

    e_N(φ S, T) = e_N(S, φ̂ T)    for $`S \in W_1[N]` and $`T \in W_2[N]`,

and consequently $`e_N(\varphi S, \varphi T) = e_N(S, T)^{\deg \varphi}`. No separability is
assumed.

For a separable isogeny the proof is Silverman's. Let $`g` be a function on $`W_2` with divisor
$`[N]^* (T) - [N]^* (O)`, the function from which $`e_N(\cdot, T)` is built. Over a separably closed
field the pullback $`\varphi^* (T)` is the fibre $`\sum_{\varphi P = T} (P)`, a translate of the
kernel, so $`\varphi^* ((T) - (O))` is a degree-zero divisor whose sum is
$`\deg \varphi \cdot P_0 = \hat{\varphi} (\varphi P_0) = \hat{\varphi} T` for any $`P_0` over $`T`.
Hence $`\varphi^* ((T) - (O)) - ((\hat{\varphi} T) - (O))` is the divisor of a function $`h`. Since
$`\varphi` commutes with $`[N]`, the function $`\varphi^* g / [N]^* h` has divisor
$`[N]^* (\hat{\varphi} T) - [N]^* (O)`, so it computes $`e_N(\cdot, \hat{\varphi} T)`. Translation
by an $`N`-torsion point fixes $`[N]^* h`, and moves $`\varphi^* g` to
$`\varphi^* (\tau_{\varphi S}^* g)`, so
$`e_N(S, \hat{\varphi} T) = \varphi^* (\tau_{\varphi S}^* g / g) = e_N(\varphi S, T)`.

An arbitrary isogeny is $`\varphi = \varphi_s \circ F^r` with $`\varphi_s` separable and
$`F^r : W_1 \to W_1^{(pr)}` the $`r`-fold relative Frobenius (Silverman II.2.12), and
$`\hat{\varphi} = \hat{F}^r \circ \hat{\varphi}_s`, so it remains to treat $`F^r`. On points $`F^r`
is the transport of points along the $`p^r`-power map $`\sigma` of $`F`, which is bijective on
$`N`-torsion; writing $`T = F^r T_0`, the dual sends $`T` to $`\hat{F}^r (F^r T_0) = p^r \cdot T_0`.
Functoriality of the pairing under the change of field $`\sigma` (Silverman III.8.1) then gives
$`e_N(F^r S, F^r T_0) = \sigma (e_N(S, T_0)) = e_N(S, T_0)^{p^r} = e_N(S, p^r \cdot T_0)`.

## Main results

* {forward}`TauCeti.Isogeny.exists_principal_eq_divisorPullback_sub`: $`\varphi^* ((T) - (O))` and
  $`(\hat{\varphi} T) - (O)` differ by a principal divisor, for separable $`\varphi`.
* {forward}`TauCeti.Isogeny.weilPairing_eq_weilPairing_dual`:
  *$`e_N(\varphi S, T) = e_N(S, \hat{\varphi} T)`*.
* {forward}`TauCeti.Isogeny.weilPairing_eq_degree_nsmul_weilPairing`:
  $`e_N(\varphi S, \varphi T) = e_N(S, T)^{\deg \varphi}`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.12, III.6.1,
  III.8.1 and III.8.2.
-/

public section

namespace TauCeti.Isogeny

open AlgebraicGeometry WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]

section Separable

variable (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]

/-- *$`\varphi^* ((T) - (O))` is linearly equivalent to $`(\hat{\varphi} T) - (O)`*: their
difference is principal, over a separably closed field (Silverman III.6.1). Its sum is
$`\deg \varphi \cdot P_0 - \hat{\varphi} T` for any $`P_0` over {lean}`T`, and
$`\hat{\varphi} T = \hat{\varphi} (\varphi P_0) = \deg \varphi \cdot P_0`. -/
theorem exists_principal_eq_divisorPullback_sub (T : W₂.Point) :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    ∃ h : W₁.FunctionFieldˣ, Divisor.principal W₁.isFunctionField h =
      φ.divisorPullback (fun _ ↦ rfl) (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₂ T).val -
          WeilDivisor.ofPoint (Place.infinity W₂)) -
        (WeilDivisor.ofPoint (pointEquivDegreeOnePlace W₁ ((Hom.ofIsogeny φ.dual).pointMap T)).val -
          WeilDivisor.ofPoint (Place.infinity W₁)) := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  obtain ⟨P₀, hP₀⟩ := φ.toPointHom_surjective T
  rw [← coe_pointEquivDegreeOnePlace_zero, ← coe_pointEquivDegreeOnePlace_zero,
    ← Point.zero_def, ← Point.zero_def, φ.divisorPullback_ofPoint_sub_eq_sum hP₀]
  set s₀ := (φ.finite_setOf_toPointHom_eq 0).toFinset with hs₀
  let D : (Divisor.degree (k := F) (F := W₁.FunctionField)).ker :=
    ∑ K ∈ s₀, ⟨_, W₁.ofPoint_sub_ofPoint_mem_ker_degree (P₀ + K) K⟩ -
      ⟨_, W₁.ofPoint_sub_ofPoint_mem_ker_degree ((Hom.ofIsogeny φ.dual).pointMap T) 0⟩
  -- the sum of `D` is `#ker φ • P₀ - φ̂ (φ P₀) = deg φ • P₀ - deg φ • P₀`
  have hσ : W₁.divisorSum D = 0 := by
    simp only [D, map_sub, map_sum, divisorSum_ofPoint_sub_ofPoint, add_sub_cancel_right,
      Finset.sum_const, sub_zero]
    rw [hs₀, ← Set.ncard_eq_toFinset_card _ (φ.finite_setOf_toPointHom_eq 0),
      φ.ncard_fiber_toPointHom_eq_degree, ← hP₀,
      ← Hom.pointMap_ofIsogeny_eq_toPointHom, pointMap_dual_pointMap, sub_self]
  obtain ⟨z, hz⟩ := W₁.divisorSum_eq_zero_iff.mp hσ
  exact ⟨z, hz.trans (by simp [D])⟩

/-! ### Adjointness of the dual for the Weil pairing -/

section Pairing

variable (N : ℕ)

omit [DecidableEq F] [IsSepClosed F]
  [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] in
/-- Pulling back along {lean}`φ` commutes with pulling back along $`[N]`, since
$`\varphi \circ [N] = [N] \circ \varphi`. -/
private theorem divisorPullback_divisorPullback_mulByIntIsogeny {hψ₁ : psiFunctionField W₁ N ≠ 0}
    {hψ₂ : psiFunctionField W₂ N ≠ 0} (hN : (N : F) ≠ 0) (D : Divisor F W₂.FunctionField) :
    letI := φ.fieldPullback.toRingHom.toAlgebra
    letI := (mulByIntIsogeny W₂ hψ₂).fieldPullback.toRingHom.toAlgebra
    letI := (mulByIntIsogeny W₁ hψ₁).fieldPullback.toRingHom.toAlgebra
    φ.divisorPullback (fun _ ↦ rfl) ((mulByIntIsogeny W₂ hψ₂).divisorPullback (fun _ ↦ rfl) D) =
      (mulByIntIsogeny W₁ hψ₁).divisorPullback (fun _ ↦ rfl)
        (φ.divisorPullback (fun _ ↦ rfl) D) := by
  -- both sides are pullbacks along a composite, and the two composites agree
  have hcomm : φ.comp (mulByIntIsogeny W₁ hψ₁) = (mulByIntIsogeny W₂ hψ₂).comp φ :=
    φ.comp_mulByIntIsogenyOfNeZero (n := N) fun h ↦ hN (by
      rw [Int.natCast_eq_zero.mp h, Nat.cast_zero])
  -- the composites carry their own algebra structures `F(W₂) → F(W₁)`, of the same type as that of
  -- `φ`, so every structure is passed explicitly
  rw [@divisorPullback_comp _ _ _ _ φ φ.fieldPullback.toRingHom.toAlgebra (fun _ ↦ rfl) _
      (mulByIntIsogeny W₂ hψ₂) (mulByIntIsogeny W₂ hψ₂).fieldPullback.toRingHom.toAlgebra
      ((mulByIntIsogeny W₂ hψ₂).comp φ).fieldPullback.toRingHom.toAlgebra (fun _ ↦ rfl)
      (fun _ ↦ rfl) D,
    @divisorPullback_comp _ _ _ _ (mulByIntIsogeny W₁ hψ₁)
      (mulByIntIsogeny W₁ hψ₁).fieldPullback.toRingHom.toAlgebra (fun _ ↦ rfl) _ φ
      φ.fieldPullback.toRingHom.toAlgebra
      (φ.comp (mulByIntIsogeny W₁ hψ₁)).fieldPullback.toRingHom.toAlgebra (fun _ ↦ rfl)
      (fun _ ↦ rfl) D]
  rw [hcomm]

variable [NeZero N] (hN : (N : F) ≠ 0)

/-- The separable case of {forward}`weilPairing_eq_weilPairing_dual`, by Silverman's divisor
argument. -/
private theorem weilPairing_eq_weilPairing_dual_of_isSeparable
    {S : Submodule.torsionBy ℤ W₁.Point (N : ℤ)} {T : Submodule.torsionBy ℤ W₂.Point (N : ℤ)}
    {S' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)} {T' : Submodule.torsionBy ℤ W₁.Point (N : ℤ)}
    (hS : (Hom.ofIsogeny φ).pointMap S = S') (hT : (Hom.ofIsogeny φ.dual).pointMap T = T') :
    weilPairing W₂ N hN S' T = weilPairing W₁ N hN S T' := by
  have hchar : ((N : ℤ) : F) ≠ 0 := by rwa [Int.cast_natCast]
  have hψ₁ := psiFunctionField_ne_zero W₁ hchar
  have hψ₂ := psiFunctionField_ne_zero W₂ hchar
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := (mulByIntIsogeny W₁ hψ₁).fieldPullback.toRingHom.toAlgebra
  let _ := (mulByIntIsogeny W₂ hψ₂).fieldPullback.toRingHom.toAlgebra
  -- `g` computes `e_N(·, T)` on `W₂`, and `div h = φ^* ((T) - (O)) - ((φ̂ T) - (O))` on `W₁`
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor W₂ hchar
    ((Submodule.mem_torsionBy_iff _ _).mp T.property)
  obtain ⟨h, hh⟩ := φ.exists_principal_eq_divisorPullback_sub T
  rw [hT] at hh
  -- `φ^* g / [N]^* h` computes `e_N(·, φ̂ T)` on `W₁`
  let g' : W₁.FunctionFieldˣ := Units.map (φ.fieldPullback : W₂.FunctionField →* _) g *
    (Units.map ((mulByIntIsogeny W₁ hψ₁).fieldPullback : W₁.FunctionField →* _) h)⁻¹
  have hg' : Divisor.principal W₁.isFunctionField g' = weilPairingDivisor W₁ hψ₁ T' := by
    -- the divisor of a pulled-back function is the pulled-back divisor
    have hφg : Divisor.principal W₁.isFunctionField
        (Units.map (φ.fieldPullback : W₂.FunctionField →* _) g) =
          φ.divisorPullback (fun _ ↦ rfl) (Divisor.principal W₂.isFunctionField g) :=
      (divisorPullback_principal φ (fun _ ↦ rfl) g).symm
    have hNh : Divisor.principal W₁.isFunctionField
        (Units.map ((mulByIntIsogeny W₁ hψ₁).fieldPullback : W₁.FunctionField →* _) h) =
          (mulByIntIsogeny W₁ hψ₁).divisorPullback (fun _ ↦ rfl)
            (Divisor.principal W₁.isFunctionField h) :=
      (divisorPullback_principal (mulByIntIsogeny W₁ hψ₁) (fun _ ↦ rfl) h).symm
    rw [Divisor.principal_mul, Divisor.principal_inv, hφg, hNh, hg, hh, weilPairingDivisor_def,
      weilPairingDivisor_def]
    simp only [map_sub, divisorPullback_divisorPullback_mulByIntIsogeny φ N (hψ₁ := hψ₁)
      (hψ₂ := hψ₂) hN]
    abel
  -- translation by `S` fixes `[N]^* h`, since `S` is `N`-torsion
  have hfix : translation W₁ (Point.equivBaseChangeSelf W₁ S)
      ((mulByIntIsogeny W₁ hψ₁).fieldPullback h) = (mulByIntIsogeny W₁ hψ₁).fieldPullback h :=
    mem_ker_iff.mp ((mem_ker_mulByIntIsogeny_iff W₁ hψ₁).mpr (by
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp S.property, map_zero]))
      _ (AlgHom.mem_fieldRange.mpr ⟨h, rfl⟩)
  -- and moves `φ^* g` to `φ^* (τ_{φ S}^* g)`
  have hφS : φ.toPointHom S = S' := by rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, hS]
  have hmove := φ.translation_fieldPullback S g
  rw [hφS] at hmove
  refine Additive.toMul.injective (Subtype.ext (Units.ext ((algebraMap F W₁.FunctionField).injective
    ?_)))
  rw [algebraMap_weilPairing W₁ N hN hg', ← φ.fieldPullback.commutes,
    algebraMap_weilPairing W₂ N hN hg, map_div₀, ← hmove]
  simp only [g', Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass,
    map_mul, map_inv₀, hfix]
  field_simp

end Pairing

end Separable

/-! ### Adjointness for an arbitrary isogeny -/

section General

variable (N : ℕ) [NeZero N] (hN : (N : F) ≠ 0)

/-- {lean}`φ` is adjoint to its dual for the Weil pairing $`e_N`:
$`e_N(\varphi S, T) = e_N(S, \hat{\varphi} T)`. -/
private def IsWeilAdjoint {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂) : Prop :=
  ∀ ⦃S : Submodule.torsionBy ℤ W₁.Point (N : ℤ)⦄ ⦃T : Submodule.torsionBy ℤ W₂.Point (N : ℤ)⦄
    ⦃S' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)⦄ ⦃T' : Submodule.torsionBy ℤ W₁.Point (N : ℤ)⦄,
    (Hom.ofIsogeny φ).pointMap S = S' → (Hom.ofIsogeny φ.dual).pointMap T = T' →
      weilPairing W₂ N hN S' T = weilPairing W₁ N hN S T'

/-- The {lean}`r`-fold relative Frobenius is adjoint to its dual: on points it is the transport
along the $`p^r`-power map $`\sigma` of {lean}`F`, and
$`e_N(\sigma S, \sigma T_0) = \sigma (e_N(S, T_0)) = e_N(S, p^r \cdot T_0)`. -/
private theorem isWeilAdjoint_iterateRelativeFrobeniusIsogeny (p : ℕ) [ExpChar F p]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (r : ℕ) :
    IsWeilAdjoint N hN (iterateRelativeFrobeniusIsogeny p W r) := by
  intro S T S' T' hS hT
  have hchar : ((N : ℤ) : F) ≠ 0 := by rwa [Int.cast_natCast]
  -- every `N`-torsion point of the Frobenius twist is the image of one of `W`
  obtain ⟨T₀, rfl⟩ :=
    (WeierstrassCurve.torsionMapAlong_bijective W (iterateFrobenius F p r) hchar).2 T
  have hmap (P : Submodule.torsionBy ℤ W.Point (N : ℤ)) :
      ((WeierstrassCurve.torsionMapAlong W (iterateFrobenius F p r) N P : _) : _) =
        (Hom.ofIsogeny (iterateRelativeFrobeniusIsogeny p W r)).pointMap P := by
    rw [WeierstrassCurve.coe_torsionMapAlong_apply, pointMap_iterateRelativeFrobeniusIsogeny]
  obtain rfl : S' = WeierstrassCurve.torsionMapAlong W (iterateFrobenius F p r) N S :=
    Subtype.ext (by rw [hmap, hS])
  -- the dual sends `Fʳ T₀` to `deg Fʳ • T₀ = p ^ r • T₀`
  obtain rfl : T' = (p ^ r) • T₀ := Subtype.ext (by
    rw [← hT, hmap, pointMap_dual_pointMap, degree_iterateRelativeFrobeniusIsogeny,
      Submodule.coe_smul_of_tower])
  rw [WeierstrassCurve.weilPairing_torsionMapAlong W _ N hN, map_nsmul]
  refine Additive.toMul.injective (Subtype.ext ?_)
  exact (TauCeti.map_iterateFrobenius_unit_eq_pow F p r _).trans (by simp)

/-- Adjointness to the dual passes to composites, since
$`\widehat{\psi \circ \varphi} = \hat{\varphi} \circ \hat{\psi}`. -/
private theorem IsWeilAdjoint.comp {W₁ W₂ W₃ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    [W₂.IsElliptic] [W₃.IsElliptic] {φ : Isogeny W₁ W₂} {ψ : Isogeny W₂ W₃}
    (hφ : IsWeilAdjoint N hN φ) (hψ : IsWeilAdjoint N hN ψ) :
    IsWeilAdjoint N hN (ψ.comp φ) := by
  intro S T S' T' hS hT
  rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap] at hS
  rw [← dual_comp_dual, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap] at hT
  -- pass through the `N`-torsion points `φ S` and `ψ̂ T` of `W₂`
  refine (hψ (S := torsionByMap _ (Hom.ofIsogeny φ).pointMapHom.toIntLinearMap S)
    (T' := torsionByMap _ (Hom.ofIsogeny ψ.dual).pointMapHom.toIntLinearMap T) ?_ ?_).trans
      (hφ ?_ ?_)
  · simpa using hS
  · simp
  · simp
  · simpa using hT

/-- *The dual isogeny is adjoint to {lean}`φ` for the Weil pairing*:
$`e_N(\varphi S, T) = e_N(S, \hat{\varphi} T)` for $`S \in W_1[N]` and $`T \in W_2[N]`, where
{lean}`φ` is any isogeny over a separably closed field in which {lean}`N` is invertible (Silverman
III.8.2). The images $`\varphi S` and $`\hat{\varphi} T` are given as the torsion points {lean}`S'`
and {lean}`T'`. -/
theorem weilPairing_eq_weilPairing_dual (φ : Isogeny W₁ W₂)
    {S : Submodule.torsionBy ℤ W₁.Point (N : ℤ)} {T : Submodule.torsionBy ℤ W₂.Point (N : ℤ)}
    {S' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)} {T' : Submodule.torsionBy ℤ W₁.Point (N : ℤ)}
    (hS : (Hom.ofIsogeny φ).pointMap S = S') (hT : (Hom.ofIsogeny φ.dual).pointMap T = T') :
    weilPairing W₂ N hN S' T = weilPairing W₁ N hN S T' := by
  obtain ⟨p, _⟩ : ∃ p, ExpChar F p := ⟨_, ringExpChar.expChar F⟩
  -- `φ = φₛ ∘ Fʳ` with `φₛ` separable
  obtain ⟨r, φₛ, _, rfl⟩ := exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p φ
  exact (isWeilAdjoint_iterateRelativeFrobeniusIsogeny N hN p W₁ r).comp N hN
    (fun _ _ _ _ ↦ φₛ.weilPairing_eq_weilPairing_dual_of_isSeparable N hN) hS hT

/-- *An isogeny scales the Weil pairing by its degree*:
$`e_N(\varphi S, \varphi T) = e_N(S, T)^{\deg \varphi}` for $`S, T \in W_1[N]`, written additively,
since $`\hat{\varphi} (\varphi T) = \deg \varphi \cdot T` (Silverman III.8.2). The images
$`\varphi S` and $`\varphi T` are given as the torsion points {lean}`S'` and {lean}`T'`. -/
theorem weilPairing_eq_degree_nsmul_weilPairing (φ : Isogeny W₁ W₂)
    {S T : Submodule.torsionBy ℤ W₁.Point (N : ℤ)}
    {S' T' : Submodule.torsionBy ℤ W₂.Point (N : ℤ)} (hS : (Hom.ofIsogeny φ).pointMap S = S')
    (hT : (Hom.ofIsogeny φ).pointMap T = T') :
    weilPairing W₂ N hN S' T' = φ.degree • weilPairing W₁ N hN S T := by
  rw [φ.weilPairing_eq_weilPairing_dual N hN hS (T' := φ.degree • T)
    (by rw [← hT, pointMap_dual_pointMap, Submodule.coe_smul_of_tower]), map_nsmul]

end General

end TauCeti.Isogeny

end
