/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.DescendsTo
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Height.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Descent.Basic
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.SquareClassGroup.Height.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# Few quadratic twists descend to $`\mathbb{Q}`

Let $`K` be a quadratic number field and $`A` an elliptic curve over $`K`. Index the quadratic
twists of $`A` by the square classes $`c \in K^x / K^{x2}`, the twist by $`c` being
{name}`WeierstrassCurve.quadraticTwistOf` of $`A` with arguments $`0` and $`-t` for a representative
$`t` of $`c`, and order them by the square-class height
$`H(c) = \prod_{v \,:\, \operatorname{ord}_v(c) \text{ odd}} N(v)`. Only $`O(\sqrt{X})` of the
twists of height at most $`X` descend to $`\mathbb{Q}`. Neither complex multiplication nor any
condition on $`K` beyond its degree is needed, and $`A` need not itself descend.

The descending twists lie in at most two cosets of the image of $`\mathbb{Q}^x / \mathbb{Q}^{x2}` in
$`K^x / K^{x2}`
({name}`WeierstrassCurve.exists_eq_mul_sq_of_descendsTo_quadraticTwistOf_of_sq_mem_range`), and each
such coset has $`O(\sqrt{X})` classes of height at most $`X`
({name}`TauCeti.SquareClassGroup.exists_ncard_setOf_height_le_rpow`): a rational prime unramified in
$`K` with odd valuation contributes its square to the height. Since there are $`\asymp X` square
classes of height at most $`X`, the descending twists have density zero in the height ordering.

## Main results

* {forward}`WeierstrassCurve.exists_ncard_descendsTo_quadraticTwistOf_le_mul_sqrt`: at most
  $`C \sqrt{X}` quadratic twists of $`A` of height at most $`X` descend to $`\mathbb{Q}`.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), Remark 3.6(ii), p. 7.
-/

public section

namespace WeierstrassCurve

open TauCeti TauCeti.SquareClassGroup NumberField Module

variable {K : Type*} [Field K] [NumberField K]

/-- If the twist of $`A` by $`\sqrt{t_0 r q u^2}` is the twist by the representative of a square
class {lean}`c`, with $`q \in \mathbb{Q}^x` and $`u \in K^x`, then $`c = [t_0 r] + [q]_K`. -/
private theorem eq_squareClass_add_squareClassMap {c : SquareClassGroup K} (r : Kˣ) {q : ℚ}
    (hq : q ≠ 0) {u : K} (hu : u ≠ 0)
    (h : ((Additive.toMul c.out : Kˣ) : K) = r * algebraMap ℚ K q * u ^ 2) :
    c = squareClass r + (algebraMap ℚ K).squareClassMap (squareClass (Units.mk0 q hq)) := by
  have hc : Additive.toMul c.out =
      Units.mk0 u hu ^ 2 * (r * Units.map (algebraMap ℚ K).toMonoidHom (Units.mk0 q hq)) :=
    Units.ext (by simp [h, mul_comm])
  rw [← squareClass_toMul_out c, hc, squareClass_sq_mul, squareClass_mul,
    RingHom.squareClassMap_apply]

/-- *Only $`O(\sqrt{X})` quadratic twists descend to $`\mathbb{Q}`.* Let {lean}`A` be an elliptic
curve over a quadratic number field {lean}`K`. For some $`C > 0` and every $`X \ge 1`, at most
$`C \sqrt{X}` square classes $`c` of {lean}`K` of height at most $`X` give a quadratic twist of
{lean}`A` that descends to $`\mathbb{Q}`. -/
theorem exists_ncard_descendsTo_quadraticTwistOf_le_mul_sqrt (hK : finrank ℚ K = 2)
    (A : WeierstrassCurve K) [A.IsElliptic] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ({c : SquareClassGroup K | (height (𝓞 K) c : ℝ) ≤ X ∧
        (A.quadraticTwistOf 0 (-((Additive.toMul c.out : Kˣ) : K))).DescendsTo ℚ}.ncard : ℝ) ≤
        C * √X := by
  by_cases hA : ∃ c₀ : SquareClassGroup K,
      (A.quadraticTwistOf 0 (-((Additive.toMul c₀.out : Kˣ) : K))).DescendsTo ℚ
  swap
  · -- No twist descends.
    refine ⟨1, one_pos, fun X _ ↦ ?_⟩
    have : {c : SquareClassGroup K | (height (𝓞 K) c : ℝ) ≤ X ∧
        (A.quadraticTwistOf 0 (-((Additive.toMul c.out : Kˣ) : K))).DescendsTo ℚ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun c hc ↦ hA ⟨c, hc.2⟩
    rw [this, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨c₀, h₀⟩ := hA
  -- `K = ℚ(θ)` with `θ² ∈ ℚ`.
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨θ, d, hθ, hθd⟩ := exists_sq_eq_algebraMap_units_of_finrank_eq_two (K := ℚ) hK
  have hθ0 : θ ≠ 0 := fun h ↦ hθ ⟨0, by rw [h, map_zero]⟩
  -- The descending twists lie in the cosets of `c₀` and of `c₀ + [θ]`.
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ncard_setOf_height_le_rpow c₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_ncard_setOf_height_le_rpow (c₀ + squareClass (Units.mk0 θ hθ0))
  refine ⟨C₁ + C₂, by positivity, fun X hX ↦ ?_⟩
  simp_rw [hK, Nat.cast_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at h₁ h₂
  set S₁ := {t : SquareClassGroup K | (∃ q : SquareClassGroup ℚ,
    t = c₀ + (algebraMap ℚ K).squareClassMap q) ∧ (height (𝓞 K) t : ℝ) ≤ X}
  set S₂ := {t : SquareClassGroup K | (∃ q : SquareClassGroup ℚ,
    t = (c₀ + squareClass (Units.mk0 θ hθ0)) + (algebraMap ℚ K).squareClassMap q) ∧
      (height (𝓞 K) t : ℝ) ≤ X}
  have hsub : {c : SquareClassGroup K | (height (𝓞 K) c : ℝ) ≤ X ∧
      (A.quadraticTwistOf 0 (-((Additive.toMul c.out : Kˣ) : K))).DescendsTo ℚ} ⊆ S₁ ∪ S₂ := by
    rintro c ⟨hcX, hc⟩
    rcases exists_eq_mul_sq_of_descendsTo_quadraticTwistOf_of_sq_mem_range two_ne_zero
      three_ne_zero hθ ⟨d, hθd.symm⟩ h₀ hc with ⟨q, hq, u, hu, h⟩ | ⟨-, q, hq, u, hu, h⟩
    · refine .inl ⟨⟨squareClass (Units.mk0 q hq), ?_⟩, hcX⟩
      rw [eq_squareClass_add_squareClassMap (c := c) (Additive.toMul c₀.out) hq hu h,
        squareClass_toMul_out]
    · refine .inr ⟨⟨squareClass (Units.mk0 q hq), ?_⟩, hcX⟩
      rw [eq_squareClass_add_squareClassMap (c := c) (Additive.toMul c₀.out * Units.mk0 θ hθ0) hq hu
        (by rw [h, Units.val_mul, Units.val_mk0]), squareClass_mul, squareClass_toMul_out]
  -- Both cosets have finitely many classes of height at most `X`.
  have hfin : {t : SquareClassGroup K | height (𝓞 K) t ≤ ⌊X⌋₊}.Finite := Northcott.finite_le _
  have hS : (S₁ ∪ S₂).Finite := hfin.subset fun t ht ↦ by
    rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩ <;> exact Nat.le_floor ht
  calc (_ : ℝ) ≤ ((S₁ ∪ S₂).ncard : ℝ) := by exact_mod_cast Set.ncard_le_ncard hsub hS
    _ ≤ (S₁.ncard : ℝ) + S₂.ncard := by exact_mod_cast Set.ncard_union_le S₁ S₂
    _ ≤ C₁ * √X + C₂ * √X := add_le_add (h₁ X hX) (h₂ X hX)
    _ = (C₁ + C₂) * √X := by ring

end WeierstrassCurve
