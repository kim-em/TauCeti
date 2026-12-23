/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
public import TauCeti.RingTheory.FormalGroup.ZSMul
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Multiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.RingTheory.PowerSeries.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Orders of multiplication series on Weierstrass formal groups

Let $`W` be a Weierstrass curve over a commutative ring $`R`, with formal group law
$`\hat{E} = \operatorname{formalGroup}(W)` and multiplication-by-$`n` series $`[n]_{\hat{E}}`. This
file determines the order of vanishing of $`[n]_{\hat{E}}` for elliptic curves and establishes sharp
order bounds and cuspidal vanishing for general Weierstrass curves:

* For an elliptic curve $`W` over a field $`K` and $`n \ne 0`, identifying the formal power series
  of the multiplication-by-$`n` isogeny $`[n]` with $`[n]_{\hat{E}}`
  ({name}`TauCeti.Isogeny.formalSeries_mulByIntIsogeny`) and its order of vanishing with the
  inseparable degree ({name}`TauCeti.Isogeny.order_formalSeries`) gives
  $`\operatorname{ord}([n]_{\hat{E}}) = \deg_i([n])`
  ({forward}`WeierstrassCurve.order_zsmulSeries_formalGroup_of_ne_zero`,
  {forward}`WeierstrassCurve.order_nsmulSeries_formalGroup_of_ne_zero`).
* Multiplication series commute with base change
  ({forward}`WeierstrassCurve.map_nsmulSeries_formalGroup`), so base change cannot decrease the
  order of $`[m]_{\hat{E}}` ({forward}`WeierstrassCurve.le_order_nsmulSeries_formalGroup_map`).
* Over an arbitrary commutative ring $`R`, whenever $`\Delta` is nilpotent and $`c_4` is not
  nilpotent (so at least one residue-field fiber is nodal) and $`m \ne 0`, $`[m]_{\hat{E}}` has
  order at most $`m`
  ({forward}`WeierstrassCurve.order_nsmulSeries_formalGroup_le_of_isNilpotent_Δ_of_not_isNilpotent_c₄`),
  and in particular over any reduced commutative ring whenever $`\Delta = 0` and $`c_4 \ne 0`
  ({forward}`WeierstrassCurve.order_nsmulSeries_formalGroup_le_of_Δ_eq_zero_of_c₄_ne_zero`).
* Over an arbitrary commutative ring $`R`, whenever $`c_4` is not nilpotent or $`\Delta` is not
  nilpotent (so at least one residue-field fiber is smooth or nodal) and $`m \ne 0`,
  $`[m]_{\hat{E}}` has order at most $`m^2`
  ({forward}`WeierstrassCurve.order_nsmulSeries_formalGroup_le_sq_of_not_isNilpotent`), and in
  particular over any reduced commutative ring whenever $`c_4 \ne 0 \lor \Delta \ne 0`
  ({forward}`WeierstrassCurve.order_nsmulSeries_formalGroup_le_sq`). From this,
  $`[n]_{\hat{E}} \ne 0` for every elliptic curve over a nontrivial commutative ring and $`n \ne 0`
  ({forward}`WeierstrassCurve.nsmulSeries_formalGroup_ne_zero`,
  {forward}`WeierstrassCurve.zsmulSeries_formalGroup_ne_zero`).
* Over a reduced commutative ring $`R`, if $`\Delta = 0`, $`c_4 = 0`, and $`(m : R) = 0`, then
  $`[m]_{\hat{E}} = 0`
  ({forward}`WeierstrassCurve.nsmulSeries_formalGroup_eq_zero_of_Δ_eq_zero_of_c₄_eq_zero`).

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.1, IV.4 and IV.7.
-/

public section

open TauCeti.Isogeny

namespace WeierstrassCurve

section Field

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- *The order of $`[n]_{\hat{E}}` ($`n : \mathbb{Z}`, $`n \ne 0`) is the inseparable degree of
$`[n]`.* -/
theorem order_zsmulSeries_formalGroup_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ((formalGroup W).zsmulSeries n).order =
      (mulByIntIsogenyOfNeZero W.toAffine hn).inseparableDegree := by
  rw [← (formalSeries_mulByIntIsogeny W _ :
      (mulByIntIsogenyOfNeZero W.toAffine hn).formalSeries = _), order_formalSeries]

/-- *The order of $`[n]_{\hat{E}}` ($`n : \mathbb{N}`, $`n \ne 0`) is the inseparable degree of
$`[n]`.* -/
theorem order_nsmulSeries_formalGroup_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ((formalGroup W).nsmulSeries n).order =
      (mulByIntIsogenyOfNeZero W.toAffine (n := n) (mod_cast hn)).inseparableDegree := by
  rw [← formalSeries_mulByIntIsogenyOfNeZero_natCast W hn, order_formalSeries]

end Field

section OrderBounds

/-- Base change commutes with taking the multiplication-by-{lean}`m` series of a Weierstrass formal
group. -/
theorem map_nsmulSeries_formalGroup {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (f : R →+* S) (m : ℕ) :
    PowerSeries.map f ((formalGroup W).nsmulSeries m) =
      (formalGroup (W.map f)).nsmulSeries m := by
  rw [map_formalGroup, FormalGroup.map_nsmulSeries]

/-- Base change cannot decrease the order of $`[m]_{\hat{E}}`. -/
theorem le_order_nsmulSeries_formalGroup_map {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (f : R →+* S) (m : ℕ) :
    ((formalGroup W).nsmulSeries m).order ≤ ((formalGroup (W.map f)).nsmulSeries m).order := by
  rw [← map_nsmulSeries_formalGroup]
  exact PowerSeries.le_order_map f

/-- Over the algebraic closure, a singular Weierstrass curve ($`\Delta = 0`) can be transformed by a
change of variables into $`y^2 + a x y = x^3` with $`a^4 = c_4`, preserving the order of
$`[m]_{\hat{E}}`. -/
private theorem exists_order_nsmulSeries_formalGroup_eq_of_Δ_eq_zero {K : Type*} [Field K]
    (W : WeierstrassCurve K) (hΔ : W.Δ = 0) (m : ℕ) :
    ∃ a : AlgebraicClosure K, a ^ 4 = algebraMap K (AlgebraicClosure K) W.c₄ ∧
      ((formalGroup W).nsmulSeries m).order =
        ((formalGroup (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve (AlgebraicClosure K))).nsmulSeries
          m).order := by
  let Ω := AlgebraicClosure K
  let ι : K →+* Ω := algebraMap K Ω
  let W₁ : WeierstrassCurve Ω := W.map ι
  obtain ⟨x, y, α, hxy, hα'⟩ :=
    W₁.toAffine.exists_isSingular_and_tangent_root_of_Δ_eq_zero (by rw [map_Δ, hΔ, map_zero])
  refine ⟨W₁.a₁ + 2 * α, ?_, ?_⟩
  · have hc₄ := Affine.c₄_eq_of_isSingular hxy hα'
    rw [map_c₄] at hc₄
    rw [add_comm, ← hc₄]
  · have hV := Affine.variableChange_eq_of_isSingular hxy hα'
    calc
      ((formalGroup W).nsmulSeries m).order
        = (PowerSeries.map ι ((formalGroup W).nsmulSeries m)).order :=
            (PowerSeries.order_map_of_injective ι.injective _).symm
      _ = ((formalGroup W₁).nsmulSeries m).order := by
            rw [map_nsmulSeries_formalGroup]
      _ = ((formalGroup (VariableChange.mk 1 x α y • W₁)).nsmulSeries m).order :=
            (VariableChange.order_nsmulSeries_formalGroup_variableChange _ W₁ m).symm
      _ = ((formalGroup (⟨W₁.a₁ + 2 * α, 0, 0, 0, 0⟩ : WeierstrassCurve Ω)).nsmulSeries m).order :=
            by rw [hV]

/-- Over a field, for a nodal Weierstrass curve ($`\Delta = 0` and $`c_4 \ne 0`) and $`m \ne 0`, the
series $`[m]_{\hat{E}}` has order at most {lean}`m`. -/
private theorem order_nsmulSeries_formalGroup_le_of_Δ_eq_zero_of_c₄_ne_zero_field {K : Type*}
    [Field K] (W : WeierstrassCurve K) {m : ℕ} (hm : m ≠ 0) (hΔ : W.Δ = 0) (hc₄ : W.c₄ ≠ 0) :
    ((formalGroup W).nsmulSeries m).order ≤ m := by
  obtain ⟨a, ha, hord⟩ := W.exists_order_nsmulSeries_formalGroup_eq_of_Δ_eq_zero hΔ m
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at ha
    exact hc₄ ((algebraMap K (AlgebraicClosure K)).injective (by simpa using ha.symm))
  have hgm : ((formalGroup (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve (AlgebraicClosure K))).nsmulSeries
      m).order = ((FormalGroup.𝔾ₘ : FormalGroup (AlgebraicClosure K)).nsmulSeries m).order := by
    rw [formalGroup_eq_homothety_smul_𝔾ₘ (Units.mk0 a ha0) rfl rfl rfl rfl rfl,
      FormalGroup.order_nsmulSeries_smul]
  rw [hord, hgm]
  have hcoeff : PowerSeries.coeff m
      ((FormalGroup.𝔾ₘ : FormalGroup (AlgebraicClosure K)).nsmulSeries m) = 1 := by
    rw [FormalGroup.nsmulSeries_𝔾ₘ, map_sub, add_comm, add_pow]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, hm]
  exact PowerSeries.order_le m (by rw [hcoeff]; exact one_ne_zero)

private theorem order_nsmulSeries_formalGroup_le_sq_field {K : Type*} [Field K]
    (W : WeierstrassCurve K) {m : ℕ} (hm : m ≠ 0) (h : W.c₄ ≠ 0 ∨ W.Δ ≠ 0) :
    ((formalGroup W).nsmulSeries m).order ≤ (m ^ 2 : ℕ) := by
  by_cases hΔ : W.Δ = 0
  · exact (W.order_nsmulSeries_formalGroup_le_of_Δ_eq_zero_of_c₄_ne_zero_field hm hΔ
      (h.resolve_right (not_not.mpr hΔ))).trans
      (by exact_mod_cast Nat.le_self_pow (by decide) m)
  · have : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
    rw [W.order_nsmulSeries_formalGroup_of_ne_zero hm, Nat.cast_le]
    set φ := TauCeti.Isogeny.mulByIntIsogenyOfNeZero W.toAffine (mod_cast hm : (m : ℤ) ≠ 0)
    calc
      φ.inseparableDegree = 1 * φ.inseparableDegree := (one_mul _).symm
      _ ≤ φ.separableDegree * φ.inseparableDegree :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt φ.separableDegree_pos)
      _ = m ^ 2 := by
        rw [φ.separableDegree_mul_inseparableDegree, TauCeti.Isogeny.degree_mulByIntIsogenyOfNeZero,
          Int.natAbs_natCast]

private theorem nsmulSeries_formalGroup_eq_zero_of_Δ_eq_zero_of_c₄_eq_zero_field {K : Type*}
    [Field K] (W : WeierstrassCurve K) {m : ℕ} (hΔ : W.Δ = 0) (hc₄ : W.c₄ = 0)
    (hm : (m : K) = 0) : (formalGroup W).nsmulSeries m = 0 := by
  obtain ⟨a, ha, hord⟩ := W.exists_order_nsmulSeries_formalGroup_eq_of_Δ_eq_zero hΔ m
  have ha0 : a = 0 := by
    rw [hc₄, map_zero] at ha
    exact (pow_eq_zero_iff (by decide)).mp ha
  have hm' : (m : AlgebraicClosure K) = 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)), hm, map_zero]
  rw [← PowerSeries.order_eq_top, hord,
    formalGroup_eq_𝔾ₐ (W := (⟨a, 0, 0, 0, 0⟩ : WeierstrassCurve (AlgebraicClosure K)))
      ha0 rfl rfl rfl rfl,
    FormalGroup.nsmulSeries_𝔾ₐ, ← map_natCast PowerSeries.C, hm', map_zero, zero_mul,
    PowerSeries.order_zero]

/-- *Nodal order bound for $`[m]_{\hat{E}}` over arbitrary rings*: over any commutative ring
{lean}`R`, if {lean}`W.c₄ ∉ (Ideal.span {W.Δ}).radical` (so at least one residue-field fiber is
nodal) and $`m \ne 0`, then the multiplication-by-{lean}`m` series has order at most {lean}`m`. -/
theorem order_nsmulSeries_formalGroup_le_of_c₄_notMem_radical {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) {m : ℕ} (hm : m ≠ 0) (hc₄ : W.c₄ ∉ (Ideal.span {W.Δ}).radical) :
    ((formalGroup W).nsmulSeries m).order ≤ m := by
  obtain ⟨P, hΔP, hP, hc₄P⟩ :
      ∃ P : Ideal R, W.Δ ∈ P ∧ P.IsPrime ∧ W.c₄ ∉ P := by
    simpa [Ideal.radical_eq_sInf, Ideal.span_singleton_le_iff_mem] using hc₄
  let _ : P.IsPrime := hP
  let f := algebraMap R P.ResidueField
  have hΔf : (W.map f).Δ = 0 := by
    rwa [map_Δ, Ideal.algebraMap_residueField_eq_zero]
  have hc₄f : (W.map f).c₄ ≠ 0 := by
    rwa [map_c₄, ne_eq, Ideal.algebraMap_residueField_eq_zero]
  exact (W.le_order_nsmulSeries_formalGroup_map f m).trans
    (order_nsmulSeries_formalGroup_le_of_Δ_eq_zero_of_c₄_ne_zero_field (W.map f) hm hΔf hc₄f)

/-- *Nodal order bound for $`[m]_{\hat{E}}` under non-nilpotency*: over any commutative ring
{lean}`R`, if {lean}`IsNilpotent W.Δ`, {lean}`¬ IsNilpotent W.c₄` (so all residue-field fibers are
singular and at least one is nodal), and $`m \ne 0`, then the multiplication-by-{lean}`m` series has
order at most {lean}`m`. -/
theorem order_nsmulSeries_formalGroup_le_of_isNilpotent_Δ_of_not_isNilpotent_c₄ {R : Type*}
    [CommRing R] (W : WeierstrassCurve R) {m : ℕ} (hm : m ≠ 0) (hΔ : IsNilpotent W.Δ)
    (hc₄ : ¬ IsNilpotent W.c₄) :
    ((formalGroup W).nsmulSeries m).order ≤ m := by
  refine W.order_nsmulSeries_formalGroup_le_of_c₄_notMem_radical hm fun ⟨k, hk⟩ ↦ hc₄ ?_
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hk
  obtain ⟨n, hn⟩ := hΔ
  exact ⟨k * n, by rw [pow_mul, hr, mul_pow, hn, zero_mul]⟩

/-- *Nodal order bound for $`[m]_{\hat{E}}` over reduced rings*: over a reduced commutative ring, if
$`\Delta = 0` and $`c_4 \ne 0` (so all residue-field fibers are singular and at least one is nodal)
and $`m \ne 0`, then the series $`[m]_{\hat{E}}` has order at most {lean}`m`. -/
theorem order_nsmulSeries_formalGroup_le_of_Δ_eq_zero_of_c₄_ne_zero {R : Type*} [CommRing R]
    [IsReduced R] (W : WeierstrassCurve R) {m : ℕ} (hm : m ≠ 0) (hΔ : W.Δ = 0)
    (hc₄ : W.c₄ ≠ 0) :
    ((formalGroup W).nsmulSeries m).order ≤ m :=
  W.order_nsmulSeries_formalGroup_le_of_isNilpotent_Δ_of_not_isNilpotent_c₄ hm
    (by simp [hΔ]) (by simpa using hc₄)

/-- *Order bound for $`[m]_{\hat{E}}` under non-nilpotency*: over any commutative ring {lean}`R`, if
{lean}`¬ IsNilpotent W.c₄ ∨ ¬ IsNilpotent W.Δ` (so at least one residue-field fiber is smooth or
nodal) and $`m \ne 0`, then the multiplication-by-{lean}`m` series has order at most $`m^2`. -/
theorem order_nsmulSeries_formalGroup_le_sq_of_not_isNilpotent {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) {m : ℕ} (hm : m ≠ 0) (h : ¬ IsNilpotent W.c₄ ∨ ¬ IsNilpotent W.Δ) :
    ((formalGroup W).nsmulSeries m).order ≤ (m ^ 2 : ℕ) := by
  have ⟨P, hP, hPmem⟩ : ∃ P : Ideal R, P.IsPrime ∧ (W.c₄ ∉ P ∨ W.Δ ∉ P) := by
    by_contra hall
    push Not at hall
    exact h.elim (fun hc₄ ↦ hc₄ (nilpotent_iff_mem_prime.mpr fun P hP ↦ (hall P hP).1))
      (fun hΔ ↦ hΔ (nilpotent_iff_mem_prime.mpr fun P hP ↦ (hall P hP).2))
  let _ : P.IsPrime := hP
  let f := algebraMap R P.ResidueField
  have hf_ne {x : R} (hx : x ∉ P) : f x ≠ 0 := by
    rwa [ne_eq, Ideal.algebraMap_residueField_eq_zero]
  have hmap : (W.map f).c₄ ≠ 0 ∨ (W.map f).Δ ≠ 0 :=
    hPmem.imp (fun hc₄ ↦ by rw [map_c₄]; exact hf_ne hc₄) (fun hΔ ↦ by rw [map_Δ]; exact hf_ne hΔ)
  exact (W.le_order_nsmulSeries_formalGroup_map f m).trans
    (order_nsmulSeries_formalGroup_le_sq_field (W.map f) hm hmap)

/-- *Order bound for $`[m]_{\hat{E}}` over reduced rings*: over a reduced commutative ring, whenever
$`c_4 \ne 0 \lor \Delta \ne 0` (so at least one residue-field fiber is smooth or nodal) and
$`m \ne 0`, the multiplication-by-{lean}`m` series has order at most $`m^2`. -/
theorem order_nsmulSeries_formalGroup_le_sq {R : Type*} [CommRing R] [IsReduced R]
    (W : WeierstrassCurve R) {m : ℕ} (hm : m ≠ 0) (h : W.c₄ ≠ 0 ∨ W.Δ ≠ 0) :
    ((formalGroup W).nsmulSeries m).order ≤ (m ^ 2 : ℕ) :=
  W.order_nsmulSeries_formalGroup_le_sq_of_not_isNilpotent hm
    (h.imp (fun hc₄ ↦ by simpa) (fun hΔ ↦ by simpa))

/-- *Vanishing of $`[m]_{\hat{E}}` at a cusp over reduced rings*: over a reduced commutative ring,
if $`\Delta = 0`, $`c_4 = 0`, and $`(m : R) = 0`, then $`[m]_{\hat{E}} = 0`. -/
theorem nsmulSeries_formalGroup_eq_zero_of_Δ_eq_zero_of_c₄_eq_zero {R : Type*} [CommRing R]
    [IsReduced R] (W : WeierstrassCurve R) {m : ℕ} (hΔ : W.Δ = 0) (hc₄ : W.c₄ = 0)
    (hm : (m : R) = 0) : (formalGroup W).nsmulSeries m = 0 := by
  ext k
  rw [map_zero]
  suffices IsNilpotent (PowerSeries.coeff k ((formalGroup W).nsmulSeries m)) from this.eq_zero
  rw [nilpotent_iff_mem_prime]
  intro P hP
  let _ : P.IsPrime := hP
  let f := algebraMap R P.ResidueField
  have hz := nsmulSeries_formalGroup_eq_zero_of_Δ_eq_zero_of_c₄_eq_zero_field (W.map f)
    (by simp [hΔ]) (by simp [hc₄]) (by rw [← map_natCast f, hm, map_zero])
  have hk : f (PowerSeries.coeff k ((formalGroup W).nsmulSeries m)) = 0 := by
    rw [← PowerSeries.coeff_map, map_nsmulSeries_formalGroup, hz, map_zero]
  exact Ideal.algebraMap_residueField_eq_zero.mp hk

end OrderBounds

section NontrivialRing

variable {R : Type*} [CommRing R] [Nontrivial R] (W : WeierstrassCurve R) [W.IsElliptic]

/-- *For $`n \ne 0` ($`n : \mathbb{N}`), multiplication by {lean}`n` on the formal group of an
elliptic curve over a nontrivial commutative ring is nonzero.* -/
theorem nsmulSeries_formalGroup_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (formalGroup W).nsmulSeries n ≠ 0 := by
  have hle := W.order_nsmulSeries_formalGroup_le_sq_of_not_isNilpotent hn
    (Or.inr W.isUnit_Δ.not_isNilpotent)
  intro h0
  simp [h0] at hle

/-- *For $`n \ne 0` ($`n : \mathbb{Z}`), multiplication by {lean}`n` on the formal group of an
elliptic curve over a nontrivial commutative ring is nonzero.* -/
theorem zsmulSeries_formalGroup_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (formalGroup W).zsmulSeries n ≠ 0 := by
  intro h0
  have hord : ((formalGroup W).nsmulSeries n.natAbs).order = ⊤ := by
    rcases Int.natAbs_eq n with h | h
    · rw [← FormalGroup.zsmulSeries_natCast, ← h, h0, PowerSeries.order_zero]
    · rw [← FormalGroup.zsmulSeries_natCast, ← FormalGroup.order_zsmulSeries_neg, ← h, h0,
        PowerSeries.order_zero]
  exact W.nsmulSeries_formalGroup_ne_zero (Int.natAbs_ne_zero.mpr hn)
    (PowerSeries.order_eq_top.mp hord)

end NontrivialRing

end WeierstrassCurve

namespace TauCeti.Isogeny

open WeierstrassCurve

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₂.IsElliptic]

/-- *Isogenous elliptic curves have $`[n]_{\hat{E}}` series of equal order* ($`n : \mathbb{N}`). -/
theorem order_nsmulSeries_formalGroup_eq (φ : Isogeny W₁.toAffine W₂.toAffine) (n : ℕ) :
    ((formalGroup W₁).nsmulSeries n).order = ((formalGroup W₂).nsmulSeries n).order := by
  have : W₁.IsElliptic := φ.isElliptic
  exact φ.formalGroupHom.order_nsmulSeries_eq (by simp [φ.formalSeries_ne_zero]) n

/-- *Isogenous elliptic curves have $`[n]_{\hat{E}}` series of equal order* ($`n : \mathbb{Z}`). -/
theorem order_zsmulSeries_formalGroup_eq (φ : Isogeny W₁.toAffine W₂.toAffine) (n : ℤ) :
    ((formalGroup W₁).zsmulSeries n).order = ((formalGroup W₂).zsmulSeries n).order := by
  have : W₁.IsElliptic := φ.isElliptic
  exact φ.formalGroupHom.order_zsmulSeries_eq (by simp [φ.formalSeries_ne_zero]) n

end TauCeti.Isogeny

end
