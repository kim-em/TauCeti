/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Quotient
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ExactOrder
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.GammaSet
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex moduli of elliptic curves with a point of order $`N`

Fix a positive level $`N`. A point $`z` of the upper half-plane gives the complex elliptic curve
$`E_z = \mathbb{C} / (\mathbb{Z} z + \mathbb{Z})`, in its Weierstrass model
$`y^2 = x^3 - (g_2 / 4) x - g_3 / 4` ({name}`PeriodPair.weierstrassCurve`), together with the point
$`P_z` of exact order $`N` given by $`1 / N` ({name}`UpperHalfPlane.pointedWeierstrassCurve`). This
file proves that $`z \mapsto (E_z, P_z)` induces a bijection from
$`\Gamma_1(N) \backslash \mathbb{H}` onto the isomorphism classes of pairs $`(E, P)` of an elliptic
curve over $`\mathbb{C}` and a point $`P \in E(\mathbb{C})` of exact order $`N`
({forward}`TauCeti.gamma1QuotientEquivExactOrder`). An isomorphism of such pairs is a change of
variables of Weierstrass curves carrying one marked point to the other, so the isomorphism classes
are the orbits of the sub-action {forward_lean}`TauCeti.PointedWeierstrassCurve.exactOrder ℂ N`.

A choice of primitive $`N`-th root of unity identifies points of exact order $`N` with embeddings
$`\mu_N \hookrightarrow E[N]`, so this is also the complex moduli description of the $`\mu_N`-marked
curves. It is the input that identifies $`\Gamma_1(N) \backslash \mathbb{H}` with the complex points
of the modular curve $`Y_1(N)`.

* *Surjectivity.* Every elliptic curve over $`\mathbb{C}` is a change of variables of some
  $`E_{\tau}` ({name}`WeierstrassCurve.exists_variableChange_smul_weierstrassCurve_periodPair_eq`),
  and its point of order $`N` is then the image of $`(m \tau + n) / N` with $`\gcd(m, n)` prime to
  $`N`. Such a pair is congruent modulo $`N` to a coprime pair
  ({name}`TauCeti.EisensteinSeries.nonempty_gammaSet_intCast_iff`), the bottom row of some
  $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`, and rescaling the lattice by $`(c \tau + d)^{-1}`
  carries $`(E_{\tau}, (m \tau + n) / N)` to $`(E_{\gamma \tau}, 1 / N)`.
* *Injectivity.* A change of variables between lattice curves is a rescaling $`u` of the lattices
  ({name}`PeriodPair.lattice_eq_smul_of_variableChange_smul_eq`), and a rescaling
  $`\mathbb{Z} z' + \mathbb{Z} = u (\mathbb{Z} z + \mathbb{Z})` comes from
  $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` with $`\gamma z' = z` and $`u = c z' + d`
  ({name}`UpperHalfPlane.exists_smul_eq_and_denom_eq_of_lattice_periodPair_eq`). The rescaling
  carries $`1 / N` to $`u / N`, which is $`1 / N` modulo $`\mathbb{Z} z' + \mathbb{Z}` exactly when
  $`c \equiv 0` and $`d \equiv 1 \bmod N`, that is, when $`\gamma \in \Gamma_1(N)`.

At positive levels the bijection is natural. For $`\gamma \in \Gamma_0(N)` with lower-right entry
$`d`, the point $`(c z + d) / N` is $`d / N` modulo $`\mathbb{Z} z + \mathbb{Z}`, so the class of
$`\gamma z` corresponds to $`(E_z, d \cdot P_z)`: the diamond operator $`\langle d\rangle`
multiplies the marked point by $`d`, that is, it precomposes the embedding
$`\mu_N \hookrightarrow E[N]` with multiplication by $`d`. For $`M \ne 0`, the map
$`\Gamma_1(N M) \backslash \mathbb{H} \to \Gamma_1(N) \backslash \mathbb{H}` corresponds to
multiplying the marked point by $`M`, since $`M / (N M) = 1 / N`: it restricts an embedding
$`\mu_{NM} \hookrightarrow E[NM]` to $`\mu_N`, using compatible primitive roots
$`\zeta_N = \zeta_{NM}^M`, for example $`\zeta_k = \exp(2\pi i/k)`.

## Main definitions

* {forward}`TauCeti.gamma1QuotientEquivExactOrder` at level $`N`: the bijection from
  $`\Gamma_1(N) \backslash \mathbb{H}` to the isomorphism classes of complex elliptic curves with a
  point of exact order $`N`.

## Main results

* {forward}`UpperHalfPlane.smul_mk_weierstrassPoint_denom_div`: rescaling by $`(c z + d)^{-1}`
  carries $`E_z` with the point of $`(c z + d) / N` to $`(E_{\gamma z}, P_{\gamma z})`.
* {forward}`UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq`: every complex elliptic curve
  with a point of exact order $`N` is isomorphic to some $`(E_z, P_z)`.
* {forward}`UpperHalfPlane.smul_pointedWeierstrassCurve_of_mem_Gamma1`: for
  $`\gamma \in \Gamma_1(N)`, rescaling by $`(c z + d)^{-1}` carries $`(E_z, P_z)` to
  $`(E_{\gamma z}, P_{\gamma z})`.
* {forward}`UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq_iff`: $`(E_z, P_z)` and
  $`(E_{z'}, P_{z'})` are isomorphic exactly when $`z' \in \Gamma_1(N) z`.
* {forward}`UpperHalfPlane.smul_mk_zsmul_weierstrassPoint_one_div`: for $`\gamma \in \Gamma_0(N)`
  with lower-right entry $`d`, rescaling by $`(c z + d)^{-1}` carries $`(E_z, d \cdot P_z)` to
  $`(E_{\gamma z}, P_{\gamma z})`.
* {forward}`TauCeti.gamma1QuotientEquivExactOrder_mk_smul`: for $`\gamma \in \Gamma_0(N)` with
  lower-right entry $`d`, the class of $`\gamma z` corresponds to the class of
  $`d \cdot (E_z, P_z)`.
* {forward}`TauCeti.gamma1QuotientEquivExactOrder_smul`: the moduli bijection carries the diamond
  operator $`\langle d\rangle` to multiplication of the marked point by $`d`.
* {forward}`TauCeti.gamma1QuotientEquivExactOrder_map_of_le`: the moduli bijection carries the map
  $`\Gamma_1(N M) \backslash \mathbb{H} \to \Gamma_1(N) \backslash \mathbb{H}` to multiplication of
  the marked point by $`M`.

## Imported prerequisites

* {forward_lean}`UpperHalfPlane.pointedWeierstrassCurve N z`, the curve $`E_z` with the point given
  by $`1 / N`, comes from {module}`TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Pointed`, and
  {name}`UpperHalfPlane.addOrderOf_weierstrassPoint_one_div`, stating that this point has exact
  order $`N`, from its sibling
  {module}`TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ExactOrder`.
* {name}`PeriodPair.coprime_gcd_of_addOrderOf_weierstrassPoint_div`, stating that a division point
  $`(m \omega_1 + n \omega_2) / N` of exact order $`N` has $`\gcd(m, n)` prime to $`N`, comes from
  {module}`TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic`.
* {name}`TauCeti.gamma1QuotientDiamond` at level $`N`, the diamond action of
  $`(\mathbb{Z}/N\mathbb{Z})^\times` on $`\Gamma_1(N) \backslash X` for any
  $`\operatorname{SL}(2, \mathbb{Z})`-space $`X`, comes from
  {module}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond`.
* The map
  {name (full := TauCeti.PointedWeierstrassCurve.nsmulExactOrder)}`PointedWeierstrassCurve.nsmulExactOrder`
  comes from {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic`, and the
  action of $`(\mathbb{Z}/N\mathbb{Z})^\times` on marked curves and on their isomorphism classes
  comes from its siblings
  {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Units` and
  {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Quotient`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, Theorem 1.5.1.
* J. S. Milne, _Modular Functions and Modular Forms_, Lemma 8.7.
-/

public section

open Complex UpperHalfPlane WeierstrassCurve CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace UpperHalfPlane

variable {N : ℕ}

variable (N) in
/-- *Rescaling by $`(c z + d)^{-1}` gives $`(E_{\gamma z}, P_{\gamma z})`*: the change of variables
with $`u = (c z + d)^{-1}` carries $`E_z` with the point of $`(c z + d) / N` to $`E_{\gamma z}` with
the point of $`1 / N`. At $`N = 0`, both marked points are zero by Lean’s division-by-zero
convention. -/
theorem smul_mk_weierstrassPoint_denom_div (γ : SL(2, ℤ)) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        (⟨z.periodPair.weierstrassCurve, z.periodPair.weierstrassPoint (denom γ z / N)⟩ :
          PointedWeierstrassCurve ℂ) =
      (γ • z).pointedWeierstrassCurve N := by
  rw [PeriodPair.smul_mk_weierstrassPoint (lattice_periodPair_smul γ z),
    pointedWeierstrassCurve_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div,
    div_div_cancel_left₀ (denom_ne_zero γ z), one_div]

/-- If $`m \equiv c` and $`n \equiv d` modulo {lean}`N` for the bottom row $`(c, d)` of {lean}`γ`,
then {lean}`((m : ℂ) * z + n) / N` is $`(c z + d) / N` modulo $`\mathbb{Z} z + \mathbb{Z}`, so both
give the same point of $`E_z`. This specializes
{name}`PeriodPair.weierstrassPoint_div_eq_of_intCast_eq` to the bottom row of {lean}`γ`. -/
private lemma weierstrassPoint_div_eq_weierstrassPoint_denom_div {γ : SL(2, ℤ)} {z : ℍ} {m n : ℤ}
    (hm : ((γ 1 0 : ℤ) : ZMod N) = m) (hn : ((γ 1 1 : ℤ) : ZMod N) = n) :
    z.periodPair.weierstrassPoint ((m * z + n) / N) =
      z.periodPair.weierstrassPoint (denom γ z / N) := by
  simpa only [periodPair_ω₁, periodPair_ω₂, mul_one, ModularGroup.denom_apply] using
    (z.periodPair.weierstrassPoint_div_eq_of_intCast_eq N hm hn).symm

/-- *Every complex elliptic curve with a point of exact order {lean}`N` is some $`(E_z, P_z)`*: it
is isomorphic, by a change of variables, to $`E_z` with the point given by $`1 / N`. -/
theorem exists_smul_pointedWeierstrassCurve_eq [NeZero N] {X : PointedWeierstrassCurve ℂ}
    (hX : X ∈ PointedWeierstrassCurve.exactOrder ℂ N) :
    ∃ (z : ℍ) (C : VariableChange ℂ), C • z.pointedWeierstrassCurve N = X := by
  obtain ⟨hE, hN⟩ := (PointedWeierstrassCurve.mem_exactOrder_iff X).mp hX
  -- Move `X` onto the lattice curve `E_τ`, where its point is the image of some `w`.
  obtain ⟨τ, C, hC⟩ := X.curve.exists_variableChange_smul_weierstrassCurve_periodPair_eq
  obtain ⟨Q, hQ⟩ := PointedWeierstrassCurve.exists_eq_mk (X := C⁻¹ • X)
    (W := τ.periodPair.weierstrassCurve) (by rw [PointedWeierstrassCurve.smul_curve, ← hC,
      inv_smul_smul])
  have hQN : addOrderOf Q = N := by
    rw [← PointedWeierstrassCurve.addOrderOf_smul_point C⁻¹ X, hQ] at hN
    exact hN
  obtain ⟨w, rfl⟩ := τ.periodPair.weierstrassPoint_surjective Q
  -- `N w = m τ + n` is a period, and `(m, n)` is the bottom row of some `γ` modulo `N`.
  have hNw : (N : ℂ) * w ∈ τ.periodPair.lattice := by
    rw [← PeriodPair.weierstrassPoint_eq_zero_iff, ← PeriodPair.nsmul_weierstrassPoint, ← hQN,
      addOrderOf_nsmul_eq_zero]
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hNw
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
  have hN₀ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hw : w = (m * τ + n) / N := by rw [hmn, mul_div_cancel_left₀ _ hN₀]
  have hcop : Nat.Coprime (Int.gcd m n) N :=
    τ.periodPair.coprime_gcd_of_addOrderOf_weierstrassPoint_div N <| by
      rwa [periodPair_ω₁, periodPair_ω₂, mul_one, ← hw]
  obtain ⟨y, hy, hy₁⟩ := (EisensteinSeries.nonempty_gammaSet_intCast_iff ![m, n]).mpr
    (by simpa using hcop)
  obtain ⟨γ, hγ₀, hγ₁⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hy₁).exists_SL2_row 1
  replace hγ₀ : ((γ 1 0 : ℤ) : ZMod N) = m := by simpa [hγ₀] using congrFun hy 0
  replace hγ₁ : ((γ 1 1 : ℤ) : ZMod N) = n := by simpa [hγ₁] using congrFun hy 1
  -- `w = (m τ + n) / N` is `(c τ + d) / N` modulo `ℤ τ + ℤ`; rescale by `(c τ + d)⁻¹`.
  have hwD : τ.periodPair.weierstrassPoint w = τ.periodPair.weierstrassPoint (denom γ τ / N) := by
    rw [hw, weierstrassPoint_div_eq_weierstrassPoint_denom_div hγ₀ hγ₁]
  refine ⟨γ • τ, (⟨(Units.mk0 _ (denom_ne_zero γ τ))⁻¹, 0, 0, 0⟩ * C⁻¹)⁻¹, ?_⟩
  rw [inv_smul_eq_iff, mul_smul, hQ, hwD, smul_mk_weierstrassPoint_denom_div]

/-- *$`\Gamma_1(N)`-equivalent pairs $`(E_z, P_z)` are isomorphic*: for $`\gamma \in \Gamma_1(N)`,
$`1 / N` is $`(c z + d) / N` modulo $`\mathbb{Z} z + \mathbb{Z}`, so rescaling by $`(c z + d)^{-1}`
carries $`(E_z, P_z)` to $`(E_{\gamma z}, P_{\gamma z})`
({name}`UpperHalfPlane.smul_mk_weierstrassPoint_denom_div`). -/
theorem smul_pointedWeierstrassCurve_of_mem_Gamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        z.pointedWeierstrassCurve N = (γ • z).pointedWeierstrassCurve N := by
  obtain ⟨-, h₁, h₀⟩ := (Gamma1_mem N γ).mp hγ
  have hD : z.periodPair.weierstrassPoint (1 / N) =
      z.periodPair.weierstrassPoint (denom γ z / N) := by
    simpa using weierstrassPoint_div_eq_weierstrassPoint_denom_div (z := z) (m := 0) (n := 1)
      (by simpa using h₀) (by simpa using h₁)
  rw [pointedWeierstrassCurve_def z, hD, smul_mk_weierstrassPoint_denom_div]

/-- *Isomorphic pairs $`(E_z, P_z)` are $`\Gamma_1(N)`-equivalent*: $`(E_z, P_z)` and
$`(E_{z'}, P_{z'})` are isomorphic by a change of variables exactly when $`z' = \gamma z` for some
$`\gamma \in \Gamma_1(N)`. -/
theorem exists_smul_pointedWeierstrassCurve_eq_iff [NeZero N] {z z' : ℍ} :
    (∃ C : VariableChange ℂ, C • z.pointedWeierstrassCurve N = z'.pointedWeierstrassCurve N) ↔
      ∃ γ ∈ Gamma1 N, γ • z = z' := by
  constructor
  · rintro ⟨C, hC⟩
    -- The change of variables is a rescaling `u` of the lattices, with `u = c z' + d`.
    have hcurve : C • z.periodPair.weierstrassCurve = z'.periodPair.weierstrassCurve :=
      by simpa only [PointedWeierstrassCurve.smul_curve, pointedWeierstrassCurve_curve] using
        congrArg PointedWeierstrassCurve.curve hC
    have hlat := PeriodPair.lattice_eq_smul_of_variableChange_smul_eq hcurve
    rw [PeriodPair.variableChange_eq_mk_of_smul_eq hcurve, pointedWeierstrassCurve_def,
      pointedWeierstrassCurve_def, PeriodPair.smul_mk_weierstrassPoint hlat,
      PointedWeierstrassCurve.mk_inj,
      PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff] at hC
    obtain ⟨σ, hσ, hden⟩ := exists_smul_eq_and_denom_eq_of_lattice_periodPair_eq hlat
    -- `u / N - 1 / N = (c z' + (d - 1)) / N` is a period, so `c ≡ 0` and `d ≡ 1 mod N`.
    obtain ⟨h₀, h₁⟩ := (z'.periodPair.div_mem_lattice_iff_intCast_eq_zero (N := N)
      (m := σ 1 0) (n := σ 1 1 - 1)).mp (by
        convert hC using 1
        rw [← hden, ModularGroup.denom_apply, periodPair_ω₁, periodPair_ω₂]
        push_cast
        ring)
    replace h₁ : ((σ 1 1 : ℤ) : ZMod N) = 1 := by simpa [sub_eq_zero] using h₁
    have hσ₁ : σ ∈ Gamma1 N := by
      refine (Gamma1_mem N σ).mpr ⟨?_, h₁, h₀⟩
      simpa [h₀, h₁] using Matrix.SpecialLinearGroup.intCast_fin_two_mul_sub_mul_eq_one
        (R := ZMod N) σ
    exact ⟨σ⁻¹, inv_mem hσ₁, by rw [← hσ, inv_smul_smul]⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, smul_pointedWeierstrassCurve_of_mem_Gamma1 hγ z⟩

variable (N) in
/-- *Diamond operators on $`(E_z, P_z)`*: for $`\gamma \in \Gamma_0(N)` with lower-right entry $`d`,
rescaling by $`(c z + d)^{-1}` carries $`E_z` with the point $`d \cdot P_z` to
$`(E_{\gamma z}, P_{\gamma z})`. Indeed $`(c z + d) / N` is $`d / N` modulo
$`\mathbb{Z} z + \mathbb{Z}`, since $`N \mid c`. This is the diamond interpretation for $`N > 0`; at
$`N = 0`, both points are zero by Lean’s division-by-zero convention. -/
theorem smul_mk_zsmul_weierstrassPoint_one_div {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (z : ℍ) :
    (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        (⟨z.periodPair.weierstrassCurve, γ 1 1 • z.periodPair.weierstrassPoint (1 / N)⟩ :
          PointedWeierstrassCurve ℂ) =
      (γ • z).pointedWeierstrassCurve N := by
  have hD : γ 1 1 • z.periodPair.weierstrassPoint (1 / N) =
      z.periodPair.weierstrassPoint (denom γ z / N) := calc
    _ = z.periodPair.weierstrassPoint (((0 : ℤ) * z + γ 1 1) / N) := by
      rw [PeriodPair.zsmul_weierstrassPoint]
      congr 1
      push_cast
      ring
    _ = _ := weierstrassPoint_div_eq_weierstrassPoint_denom_div
      (by simpa using Gamma0_mem.mp hγ) rfl
  rw [hD, smul_mk_weierstrassPoint_denom_div]

end UpperHalfPlane

namespace TauCeti

variable (N : ℕ)

variable [NeZero N]

/-- *The moduli bijection for $`\Gamma_1(N)`*: $`z \mapsto (E_z, P_z)`, the curve
$`\mathbb{C} / (\mathbb{Z} z + \mathbb{Z})` with the point given by $`1 / N`, induces a bijection
from $`\Gamma_1(N) \backslash \mathbb{H}` onto the isomorphism classes of complex elliptic curves
with a point of exact order {lean}`N`. -/
noncomputable def gamma1QuotientEquivExactOrder :
    MulAction.orbitRel.Quotient (Gamma1 N) ℍ ≃
      MulAction.orbitRel.Quotient (VariableChange ℂ) (PointedWeierstrassCurve.exactOrder ℂ N) :=
  Equiv.ofBijective
    (Quotient.map (fun z ↦ ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩)
      fun z z' h ↦ by
        obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
        obtain ⟨C, hC⟩ := UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq_iff.mpr
          ⟨γ, γ.property, hγ⟩
        exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨C, Subtype.ext hC⟩))
    ⟨fun q q' ↦ Quotient.inductionOn₂ q q' fun z z' h ↦ by
        obtain ⟨C, hC⟩ := MulAction.mem_orbit_iff.mp
          (MulAction.orbitRel_apply.mp (Quotient.exact h))
        obtain ⟨γ, hγ, hγz⟩ := UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq_iff.mp
          ⟨C, congrArg Subtype.val hC⟩
        exact Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr ⟨⟨γ, hγ⟩, hγz⟩)),
      fun q ↦ Quotient.inductionOn q fun X ↦ by
        obtain ⟨z, C, hC⟩ := UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq X.property
        exact ⟨⟦z⟧, Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr
            ⟨C⁻¹, Subtype.ext (by rw [SubMulAction.val_smul, ← hC, inv_smul_smul])⟩))⟩⟩

@[simp]
theorem gamma1QuotientEquivExactOrder_mk (z : ℍ) :
    gamma1QuotientEquivExactOrder N ⟦z⟧ =
      ⟦⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩⟧ :=
  (rfl)

/-- *The moduli bijection commutes with the diamond operators*: for $`\gamma \in \Gamma_0(N)` with
lower-right entry $`d`, the class of $`\gamma z` corresponds to $`(E_z, d \cdot P_z)`. In terms of
the embeddings $`\alpha : \mu_N \hookrightarrow E[N]`, the diamond operator $`\langle d\rangle`
precomposes $`\alpha` with multiplication by $`d` on $`\mu_N`. -/
@[simp↓]
theorem gamma1QuotientEquivExactOrder_mk_smul (γ : Gamma0 N) (z : ℍ) :
    gamma1QuotientEquivExactOrder N ⟦(γ : SL(2, ℤ)) • z⟧ =
      ⟦(Gamma0Map N).toHomUnits γ •
        ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩⟧ := by
  rw [gamma1QuotientEquivExactOrder_mk]
  refine Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨⟨(Units.mk0 _ (denom_ne_zero (γ : SL(2, ℤ)) z))⁻¹, 0, 0, 0⟩, Subtype.ext ?_⟩))
  rw [SubMulAction.val_smul, PointedWeierstrassCurve.val_units_smul_of_intCast_eq
    (n := (γ : SL(2, ℤ)) 1 1) _ _ (by rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply])]
  -- The goal still projects out of the subtype `⟨z.pointedWeierstrassCurve N, _⟩`, whose
  -- membership proof mentions `z.pointedWeierstrassCurve N`, so rewriting with its defining
  -- equation would give an ill-typed motive. `change` reduces these projections first.
  change _ • (⟨(z.pointedWeierstrassCurve N).curve,
    (γ : SL(2, ℤ)) 1 1 • (z.pointedWeierstrassCurve N).point⟩ : PointedWeierstrassCurve ℂ) =
      (γ • z).pointedWeierstrassCurve N
  rw [UpperHalfPlane.pointedWeierstrassCurve_def z]
  exact UpperHalfPlane.smul_mk_zsmul_weierstrassPoint_one_div N γ.property z

/-- The moduli bijection is equivariant for diamonds on arbitrary quotient classes. Over ℂ
with a chosen primitive {lean}`N`-th root, this is precomposition of the μ-marking by the unit. -/
@[simp↓]
theorem gamma1QuotientEquivExactOrder_smul (d : (ZMod N)ˣ)
    (q : MulAction.orbitRel.Quotient (Gamma1 N) ℍ) :
    gamma1QuotientEquivExactOrder N (d • q) = d • gamma1QuotientEquivExactOrder N q := by
  obtain ⟨γ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  induction q using Quotient.inductionOn with
  | h z =>
    rw [units_smul_gamma1Quotient_mk, gamma1QuotientEquivExactOrder_mk_smul,
      gamma1QuotientEquivExactOrder_mk, PointedWeierstrassCurve.units_smul_quotient_mk]

/-- *The moduli bijection is natural in the level*: for $`M \ne 0`, the map
$`\Gamma_1(N M) \backslash \mathbb{H} \to \Gamma_1(N) \backslash \mathbb{H}` induced by
$`\Gamma_1(N M) \le \Gamma_1(N)` corresponds to multiplying the point of exact order {lean}`N * M`
by {lean}`M`. In terms of the embeddings $`\alpha : \mu_{NM} \hookrightarrow E[NM]`, it restricts
$`\alpha` to $`\mu_N`, forgetting the auxiliary marking, using compatible primitive roots
$`\zeta_N = \zeta_{NM}^M` (for example $`\zeta_k = \exp(2\pi i/k)`). -/
@[simp↓]
theorem gamma1QuotientEquivExactOrder_map_of_le (M : ℕ) [NeZero M]
    (q : MulAction.orbitRel.Quotient (Gamma1 (N * M)) ℍ) :
    gamma1QuotientEquivExactOrder N (Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le
        (Gamma1_le_Gamma1_of_dvd (dvd_mul_right N M))) q) =
      (PointedWeierstrassCurve.nsmulExactOrder N M).orbitRelQuotientMap
        (gamma1QuotientEquivExactOrder (N * M) q) := by
  induction q using Quotient.inductionOn with
  | h z =>
    rw [Setoid.map_of_le_mk, gamma1QuotientEquivExactOrder_mk, gamma1QuotientEquivExactOrder_mk,
      MulActionHom.orbitRelQuotientMap_mk]
    refine congrArg _ (Subtype.ext ?_)
    rw [PointedWeierstrassCurve.val_nsmulExactOrder_apply]
    -- As in `gamma1QuotientEquivExactOrder_mk_smul`, reduce the projections out of the subtype
    -- `⟨z.pointedWeierstrassCurve (N * M), _⟩` so that its defining equation can be rewritten.
    change z.pointedWeierstrassCurve N =
      ⟨(z.pointedWeierstrassCurve (N * M)).curve, M • (z.pointedWeierstrassCurve (N * M)).point⟩
    rw [UpperHalfPlane.pointedWeierstrassCurve_def, UpperHalfPlane.pointedWeierstrassCurve_def,
      PointedWeierstrassCurve.mk_inj, PeriodPair.nsmul_weierstrassPoint]
    congr 1
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne M)]

end TauCeti
