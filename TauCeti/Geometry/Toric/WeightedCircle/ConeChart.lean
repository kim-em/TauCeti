/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.WeightedCircle.Slice.Basic
import TauCeti.Analysis.Complex.RootsOfUnity.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Cone charts of the weighted ellipsoid quotient

Let $`a, b` be coprime positive integers and $`\varepsilon : \mathbb{R}`. The circle acts on
$`\mathbb{C}^2` by the weighted rotations $`u \cdot (z_1, z_2) = (u^a z_1, u^b z_2)`
({name}`TauCeti.Toric.weightedRotation`) and preserves the ellipsoid
$`E : a |z_1|^2 + b |z_2|^2 = 2 \varepsilon` ({name}`TauCeti.Toric.weightedEllipsoid`). The orbit
space $`E / S^1` has two slice charts ({name}`TauCeti.Toric.weightedSliceChartFst`,
{name}`TauCeti.Toric.weightedSliceChartSnd`): over $`z_1 \ne 0` the disc $`b |w|^2 < 2 \varepsilon`,
whose point $`w` goes to the orbit of $`\left(\sqrt{(2 \varepsilon - b |w|^2) / a}, w\right)`, and
over $`z_2 \ne 0` the disc $`a |u|^2 < 2 \varepsilon`. Two points of the first disc go to the same
orbit exactly when they differ by the residual action $`w \mapsto \exp(-2\pi i b k / a) w` of
$`\mathbb{Z} / a`.

For coprime weights, $`k \mapsto b k` is a bijection of $`\mathbb{Z} / a`, so the residual group
acts through all the $`a`-th roots of unity, exactly as in the standard cone of angle $`2\pi / a`:
two points $`w, w'` of the disc go to the same orbit exactly when $`w^a = w'^a`
({forward}`TauCeti.Toric.weightedSliceChartFst_eq_iff_pow_eq`). The quotient of a disc by the
$`a`-th roots of unity is again a disc, with coordinate $`w \mapsto w^a`
({name}`TauCeti.rootsOfUnityBallQuotientHomeomorph`). So the open set of orbits with $`z_1 \ne 0` is
homeomorphic to the disc of radius $`\sqrt{2 \varepsilon / b}^a`, by the *cone chart*
({forward}`TauCeti.Toric.weightedConeChartFst`)

$`[z_1, z_2] \mapsto z_2^a \left(\overline{z_1} / |z_1|\right)^b`

({forward}`TauCeti.Toric.coe_weightedConeChartFst_mk`). The expression on the right is invariant
under the weighted rotations, and on the slice point over $`w`, whose first coordinate is real and
positive, it is $`w^a`: the slice chart followed by the cone chart is the power map $`w \mapsto w^a`
({forward}`TauCeti.Toric.coe_weightedConeChartFst_weightedSliceChartFst`), the quotient map of the
standard cone of angle $`2\pi / a`. Its inverse sends $`t` to the orbit of the slice point over any
$`a`-th root of $`t` ({forward}`TauCeti.Toric.weightedConeChartFst_symm_apply`). Over $`z_2 \ne 0`
the cone chart $`[z_1, z_2] \mapsto z_1^b \left(\overline{z_2} / |z_2|\right)^a`
({forward}`TauCeti.Toric.weightedConeChartSnd`) identifies the open set of orbits with $`z_2 \ne 0`
with the disc of radius $`\sqrt{2 \varepsilon / a}^b`, the cone of angle $`2\pi / b`.

For $`\varepsilon > 0` no point of $`E` has both coordinates zero, so the two cone charts cover
$`E / S^1`. The centres of the two discs are the orbits of the axes $`z_2 = 0` and $`z_1 = 0`, whose
stabilizers are the cyclic groups of orders $`a` and $`b`
({name}`TauCeti.Toric.natCard_stabilizer_weightedEllipsoid_of_snd_eq_zero`,
{name}`TauCeti.Toric.natCard_stabilizer_weightedEllipsoid_of_fst_eq_zero`), matching the cone angles
$`2\pi / a` and $`2\pi / b`. On the overlap, where both coordinates are nonzero, the two coordinates
$`t_1 = z_2^a \left(\overline{z_1} / |z_1|\right)^b` and
$`t_2 = z_1^b \left(\overline{z_2} / |z_2|\right)^a` have conjugate phases,
$`t_1 t_2 = |t_1| |t_2|`, and their norms $`|t_1| = |z_2|^a`, $`|t_2| = |z_1|^b` are tied by the
equation of the ellipsoid ({forward}`TauCeti.Toric.weightedConeChartFst_mul_weightedConeChartSnd`,
{forward}`TauCeti.Toric.norm_weightedConeChartFst`,
{forward}`TauCeti.Toric.norm_weightedConeChartSnd`).

## Main definitions

* {forward}`TauCeti.Toric.weightedConeChartFst`: the open set of orbits with $`z_1 \ne 0` is
  homeomorphic to the disc of radius $`\sqrt{2 \varepsilon / b}^a`.
* {forward}`TauCeti.Toric.weightedConeChartSnd`: the open set of orbits with $`z_2 \ne 0` is
  homeomorphic to the disc of radius $`\sqrt{2 \varepsilon / a}^b`.

## Main results

* {forward}`TauCeti.Toric.weightedSliceChartFst_eq_iff_pow_eq`,
  {forward}`TauCeti.Toric.weightedSliceChartSnd_eq_iff_pow_eq`: for coprime weights, the residual
  actions have the orbits of the standard rotation actions of the $`a`-th and $`b`-th roots of
  unity.
* {forward}`TauCeti.Toric.coe_weightedConeChartFst_mk`,
  {forward}`TauCeti.Toric.coe_weightedConeChartSnd_mk`: the cone charts in the coordinates of
  $`\mathbb{C}^2`.
* {forward}`TauCeti.Toric.coe_weightedConeChartFst_weightedSliceChartFst`,
  {forward}`TauCeti.Toric.coe_weightedConeChartSnd_weightedSliceChartSnd`: each slice chart followed
  by its cone chart is the power map of the standard cone.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. *349* (1997), 4201–4230, Section 1 (weighted projective
  spaces as symplectic orbifold quotients).
* W. Thurston, _The Geometry and Topology of Three-Manifolds_, Chapter 13 (orbifolds and cone
  points).
-/

public section

noncomputable section

open Set Topology ComplexConjugate

namespace TauCeti.Toric

variable {a b : ℕ} {ε : ℝ}

/-! ### The orbits of the residual actions -/

/-- For $`b > 0`, the disc $`b |w|^2 < 2 \varepsilon` of the slice over $`z_1 \ne 0` is the disc of
radius $`\sqrt{2 \varepsilon / b}`. -/
private theorem norm_lt_sqrt_iff (hb : 0 < b) {w : ℂ} :
    ‖w‖ < √(2 * ε / b) ↔ b * ‖w‖ ^ 2 < 2 * ε := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Real.lt_sqrt (norm_nonneg w), lt_div_iff₀ hb', mul_comm]

/-- The expression $`z_2^a \left(\overline{z_1} / |z_1|\right)^b` is invariant under the weighted
rotations. -/
private theorem coneCoord_weightedRotation (u : Circle) (z : ℂ × ℂ) :
    (weightedRotation a b u z).2 ^ a *
        (conj (weightedRotation a b u z).1 / ‖(weightedRotation a b u z).1‖) ^ b =
      z.2 ^ a * (conj z.1 / ‖z.1‖) ^ b := by
  have hu : (u : ℂ) * conj (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  simp only [weightedRotation_fst, weightedRotation_snd, map_mul, map_pow, norm_mul, norm_pow,
    Circle.norm_coe, one_pow, one_mul]
  calc ((u : ℂ) ^ b * z.2) ^ a * (conj (u : ℂ) ^ a * conj z.1 / ‖z.1‖) ^ b
      = ((u : ℂ) * conj (u : ℂ)) ^ (a * b) * (z.2 ^ a * (conj z.1 / ‖z.1‖) ^ b) := by ring
    _ = z.2 ^ a * (conj z.1 / ‖z.1‖) ^ b := by rw [hu, one_pow, one_mul]

/-- On the slice point over {lean}`w`, whose first coordinate is real and positive, the expression
$`z_2^a \left(\overline{z_1} / |z_1|\right)^b` is $`w^a`. -/
private theorem coneCoord_weightedSliceFst (ha : 0 < a) {w : ℂ} (hw : b * ‖w‖ ^ 2 < 2 * ε) :
    (weightedSliceFst a b ε w).2 ^ a *
        (conj (weightedSliceFst a b ε w).1 / ‖(weightedSliceFst a b ε w).1‖) ^ b = w ^ a := by
  have hne := weightedSliceFst_fst_ne_zero ha hw
  rw [weightedSliceFst_fst] at hne ⊢
  rw [Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_self hne, one_pow, mul_one, weightedSliceFst_snd]

/-- *The residual action over $`z_1 \ne 0` has the orbits of the standard cone.* For coprime
weights, two points $`w, w'` of the disc $`b |w|^2 < 2 \varepsilon` go to the same orbit under the
slice chart over $`z_1 \ne 0` exactly when $`w^a = w'^a`, that is, when they differ by an
{lean}`a`-th root of unity. -/
theorem weightedSliceChartFst_eq_iff_pow_eq [NeZero a] (hab : a.Coprime b)
    {w w' : weightedSliceDisc b ε} :
    weightedSliceChartFst a b ε w = weightedSliceChartFst a b ε w' ↔
      (w : ℂ) ^ a = (w' : ℂ) ^ a := by
  have ha := NeZero.pos a
  rw [weightedSliceChartFst_eq_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    have h := congrArg (fun z : ℂ × ℂ ↦ z.2 ^ a * (conj z.1 / ‖z.1‖) ^ b) hu
    simp only [coneCoord_weightedRotation] at h
    rwa [coneCoord_weightedSliceFst ha (mem_weightedSliceDisc.1 w.property),
      coneCoord_weightedSliceFst ha (mem_weightedSliceDisc.1 w'.property)] at h
  · intro h
    -- `w' = ζ w` for an `a`-th root of unity `ζ`. As `a` and `b` are coprime, the circle element
    -- `ξ = ζ` is the `b`-th power of an `a`-th root of unity `v`.
    obtain ⟨ζ, hζ⟩ := (pow_eq_pow_iff_exists_rootsOfUnity_smul (NeZero.ne a)).1 h
    set ξ : Circle := rootsOfUnitytoCircle a ζ
    -- The circle element `ξ` is `ζ`, by the definition of `rootsOfUnitytoCircle`.
    have hξζ : (ξ : ℂ) = ((ζ : ℂˣ) : ℂ) := (rfl)
    have hξ : (ξ : ℂ) * w = w' := by rw [hξζ, ← rootsOfUnity.smul_eq_mul, hζ]
    have hξa : ξ ^ a = 1 := by
      rw [← map_pow, show ζ ^ a = 1 from Subtype.ext ((mem_rootsOfUnity a _).1 ζ.property),
        map_one]
    obtain ⟨v, hvb, hva⟩ :=
      (pow_eq_pow_iff_of_coprime' (x := ξ) (y := (1 : Circle)) hab).1 (by rw [hξa, one_pow])
    refine ⟨v, ?_⟩
    rw [weightedRotation_weightedSliceFst hva.symm, ← Circle.coe_pow, ← hvb, hξ]

/-- *The residual action over $`z_2 \ne 0` has the orbits of the standard cone.* For coprime
weights, two points $`u, u'` of the disc $`a |u|^2 < 2 \varepsilon` go to the same orbit under the
slice chart over $`z_2 \ne 0` exactly when $`u^b = u'^b`. -/
theorem weightedSliceChartSnd_eq_iff_pow_eq [NeZero b] (hab : a.Coprime b)
    {u u' : weightedSliceDisc a ε} :
    weightedSliceChartSnd a b ε u = weightedSliceChartSnd a b ε u' ↔
      (u : ℂ) ^ b = (u' : ℂ) ^ b := by
  rw [weightedSliceChartSnd_eq_swapOrbitHomeomorph, weightedSliceChartSnd_eq_swapOrbitHomeomorph,
    (swapOrbitHomeomorph a b ε).injective.eq_iff]
  exact weightedSliceChartFst_eq_iff_pow_eq hab.symm

/-! ### The cone chart over $`z_1 \ne 0` -/

/-- The slice chart over $`z_1 \ne 0`, with codomain the open set of orbits with $`z_1 \ne 0`. -/
private def sliceChartFstCod [NeZero a] :
    C(weightedSliceDisc b ε,
      (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0} :
        Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)))) where
  toFun w := ⟨weightedSliceChartFst a b ε w,
    range_weightedSliceChartFst (a := a) (b := b) (ε := ε) ▸ mem_range_self w⟩
  continuous_toFun := continuous_weightedSliceChartFst.subtype_mk _

private theorem coe_sliceChartFstCod [NeZero a] (w : weightedSliceDisc b ε) :
    (sliceChartFstCod (a := a) w : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) =
      weightedSliceChartFst a b ε w :=
  (rfl)

private theorem isQuotientMap_sliceChartFstCod [NeZero a] :
    IsQuotientMap (sliceChartFstCod (a := a) (b := b) (ε := ε)) := by
  refine IsOpenMap.isQuotientMap ?_ (map_continuous _) ?_
  · exact isOpenMap_weightedSliceChartFst.codRestrict _
  · rintro ⟨q, hq⟩
    rw [← range_weightedSliceChartFst] at hq
    obtain ⟨w, rfl⟩ := hq
    exact ⟨w, rfl⟩

/-- The disc $`b |w|^2 < 2 \varepsilon` of the slice over $`z_1 \ne 0` is the disc of radius
$`\sqrt{2 \varepsilon / b}`, as a set invariant under the {lean}`a`-th roots of unity. -/
private def sliceDiscHomeomorphFst [NeZero a] [NeZero b] :
    weightedSliceDisc b ε ≃ₜ rootsOfUnityBall a √(2 * ε / b) :=
  (Homeomorph.refl ℂ).subtype fun _ ↦
    mem_weightedSliceDisc.trans (mem_rootsOfUnityBall.trans (norm_lt_sqrt_iff (NeZero.pos b))).symm

private theorem coe_sliceDiscHomeomorphFst [NeZero a] [NeZero b]
    (w : weightedSliceDisc b ε) :
    (sliceDiscHomeomorphFst (a := a) w : ℂ) = w :=
  (rfl)

/-- For coprime weights, two points of the disc $`b |w|^2 < 2 \varepsilon` go to the same orbit
under the slice chart over $`z_1 \ne 0` exactly when they lie in the same orbit of the {lean}`a`-th
roots of unity acting on the disc of radius $`\sqrt{2 \varepsilon / b}`. -/
private theorem sliceChartFstCod_eq_iff_orbitRel [NeZero a] [NeZero b] (hab : a.Coprime b)
    {w w' : weightedSliceDisc b ε} :
    sliceChartFstCod (a := a) w = sliceChartFstCod (a := a) w' ↔
      MulAction.orbitRel (rootsOfUnity a ℂ) (rootsOfUnityBall a √(2 * ε / b))
        (sliceDiscHomeomorphFst w) (sliceDiscHomeomorphFst w') := by
  rw [← Subtype.coe_inj, coe_sliceChartFstCod, coe_sliceChartFstCod,
    weightedSliceChartFst_eq_iff_pow_eq hab, MulAction.orbitRel_apply,
    SubMulAction.mem_orbit_subMul_iff, coe_sliceDiscHomeomorphFst, coe_sliceDiscHomeomorphFst]
  exact (orbitRel_rootsOfUnity_apply (NeZero.ne a)).symm

variable (a b ε) in
/-- *The cone chart over $`z_1 \ne 0`* of the orbit space of the weighted ellipsoid
$`E : a |z_1|^2 + b |z_2|^2 = 2 \varepsilon`, for coprime weights: the open set of orbits with
$`z_1 \ne 0` is homeomorphic to the disc of radius $`\sqrt{2 \varepsilon / b}^a`, by
$`[z_1, z_2] \mapsto z_2^a \left(\overline{z_1} / |z_1|\right)^b`
({forward}`TauCeti.Toric.coe_weightedConeChartFst_mk`). The slice chart over $`z_1 \ne 0` followed
by it is the power map $`w \mapsto w^a`
({forward}`TauCeti.Toric.coe_weightedConeChartFst_weightedSliceChartFst`), the quotient map of the
standard cone of angle $`2\pi / a`. -/
def weightedConeChartFst [NeZero a] [NeZero b] (hab : a.Coprime b) :
    (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0} :
      Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε))) ≃ₜ
      Metric.ball (0 : ℂ) (√(2 * ε / b) ^ a) :=
  (isQuotientMap_sliceChartFstCod (a := a) (b := b) (ε := ε)).homeomorph.symm.trans
    ((Homeomorph.Quotient.congr sliceDiscHomeomorphFst fun _ _ ↦ by
      rw [Setoid.ker_def]
      exact sliceChartFstCod_eq_iff_orbitRel hab).trans
      (rootsOfUnityBallQuotientHomeomorph (Real.sqrt_nonneg _)))

/-- *The slice chart followed by the cone chart is the power map.* The cone chart over $`z_1 \ne 0`
sends the orbit of the slice point over {lean}`w` to $`w^a`. -/
@[simp]
theorem coe_weightedConeChartFst_weightedSliceChartFst [NeZero a] [NeZero b] (hab : a.Coprime b)
    (w : weightedSliceDisc b ε)
    (hw : weightedSliceChartFst a b ε w ∈
      Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0}) :
    (weightedConeChartFst a b ε hab ⟨weightedSliceChartFst a b ε w, hw⟩ : ℂ) = (w : ℂ) ^ a := by
  have h : (isQuotientMap_sliceChartFstCod (a := a) (b := b) (ε := ε)).homeomorph.symm
      (⟨weightedSliceChartFst a b ε w, hw⟩ :
        (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0} :
          Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)))) =
      Quotient.mk _ w :=
    (isQuotientMap_sliceChartFstCod (a := a) (b := b) (ε := ε)).homeomorph.symm_apply_eq.2
      (Subtype.ext (by rw [IsQuotientMap.homeomorph_apply, Setoid.kerLift_mk,
        coe_sliceChartFstCod]))
  rw [weightedConeChartFst, Homeomorph.trans_apply, Homeomorph.trans_apply, h,
    Homeomorph.Quotient.congr_mk, coe_rootsOfUnityBallQuotientHomeomorph_mk,
    coe_sliceDiscHomeomorphFst]

/-- *The cone chart over $`z_1 \ne 0` in coordinates.* For a point {lean}`z` of the ellipsoid with
$`z_1 \ne 0`, the cone chart sends its orbit to $`z_2^a \left(\overline{z_1} / |z_1|\right)^b`. -/
theorem coe_weightedConeChartFst_mk [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz : (z : ℂ × ℂ).1 ≠ 0) :
    (weightedConeChartFst a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz⟩ : ℂ) =
      (z : ℂ × ℂ).2 ^ a * (conj (z : ℂ × ℂ).1 / ‖(z : ℂ × ℂ).1‖) ^ b := by
  have ha := NeZero.pos a
  obtain ⟨u, hu⟩ := exists_weightedRotation_eq_weightedSliceFst (ε := ε) ha z.property
  have hw : b * ‖(u : ℂ) ^ b * (z : ℂ × ℂ).2‖ ^ 2 < 2 * ε := by
    simpa [norm_pow] using (fst_ne_zero_iff_of_mem_weightedEllipsoid ha z.property).1 hz
  have hq : Quotient.mk _ z = weightedSliceChartFst a b ε ⟨_, mem_weightedSliceDisc.2 hw⟩ := by
    rw [weightedSliceChartFst_apply, Quotient.eq, MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff]
    refine ⟨u⁻¹, Subtype.ext ?_⟩
    simp only [coe_smul_weightedEllipsoid]
    rw [← hu, ← weightedRotation_mul, inv_mul_cancel, weightedRotation_one]
  have h := coe_weightedConeChartFst_weightedSliceChartFst hab ⟨_, mem_weightedSliceDisc.2 hw⟩
    (hq ▸ mem_image_of_mem _ hz)
  simp only [← hq] at h
  rw [h, ← coneCoord_weightedRotation u, hu, coneCoord_weightedSliceFst ha hw]

/-- *The inverse of the cone chart over $`z_1 \ne 0`* sends {lean}`t` to the orbit of the slice
point over any {lean}`a`-th root {lean}`w` of {lean}`t`. -/
theorem weightedConeChartFst_symm_apply [NeZero a] [NeZero b] (hab : a.Coprime b)
    {t : Metric.ball (0 : ℂ) (√(2 * ε / b) ^ a)} {w : weightedSliceDisc b ε}
    (hw : (w : ℂ) ^ a = t) :
    ((weightedConeChartFst a b ε hab).symm t :
        MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) =
      weightedSliceChartFst a b ε w := by
  have hw' : weightedSliceChartFst a b ε w ∈
      Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0} :=
    range_weightedSliceChartFst (a := a) (b := b) (ε := ε) ▸ mem_range_self w
  have h : (weightedConeChartFst a b ε hab).symm t = ⟨weightedSliceChartFst a b ε w, hw'⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (by rw [coe_weightedConeChartFst_weightedSliceChartFst, hw])
  rw [h]

/-! ### The cone chart over $`z_2 \ne 0` -/

/-- The exchange of coordinates carries the orbits with $`z_1 \ne 0` for the weights $`(b, a)` onto
the orbits with $`z_2 \ne 0` for the weights $`(a, b)`. -/
private theorem swapOrbitHomeomorph_mem_image_snd_ne_zero_iff [NeZero b]
    (q : MulAction.orbitRel.Quotient Circle (weightedEllipsoid b a ε)) :
    swapOrbitHomeomorph a b ε q ∈
        Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0} ↔
      q ∈ Quotient.mk _ '' {z : weightedEllipsoid b a ε | (z : ℂ × ℂ).1 ≠ 0} := by
  rw [← range_weightedSliceChartSnd, ← range_weightedSliceChartFst,
    show weightedSliceChartSnd a b ε = swapOrbitHomeomorph a b ε ∘ weightedSliceChartFst b a ε from
      funext weightedSliceChartSnd_eq_swapOrbitHomeomorph,
    range_comp, (swapOrbitHomeomorph a b ε).injective.mem_set_image]

variable (a b ε) in
/-- *The cone chart over $`z_2 \ne 0`* of the orbit space of the weighted ellipsoid
$`E : a |z_1|^2 + b |z_2|^2 = 2 \varepsilon`, for coprime weights: the open set of orbits with
$`z_2 \ne 0` is homeomorphic to the disc of radius $`\sqrt{2 \varepsilon / a}^b`, by
$`[z_1, z_2] \mapsto z_1^b \left(\overline{z_2} / |z_2|\right)^a`
({forward}`TauCeti.Toric.coe_weightedConeChartSnd_mk`). It is the cone chart over $`z_1 \ne 0` for
the exchanged weights, read through the exchange of coordinates. -/
def weightedConeChartSnd [NeZero a] [NeZero b] (hab : a.Coprime b) :
    (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0} :
      Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε))) ≃ₜ
      Metric.ball (0 : ℂ) (√(2 * ε / a) ^ b) :=
  ((swapOrbitHomeomorph a b ε).symm.subtype fun q ↦ by
      rw [← swapOrbitHomeomorph_mem_image_snd_ne_zero_iff, Homeomorph.apply_symm_apply]).trans
    (weightedConeChartFst b a ε hab.symm)

/-- The cone chart over $`z_2 \ne 0` is the cone chart over $`z_1 \ne 0` for the exchanged weights,
applied after the exchange of coordinates. -/
private theorem weightedConeChartSnd_apply [NeZero a] [NeZero b] (hab : a.Coprime b)
    (q : (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0} :
      Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)))) :
    weightedConeChartSnd a b ε hab q =
      weightedConeChartFst b a ε hab.symm ⟨(swapOrbitHomeomorph a b ε).symm q, by
        rw [← swapOrbitHomeomorph_mem_image_snd_ne_zero_iff, Homeomorph.apply_symm_apply]
        exact q.property⟩ :=
  (rfl)

/-- *The cone chart over $`z_2 \ne 0` in coordinates.* For a point {lean}`z` of the ellipsoid with
$`z_2 \ne 0`, the cone chart sends its orbit to $`z_1^b \left(\overline{z_2} / |z_2|\right)^a`. -/
theorem coe_weightedConeChartSnd_mk [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz : (z : ℂ × ℂ).2 ≠ 0) :
    (weightedConeChartSnd a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz⟩ : ℂ) =
      (z : ℂ × ℂ).1 ^ b * (conj (z : ℂ × ℂ).2 / ‖(z : ℂ × ℂ).2‖) ^ a := by
  let z' : weightedEllipsoid b a ε := ⟨(z : ℂ × ℂ).swap, swap_mem_weightedEllipsoid.2 z.property⟩
  have hz' : (z' : ℂ × ℂ).1 ≠ 0 := by rwa [Prod.fst_swap]
  have h : (swapOrbitHomeomorph a b ε).symm (Quotient.mk _ z) = Quotient.mk _ z' := by
    rw [Homeomorph.symm_apply_eq, swapOrbitHomeomorph_mk]
    exact congrArg _ (Subtype.ext (Prod.swap_swap _).symm)
  rw [weightedConeChartSnd_apply]
  simp only [h]
  rw [coe_weightedConeChartFst_mk hab.symm hz', Prod.fst_swap, Prod.snd_swap]

/-- *The slice chart followed by the cone chart is the power map.* The cone chart over $`z_2 \ne 0`
sends the orbit of the slice point over {lean}`u` to $`u^b`. -/
@[simp]
theorem coe_weightedConeChartSnd_weightedSliceChartSnd [NeZero a] [NeZero b] (hab : a.Coprime b)
    (u : weightedSliceDisc a ε)
    (hu : weightedSliceChartSnd a b ε u ∈
      Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0}) :
    (weightedConeChartSnd a b ε hab ⟨weightedSliceChartSnd a b ε u, hu⟩ : ℂ) = (u : ℂ) ^ b := by
  have hne : (weightedSliceSnd a b ε u).2 ≠ 0 := by
    rw [weightedSliceSnd_eq_swap, Prod.snd_swap]
    exact weightedSliceFst_fst_ne_zero (NeZero.pos b) (mem_weightedSliceDisc.1 u.property)
  have h := coe_weightedConeChartSnd_mk (ε := ε) hab
    (z := ⟨weightedSliceSnd a b ε u, weightedSliceSnd_mem_weightedEllipsoid (NeZero.pos b)
      (mem_weightedSliceDisc.1 u.property).le⟩) hne
  simp only [← weightedSliceChartSnd_apply] at h
  rw [h]
  have := coneCoord_weightedSliceFst (a := b) (b := a) (NeZero.pos b)
    (mem_weightedSliceDisc.1 u.property)
  simpa only [weightedSliceSnd_eq_swap, Prod.fst_swap, Prod.snd_swap] using this

/-- *The inverse of the cone chart over $`z_2 \ne 0`* sends {lean}`t` to the orbit of the slice
point over any {lean}`b`-th root {lean}`u` of {lean}`t`. -/
theorem weightedConeChartSnd_symm_apply [NeZero a] [NeZero b] (hab : a.Coprime b)
    {t : Metric.ball (0 : ℂ) (√(2 * ε / a) ^ b)} {u : weightedSliceDisc a ε}
    (hu : (u : ℂ) ^ b = t) :
    ((weightedConeChartSnd a b ε hab).symm t :
        MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) =
      weightedSliceChartSnd a b ε u := by
  have hu' : weightedSliceChartSnd a b ε u ∈
      Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0} :=
    range_weightedSliceChartSnd (a := a) (b := b) (ε := ε) ▸ mem_range_self u
  have h : (weightedConeChartSnd a b ε hab).symm t = ⟨weightedSliceChartSnd a b ε u, hu'⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (by rw [coe_weightedConeChartSnd_weightedSliceChartSnd, hu])
  rw [h]

/-! ### The overlap of the cone charts -/

/-- For $`z_1 \ne 0`, the norm of $`z_2^a \left(\overline{z_1} / |z_1|\right)^b` is $`|z_2|^a`. -/
private theorem norm_coneCoord {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) :
    ‖z₂ ^ a * (conj z₁ / ‖z₁‖) ^ b‖ = ‖z₂‖ ^ a := by
  rw [norm_mul, norm_pow, norm_pow, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hz₁), one_pow, mul_one]

/-- On the cone chart over $`z_1 \ne 0`, the norm of the coordinate of the orbit of {lean}`z` is
$`|z_2|^a`. -/
theorem norm_weightedConeChartFst [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz : (z : ℂ × ℂ).1 ≠ 0) :
    ‖(weightedConeChartFst a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz⟩ : ℂ)‖ =
      ‖(z : ℂ × ℂ).2‖ ^ a := by
  rw [coe_weightedConeChartFst_mk hab hz, norm_coneCoord hz]

/-- On the cone chart over $`z_2 \ne 0`, the norm of the coordinate of the orbit of {lean}`z` is
$`|z_1|^b`. -/
theorem norm_weightedConeChartSnd [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz : (z : ℂ × ℂ).2 ≠ 0) :
    ‖(weightedConeChartSnd a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz⟩ : ℂ)‖ =
      ‖(z : ℂ × ℂ).1‖ ^ b := by
  rw [coe_weightedConeChartSnd_mk hab hz, norm_coneCoord hz]

/-- *The two cone coordinates have conjugate phases.* On the overlap of the cone charts, where both
coordinates of {lean}`z` are nonzero, the product of the two cone coordinates of the orbit of
{lean}`z` is the positive real number $`|z_2|^a |z_1|^b`, the product of their norms. -/
theorem weightedConeChartFst_mul_weightedConeChartSnd [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz₁ : (z : ℂ × ℂ).1 ≠ 0) (hz₂ : (z : ℂ × ℂ).2 ≠ 0) :
    (weightedConeChartFst a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz₁⟩ : ℂ) *
        (weightedConeChartSnd a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz₂⟩ : ℂ) =
      ((‖(z : ℂ × ℂ).2‖ ^ a * ‖(z : ℂ × ℂ).1‖ ^ b : ℝ) : ℂ) := by
  rw [coe_weightedConeChartFst_mk hab hz₁, coe_weightedConeChartSnd_mk hab hz₂]
  have hn₁ : (‖(z : ℂ × ℂ).1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz₁)
  have hn₂ : (‖(z : ℂ × ℂ).2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz₂)
  calc (z : ℂ × ℂ).2 ^ a * (conj (z : ℂ × ℂ).1 / ‖(z : ℂ × ℂ).1‖) ^ b *
        ((z : ℂ × ℂ).1 ^ b * (conj (z : ℂ × ℂ).2 / ‖(z : ℂ × ℂ).2‖) ^ a)
      = ((z : ℂ × ℂ).2 * conj (z : ℂ × ℂ).2 / ‖(z : ℂ × ℂ).2‖) ^ a *
          ((z : ℂ × ℂ).1 * conj (z : ℂ × ℂ).1 / ‖(z : ℂ × ℂ).1‖) ^ b := by ring
    _ = _ := by
      rw [Complex.mul_conj', Complex.mul_conj', sq, sq, mul_div_assoc, mul_div_assoc,
        div_self hn₁, div_self hn₂, mul_one, mul_one]
      push_cast
      ring

end TauCeti.Toric
