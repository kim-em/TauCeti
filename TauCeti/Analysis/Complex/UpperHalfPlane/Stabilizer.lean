/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
public import TauCeti.RingTheory.RootsOfUnity.PowFiber
import TauCeti.Algebra.Group.Subgroup.ZPowers
import Mathlib.RingTheory.IntegralDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# Point stabilizers of subgroups of $`\operatorname{PSL}(2, \mathbb{R})`

The transformations fixing a point $`z` of the upper half-plane are recorded by their derivative
there. By the chain rule that derivative is multiplicative on the stabilizer, so it is a character a
monoid homomorphism from $`\operatorname{stabilizer}(\Gamma, z)` to $`\mathbb{C}` for any subgroup
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`, and it is injective: a Möbius transformation fixing
$`z` with derivative $`1` there is the identity. Hence a point stabilizer is commutative, and cyclic
as soon as it is finite — a finite subgroup of the multiplicative monoid of a field is cyclic.

The injectivity of the character turns the order of a generator into the order of its
derivative, so the derivative of a generator of a finite point stabilizer is a primitive root of
unity whose order is the order of the stabilizer. Consequently the character identifies a finite
point stabilizer of order $`m` with the group of $`m`-th roots of unity, and in the disc coordinate
centred at the fixed point the stabilizer acts by exactly those rotations. Finally, every
nontrivial element of a point stabilizer is an elliptic matrix.

The specialization to discrete subgroups, whose point stabilizers are finite, is
{module -checked}`TauCeti.Analysis.Complex.Fuchsian.Stabilizer`.

## Main declarations

* {forward}`Subgroup.stabilizerDeriv`: the derivative character of a point stabilizer, and
  {forward}`Subgroup.stabilizerDeriv_injective`.
* {forward}`Subgroup.isCyclic_stabilizer`: a finite point stabilizer is cyclic.
* {forward}`Subgroup.exists_isPrimitiveRoot_stabilizerDeriv`: a generator of a finite point
  stabilizer has a primitive root of unity of the stabilizer's order as its derivative.
* {forward}`Subgroup.stabilizerRotation` and {forward}`Subgroup.stabilizerRotationEquiv`: the
  derivative character of a point stabilizer, and, for a finite stabilizer of order $`m`, the
  isomorphism it gives onto the $`m`-th roots of unity.
* {forward}`Subgroup.positiveStabilizerGenerator`: the generator of a finite stabilizer whose
  derivative is $`\exp(2\pi i/m)`, together with its order, generation, and disc-coordinate
  formulas.
* {forward}`Subgroup.coe_stabilizerRotation_eq_denom_zpow` and
  {forward}`Subgroup.smul_eq_self_of_coe_eq`: a lift $`g \in \operatorname{SL}(2, \mathbb{R})` of an
  element of the stabilizer fixes $`z`, and its rotation is $`\operatorname{denom}(g, z)^{-2}`.
* {forward}`Subgroup.denom_zpow_eq_one_of_dvd`: for a lift $`g` of an element of the stabilizer of
  $`z`, of order $`m`, $`\operatorname{denom}(g, z)^n = 1` whenever $`2 \cdot m \mid n`.
* {forward}`Subgroup.odd_card_stabilizer_of_le_map_of_neg_one_notMem`: a finite point stabilizer
  that lifts to a subgroup of $`\operatorname{SL}(2, \mathbb{R})` not containing $`-1` has odd
  order.
* {forward}`Subgroup.discCoordinate_stabilizer_smul` and
  {forward}`Subgroup.discCoordinate_smul_eq_rotation_smul`: in the disc coordinate centred at the
  fixed point, an element of the stabilizer acts by multiplication by its derivative, that is, by
  its rotation.
* {forward}`Subgroup.exists_discCoordinate_generator_transition`: replacing a stabilizer generator
  raises its rotation factor to a power coprime to the stabilizer order.
* {forward}`Subgroup.mem_orbit_stabilizer_iff_discCoordinate_pow_eq_pow`: two points lie in the same
  orbit of a finite stabilizer of order $`m` exactly when their disc coordinates have the same
  $`m`-th power.
* {forward}`Matrix.SpecialLinearGroup.isElliptic_of_smul_eq_self_of_ne_one`: a matrix fixing a point
  of $`\mathbb{H}` and nontrivial in $`\operatorname{PSL}(2, \mathbb{R})` is elliptic, which by
  {name (scope := "TauCeti.LinearAlgebra.Matrix.Trace.FinTwo")}`Matrix.isElliptic_iff_abs_trace_lt_two`
  means that its trace has absolute value less than $`2`.
* {forward}`Matrix.SpecialLinearGroup.smul_eq_self_iff_of_isElliptic`: an elliptic matrix fixing
  $`w \in \mathbb{H}` fixes no other point of $`\mathbb{H}`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self`: a
  nontrivial element of $`\operatorname{PSL}(2, \mathbb{R})` fixes at most one point of
  $`\mathbb{H}`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I`: the stabilizer
  of $`I` in $`\operatorname{PSL}(2, \mathbb{R})` consists of the classes of the rotations
  {forward_lean}`Matrix.SpecialLinearGroup.rotation θ`.

## References

* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91,
  Springer, 1983, Chapters 7–8.
* Hershel Farkas and Irwin Kra, _Riemann Surfaces_, Chapter I §§4–5.
* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of
  Chicago Press, 1992, §§2.1–2.4.
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup MulAction UpperHalfPlane

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- An element of $`\operatorname{SL}(2, \mathbb{R})` that fixes $`z : \mathbb{H}` and whose
automorphy factor at {lean}`z` is a real number {lean}`e` is the scalar matrix {lean}`e`. -/
theorem coe_eq_scalar_of_smul_eq_self_of_denom_eq {g : SL(2, ℝ)} {z : ℍ} {e : ℝ}
    (hz : g • z = z)
    (hd : denom (mapGL ℝ g) (z : ℂ) = (e : ℂ)) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) e := by
  have hdet : (0 : ℝ) < (mapGL ℝ g).det.val := by simp
  have hne : (e : ℂ) ≠ 0 := hd ▸ denom_ne_zero (mapGL ℝ g) z
  have hn : num (mapGL ℝ g) (z : ℂ) = (e : ℂ) * (z : ℂ) := by
    have h1 : ((mapGL ℝ g) • z : ℍ) = z := hz
    have h2 := coe_smul_of_det_pos hdet z
    rw [h1, hd, eq_div_iff hne] at h2
    rw [← h2]
    ring
  simp only [num, denom, mapGL_coe_matrix, map_apply_coe, Matrix.map_apply,
    RingHom.id_apply, Algebra.algebraMap_self, Complex.ext_iff, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hd hn
  have him : (z : ℂ).im ≠ 0 := z.im_ne_zero
  have h10 : g 1 0 = 0 := (mul_eq_zero.mp hd.2).resolve_right him
  have h00 : g 0 0 = e := mul_right_cancel₀ him hn.2
  have h11 : g 1 1 = e := by
    have h := hd.1
    rw [h10] at h
    linarith
  have h01 : g 0 1 = 0 := by
    have h := hn.1
    rw [h00] at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, h00, h01, h10, h11]

/-- An element of $`\operatorname{SL}(2, \mathbb{R})` fixing $`z : \mathbb{H}` whose automorphy
factor at {lean}`z` squares to one is central, that is, $`\pm1`. -/
theorem mem_center_of_smul_eq_self_of_denom_sq_eq_one {g : SL(2, ℝ)} {z : ℍ}
    (hz : g • z = z)
    (hd : denom (mapGL ℝ g) (z : ℂ) ^ 2 = 1) : g ∈ Subgroup.center SL(2, ℝ) := by
  rw [mem_center_iff_eq_one_or_eq_neg_one]
  have hd' : denom (mapGL ℝ g) (z : ℂ) * denom (mapGL ℝ g) (z : ℂ) = 1 := by rw [← sq]; exact hd
  rcases mul_self_eq_one_iff.mp hd' with h | h
  · exact Or.inl (Subtype.ext (by
      rw [coe_eq_scalar_of_smul_eq_self_of_denom_eq hz (e := 1) (by simpa using h)]; simp))
  · refine Or.inr (Subtype.ext ?_)
    rw [coe_eq_scalar_of_smul_eq_self_of_denom_eq hz (e := -1) (by simpa using h)]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- *The derivative of the action detects the identity*: a Möbius transformation of $`\mathbb{H}`
fixing {lean}`z` whose derivative at {lean}`z` is $`1` is the identity of
$`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem eq_one_of_smul_eq_self_of_smulDeriv_eq_one {q : PSL(2, ℝ)} {z : ℍ}
    (hz : q • z = z)
    (h : smulDeriv q z = 1) : q = 1 := by
  induction q using QuotientGroup.induction_on with | _ g =>
  rw [smulDeriv_coe, inv_eq_one] at h
  refine (QuotientGroup.eq_one_iff g).mpr
    (Matrix.SpecialLinearGroup.mem_center_of_smul_eq_self_of_denom_sq_eq_one ?_ h)
  rwa [pslMk_smul] at hz

/-- *A nontrivial Möbius transformation fixes at most one point of $`\mathbb{H}`*: an element of
$`\operatorname{PSL}(2, \mathbb{R})` fixing two distinct points of the upper half-plane is the
identity. -/
theorem eq_one_of_smul_eq_self_of_smul_eq_self {q : PSL(2, ℝ)} {z w : ℍ} (hz : q • z = z)
    (hw : q • w = w) (hwz : w ≠ z) : q = 1 := by
  refine eq_one_of_smul_eq_self_of_smulDeriv_eq_one hz ?_
  have h := UpperHalfPlane.discCoordinate_psl_smul_of_smul_eq_self hz w
  rw [hw] at h
  exact (mul_eq_right₀ (UpperHalfPlane.discCoordinate_eq_zero_iff.not.mpr hwz)).mp h.symm

/-- *The stabilizer of $`I` is the rotation group*: every element of
$`\operatorname{PSL}(2, \mathbb{R})` fixing $`I` is the class of a rotation
{forward_lean}`Matrix.SpecialLinearGroup.rotation θ`. Source: Katok, _Fuchsian groups, geodesic
flows…_ (Clay Math. Proc. 10), §1 p. 6: $`K = \operatorname{SO}(2)` is the stabiliser of $`i` in
$`\operatorname{SL}(2, \mathbb{R})`. -/
theorem exists_rotation_eq_of_smul_I_eq_I {q : PSL(2, ℝ)}
    (hq : q • UpperHalfPlane.I = UpperHalfPlane.I) :
    ∃ θ : ℝ, q = ↑(Matrix.SpecialLinearGroup.rotation θ) := by
  induction q using QuotientGroup.induction_on with | _ g =>
  rw [pslMk_smul] at hq
  obtain ⟨h₀, h₁⟩ := (Matrix.SpecialLinearGroup.smul_I_eq_I_iff g).1 hq
  -- the representative is `!![a, -c; c, a]` with `a ^ 2 + c ^ 2 = 1`
  have hdet : g 0 0 ^ 2 + g 1 0 ^ 2 = 1 := by
    rw [h₁, neg_sq]
    exact Matrix.SpecialLinearGroup.sq_add_sq_eq_one_of_smul_I_eq_I hq
  set w : ℂ := g 0 0 - g 1 0 * Complex.I with hw
  have hnorm : ‖w‖ = 1 := by
    rw [hw, Complex.norm_eq_sqrt_sq_add_sq]
    simp [hdet]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨w.arg, ?_⟩
  congr 1
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ ?_
  have hcos : Real.cos w.arg = g 0 0 := by
    rw [Complex.cos_arg hw0, hnorm, div_one, hw]
    simp
  have hsin : Real.sin w.arg = -g 1 0 := by
    rw [Complex.sin_arg, hnorm, div_one, hw]
    simp
  fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h₀, h₁]

end Matrix.ProjectiveSpecialLinearGroup

namespace Subgroup

/-- The derivative character of the stabilizer of $`z : \mathbb{H}` in a subgroup
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`: it sends an element fixing {lean}`z` to its
derivative {name}`Matrix.ProjectiveSpecialLinearGroup.smulDeriv` at {lean}`z`. -/
def stabilizerDeriv (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) : stabilizer Γ z →* ℂ where
  toFun q := Matrix.ProjectiveSpecialLinearGroup.smulDeriv ((q : Γ) : PSL(2, ℝ)) z
  map_one' := by simp
  map_mul' q₁ q₂ := by
    have h₂ : (((q₂ : Γ) : PSL(2, ℝ)) • z) = z := q₂.property
    simp only [Subgroup.coe_mul, Matrix.ProjectiveSpecialLinearGroup.smulDeriv_mul, h₂]

/-- The derivative character evaluated on an element of the stabilizer. -/
@[simp]
theorem stabilizerDeriv_apply (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) (q : stabilizer Γ z) :
    stabilizerDeriv Γ z q =
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv ((q : Γ) : PSL(2, ℝ)) z := (rfl)

/-- *The derivative character of a point stabilizer is injective*: a transformation fixing {lean}`z`
is determined by its derivative at {lean}`z`. -/
theorem stabilizerDeriv_injective (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) :
    Function.Injective (stabilizerDeriv Γ z) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  exact Subtype.ext (Subtype.ext
    (Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smulDeriv_eq_one q.property hq))

/-- A point stabilizer in a subgroup of $`\operatorname{PSL}(2, \mathbb{R})` is commutative. -/
instance instIsMulCommutativeStabilizer (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) :
    IsMulCommutative (stabilizer Γ z) where
  is_comm := ⟨fun q₁ q₂ ↦ stabilizerDeriv_injective Γ z (by rw [map_mul, map_mul, mul_comm])⟩

/-- *A finite point stabilizer is cyclic.* For a discrete subgroup of
$`\operatorname{PSL}(2, \mathbb{R})`, where the finiteness hypothesis is automatic, see
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Stabilizer")}`Subgroup.instIsCyclicStabilizer`.
-/
theorem isCyclic_stabilizer (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) [Finite (stabilizer Γ z)] :
    IsCyclic (stabilizer Γ z) :=
  isCyclic_of_injective_ringHom _ (stabilizerDeriv_injective Γ z)

/-- *The disc coordinate linearizes a point stabilizer*: an element of the stabilizer of {lean}`z`
acts, in the disc coordinate centred at {lean}`z`, by multiplication by its derivative at {lean}`z`.
-/
theorem discCoordinate_stabilizer_smul (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) (q : stabilizer Γ z)
    (τ : ℍ) :
    discCoordinate z (q • τ) = stabilizerDeriv Γ z q * discCoordinate z τ := by
  have hq : ((q : Γ) : PSL(2, ℝ)) • z = z := by
    have h := q.property
    rwa [MulAction.mem_stabilizer_iff, Subgroup.smul_def] at h
  rw [Subgroup.smul_def, Subgroup.smul_def, stabilizerDeriv_apply]
  exact discCoordinate_psl_smul_of_smul_eq_self hq τ

/-- The order of an element of a point stabilizer is the order of its derivative at that
point. -/
theorem orderOf_stabilizerDeriv (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) (q : stabilizer Γ z) :
    orderOf (stabilizerDeriv Γ z q) = orderOf q :=
  orderOf_injective _ (stabilizerDeriv_injective Γ z) q

/-- Replacing a primitive stabilizer generator by another raises its rotation factor to a
power coprime to the stabilizer order. This also gives the exact change in the action on every
disc coordinate. -/
theorem exists_discCoordinate_generator_transition
    (Γ : Subgroup PSL(2, ℝ)) (z : ℍ)
    (q r : stabilizer Γ z) (hq : zpowers q = ⊤) (hr : zpowers r = ⊤) :
    ∃ k : ℤ, k.gcd (Nat.card (stabilizer Γ z)) = 1 ∧ r = q ^ k ∧
      stabilizerDeriv Γ z r = (stabilizerDeriv Γ z q) ^ k ∧
      ∀ τ : ℍ, discCoordinate z (r • τ) =
        (stabilizerDeriv Γ z q) ^ k * discCoordinate z τ := by
  obtain ⟨k, hk, rfl⟩ := exists_coprime_zpow_of_generators q r hq hr
  refine ⟨k, hk, rfl, map_zpow _ _ _, ?_⟩
  intro τ
  rw [discCoordinate_stabilizer_smul, map_zpow]

/-- *A finite point stabilizer is generated by a transformation whose derivative at the point
is a primitive root of unity* of order the stabilizer's order — the elliptic order of the
point. -/
theorem exists_isPrimitiveRoot_stabilizerDeriv (Γ : Subgroup PSL(2, ℝ)) (z : ℍ)
    [Finite (stabilizer Γ z)] :
    ∃ q : stabilizer Γ z, Subgroup.zpowers q = ⊤ ∧
      IsPrimitiveRoot (stabilizerDeriv Γ z q) (Nat.card (stabilizer Γ z)) := by
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_stabilizer Γ z)
  refine ⟨q, hq, ?_⟩
  have hcard : orderOf q = Nat.card (stabilizer Γ z) := by
    rw [← Nat.card_zpowers, hq, Subgroup.card_top]
  rw [← hcard, ← orderOf_stabilizerDeriv]
  exact IsPrimitiveRoot.orderOf _

/-- The rotation character of a point stabilizer: its derivative character at the fixed point, which
lands in the group of $`m`-th roots of unity for $`m` = {lean}`Nat.card (stabilizer Γ z)`. For a
finite stabilizer — the case of interest, and the only one in which $`m` is the order of the
stabilizer — that is Lagrange's theorem, and the character is moreover an isomorphism, by
{forward}`Subgroup.stabilizerRotationEquiv`. For an infinite stabilizer $`m = 0`, so the codomain is
the whole unit group and the roots-of-unity condition is vacuous. -/
def stabilizerRotation (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) :
    stabilizer Γ z →* rootsOfUnity (Nat.card (stabilizer Γ z)) ℂ :=
  (stabilizerDeriv Γ z).toHomUnits.codRestrict _ fun q ↦ by
    rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]

@[simp]
theorem coe_stabilizerRotation (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) (q : stabilizer Γ z) :
    ((stabilizerRotation Γ z q : ℂˣ) : ℂ) = stabilizerDeriv Γ z q :=
  (rfl)

/-- On a lift $`g \in \operatorname{SL}(2, \mathbb{R})` of an element of the stabilizer, the
rotation character is $`\operatorname{denom}(g, z)^{-2}`, the derivative of
$`\tau \mapsto g \cdot \tau` at its fixed point {lean}`z`. -/
theorem coe_stabilizerRotation_eq_denom_zpow {Γ : Subgroup PSL(2, ℝ)} {z : ℍ}
    (q : stabilizer Γ z) {g : SL(2, ℝ)} (hg : (g : PSL(2, ℝ)) = ((q : Γ) : PSL(2, ℝ))) :
    ((stabilizerRotation Γ z q : ℂˣ) : ℂ) = denom (mapGL ℝ g) z ^ (-2 : ℤ) := by
  rw [coe_stabilizerRotation, stabilizerDeriv_apply, ← hg, smulDeriv_coe, _root_.zpow_neg, zpow_two,
    sq]

/-- A lift to $`\operatorname{SL}(2, \mathbb{R})` of an element of the stabilizer of {lean}`z` fixes
{lean}`z`. -/
theorem smul_eq_self_of_coe_eq {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} (q : stabilizer Γ z)
    {g : SL(2, ℝ)} (hg : (g : PSL(2, ℝ)) = ((q : Γ) : PSL(2, ℝ))) : g • z = z := by
  have h : ((q : Γ) : PSL(2, ℝ)) • z = z := q.property
  rwa [← hg, pslMk_smul] at h

/-- *The automorphy factor at a fixed point is a root of unity.* If the image of
$`g \in \operatorname{SL}(2, \mathbb{R})` lies in the stabilizer of {lean}`z`, of order $`m`, then
{forward_lean}`denom g z ^ (2 * m) = 1`, since the image rotates the disc coordinate by
$`\operatorname{denom}(g, z)^{-2}`, an $`m`-th root of unity. Hence {lean}`denom g z ^ n = 1`
whenever $`2 \cdot m \mid n`. With $`n = 2 \cdot r + k` this is the condition on the exponent $`r`
of the local automorphy frame
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Elliptic.Automorphy.Basic")}`Subgroup.LinearizingCoordinate.automorphyFrame`;
for even $`k` such an $`r < m` exists, $`r \equiv -k / 2` modulo $`m`. -/
theorem denom_zpow_eq_one_of_dvd {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} {g : SL(2, ℝ)}
    (hg : (g : PSL(2, ℝ)) ∈ Γ) (hgz : g • z = z) {n : ℤ}
    (hdvd : (2 * Nat.card (stabilizer Γ z) : ℤ) ∣ n) :
    denom (mapGL ℝ g) z ^ n = 1 := by
  let q : stabilizer Γ z := ⟨⟨g, hg⟩, by rw [mem_stabilizer_iff, Subgroup.mk_smul, pslMk_smul, hgz]⟩
  have hroot : ((stabilizerRotation Γ z q : ℂˣ) : ℂ) ^ Nat.card (stabilizer Γ z) = 1 := by
    rw [← Units.val_pow_eq_pow_val,
      (mem_rootsOfUnity _ _).mp (stabilizerRotation Γ z q).property, Units.val_one]
  rw [coe_stabilizerRotation_eq_denom_zpow q rfl, ← zpow_natCast, ← _root_.zpow_mul] at hroot
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, show (2 * Nat.card (stabilizer Γ z) : ℤ) * t = (-2 * Nat.card (stabilizer Γ z)) * -t by
    ring, _root_.zpow_mul, hroot, _root_.one_zpow]

theorem stabilizerRotation_injective (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) :
    Function.Injective (stabilizerRotation Γ z) := fun q₁ q₂ h ↦
  stabilizerDeriv_injective Γ z <| by
    rw [← coe_stabilizerRotation, ← coe_stabilizerRotation, h]

theorem stabilizerRotation_bijective (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) [Finite (stabilizer Γ z)] :
    Function.Bijective (stabilizerRotation Γ z) := by
  have : NeZero (Nat.card (stabilizer Γ z)) := ⟨Nat.card_pos.ne'⟩
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨stabilizerRotation_injective Γ z, (Complex.card_rootsOfUnity _).symm⟩

/-- *A finite point stabilizer of order $`m` is the group of $`m`-th roots of unity*, identified
by the derivative character at the fixed point. Together with
{name}`Subgroup.discCoordinate_stabilizer_smul` this conjugates the stabilizer action on the upper
half-plane to the rotation action of the $`m`-th roots of unity on the unit disc. -/
noncomputable def stabilizerRotationEquiv (Γ : Subgroup PSL(2, ℝ)) (z : ℍ)
    [Finite (stabilizer Γ z)] :
    stabilizer Γ z ≃* rootsOfUnity (Nat.card (stabilizer Γ z)) ℂ :=
  MulEquiv.ofBijective _ (stabilizerRotation_bijective Γ z)

@[simp]
theorem coe_stabilizerRotationEquiv (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) [Finite (stabilizer Γ z)] :
    ⇑(stabilizerRotationEquiv Γ z) = stabilizerRotation Γ z :=
  (rfl)

/-- *A finite point stabilizer lifting without $`-1` has odd order.* If
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` lies in the image of
$`\Gamma' \le \operatorname{SL}(2, \mathbb{R})` and $`-1 \notin \Gamma'`, then the stabilizer of
{lean}`z` in {lean}`Γ` has odd order: an element of order $`2` rotates the disc coordinate by $`-1`,
so a lift $`g \in \Gamma'` has {forward_lean}`denom g z ^ 2 = -1`, which forces $`g^2 = -1`. -/
theorem odd_card_stabilizer_of_le_map_of_neg_one_notMem {Γ : Subgroup PSL(2, ℝ)} {z : ℍ}
    {Γ' : Subgroup SL(2, ℝ)} (hΓ : Γ ≤ Γ'.map (QuotientGroup.mk' (center SL(2, ℝ))))
    [Finite (stabilizer Γ z)] (hneg : (-1 : SL(2, ℝ)) ∉ Γ') :
    Odd (Nat.card (stabilizer Γ z)) := by
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  obtain ⟨q, hq⟩ := (stabilizerRotation_bijective Γ z).2
    ⟨-1, (mem_rootsOfUnity _ _).mpr hev.neg_one_pow⟩
  obtain ⟨g, hg, hgq⟩ := mem_map.mp (hΓ (q : Γ).property)
  have hgz : g • z = z := smul_eq_self_of_coe_eq q hgq
  have hrot := coe_stabilizerRotation_eq_denom_zpow q hgq
  rw [hq] at hrot
  have hsq : denom (mapGL ℝ (g ^ 2)) z = -1 := by
    rw [denom_mapGL_pow_of_smul_eq_self hgz]
    simp only [Units.val_neg, Units.val_one] at hrot
    rw [_root_.zpow_neg, zpow_two] at hrot
    have h := congrArg (·⁻¹) hrot
    simp only [inv_inv, inv_neg, inv_one] at h
    rw [sq, h]
  have hc := mem_center_of_smul_eq_self_of_denom_sq_eq_one (g := g ^ 2) (z := z)
    (by rw [sq, mul_smul, hgz, hgz]) (by rw [hsq]; norm_num)
  rcases mem_center_iff_eq_one_or_eq_neg_one.mp hc with h | h
  · rw [h] at hsq
    norm_num at hsq
  · exact hneg (h ▸ pow_mem hg 2)

section PositiveGenerator

variable (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) [Finite (stabilizer Γ z)]

/-- The generator of a finite point stabilizer whose rotation in the disc coordinate is
$`\exp(2\pi i/m)`, where $`m` is the order of the stabilizer. -/
def positiveStabilizerGenerator : stabilizer Γ z :=
  (stabilizerRotationEquiv Γ z).symm
    (Complex.isPrimitiveRoot_exp (Nat.card (stabilizer Γ z)) (NeZero.ne _)).toRootsOfUnity

/-- The derivative of the positive generator is the counterclockwise primitive root. -/
@[simp]
theorem smulDeriv_positiveStabilizerGenerator :
    ((positiveStabilizerGenerator Γ z : Γ) : PSL(2, ℝ)).smulDeriv z =
      Complex.exp (2 * Real.pi * Complex.I / Nat.card (stabilizer Γ z)) := by
  rw [← stabilizerDeriv_apply Γ z (positiveStabilizerGenerator Γ z),
    ← coe_stabilizerRotation, ← coe_stabilizerRotationEquiv]
  simp [positiveStabilizerGenerator]

/-- The positive generator has exactly the order of the point stabilizer. -/
@[simp]
theorem orderOf_positiveStabilizerGenerator :
    orderOf (positiveStabilizerGenerator Γ z) = Nat.card (stabilizer Γ z) := by
  rw [← orderOf_injective (stabilizerDeriv Γ z) (stabilizerDeriv_injective Γ z),
    stabilizerDeriv_apply, smulDeriv_positiveStabilizerGenerator]
  exact (Complex.isPrimitiveRoot_exp _ (NeZero.ne _)).eq_orderOf.symm

/-- The powers of the positive generator exhaust the full stabilizer. -/
@[simp]
theorem zpowers_positiveStabilizerGenerator : zpowers (positiveStabilizerGenerator Γ z) = ⊤ := by
  rw [← card_eq_iff_eq_top, Nat.card_zpowers, orderOf_positiveStabilizerGenerator]

/-- Signed powers of the positive generator rotate the disc coordinate through $`2\pi n/m`. -/
theorem discCoordinate_positiveStabilizerGenerator_zpow (n : ℤ) (τ : ℍ) :
    discCoordinate z (positiveStabilizerGenerator Γ z ^ n • τ) =
      discCoordinate z τ * Complex.exp
        (((2 * Real.pi * n / Nat.card (stabilizer Γ z) : ℝ) : ℂ) * Complex.I) := by
  have hangle : (n : ℂ) * (2 * Real.pi * Complex.I / Nat.card (stabilizer Γ z)) =
      ((2 * Real.pi * n / Nat.card (stabilizer Γ z) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [discCoordinate_stabilizer_smul]
  simp only [map_zpow, stabilizerDeriv_apply, smulDeriv_positiveStabilizerGenerator]
  rw [← Complex.exp_intCast_mul, hangle, mul_comm]

end PositiveGenerator

/-- *The disc coordinate conjugates a point stabilizer into the roots of unity*: an element of
the stabilizer of {lean}`z` acts, in the disc coordinate centred at {lean}`z`, by its rotation. -/
@[simp]
theorem discCoordinate_smul_eq_rotation_smul (Γ : Subgroup PSL(2, ℝ)) (z : ℍ)
    (q : stabilizer Γ z) (τ : ℍ) :
    discCoordinate z (q • τ) = stabilizerRotation Γ z q • discCoordinate z τ := by
  rw [rootsOfUnity.smul_eq_mul, coe_stabilizerRotation, discCoordinate_stabilizer_smul]

/-- Two points of $`\mathbb{H}` lie in the same orbit of a finite stabilizer of {lean}`z` of order
$`m` exactly when their disc coordinates centred at {lean}`z` have the same $`m`-th power. -/
@[simp]
theorem mem_orbit_stabilizer_iff_discCoordinate_pow_eq_pow (Γ : Subgroup PSL(2, ℝ)) (z : ℍ)
    [Finite (stabilizer Γ z)] {τ σ : ℍ} :
    τ ∈ orbit (stabilizer Γ z) σ ↔
      discCoordinate z τ ^ Nat.card (stabilizer Γ z) =
        discCoordinate z σ ^ Nat.card (stabilizer Γ z) := by
  have : NeZero (Nat.card (stabilizer Γ z)) := ⟨Nat.card_pos.ne'⟩
  rw [TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul (NeZero.ne _)]
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨stabilizerRotation Γ z q⁻¹, ?_⟩
    simp only [discCoordinate_smul_eq_rotation_smul, map_inv, inv_smul_smul]
  · rintro ⟨ζ, hζ⟩
    let q := (stabilizerRotationEquiv Γ z).symm ζ
    have hq : stabilizerRotation Γ z q = ζ := by
      rw [← coe_stabilizerRotationEquiv]
      exact (stabilizerRotationEquiv Γ z).apply_symm_apply ζ
    refine ⟨q⁻¹, discCoordinate_injective z ?_⟩
    simpa only [discCoordinate_smul_eq_rotation_smul, map_inv, hq, inv_smul_eq_iff] using hζ.symm

end Subgroup

namespace Matrix.SpecialLinearGroup

/-- *A nonidentity element fixing a point of $`\mathbb{H}` is elliptic.* -/
theorem isElliptic_of_smul_eq_self_of_ne_one {g : SL(2, ℝ)} {z : ℍ} (hz : g • z = z)
    (hg : (g : PSL(2, ℝ)) ≠ 1) : Matrix.GeneralLinearGroup.IsElliptic (mapGL ℝ g) := by
  refine isElliptic_of_exists_smul_eq_self (by simp) (fun hc ↦ hg ?_) ⟨z, hz⟩
  have h := forall_smul_eq_self_iff_mem_center.mpr hc
  exact eq_of_smul_eq_smul fun w : ℍ ↦ by rw [one_smul, pslMk_smul]; exact h w

/-- *An elliptic element fixes exactly one point of $`\mathbb{H}`.* If {lean}`mapGL ℝ g` is elliptic
and {lean}`g` fixes {lean}`w`, then {lean}`w` is the only point of $`\mathbb{H}` fixed by {lean}`g`.
-/
theorem smul_eq_self_iff_of_isElliptic {g : SL(2, ℝ)} {w : ℍ}
    (hell : Matrix.GeneralLinearGroup.IsElliptic (mapGL ℝ g)) (hw : g • w = w) (z : ℍ) :
    g • z = z ↔ z = w := by
  have hpos : 0 < (mapGL ℝ g).val.det := by simp
  rw [← mapGL_smul, gl_smul_eq_self_iff_eq_fixedPt hpos hell] at hw ⊢
  rw [hw]

end Matrix.SpecialLinearGroup
