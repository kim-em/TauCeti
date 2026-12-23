/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.ComponentCount
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
-- Proof-only: `|c| Ω(W₁) · [W₂(ℝ) : φ(W₁(ℝ))] = #ker φ(ℝ) · Ω(W₂)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RealPeriod
-- Proof-only: `[n]` is `n • id`, it pulls `ω` back to `n ω`, and `deg (n • f) = n² deg f`
-- (`MulByInt.Separability` re-exports `MulByInt.Hom`).
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.GroupTheory.Index.NSmul
import scripts.DocRoles

set_option doc.verso true

/-!
# The cokernel of an isogeny on real points

Let $`E` be an elliptic curve over $`\mathbb{R}`. For a natural number $`n \ne 0`,

$`n \cdot \#(E(\mathbb{R}) / n E(\mathbb{R})) = \#E(\mathbb{R})[n]`.

So the local factor $`\#(E(\mathbb{R}) / n E(\mathbb{R})) / \#E(\mathbb{R})[n]` of multiplication by
$`n` at a real place is $`1 / n`, the inverse of the absolute value $`|n| = n`. This is the
archimedean counterpart of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul")}`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`,
where the local factor at a finite place $`u` is $`\#(O_u / n O_u)`, the inverse of the normalised
absolute value of $`n` at $`u`. It reflects
$`E(\mathbb{R}) \cong \mathbb{R}/\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{\varepsilon}`, but the
proof does not use that structure. It reads the equality off the real period: $`[n]` pulls the
invariant differential back to $`n \omega`, so the transformation formula
$`|c|\, \Omega(W_1) \cdot [W_2(\mathbb{R}) : \varphi(W_1(\mathbb{R}))] = \#\ker \varphi(\mathbb{R}) \cdot \Omega(W_2)`
({name}`TauCeti.Isogeny.abs_mul_realPeriod_mul_index_eq_card_ker_mul`) gives
$`n\, \Omega(E) \cdot [E(\mathbb{R}) : n E(\mathbb{R})] = \#E(\mathbb{R})[n] \cdot \Omega(E)`, and
$`\Omega(E) > 0`.

For $`n = 2` both sides are explicit. The points of order dividing two are $`O` and the points over
the real roots of the two-division cubic {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq`, which has
three real roots when $`\Delta > 0` and one when $`\Delta < 0`, so $`\#E(\mathbb{R})[2] = 2c`
({name}`WeierstrassCurve.natCard_torsionBy_two_eq_two_mul_realComponentCount`), and hence
$`\#(E(\mathbb{R}) / 2 E(\mathbb{R})) = c`, where $`c` is
{name}`WeierstrassCurve.realComponentCount` ($`2` if $`\Delta > 0`, $`1` if $`\Delta < 0`):
$`E(\mathbb{R})[2]` has four elements and $`E(\mathbb{R}) / 2 E(\mathbb{R})` two when $`\Delta > 0`,
and two and one when $`\Delta < 0`. These are the values at the real place in Bhargava and Shankar's
computation of the average size of the two-Selmer group, where the ratio
$`\#(E(\mathbb{R}) / 2 E(\mathbb{R})) / \#E(\mathbb{R})[2]` is $`1/2` in both cases.

Consequently, for a nonzero morphism $`f : E_1 \to E_2` over $`\mathbb{R}` of degree $`n`, the local
factors $`\#(E_2(\mathbb{R}) / f E_1(\mathbb{R})) / \#E_1(\mathbb{R})[f]` of $`f` and of its dual
$`\hat{f}` multiply to $`1 / n`:

$`n \cdot \#(E_2(\mathbb{R}) / f E_1(\mathbb{R})) \cdot \#(E_1(\mathbb{R}) / \hat{f} E_2(\mathbb{R})) = \#E_1(\mathbb{R})[f] \cdot \#E_2(\mathbb{R})[\hat{f}]`,

since $`\hat{f} \circ f = [n]`
({name}`TauCeti.Isogeny.Hom.index_range_nsmul_mul_card_ker_mul_card_ker_dual`). This is the
archimedean counterpart of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Basic")}`TauCeti.Isogeny.Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul`.
Together with it and the product formula for $`n`, the local factors of $`f` and $`\hat{f}` multiply
to $`1` over all places of $`\mathbb{Q}`, which is how they enter Cassels' proof that the
Birch–Swinnerton-Dyer quotient is an isogeny invariant.

## Main results

* {forward}`WeierstrassCurve.mul_index_range_nsmul_eq_natCard_torsionBy` and
  {forward}`WeierstrassCurve.mul_index_range_nsmul_eq_natCard_torsionBy_of_ringEquivReal`:
  $`n \cdot \#(E(F) / n E(F)) = \#E(F)[n]` for $`n \ne 0` over $`\mathbb{R}` and along
  $`F \simeq_{+*} \mathbb{R}`.
* {forward}`TauCeti.Isogeny.Hom.degree_mul_index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual`
  and {name}`TauCeti.Isogeny.Hom`: the local cokernel/kernel ratios of a nonzero morphism and of its
  dual over $`\mathbb{R}` (or along $`F \simeq_{+*} \mathbb{R}`) multiply to the inverse of its
  degree.
* {forward}`WeierstrassCurve.Affine.infinite_point_of_ringEquivReal`: an elliptic curve over a field
  isomorphic to $`\mathbb{R}` has infinitely many points.
* {forward}`WeierstrassCurve.index_range_nsmul_two_eq_realComponentCount`:
  $`\#(E(\mathbb{R}) / 2 E(\mathbb{R})) = c`, with $`c = 2` if $`\Delta > 0` and $`c = 1` if
  $`\Delta < 0`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.5 and III.6.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §3.6.
-/

public section

open WeierstrassCurve.Affine

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ) [W.IsElliptic] {n : ℕ}

/-- *The index of $`n E(\mathbb{R})`*: for an elliptic curve over $`\mathbb{R}` and a natural number
$`n \ne 0`,

$`n \cdot \#(E(\mathbb{R}) / n E(\mathbb{R})) = \#E(\mathbb{R})[n]`.

So the local factor $`\#(E(\mathbb{R}) / n E(\mathbb{R})) / \#E(\mathbb{R})[n]` of multiplication by
{lean}`n` is the inverse of the absolute value of {lean}`n`. -/
theorem mul_index_range_nsmul_eq_natCard_torsionBy (hn : n ≠ 0) :
    n * (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) := by
  have hnR : ((n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn
  let φ := TauCeti.Isogeny.mulByIntIsogeny W.toAffine
    (TauCeti.Isogeny.psiFunctionField_ne_zero W.toAffine hnR)
  have hφ : (TauCeti.Isogeny.Hom.ofIsogeny φ).pointMapHom = nsmulAddMonoidHom n := by
    ext P
    rw [TauCeti.Isogeny.Hom.pointMapHom_apply, TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny,
      TauCeti.Isogeny.Hom.zsmul_pointMap, TauCeti.Isogeny.Hom.id_pointMap, natCast_zsmul,
      nsmulAddMonoidHom_apply]
  have hc : φ.pullbackDifferential (invariantDifferential W.toAffine) =
      (n : ℝ) • invariantDifferential W.toAffine := by
    rw [TauCeti.Isogeny.pullbackDifferential_mulByIntIsogeny_invariantDifferential,
      natCast_zsmul, Nat.cast_smul_eq_nsmul]
  -- `n Ω · [E(ℝ) : n E(ℝ)] = #E(ℝ)[n] · Ω`, and `Ω ≠ 0`
  have h := TauCeti.Isogeny.abs_mul_realPeriod_mul_index_eq_card_ker_mul φ hc
  rw [hφ, TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, Nat.abs_cast] at h
  have h' : (n * (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index : ℝ) * W.realPeriod =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) * W.realPeriod := by
    linear_combination h
  exact_mod_cast mul_right_cancel₀ W.realPeriod_pos.ne' h'

/-- Along a ring isomorphism {lean}`e : F ≃+* ℝ`, $`n \cdot \#(E(F) / n E(F)) = \#E(F)[n]` for
$`n \ne 0`.
-/
theorem mul_index_range_nsmul_eq_natCard_torsionBy_of_ringEquivReal {F : Type*} [Field F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] (e : F ≃+* ℝ) {n : ℕ} (hn : n ≠ 0) :
    n * (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) := by
  let _ : Algebra F ℝ := e.toRingHom.toAlgebra
  let eqv : W.toAffine.Point ≃+ (W⁄ℝ).toAffine.Point :=
    (Affine.Point.equivBaseChangeSelf W.toAffine).trans
      (Affine.Point.mapEquiv W (AlgEquiv.ofCommutes (e := e) fun _ => rfl))
  rw [eqv.index_range_nsmulAddMonoidHom n, (W⁄ℝ).mul_index_range_nsmul_eq_natCard_torsionBy hn,
    ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy,
    ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, eqv.card_ker_nsmulAddMonoidHom]

/-- *An elliptic curve over a field isomorphic to $`\mathbb{R}` has infinitely many points.* -/
theorem Affine.infinite_point_of_ringEquivReal {F : Type*} [Field F] (W : Affine F) [W.IsElliptic]
    (e : F ≃+* ℝ) : Infinite W.Point := by
  classical
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  obtain ⟨n, hn, hlt⟩ : ∃ n, n ≠ 0 ∧ Nat.card W.Point < n :=
    ⟨_, Nat.add_one_ne_zero _, Nat.lt_add_one _⟩
  have hidx := WeierstrassCurve.mul_index_range_nsmul_eq_natCard_torsionBy_of_ringEquivReal W e hn
  have hle : Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) ≤ Nat.card W.Point :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have := Nat.le_mul_of_pos_right n
    (Nat.pos_of_ne_zero (nsmulAddMonoidHom (α := W.Point) n).range.index_ne_zero_of_finite)
  omega

/-- *The real doubling quotient counts the real components*: an elliptic curve over $`\mathbb{R}`
has $`\#(E(\mathbb{R}) / 2 E(\mathbb{R})) =` {lean}`W.realComponentCount`, which is $`2` when
$`\Delta > 0` and $`1` when $`\Delta < 0`. -/
theorem index_range_nsmul_two_eq_realComponentCount :
    (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index = W.realComponentCount := by
  have h := W.mul_index_range_nsmul_eq_natCard_torsionBy two_ne_zero
  rw [Nat.cast_ofNat, natCard_torsionBy_two_eq_two_mul_realComponentCount] at h
  omega

end WeierstrassCurve

namespace TauCeti.Isogeny.Hom

variable {W₁ W₂ : WeierstrassCurve ℝ} [W₁.IsElliptic] [W₂.IsElliptic]
  (f : Hom W₁.toAffine W₂.toAffine)

/-- *The local cokernel/kernel ratios over $`\mathbb{R}` of a morphism and of its dual multiply to
the inverse of its degree*: for a nonzero morphism {lean}`f` of degree $`n` of elliptic curves over
$`\mathbb{R}`,

$`n \cdot \#(E_2(\mathbb{R}) / f E_1(\mathbb{R})) \cdot \#(E_1(\mathbb{R}) / \hat{f} E_2(\mathbb{R})) = \#E_1(\mathbb{R})[f] \cdot \#E_2(\mathbb{R})[\hat{f}]`,

all four orders being finite. -/
theorem degree_mul_index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual (hf : f ≠ 0) :
    f.degree * (f.pointMapHom.range.index * f.dual.pointMapHom.range.index) =
      Nat.card f.pointMapHom.ker * Nat.card f.dual.pointMapHom.ker :=
  f.degree_mul_index_range_mul_dual_eq_card_ker_mul_dual_of_nsmul
    hf (W₁.mul_index_range_nsmul_eq_natCard_torsionBy (f.degree_eq_zero_iff.not.mpr hf))

/-- Along {lean}`e : F ≃+* ℝ`, the local cokernel/kernel ratios of a nonzero morphism {lean}`f` and
of its dual $`\hat{f}` multiply to $`(\deg f)^{-1}`. -/
theorem degree_mul_index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_of_ringEquivReal
    {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic]
    [W₂.IsElliptic] (f : Hom W₁.toAffine W₂.toAffine) (e : F ≃+* ℝ) (hf : f ≠ 0) :
    f.degree * (f.pointMapHom.range.index * f.dual.pointMapHom.range.index) =
      Nat.card f.pointMapHom.ker * Nat.card f.dual.pointMapHom.ker :=
  f.degree_mul_index_range_mul_dual_eq_card_ker_mul_dual_of_nsmul
    hf (W₁.mul_index_range_nsmul_eq_natCard_torsionBy_of_ringEquivReal e
      (f.degree_eq_zero_iff.not.mpr hf))

end TauCeti.Isogeny.Hom
