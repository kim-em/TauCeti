/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Dual
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
-- Proof-only: `deg (id - π) = #E(𝔽_q)` and the determinants of the Frobenius pencil on torsion.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
-- Proof-only: base change of morphisms is an injective ring map.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
-- Proof-only: the pencil determinant of a `2 × 2` matrix.
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
-- Proof-only: the Cayley–Hamilton theorem for `2 × 2` matrices.
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of Frobenius

Let $`W` be an elliptic curve over a finite field $`F` with $`q` elements, $`\pi = \pi_q` its
Frobenius endomorphism, $`\hat{\pi}` the dual of $`\pi`, and $`a_q = q + 1 - \#E(\mathbb{F}_q)` the
trace of Frobenius. This file proves the Frobenius identities

$`\pi \circ \pi = [a_q] \circ \pi - [q]` and $`\pi + \hat{\pi} = [a_q]`

in the endomorphisms of $`W` (Silverman V.2.3.1). The first says that $`\pi` is a root of
$`X^2 - a_q X + q`; the second, with $`\pi \circ \hat{\pi} = [q]`, says that $`\pi` and $`\hat{\pi}`
are the two roots.

The proof works on torsion over a separably closed extension $`K` of $`F`. For a prime
$`\mathcal{l} \ne \operatorname{char} F`, the base-changed Frobenius acts on $`E[\mathcal{l}]` by a
$`2 \times 2` matrix over {forward_lean}`ZMod ℓ` of determinant $`q`, through the Weil pairing, and
with $`\det(1 - M) = \deg(\operatorname{id} - \pi) = \#E(\mathbb{F}_q)`; so its trace is $`a_q`
modulo $`\mathcal{l}`, and the Cayley–Hamilton theorem kills $`\pi^2 - a_q \pi + q` on
$`E[\mathcal{l}]`. An endomorphism killing the $`\mathcal{l}`-torsion for every such $`\mathcal{l}`
is zero, by rigidity. Base change of morphisms is injective, so the identity descends to $`F`, and
cancelling $`\pi`, which is nonzero in the domain of endomorphisms, against
$`\hat{\pi} \circ \pi = [q]` gives $`\hat{\pi} = [a_q] - \pi`.

## Main results

* {forward}`TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny`:
  $`\pi \circ \pi = a_q \pi - q`.
* {forward}`TauCeti.Isogeny.ofIsogeny_dualFrobeniusIsogeny`: $`\hat{\pi} = a_q - \pi`.
* {forward}`TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny`:
  $`\pi + \hat{\pi} = a_q`.
* {forward}`TauCeti.Isogeny.pointMap_frobeniusIsogeny_add_pointMap_dualFrobeniusIsogeny`: on points,
  $`\pi P + \hat{\pi} P = a_q \cdot P`.
* {forward}`TauCeti.Isogeny.map_frobeniusAlgHom_map_frobeniusAlgHom`: over every extension $`K` of
  $`F`, the $`q`-power map $`\operatorname{Fr}` on the coordinates of the points over $`K` satisfies
  $`\operatorname{Fr}(\operatorname{Fr}(P)) = a_q \cdot \operatorname{Fr}(P) - q \cdot P`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.8.6, V.2.3.1 and
  V.2.3.2.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F : Type*} [Field F]

section Finite

variable [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

namespace Hom

variable {K : Type*} [Field K] [Algebra F K] [IsSepClosed K]

/-- Over a separably closed extension, $`\pi \circ \pi` and $`a_q \pi - q` act alike on
$`E[\mathcal{l}]` for every prime {lean}`ℓ` invertible in the field: the matrix of $`\pi` there has
determinant $`q` and trace $`a_q`, and satisfies its characteristic polynomial. -/
private theorem torsionLinearMap_baseChangeFrobenius_comp [DecidableEq K] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓK : (ℓ : K) ≠ 0) :
    ((ofIsogeny (baseChangeFrobenius K W)).comp
        (ofIsogeny (baseChangeFrobenius K W))).torsionLinearMap ℓ =
      (W.frobeniusTrace • ofIsogeny (baseChangeFrobenius K W) -
        Nat.card F • id (W⁄K).toAffine).torsionLinearMap ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy (W⁄K) ℓ hℓK
  set π := ofIsogeny (baseChangeFrobenius K W)
  set M := LinearMap.toMatrix b b (π.torsionLinearMap ℓ)
  have hdet : M.det = (Nat.card F : ZMod ℓ) := by
    rw [LinearMap.det_toMatrix]
    exact det_torsionLinearMap_ofIsogeny_baseChangeFrobenius W hℓK
  -- the determinant of `id - π` is its degree `#E(𝔽_q)`
  have hdetOneSub : (1 - M).det = (W.pointCount : ZMod ℓ) := by
    rw [← degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount (K := K) W,
      ← det_torsionLinearMap hℓK, ← LinearMap.det_toMatrix b, torsionLinearMap_sub,
      torsionLinearMap_id, _root_.map_sub, LinearMap.toMatrix_id]
  -- so the trace of `M` is `q + 1 - #E(𝔽_q) = a_q`
  have htrace : M.trace = (W.frobeniusTrace : ZMod ℓ) := by
    have h := Matrix.det_one_sub_fin_two M
    rw [hdetOneSub, hdet] at h
    rw [frobeniusTrace_def]
    push_cast
    linear_combination h
  -- the Cayley–Hamilton theorem for `M`
  have hcayley : M * M - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0 := by
    simpa [Matrix.charpoly_fin_two, sq, Algebra.smul_def] using Matrix.aeval_self_charpoly M
  apply (LinearMap.toMatrix b b).injective
  rw [htrace, hdet, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul] at hcayley
  rw [torsionLinearMap_comp, torsionLinearMap_sub, torsionLinearMap_zsmul, torsionLinearMap_nsmul,
    torsionLinearMap_id, LinearMap.toMatrix_comp b b b, _root_.map_sub, _root_.map_zsmul,
    _root_.map_nsmul, LinearMap.toMatrix_id b, ← sub_eq_zero, ← hcayley]
  abel

/-- Over a separably closed extension, the base-changed Frobenius satisfies
$`\pi \circ \pi = a_q \pi - q`, by rigidity on prime torsion. -/
private theorem baseChangeFrobenius_comp_baseChangeFrobenius :
    (ofIsogeny (baseChangeFrobenius K W)).comp (ofIsogeny (baseChangeFrobenius K W)) =
      W.frobeniusTrace • ofIsogeny (baseChangeFrobenius K W) - Nat.card F • id (W⁄K).toAffine := by
  classical
  refine ext_pointMap_of_prime_zsmul_eq_zero fun ℓ hℓ hℓK P hP ↦ ?_
  rw [← torsionLinearMap_apply _ ℓ ⟨P, hP⟩, ← torsionLinearMap_apply _ ℓ ⟨P, hP⟩,
    torsionLinearMap_baseChangeFrobenius_comp W hℓ hℓK]

end Hom

/-- *Frobenius is a root of $`X^2 - a_q X + q`*: $`\pi \circ \pi = a_q \pi - q` in the endomorphisms
of an elliptic curve over a finite field with $`q` elements, where $`a_q` is the trace of Frobenius
(Silverman V.2.3.1). -/
theorem ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny :
    (Hom.ofIsogeny (frobeniusIsogeny W)).comp (Hom.ofIsogeny (frobeniusIsogeny W)) =
      W.frobeniusTrace • Hom.ofIsogeny (frobeniusIsogeny W) - Nat.card F • Hom.id W := by
  classical
  -- base change to an algebraic closure, where the identity holds by the torsion argument
  have h := Hom.baseChangeFrobenius_comp_baseChangeFrobenius W (K := AlgebraicClosure F)
  rw [baseChangeFrobenius_def] at h
  rw [← Hom.map_inj (algebraMap F (AlgebraicClosure F))]
  simp only [Hom.map_sub, Hom.map_zsmul, Hom.map_nsmul, Hom.comp_map, Hom.id_map,
    Hom.ofIsogeny_map]
  -- `h` is stated on `W⁄K`, the goal on `W.map (algebraMap F K)`; these are the same curve, but
  -- `WeierstrassCurve.baseChange` is semireducible, so only `exact` sees through it
  exact h

/-- *The dual of Frobenius is $`a_q - \pi`* in the endomorphisms of an elliptic curve over a finite
field, where $`a_q` is the trace of Frobenius (Silverman V.2.3.1). -/
theorem ofIsogeny_dualFrobeniusIsogeny :
    Hom.ofIsogeny (dualFrobeniusIsogeny W) =
      W.frobeniusTrace • Hom.id W - Hom.ofIsogeny (frobeniusIsogeny W) := by
  -- both sides give `q` when composed with `π` on the right, and `π` is not a zero divisor
  refine mul_right_cancel₀ (Hom.ofIsogeny_ne_zero (frobeniusIsogeny W)) ?_
  rw [Hom.mul_def, Hom.mul_def, ofIsogeny_dualFrobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny,
    Hom.sub_comp, Hom.zsmul_comp, Hom.id_comp,
    ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny, sub_sub_cancel]

/-- *$`\pi + \hat{\pi} = a_q`*: Frobenius and its dual sum to multiplication by the trace of
Frobenius, in the endomorphisms of an elliptic curve over a finite field (Silverman V.2.3.1). -/
theorem ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny :
    Hom.ofIsogeny (frobeniusIsogeny W) + Hom.ofIsogeny (dualFrobeniusIsogeny W) =
      W.frobeniusTrace • Hom.id W := by
  rw [ofIsogeny_dualFrobeniusIsogeny, add_sub_cancel]

/-- *On points, $`\pi P + \hat{\pi} P = a_q \cdot P`*, where $`a_q` is the trace of Frobenius. -/
theorem pointMap_frobeniusIsogeny_add_pointMap_dualFrobeniusIsogeny [DecidableEq F]
    (P : W.Point) :
    (Hom.ofIsogeny (frobeniusIsogeny W)).pointMap P +
        (Hom.ofIsogeny (dualFrobeniusIsogeny W)).pointMap P = W.frobeniusTrace • P := by
  rw [← Hom.add_pointMap, ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny,
    Hom.zsmul_pointMap, Hom.id_pointMap]

end Finite

/-- *The $`q`-power map on points is a root of $`X^2 - a_q X + q`*: for an elliptic curve over a
finite field {lean}`F` with $`q` elements and any extension {lean}`K` of {lean}`F`, the map
$`\operatorname{Fr}` raising the coordinates of the points over {lean}`K` to the $`q`-th power
satisfies $`\operatorname{Fr}(\operatorname{Fr}(P)) = a_q \cdot \operatorname{Fr}(P) - q \cdot P`,
where $`a_q` is the trace of Frobenius. -/
theorem map_frobeniusAlgHom_map_frobeniusAlgHom [Fintype F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (P : (W⁄K).toAffine.Point) :
    Point.map (FiniteField.frobeniusAlgHom F K) (Point.map (FiniteField.frobeniusAlgHom F K) P) =
      W.frobeniusTrace • Point.map (FiniteField.frobeniusAlgHom F K) P - Nat.card F • P := by
  -- base change `π ∘ π = a_q π - q` to `K`; `W⁄K` and `W.map (algebraMap F K)` are the same curve,
  -- but `WeierstrassCurve.baseChange` is semireducible, so only `exact` sees through it
  have h : (Hom.ofIsogeny (baseChangeFrobenius K W)).comp
        (Hom.ofIsogeny (baseChangeFrobenius K W)) =
      W.frobeniusTrace • Hom.ofIsogeny (baseChangeFrobenius K W) -
        Nat.card F • Hom.id (W⁄K).toAffine := by
    have h := congrArg (fun f ↦ Hom.map f (algebraMap F K))
      (ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W)
    simp only [Hom.map_sub, Hom.map_zsmul, Hom.map_nsmul, Hom.comp_map, Hom.id_map,
      Hom.ofIsogeny_map] at h
    rw [baseChangeFrobenius_def]
    exact h
  -- the base-changed Frobenius acts on points as `Fr`
  have hP := congrArg (fun f ↦ Hom.pointMap f P) h
  simp only [Hom.sub_pointMap, Hom.zsmul_pointMap, Hom.nsmul_pointMap, Hom.comp_pointMap,
    Hom.id_pointMap, Hom.pointMap_ofIsogeny_baseChangeFrobenius] at hP
  exact hP

end TauCeti.Isogeny

end
