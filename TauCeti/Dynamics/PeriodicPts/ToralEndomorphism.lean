/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
import TauCeti.Algebra.AddCircle
import TauCeti.Dynamics.PeriodicPts.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Periodic points of toral endomorphisms

Let $`A` be a square integer matrix and $`f_A`, that is {name}`TauCeti.toralEndomorphism` applied to
$`A`, the endomorphism of the torus
$`\operatorname{UnitAddTorus}(\iota) = (\mathbb{R} / \mathbb{Z})^\iota` it induces. Since
$`f_A^n = f_{A^n}`, a point $`x` is fixed by $`f_A^n` exactly when $`f_{1 - A^n} x = 0`: the fixed
points of the $`n`-th iterate are the kernel of the toral endomorphism of $`1 - A^n`
({forward}`TauCeti.fixedPoints_iterate_toralEndomorphism`). The kernel of the map of the torus
induced by an integer matrix $`B` has {name}`Nat.card` equal to $`|\det B|`
({name}`TauCeti.natCard_ker_toralEndomorphism`), so

$`\#\operatorname{Fix}(f_A^n) = |\det (1 - A^n)|`

for every square integer matrix $`A` and every $`n`
({forward}`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism`). The fixed points are finite
exactly when $`\det (1 - A^n) \ne 0`
({forward}`TauCeti.finite_fixedPoints_iterate_toralEndomorphism_iff`); otherwise there are
infinitely many, and {name}`Nat.card` takes its junk value $`0`. For
$`A \in \operatorname{GL}(\iota, \mathbb{Z})` acting by $`x \mapsto A \cdot x`, the fixed-point
count is
{name (scope := "TauCeti.Dynamics.TorusAutomorphism")}`AddCircle.nat_card_fixedPoints_generalLinearGroup_smul`,
and the points of period $`n` are identified with a kernel by
{name (scope := "TauCeti.Dynamics.TorusAutomorphism")}`AddCircle.ptsOfPeriod_generalLinearGroup_smul_eq_ker`
(finiteness:
{name (scope := "TauCeti.Dynamics.TorusAutomorphism")}`AddCircle.finite_ptsOfPeriod_generalLinearGroup_smul_iff`);
here $`A` need not be invertible.

By Lagrange's theorem in the kernel, a point of period $`n` has additive order dividing
$`|\det (1 - A^n)|`
({forward}`TauCeti.addOrderOf_dvd_natAbs_det_of_isPeriodicPt_toralEndomorphism`). So when
$`\det (1 - A^n) \ne 0` for every $`n > 0`, that is, when no eigenvalue of $`A` is a root of unity,
every periodic point of $`f_A` has finite order
({forward}`TauCeti.isOfFinAddOrder_of_mem_periodicPts_toralEndomorphism`). Conversely, when
$`\det A = \pm1` the map $`f_A` is injective, and for a point $`x` of finite order $`N` it maps the
finite set of points killed by $`N` into itself, so it permutes that set and $`x` is periodic
({forward}`TauCeti.mem_periodicPts_toralEndomorphism_of_isOfFinAddOrder`). Together, for an integer
matrix with $`\det A = \pm1` none of whose eigenvalues is a root of unity, the periodic points of
$`f_A` are exactly the points of finite order of the torus
({forward}`TauCeti.mem_periodicPts_toralEndomorphism_iff_isOfFinAddOrder`), the points with rational
coordinates ({name}`AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div` in each coordinate). This
applies to every hyperbolic toral automorphism, such as the one of Arnold's cat map
{lean}`!![2, 1; 1, 1]`.

Both hypotheses are needed for the characterization. For $`A = 1` every point is fixed, including
the points with irrational coordinates. For the $`1 \times 1` matrix $`A = (2)`, the doubling map of
the circle, the point $`1/2` has order $`2` but is not periodic, since its image $`0` is fixed.

## Main results

* {forward}`TauCeti.fixedPoints_iterate_toralEndomorphism`: the fixed points of $`f_A^n` are the
  kernel of $`f_{1 - A^n}`.
* {forward}`TauCeti.natCard_fixedPoints_iterate_toralEndomorphism`:
  $`\#\operatorname{Fix}(f_A^n) = |\det (1 - A^n)|`.
* {forward}`TauCeti.finite_fixedPoints_iterate_toralEndomorphism_iff`: $`f_A^n` has finitely many
  fixed points exactly when $`\det (1 - A^n) \ne 0`.
* {forward}`TauCeti.mem_periodicPts_toralEndomorphism_iff_isOfFinAddOrder`: for $`\det A = \pm1` and
  $`\det (1 - A^n) \ne 0` for every $`n > 0`, the periodic points of $`f_A` are the points of finite
  order.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, arXiv:0808.3489 (2008), Facts 2 and 4 (the case of the 2-torus).
-/

public section

open Function

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fixed points of the iterates -/

/-- The fixed points of the {lean}`n`-th iterate of the toral endomorphism of {lean}`A` are the
kernel of the toral endomorphism of $`1 - A^n`. -/
theorem fixedPoints_iterate_toralEndomorphism (A : Matrix ι ι ℤ) (n : ℕ) :
    fixedPoints (⇑(toralEndomorphism A))^[n] =
      (toralEndomorphism (1 - A ^ n) : UnitAddTorus ι →+ UnitAddTorus ι).ker := by
  simp only [toralEndomorphism_def]
  exact A.fixedPoints_iterate_smulVecHom n

/-- *The number of fixed points of an iterate of a toral endomorphism.* For every square integer
matrix {lean}`A` and every {lean}`n`, the set of fixed points of the {lean}`n`-th iterate of the
toral endomorphism of {lean}`A` has {name}`Nat.card` equal to $`|\det (1 - A^n)|`: when
$`\det (1 - A^n) \ne 0` there are exactly $`|\det (1 - A^n)|` fixed points, and otherwise infinitely
many, and both sides are $`0`. -/
theorem natCard_fixedPoints_iterate_toralEndomorphism (A : Matrix ι ι ℤ) (n : ℕ) :
    Nat.card (fixedPoints (⇑(toralEndomorphism A))^[n]) = (1 - A ^ n).det.natAbs := by
  rw [fixedPoints_iterate_toralEndomorphism, SetLike.coe_sort_coe, natCard_ker_toralEndomorphism]

/-- The {lean}`n`-th iterate of the toral endomorphism of {lean}`A` has finitely many fixed points
exactly when $`\det (1 - A^n) \ne 0`. -/
theorem finite_fixedPoints_iterate_toralEndomorphism_iff (A : Matrix ι ι ℤ) (n : ℕ) :
    (fixedPoints (⇑(toralEndomorphism A))^[n]).Finite ↔ (1 - A ^ n).det ≠ 0 := by
  rw [fixedPoints_iterate_toralEndomorphism, ← Set.finite_coe_iff, SetLike.coe_sort_coe,
    finite_ker_toralEndomorphism_iff]

/-! ### Periodic points and points of finite order -/

/-- A point of period {lean}`n` of the toral endomorphism of {lean}`A` has additive order dividing
$`|\det (1 - A^n)|`, the number of points of period {lean}`n`. When $`\det (1 - A^n) = 0` this says
nothing, since every natural number divides $`0`. -/
theorem addOrderOf_dvd_natAbs_det_of_isPeriodicPt_toralEndomorphism {A : Matrix ι ι ℤ} {n : ℕ}
    {x : UnitAddTorus ι} (hx : IsPeriodicPt (toralEndomorphism A) n x) :
    addOrderOf x ∣ (1 - A ^ n).det.natAbs := by
  have hmem : x ∈ (toralEndomorphism (1 - A ^ n) : UnitAddTorus ι →+ UnitAddTorus ι).ker := by
    rw [← SetLike.mem_coe, ← fixedPoints_iterate_toralEndomorphism]
    exact mem_fixedPoints.2 hx.isFixedPt
  exact natCard_ker_toralEndomorphism (1 - A ^ n) ▸ AddSubgroup.addOrderOf_dvd_natCard _ hmem

/-- If $`\det (1 - A^n) \ne 0` for every $`n > 0`, every periodic point of the toral endomorphism of
{lean}`A` has finite order. -/
theorem isOfFinAddOrder_of_mem_periodicPts_toralEndomorphism {A : Matrix ι ι ℤ}
    (hA : ∀ n, 0 < n → (1 - A ^ n).det ≠ 0) {x : UnitAddTorus ι}
    (hx : x ∈ periodicPts (toralEndomorphism A)) : IsOfFinAddOrder x := by
  obtain ⟨n, hn, hxn⟩ := hx
  exact addOrderOf_pos_iff.1 <| Nat.pos_of_dvd_of_pos
    (addOrderOf_dvd_natAbs_det_of_isPeriodicPt_toralEndomorphism hxn) (Int.natAbs_pos.2 (hA n hn))

open AddSubgroup in
/-- If $`\det A = \pm1`, every point of finite order of the torus is a periodic point of the toral
endomorphism of {lean}`A`. -/
theorem mem_periodicPts_toralEndomorphism_of_isOfFinAddOrder {A : Matrix ι ι ℤ}
    (hA : IsUnit A.det) {x : UnitAddTorus ι} (hx : IsOfFinAddOrder x) :
    x ∈ periodicPts (toralEndomorphism A) := by
  -- The points killed by `N`, the order of `x`, form a finite set mapped into itself by the
  -- toral endomorphism, which is injective; so it permutes them and `x` is periodic.
  set N := addOrderOf x
  have hT : ((UnitAddTorus ι)[(N : ℤ)] : Set (UnitAddTorus ι)).Finite :=
    have := AddCircle.finite_torsionBy_pi (fun _ : ι ↦ (1 : ℝ))
      (smul_right_injective ℝ (addOrderOf_pos_iff.2 hx).ne')
    Set.toFinite _
  have hmaps : Set.MapsTo (toralEndomorphism A) ((UnitAddTorus ι)[(N : ℤ)])
      ((UnitAddTorus ι)[(N : ℤ)]) := fun y hy ↦ by
    rw [SetLike.mem_coe, torsionBy.nsmul_iff, ← map_nsmul, torsionBy.nsmul_iff.1 hy, map_zero]
  exact hmaps.mem_periodicPts hT (toralEndomorphism_injective hA).injOn
    (torsionBy.nsmul_iff.2 (addOrderOf_nsmul_eq_zero x))

/-- *Periodic points of a toral automorphism.* For an integer matrix {lean}`A` with $`\det A = \pm1`
such that $`\det (1 - A^n) \ne 0` for every $`n > 0`, that is, none of whose eigenvalues is a root
of unity, the periodic points of the toral endomorphism of {lean}`A` are exactly the points of
finite order of the torus, the points with rational coordinates. -/
theorem mem_periodicPts_toralEndomorphism_iff_isOfFinAddOrder {A : Matrix ι ι ℤ}
    (hdet : IsUnit A.det) (hA : ∀ n, 0 < n → (1 - A ^ n).det ≠ 0) (x : UnitAddTorus ι) :
    x ∈ periodicPts (toralEndomorphism A) ↔ IsOfFinAddOrder x :=
  ⟨isOfFinAddOrder_of_mem_periodicPts_toralEndomorphism hA,
    mem_periodicPts_toralEndomorphism_of_isOfFinAddOrder hdet⟩

end TauCeti
