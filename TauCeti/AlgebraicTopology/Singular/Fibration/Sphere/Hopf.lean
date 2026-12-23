/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Sphere2
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre spectral sequence of the Hopf fibration

The Hopf map $`S^3 \to S^2` ({name}`TauCeti.hopfSphere2Hom`) is a Serre fibration with fibre the
circle ({name}`TauCeti.hopfSphere2Hom_mem_serreFibrations`,
{name}`TauCeti.hopfSphere2FiberHomeomorph`). Its Serre spectral sequence
({forward}`TauCeti.TopCat.hopfSerreSpectralSequence`), over the CW structure of $`S^2` with one
$`0`-cell and one $`2`-cell, is computed here from the general shape of the spectral sequence of a
fibration over a sphere
({module}`TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence`). In the classical
indexing:

* the second page is the homology of the circle in the columns $`0` and $`2`,
  $`E^2_{0,q} \cong H_q(S^1; R)` and $`E^2_{2,q} \cong H_q(S^1; R)`
  ({forward}`TauCeti.TopCat.hopfSerreSpectralSequenceSecondPageXIsoPole`,
  {forward}`TauCeti.TopCat.hopfSerreSpectralSequenceSecondPageXIsoTopCell`), and vanishes in every
  other column; since $`H_0(S^1; \mathbb{Z}) \cong H_1(S^1; \mathbb{Z}) \cong \mathbb{Z}` and the
  higher homology of the circle vanishes, its rows $`q \ge 2` vanish
  ({forward}`TauCeti.TopCat.isZero_hopfSerreSpectralSequence_page_three_X_of_le_neg_three`), and
  over $`\mathbb{Z}` it is $`\mathbb{Z}` at $`(0, 0)`, $`(0, 1)`, $`(2, 0)` and $`(2, 1)` and zero
  elsewhere;
* the differential $`d^2 : E^2_{2,0} \longrightarrow E^2_{0,1}` is an isomorphism
  ({forward}`TauCeti.TopCat.isIso_hopfSerreSpectralSequence_page_three_d`), since its kernel and
  cokernel are graded pieces of $`H_2(S^3; R)` and $`H_1(S^3; R)`, which vanish;
* so the last page $`E^3 = E^{\infty}` is the homology of $`S^3`: it vanishes outside the positions
  $`(0, 0)` and $`(2, 1)` ({forward}`TauCeti.TopCat.isZero_hopfSerreSpectralSequence_page_four_X`),
  where it is $`H_0(S^3; R)` and $`H_3(S^3; R)`
  ({forward}`TauCeti.TopCat.hopfSerreSpectralSequenceLastPageXIsoZero`,
  {forward}`TauCeti.TopCat.hopfSerreSpectralSequenceLastPageXIsoTop`).

So trivial monodromy does not make a Serre spectral sequence collapse: for comparison, the product
$`S^2 \times S^1 \to S^2` has the same second page, but there $`d^2 = 0`, since
$`H_2(S^2 \times S^1; \mathbb{Z}) \cong \mathbb{Z}`.

In Mathlib's cohomological indexing the second page is the page numbered $`3`, and the classical
position $`(k, q)` is $`(1 - q - 2k, k - 1)`, so $`d^2` goes from $`(-3, 1)` to $`(0, -1)`, and the
last page is the page numbered $`4`, with its two nonzero objects at $`(1, -1)` and $`(-4, 1)`.

## References

* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1.
* H. Hopf, _Über die Abbildungen der dreidimensionalen Sphäre auf die Kugelfläche_, Math. Ann.
  104 (1931), 637–665.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Metric

namespace TauCeti

namespace TopCat

variable (R : Type) [Ring R]

/-- *The Serre spectral sequence of the Hopf fibration* $`S^1 \to S^3 \to S^2`, for the CW structure
on $`S^2` with one $`0`-cell and one $`2`-cell. -/
abbrev hopfSerreSpectralSequence :=
  sphereSerreSpectralSequence (rfl : Fintype.card (Fin 3) = 2 + 1) hopfSphere2Hom R

/-- *The transgression of the Hopf fibration is an isomorphism.* In the Serre spectral sequence of
the Hopf fibration $`S^1 \to S^3 \to S^2`, the differential
$`d^2 : E^2_{2,0} \longrightarrow E^2_{0,1}`, at the positions $`(-3, 1)` and $`(0, -1)` of the page
$`3`, is an isomorphism: its kernel and cokernel are graded pieces of $`H_2(S^3; R)` and
$`H_1(S^3; R)`, which vanish. -/
theorem isIso_hopfSerreSpectralSequence_page_three_d :
    IsIso (((hopfSerreSpectralSequence R).page 3).d (-3, 1) (0, -1)) := by
  -- `S³` has no homology in the degrees `1` and `2`.
  have hS (m : ℕ) (hm₀ : m ≠ 0) (hm₃ : m ≠ 3) :
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) m).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))) :=
    (ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne
      (ModuleCat.of R R) (finrank_real_euclideanSpace_complex 1) hm₀ hm₃
  have := mono_sphereSerreSpectralSequence_page_d (ι := Fin 3) (n := 2) rfl hopfSphere2Hom R
    (by norm_num) 3 (by norm_num) (-3, 1) (0, -1) (by norm_num) (by ext <;> norm_num) (m := 2)
    (by norm_num) (hS 2 (by lia) (by lia))
  have := epi_sphereSerreSpectralSequence_page_d (ι := Fin 3) (n := 2) rfl hopfSphere2Hom R
    (by norm_num) 3 (by norm_num) (-3, 1) (0, -1) (by norm_num) (by ext <;> norm_num) (m := 1)
    (by norm_num) (hS 1 (by lia) (by lia))
  exact isIso_of_mono_of_epi _

/-- *The column $`0` of the second page of the Serre spectral sequence of the Hopf fibration* is the
homology of the circle: $`E^2_{0,q} \cong H_q(S^1; R)`, through the fibre over the pole, identified
with the circle by the orbit map of a point {lean}`v` of that fibre. -/
@[expose, simps! hom]
def hopfSerreSpectralSequenceSecondPageXIsoPole (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : hopfSphere2 v = spherePolePoint (rfl : Fintype.card (Fin 3) = 2 + 1)) (q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -(q : ℕ)) :
    ((hopfSerreSpectralSequence R).page 3).X pq ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (sphere (0 : ℂ) 1)) :=
  sphereSerreSpectralSequencePageXIsoFirstPageX (ι := Fin 3) (n := 2) rfl hopfSphere2Hom R 3
      (by lia) (by lia) pq (Or.inl hb) ≪≫
    sphereSerreSpectralSequenceFirstPageXIsoPole (ι := Fin 3) (n := 2) rfl hopfSphere2Hom R
      (by norm_num) q pq hb ha ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj
      (ModuleCat.of R R)).mapIso
        -- `hopfSphere2Hom ⁻¹' {x}` is `hopfSphere2 ⁻¹' {x}` by definition, since `hopfSphere2Hom`
        -- is the abbreviation `TopCat.ofHom hopfSphere2`.
        (_root_.TopCat.isoOfHomeo (hopfSphere2FiberHomeomorph v hv).symm)

/-- *The column $`2` of the second page of the Serre spectral sequence of the Hopf fibration* is
the homology of the circle: $`E^2_{2,q} \cong H_q(S^1; R)`, through the fibre over the centre of the
$`2`-cell, identified with the circle by the orbit map of a point {lean}`v` of that fibre. -/
@[expose, simps! hom]
def hopfSerreSpectralSequenceSecondPageXIsoTopCell (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hv : hopfSphere2 v = sphereTopCellCenter (rfl : Fintype.card (Fin 3) = 2 + 1)) (q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = 1) (ha : pq.1 + pq.2 = -(q + 2 : ℕ)) :
    ((hopfSerreSpectralSequence R).page 3).X pq ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (sphere (0 : ℂ) 1)) :=
  sphereSerreSpectralSequencePageXIsoFirstPageX (ι := Fin 3) (n := 2) rfl hopfSphere2Hom R 3
      (by lia) (by lia) pq (Or.inr hb) ≪≫
    sphereSerreSpectralSequenceFirstPageXIsoTopCell (ι := Fin 3) (n := 2) rfl R
      hopfSphere2Hom_mem_serreFibrations (by norm_num) q pq hb ha ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj
      (ModuleCat.of R R)).mapIso
        -- `hopfSphere2Hom ⁻¹' {x}` is `hopfSphere2 ⁻¹' {x}` by definition, since `hopfSphere2Hom`
        -- is the abbreviation `TopCat.ofHom hopfSphere2`.
        (_root_.TopCat.isoOfHomeo (hopfSphere2FiberHomeomorph v hv).symm)

/-- *The rows $`q \ge 2` of the second page of the Serre spectral sequence of the Hopf fibration
vanish*, since the circle has no homology above degree $`1`. The classical row of a position
{lean}`pq` of the page $`3` is $`q` = {lean}`-(pq.1 + 2 * pq.2) - 1`, so these are the positions
with {lean}`pq.1 + 2 * pq.2 ≤ -3`. -/
theorem isZero_hopfSerreSpectralSequence_page_three_X_of_le_neg_three (pq : ℤ × ℤ)
    (hq : pq.1 + 2 * pq.2 ≤ -3) : IsZero (((hopfSerreSpectralSequence R).page 3).X pq) := by
  obtain ⟨a, b⟩ := pq
  obtain ⟨q, hq'⟩ : ∃ q : ℕ, a + 2 * b = -(q : ℤ) - 1 := ⟨(-(a + 2 * b) - 1).toNat, by lia⟩
  have hS : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj
      (ModuleCat.of R R)).obj (_root_.TopCat.of (sphere (0 : ℂ) 1))) :=
    (ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne
      (ModuleCat.of R R) Complex.finrank_real_complex (by simp only at hq; lia)
      (by simp only at hq; lia)
  by_cases hb : b ≠ -1 ∧ b ≠ 1
  · exact (hopfSerreSpectralSequence R).isZero_page_X_of_le (by norm_num)
      (isZero_sphereSerreSpectralSequence_page_two_X (ι := Fin 3) (n := 2) rfl hopfSphere2Hom R
        (a, b) hb.1 hb.2) 3 (by norm_num)
  rcases (by lia : b = -1 ∨ b = 1) with rfl | rfl
  · obtain ⟨v, hv⟩ := hopfSphere2_surjective (spherePolePoint (rfl : Fintype.card (Fin 3) = 2 + 1))
    exact hS.of_iso (hopfSerreSpectralSequenceSecondPageXIsoPole R v hv q (a, -1) rfl
      (by simp only; lia))
  · obtain ⟨v, hv⟩ :=
      hopfSphere2_surjective (sphereTopCellCenter (rfl : Fintype.card (Fin 3) = 2 + 1))
    exact hS.of_iso (hopfSerreSpectralSequenceSecondPageXIsoTopCell R v hv q (a, 1) rfl
      (by simp only; lia))

/-! ### The last page -/

/-- The fibre of the Hopf fibration over a point of $`S^2` is a circle, so it has no homology in
degrees other than $`0` and $`1`. -/
private lemma isZero_singularHomology_hopfSphere2Hom_fiber (x : Sphere2) {q : ℕ} (hq₀ : q ≠ 0)
    (hq₁ : q ≠ 1) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj
      (ModuleCat.of R R)).obj (_root_.TopCat.of (hopfSphere2Hom ⁻¹' {x} : Set _))) := by
  obtain ⟨v, hv⟩ := hopfSphere2_surjective x
  exact (hopfSphere2FiberHomeomorph v hv).symm.toHomotopyEquiv
    |>.isZero_singularHomology_of_sphere_of_ne (ModuleCat.of R R) Complex.finrank_real_complex hq₀
      hq₁

/-- *The last page of the Serre spectral sequence of the Hopf fibration has two nonzero objects.* On
the page $`4`, the classical $`E^3 = E^{\infty}`, the object at {lean}`pq` vanishes unless
{lean}`pq` is the classical position $`(0, 0)` or $`(2, 1)`, which are $`(1, -1)` and $`(-4, 1)` in
Mathlib's indexing. The rows $`q \ge 2` vanish because the circle has no homology above degree $`1`,
and the positions $`(0, 1)` and $`(2, 0)` are killed by the transgression
({name}`TauCeti.TopCat.isIso_hopfSerreSpectralSequence_page_three_d`). -/
theorem isZero_hopfSerreSpectralSequence_page_four_X (pq : ℤ × ℤ) (h₀ : pq ≠ (1, -1))
    (h₁ : pq ≠ (-4, 1)) : IsZero (((hopfSerreSpectralSequence R).page 4).X pq) := by
  let _ := sphereRelCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1)
  let S := hopfSerreSpectralSequence R
  obtain ⟨a, b⟩ := pq
  simp only [ne_eq, Prod.mk.injEq, not_and] at h₀ h₁
  -- Below the row `0` the first page vanishes.
  by_cases hq : 0 ≤ a + 2 * b
  · exact S.isZero_page_X_of_le le_rfl (isZero_serreSpectralSequence_page_two_X
      hopfSphere2Hom_mem_serreFibrations R _ (a, b) hq) 4 (by norm_num)
  -- Outside the columns `0` and `2` the first page vanishes.
  by_cases hb : b ≠ -1 ∧ b ≠ 1
  · exact S.isZero_page_X_of_le le_rfl (isZero_sphereSerreSpectralSequence_page_two_X
      (ι := Fin 3) (n := 2) rfl hopfSphere2Hom R (a, b) hb.1 hb.2) 4 (by norm_num)
  have hb' : b = -1 ∨ b = 1 := by lia
  -- In the rows `q ≥ 2` both columns are the homology of a circle in degree `q`, which vanishes.
  by_cases h₂ : a + 2 * b ≤ -3
  · exact S.isZero_page_X_of_le (by norm_num)
      (isZero_hopfSerreSpectralSequence_page_three_X_of_le_neg_three R (a, b) h₂) 4 (by norm_num)
  -- The two remaining positions, the classical `(0, 1)` and `(2, 0)`, have total degree `1` and
  -- `2`, where `S³` has no homology.
  obtain ⟨m, hm, hm₀, hm₃⟩ : ∃ m : ℕ, a + b = -(m : ℤ) ∧ m ≠ 0 ∧ m ≠ 3 := by
    rcases hb' with rfl | rfl
    · exact ⟨1, by lia, by lia, by lia⟩
    · exact ⟨2, by lia, by lia, by lia⟩
  exact isZero_sphereSerreSpectralSequence_page_X_of_isZero (ι := Fin 3) (n := 2) rfl
    hopfSphere2Hom R (a, b) (by simp only; lia) hm
    ((ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne
      (ModuleCat.of R R) (finrank_real_euclideanSpace_complex 1) hm₀ hm₃)

/-- *The corner $`E^{\infty}_{0,0}` of the Serre spectral sequence of the Hopf fibration* is
$`H_0(S^3; R)`: on the page $`4`, the last one, the object at the classical position $`(0, 0)`,
which is $`(1, -1)` in Mathlib's indexing, is the homology of the total space in degree $`0`. -/
def hopfSerreSpectralSequenceLastPageXIsoZero :
    ((hopfSerreSpectralSequence R).page 4).X (1, -1) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :=
  sphereSerreSpectralSequencePageXIsoHomologyZero (ι := Fin 3) (n := 2) rfl R
    hopfSphere2Hom_mem_serreFibrations (1, -1) rfl (by norm_num)

/-- *The corner $`E^{\infty}_{2,1}` of the Serre spectral sequence of the Hopf fibration* is
$`H_3(S^3; R)`: on the page $`4`, the last one, the object at the classical position $`(2, 1)`,
which is $`(-4, 1)` in Mathlib's indexing, is the homology of the total space in degree $`3`, since
the fibre over the pole, a circle, has no homology in degree $`3`. Together with
{name}`TauCeti.TopCat.hopfSerreSpectralSequenceLastPageXIsoZero` and
{name}`TauCeti.TopCat.isZero_hopfSerreSpectralSequence_page_four_X`, the last page is the homology
of $`S^3`. -/
def hopfSerreSpectralSequenceLastPageXIsoTop :
    ((hopfSerreSpectralSequence R).page 4).X (-4, 1) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 3).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) :=
  sphereSerreSpectralSequencePageXIsoHomologyTop (ι := Fin 3) (n := 2) rfl hopfSphere2Hom R
    (isZero_singularHomology_hopfSphere2Hom_fiber R _ (by norm_num) (by norm_num)) (-4, 1) rfl
    (by norm_num)

end TopCat

end TauCeti
