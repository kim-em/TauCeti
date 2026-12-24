/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PeriodGroup
public import TauCeti.RingTheory.NovikovSeries.Field
public import TauCeti.RingTheory.NovikovSeries.Grading
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# The Floer Novikov ring

Let $`\Gamma = \operatorname{PeriodGroup}(\omega, c)` be the period group of a closed symplectic
manifold, with symplectic area $`\omega` and first Chern number $`c`. Capped Hamiltonian Floer
complexes are modules over the _Floer Novikov ring_ $`\Lambda`: Novikov series
$`\sum a_\gamma e^\gamma` in the classes $`\gamma \in \Gamma`, where the monomial $`e^{\gamma}` has

* valuation $`\nu(\gamma) = -\omega(\gamma)`: for every bound $`C` only finitely many $`\gamma` with
  $`a_{\gamma} \ne 0` have $`\nu(\gamma) < C`, so infinitely many terms are allowed only as the area
  tends to $`-\infty`;
* degree $`2 c(\gamma)`, the grading shift of a recapping by $`\gamma`.

We write $`\Lambda` as $`\operatorname{NovikovSeries}(R, \Gamma, -\operatorname{area})`, so the ring
structure, the period-filtration topology and the completeness of Novikov series apply to it
directly, and we grade it by the homomorphism {name}`TauCeti.Floer.PeriodGroup.degree`
$`= 2 \cdot \operatorname{chern}`. A series whose support meets infinitely many degrees is not a
finite sum of homogeneous series, so $`\Lambda` is not in general the direct sum of its homogeneous
pieces; the graded structure is the graded monoid of homogeneous series of
{module}`TauCeti.RingTheory.NovikovSeries.Grading`. For nontrivial coefficients $`\Lambda` is that
direct sum exactly when $`\omega` or $`c` vanishes on spherical classes
({forward (full := TauCeti.Floer.NovikovRing.isInternal_gradeBy_degree_iff)}`NovikovRing.isInternal_gradeBy_degree_iff`).
In every case each series is the sum, convergent in the period topology, of its homogeneous
components
({name (scope := "TauCeti.RingTheory.NovikovSeries.HomogeneousComponents")}`TauCeti.NovikovSeries.hasSum_gradeProj`).

The two classical coefficient regimes are distinguished by this grading.

* If $`c` vanishes on spherical classes, every series has degree $`0`: the grading of the Floer
  complex is entirely carried by the generators.
* If every spherical class with vanishing first Chern number has vanishing area, for instance if
  $`\omega = \tau c` on spherical classes (spherical monotonicity), each degree is carried by at
  most one class, so every homogeneous series is a monomial, and the homogeneous series span exactly
  the group ring $`R[\Gamma]` of the cyclic group $`\Gamma`
  ({name (full := TauCeti.Floer.PeriodGroup.isAddCyclic_of_ker_le)}`PeriodGroup.isAddCyclic_of_ker_le`):
  in the monotone case this is the finite Laurent model of the coefficient ring. When moreover
  $`\omega = \tau c` with $`\tau > 0`, the Novikov condition says exactly that the degrees of the
  support are bounded above.

## Main definitions

* $`\operatorname{NovikovRing}(R, \omega, c)`: the Floer Novikov ring over $`R`, graded by the
  degree {name}`TauCeti.Floer.PeriodGroup.degree` of
  {module}`TauCeti.Geometry.Symplectic.Floer.PeriodGroup`.

## Main results

* {forward}`TauCeti.Floer.NovikovRing.gradeBy_degree_eq_bot_of_odd`: there are no nonzero series of
  odd degree.
* {forward}`TauCeti.Floer.NovikovRing.gradeBy_degree_zero_eq_top_of_chern_eq_zero`,
  {forward}`TauCeti.Floer.NovikovRing.gradeBy_degree_eq_bot_of_chern_eq_zero`: if the first Chern
  number vanishes, the ring is concentrated in degree $`0`.
* {forward}`TauCeti.Floer.NovikovRing.eq_single_of_mem_gradeBy_degree`: if
  $`\ker c \le \ker \omega`, for instance for a spherically monotone pair, every homogeneous series
  is a monomial.
* {forward}`TauCeti.Floer.NovikovRing.mem_iSup_gradeBy_degree_iff`: if $`\ker c \le \ker \omega`,
  the homogeneous series span exactly the finitely supported series, the image of $`R[\Gamma]`.
* {forward}`TauCeti.Floer.NovikovRing.isInternal_gradeBy_degree_iff`: for nontrivial coefficients,
  the ring is the internal direct sum of its homogeneous pieces exactly when the area or the first
  Chern number vanishes on spherical classes.
* {forward}`TauCeti.Floer.NovikovRing.forall_finite_lt_iff_bddAbove_degree`: for a positively
  monotone pair, a coefficient function is a Floer Novikov series exactly when the degrees of its
  support are bounded above.
* {forward}`TauCeti.Floer.NovikovRing.isField_iff`: the ring is a field exactly when the
  coefficients form a field and the area is injective on the period group.

## References

* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, the construction of
  the Novikov ring in the chapter on quantum cohomology.
-/

public section

noncomputable section

open Function Set

namespace TauCeti.Floer

variable {S : Type*} [AddGroup S]

open PeriodGroup

variable (R : Type*) (ω : S →+ ℝ) (c : S →+ ℤ)

/-- The Floer Novikov ring over {lean}`R`: Novikov series $`\sum a_\gamma e^\gamma` over the period
group, with valuation $`\nu(\gamma) = -\omega(\gamma)`, so that for every bound $`C` only finitely
many classes with nonzero coefficient have area greater than $`-C`. It is graded by
{name}`PeriodGroup.degree`.
-/
abbrev NovikovRing [Zero R] : Type _ :=
  NovikovSeries R (PeriodGroup ω c) (-area ω c)

namespace NovikovRing

variable {R ω c}

section Semiring

variable [Semiring R]

/-- There are no nonzero Floer Novikov series of odd degree. -/
theorem gradeBy_degree_eq_bot_of_odd {k : ℤ} (hk : Odd k) :
    NovikovSeries.gradeBy R (-area ω c) (degree ω c) k = ⊥ :=
  NovikovSeries.gradeBy_eq_bot fun ⟨γ, hγ⟩ =>
    Int.not_even_iff_odd.2 hk (hγ ▸ even_degree ω c γ)

section ChernZero

variable (h : ∀ s, c s = 0)
include h

/-- If the first Chern number vanishes on spherical classes, every Floer Novikov series has
degree $`0`. -/
theorem gradeBy_degree_zero_eq_top_of_chern_eq_zero :
    NovikovSeries.gradeBy R (-area ω c) (degree ω c) 0 = ⊤ :=
  NovikovSeries.gradeBy_eq_top fun γ => by rw [degree_apply, chern_eq_zero h, mul_zero]

/-- If the first Chern number vanishes on spherical classes, there are no nonzero Floer Novikov
series of nonzero degree. -/
theorem gradeBy_degree_eq_bot_of_chern_eq_zero {k : ℤ} (hk : k ≠ 0) :
    NovikovSeries.gradeBy R (-area ω c) (degree ω c) k = ⊥ :=
  NovikovSeries.gradeBy_eq_bot fun ⟨γ, hγ⟩ =>
    hk (by rw [← hγ, degree_apply, chern_eq_zero h, mul_zero])

end ChernZero

section KerLE

variable (hker : c.ker ≤ ω.ker)
include hker

/-- If every spherical class with vanishing first Chern number has vanishing area, for instance
for a spherically monotone pair, a Floer Novikov series of the degree of {lean}`γ` is the monomial
$`a_{\gamma} e^{\gamma}`. -/
theorem eq_single_of_mem_gradeBy_degree {γ : PeriodGroup ω c} {a : NovikovRing R ω c}
    (ha : a ∈ NovikovSeries.gradeBy R (-area ω c) (degree ω c) (degree ω c γ)) :
    a = NovikovSeries.single γ (a.coeff γ) :=
  NovikovSeries.eq_single_of_mem_gradeBy (degree_injective_iff.2 (chern_injective_iff.2 hker)) ha

/-- If every spherical class with vanishing first Chern number has vanishing area, for instance
for a spherically monotone pair, the homogeneous Floer Novikov series span exactly the finitely
supported series, that is, the image of the group ring $`R[\Gamma]`
({name}`TauCeti.NovikovSeries.mem_range_ofFinsupp_iff`). -/
theorem mem_iSup_gradeBy_degree_iff {a : NovikovRing R ω c} :
    a ∈ ⨆ k, NovikovSeries.gradeBy R (-area ω c) (degree ω c) k ↔ a.support.Finite :=
  NovikovSeries.mem_iSup_gradeBy_iff fun _ =>
    ((subsingleton_singleton.preimage
      (degree_injective_iff.2 (chern_injective_iff.2 hker))).finite.image _).bddAbove

end KerLE

/-- *The Floer Novikov ring is internally graded only in the degenerate cases.* For nontrivial
coefficients, the Floer Novikov ring is the internal direct sum of its homogeneous pieces exactly
when the symplectic area or the first Chern number vanishes on the spherical classes. Otherwise some
class has positive area and nonzero Chern number, and its geometric series meets infinitely many
degrees; the ring is then only the completion of the sum of its homogeneous pieces, each series
being the convergent sum of its homogeneous components
({name (scope := "TauCeti.RingTheory.NovikovSeries.HomogeneousComponents")}`TauCeti.NovikovSeries.hasSum_gradeProj`).
-/
theorem isInternal_gradeBy_degree_iff [Nontrivial R] :
    DirectSum.IsInternal (NovikovSeries.gradeBy R (-area ω c) (degree ω c)) ↔ ω = 0 ∨ c = 0 := by
  rw [NovikovSeries.isInternal_gradeBy_iff_eq_zero_or_eq_zero, neg_eq_zero, area_eq_zero_iff,
    degree_eq_zero_iff]

end Semiring

section Monotone

variable [Zero R] {τ : ℝ} (h : ∀ s, ω s = τ * c s)
include h

/-- For a positively monotone pair, a coefficient function on the period group satisfies the
Novikov condition of the Floer Novikov ring exactly when the degrees of its support are bounded
above. -/
theorem forall_finite_lt_iff_bddAbove_degree (hτ : 0 < τ) (g : PeriodGroup ω c → R) :
    (∀ C : ℝ, {γ | g γ ≠ 0 ∧ (-area ω c) γ < C}.Finite) ↔
      BddAbove (degree ω c '' support g) := by
  -- On the period group `-area = -(τ / 2) • degree`.
  have hval (γ : PeriodGroup ω c) : (-area ω c) γ = -(τ / 2) * degree ω c γ := by
    rw [AddMonoidHom.neg_apply, area_eq_mul_chern h, degree_apply]
    push_cast
    ring
  refine ⟨fun hg => ?_, fun ⟨D, hD⟩ C => ?_⟩
  · obtain ⟨D, hD⟩ := ((hg 0).image (degree ω c)).bddAbove
    refine ⟨max D 0, ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    by_cases hpos : 0 < degree ω c γ
    · refine le_max_of_le_left (hD ⟨γ, ⟨hγ, ?_⟩, rfl⟩)
      rw [hval]
      have : (0 : ℝ) < degree ω c γ := by exact_mod_cast hpos
      nlinarith
    · exact le_max_of_le_right (not_lt.1 hpos)
  · -- The support below `C` has degrees in `[⌊-2C/τ⌋, D]`, a finite set of integers.
    refine ((finite_Icc ⌊-(2 * C / τ)⌋ D).preimage
      (degree_injective_of_area_eq_mul_chern h).injOn).subset ?_
    rintro γ ⟨hγ, hC⟩
    refine ⟨Int.floor_le_iff.2 ?_, hD ⟨γ, hγ, rfl⟩⟩
    rw [hval] at hC
    have hdeg : -(2 * C / τ) < degree ω c γ := by
      rw [neg_lt, lt_div_iff₀ hτ]
      linarith
    linarith

/-- For a positively monotone pair, the degrees of the support of a Floer Novikov series are
bounded above. -/
theorem bddAbove_degree_image_support (hτ : 0 < τ) (a : NovikovRing R ω c) :
    BddAbove (degree ω c '' a.support) := by
  have hsupp : a.support = support a.coeff :=
    Set.ext fun _ => NovikovSeries.mem_support.trans Function.mem_support.symm
  rw [hsupp]
  exact (forall_finite_lt_iff_bddAbove_degree h hτ a.coeff).1 a.finite_lt

end Monotone

/-- *When the Floer Novikov ring is a field.* For spherical classes forming a commutative group,
the Floer Novikov ring is a field exactly when the coefficient ring is a field and the symplectic
area is injective on the period group ({name}`TauCeti.NovikovSeries.isField_iff` for the valuation
$`-\omega`). -/
theorem isField_iff {S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ} [CommRing R] :
    IsField (NovikovRing R ω c) ↔ IsField R ∧ Injective (area ω c) := by
  rw [NovikovSeries.isField_iff]
  refine and_congr_right' ⟨fun h γ γ' hγ ↦ h ?_, fun h γ γ' hγ ↦ h (by simpa using hγ)⟩
  rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hγ]

end NovikovRing

end TauCeti.Floer
