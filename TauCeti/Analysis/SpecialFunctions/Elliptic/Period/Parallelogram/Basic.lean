/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Algebra.BigOperators.Finprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Period parallelograms

For a period pair $`L = (\omega_1, \omega_2)` and a corner $`a : \mathbb{C}`, the *period
parallelogram* {forward_lean (ns := PeriodPair)}`(L : PeriodPair).periodParallelogram a` is the
half-open parallelogram $`\{a + s \omega_1 + t \omega_2 : 0 \le s < 1,\ 0 \le t < 1\}`, the
translate by $`a` of Mathlib's fundamental domain
{forward_lean (ns := PeriodPair)}`ZSpan.fundamentalDomain (L : PeriodPair).basis` of the lattice
{forward_lean (ns := PeriodPair)}`(L : PeriodPair).lattice`. Because it is half-open, every point of
$`\mathbb{C}` is congruent modulo {forward_lean (ns := PeriodPair)}`(L : PeriodPair).lattice` to
exactly one of its points. Sums over it therefore count each class modulo the lattice once, which is
how the zeros, poles and residues of an elliptic function are counted (Whittaker–Watson, _A Course
of Modern Analysis_, §20.11, p. 430; Stein–Shakarchi, _Complex Analysis_, Chapter 9, §1, pp.
262–265).

## Main results

* {forward}`PeriodPair.basis_repr_ofReal_mul_add_ofReal_mul`: the coordinates of
  $`s \omega_1 + t \omega_2` in the basis $`(\omega_1, \omega_2)` are $`s` and $`t`.
* {forward}`PeriodPair.eq_basis_repr_mul_add`: conversely, every $`z` is $`s \omega_1 + t \omega_2`
  for its coordinates $`s` and $`t`.
* {forward}`PeriodPair.mem_periodParallelogram_iff_exists`: the points of the parallelogram are the
  $`a + s \omega_1 + t \omega_2` with $`s, t \in [0, 1)`.
* {forward}`PeriodPair.existsUnique_add_mem_periodParallelogram`: every point has exactly one
  lattice translate in the parallelogram (Stein–Shakarchi, Proposition 9.1.1 (ii), p. 264).
* {forward}`PeriodPair.bijOn_add_fract_sub_periodParallelogram`: reduction modulo the lattice maps
  any period parallelogram bijectively onto any other.
* {forward}`PeriodPair.finite_support_divisor_inter_periodParallelogram`: the divisor of a function
  on $`\mathbb{C}` has finite support in a period parallelogram, so a meromorphic function that is
  not locally zero has finitely many zeros and poles there (Whittaker–Watson §20.12 (I), (II), p.
  431).
* {forward}`PeriodPair.finsum_mem_periodParallelogram_eq`: the sum over the parallelogram of a
  quantity with every lattice vector as period does not depend on the corner.
* {forward}`PeriodPair.finsum_mem_periodParallelogram_intCast_mul_sub_mem_lattice`: for an integer
  weight periodic under the lattice, the weighted sums of the points of two period parallelograms
  differ by a lattice vector.
-/

public section

open Set
open scoped Pointwise

namespace PeriodPair

variable (L : PeriodPair)

/-- The half-open *period parallelogram* of {lean}`L` with corner {lean}`a`: the points $`z` whose
coordinates of $`z - a` given by {name}`Module.Basis.repr` of {lean}`L.basis` in the basis
$`(\omega_1, \omega_2)` both lie in $`[0, 1)`, that is,
$`\{a + s \omega_1 + t \omega_2 : 0 \le s < 1,\ 0 \le t < 1\}`
({forward}`PeriodPair.mem_periodParallelogram_iff_exists`). -/
def periodParallelogram (a : ℂ) : Set ℂ :=
  {z | ∀ i, L.basis.repr (z - a) i ∈ Ico (0 : ℝ) 1}

variable {L}

/-- Membership in the period parallelogram, unfolded to the coordinates of $`z - a`. -/
theorem mem_periodParallelogram {a z : ℂ} :
    z ∈ L.periodParallelogram a ↔ ∀ i, L.basis.repr (z - a) i ∈ Ico (0 : ℝ) 1 :=
  Iff.rfl

/-- A point lies in the period parallelogram with corner {lean}`a` exactly when its difference with
{lean}`a` lies in Mathlib's fundamental domain of the basis $`(\omega_1, \omega_2)`. -/
theorem mem_periodParallelogram_iff_sub_mem_fundamentalDomain {a z : ℂ} :
    z ∈ L.periodParallelogram a ↔ z - a ∈ ZSpan.fundamentalDomain L.basis :=
  (ZSpan.mem_fundamentalDomain L.basis).symm

/-- The coordinates of $`s \omega_1 + t \omega_2` in the basis $`(\omega_1, \omega_2)` are {lean}`s`
and {lean}`t`. -/
theorem basis_repr_ofReal_mul_add_ofReal_mul (s t : ℝ) :
    L.basis.repr ((s : ℂ) * L.ω₁ + t * L.ω₂) = Finsupp.single 0 s + Finsupp.single 1 t := by
  rw [← L.basis_zero, ← L.basis_one, ← Complex.real_smul, ← Complex.real_smul, map_add,
    map_smul, map_smul, L.basis.repr_self, L.basis.repr_self, Finsupp.smul_single_one,
    Finsupp.smul_single_one]

/-- Every complex number is $`s \omega_1 + t \omega_2` for its coordinates $`s`, $`t` in the basis
$`(\omega_1, \omega_2)`. -/
theorem eq_basis_repr_mul_add (z : ℂ) :
    z = (L.basis.repr z 0 : ℂ) * L.ω₁ + (L.basis.repr z 1 : ℂ) * L.ω₂ := by
  have h := L.basis.sum_repr z
  rw [Fin.sum_univ_two, L.basis_zero, L.basis_one, Complex.real_smul, Complex.real_smul] at h
  exact h.symm

/-- The points of the period parallelogram with corner {lean}`a` are the
$`a + s \omega_1 + t \omega_2` with $`0 \le s < 1` and $`0 \le t < 1`. -/
theorem mem_periodParallelogram_iff_exists {a z : ℂ} :
    z ∈ L.periodParallelogram a ↔
      ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, z = a + s * L.ω₁ + t * L.ω₂ := by
  refine ⟨fun h => ⟨_, h 0, _, h 1, ?_⟩, ?_⟩
  · linear_combination eq_basis_repr_mul_add (z - a)
  · rintro ⟨s, hs, t, ht, rfl⟩ i
    rw [add_assoc, add_sub_cancel_left, basis_repr_ofReal_mul_add_ofReal_mul]
    fin_cases i <;> simpa

/-- Moving a point and the corner by the same vector preserves membership. -/
@[simp]
theorem add_mem_periodParallelogram_add_iff {a b z : ℂ} :
    z + b ∈ L.periodParallelogram (a + b) ↔ z ∈ L.periodParallelogram a := by
  simp [mem_periodParallelogram]

/-- Two points of a period parallelogram that differ by a lattice vector are equal. -/
theorem eq_of_mem_periodParallelogram_of_sub_mem_lattice {a z w : ℂ}
    (hz : z ∈ L.periodParallelogram a) (hw : w ∈ L.periodParallelogram a)
    (hzw : z - w ∈ L.lattice) : z = w := by
  rw [mem_periodParallelogram_iff_sub_mem_fundamentalDomain, ← ZSpan.fract_eq_self] at hz hw
  have h : ZSpan.fract L.basis (z - a) = ZSpan.fract L.basis (w - a) := by
    rw [ZSpan.fract_eq_fract, ← L.lattice_eq_span_range_basis]
    convert neg_mem hzw using 1
    ring
  rw [hz, hw] at h
  exact sub_left_injective h

section

variable (L)

/-- The period parallelogram with corner $`0` is Mathlib's fundamental domain of the basis
$`(\omega_1, \omega_2)`. -/
theorem periodParallelogram_zero :
    L.periodParallelogram 0 = ZSpan.fundamentalDomain L.basis := by
  ext z
  simp [mem_periodParallelogram_iff_sub_mem_fundamentalDomain]

/-- Translating a period parallelogram by {lean}`b` moves its corner by {lean}`b`. -/
@[simp]
theorem vadd_periodParallelogram (a b : ℂ) :
    b +ᵥ L.periodParallelogram a = L.periodParallelogram (b + a) := by
  ext z
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, ← add_mem_periodParallelogram_add_iff (b := b),
    neg_add_cancel_comm, add_comm a]

/-- The corner of a period parallelogram belongs to it. -/
@[simp]
theorem self_mem_periodParallelogram (a : ℂ) : a ∈ L.periodParallelogram a := by
  simp [mem_periodParallelogram]

/-- A period parallelogram is bounded. -/
theorem isBounded_periodParallelogram (a : ℂ) :
    Bornology.IsBounded (L.periodParallelogram a) := by
  have h := L.vadd_periodParallelogram 0 a
  rw [add_zero, periodParallelogram_zero] at h
  rw [← h]
  exact (ZSpan.fundamentalDomain_isBounded L.basis).vadd a

/-- The point $`a + \operatorname{fract}(z - a)` is the representative of {lean}`z` in the period
parallelogram with corner {lean}`a`, where {name}`ZSpan.fract` reduces modulo the lattice into the
fundamental domain. -/
theorem add_fract_sub_mem_periodParallelogram (a z : ℂ) :
    a + ZSpan.fract L.basis (z - a) ∈ L.periodParallelogram a := by
  rw [mem_periodParallelogram_iff_sub_mem_fundamentalDomain, add_sub_cancel_left]
  exact ZSpan.fract_mem_fundamentalDomain L.basis (z - a)

/-- The representative $`a + \operatorname{fract}(z - a)` of {lean}`z` in the period parallelogram
with corner {lean}`a` differs from {lean}`z` by a lattice vector. -/
theorem add_fract_sub_sub_mem_lattice (a z : ℂ) :
    a + ZSpan.fract L.basis (z - a) - z ∈ L.lattice := by
  rw [ZSpan.fract_apply, L.lattice_eq_span_range_basis]
  convert neg_mem (ZSpan.floor L.basis (z - a)).property using 1
  ring

/-- Every point of $`\mathbb{C}` has exactly one lattice translate in the period parallelogram with
corner {lean}`a` (Stein–Shakarchi, Proposition 9.1.1 (ii), p. 264). -/
theorem existsUnique_add_mem_periodParallelogram (a z : ℂ) :
    ∃! l : L.lattice, z + l ∈ L.periodParallelogram a := by
  rw [lattice_eq_span_range_basis]
  refine (existsUnique_congr fun l => ?_).mpr
    (ZSpan.exist_unique_vadd_mem_fundamentalDomain L.basis (z - a))
  rw [mem_periodParallelogram_iff_sub_mem_fundamentalDomain, Submodule.vadd_def, vadd_eq_add,
    add_sub_right_comm, add_comm (z - a)]

/-- Reduction modulo the lattice into the period parallelogram with corner {lean}`b` maps the period
parallelogram with corner {lean}`a` bijectively onto it. -/
theorem bijOn_add_fract_sub_periodParallelogram (a b : ℂ) :
    BijOn (fun z => b + ZSpan.fract L.basis (z - b)) (L.periodParallelogram a)
      (L.periodParallelogram b) := by
  refine ⟨fun z _ => L.add_fract_sub_mem_periodParallelogram b z, fun z hz w hw hzw => ?_,
    fun w _ => ⟨_, L.add_fract_sub_mem_periodParallelogram a w, ?_⟩⟩
  · refine eq_of_mem_periodParallelogram_of_sub_mem_lattice hz hw ?_
    convert sub_mem (L.add_fract_sub_sub_mem_lattice b w) (L.add_fract_sub_sub_mem_lattice b z)
      using 1
    simp only at hzw
    rw [hzw]
    ring
  · refine eq_of_mem_periodParallelogram_of_sub_mem_lattice
      (L.add_fract_sub_mem_periodParallelogram b _) ‹_› ?_
    convert add_mem (L.add_fract_sub_sub_mem_lattice b (a + ZSpan.fract L.basis (w - a)))
      (L.add_fract_sub_sub_mem_lattice a w) using 1
    ring

/-- The divisor of a function on $`\mathbb{C}` is supported at finitely many points of a period
parallelogram. For a meromorphic function that does not vanish identically near any point, these
are its zeros and poles in the parallelogram; otherwise the divisor may vanish at such points
(for instance it is $`0` for the zero function, and for a non-meromorphic function). -/
theorem finite_support_divisor_inter_periodParallelogram {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℂ → E) (a : ℂ) :
    (Function.support (MeromorphicOn.divisor f univ) ∩ L.periodParallelogram a).Finite := by
  rw [inter_comm]
  exact MeromorphicOn.divisor_finite_inter_support (L.isBounded_periodParallelogram a)
    (subset_univ _)

end

/-- A sum over the period parallelogram of a quantity with every lattice vector as period does
not depend on the corner. No finiteness is assumed: if the support in one parallelogram is
infinite, so is the support in the other, and both sums are $`0`. -/
theorem finsum_mem_periodParallelogram_eq {M : Type*} [AddCommMonoid M] {g : ℂ → M}
    (hg : ∀ l ∈ L.lattice, Function.Periodic g l) (a b : ℂ) :
    ∑ᶠ z ∈ L.periodParallelogram a, g z = ∑ᶠ z ∈ L.periodParallelogram b, g z :=
  finsum_mem_eq_of_bijOn _ (L.bijOn_add_fract_sub_periodParallelogram a b) fun z _ => by
    simpa using (hg _ (L.add_fract_sub_sub_mem_lattice b z) z).symm

/-- *Changing the corner of a period parallelogram.* If an integer weight {lean}`D` is periodic
under the lattice, then the weighted sums $`\sum D(z)\, z` over the period parallelograms with
corners {lean}`a` and {lean}`b` differ by a lattice vector. If {lean}`D` has infinitely many nonzero
values in a period parallelogram, both sums are $`0` by the convention for infinite sums
{name}`finsum`. -/
theorem finsum_mem_periodParallelogram_intCast_mul_sub_mem_lattice {D : ℂ → ℤ}
    (hD : ∀ l ∈ L.lattice, Function.Periodic D l) (a b : ℂ) :
    (∑ᶠ z ∈ L.periodParallelogram a, (D z : ℂ) * z) -
      ∑ᶠ z ∈ L.periodParallelogram b, (D z : ℂ) * z ∈ L.lattice := by
  -- `φ z = b + fract (z - b)` maps `P(a)` bijectively onto `P(b)`, moving `z` by a lattice vector.
  set φ : ℂ → ℂ := fun z ↦ b + ZSpan.fract L.basis (z - b)
  have hφ (z : ℂ) : φ z - z ∈ L.lattice := L.add_fract_sub_sub_mem_lattice b z
  rw [← finsum_mem_eq_of_bijOn φ (L.bijOn_add_fract_sub_periodParallelogram a b)
    (g := fun z ↦ (D z : ℂ) * z) fun z _ ↦ by
      rw [← sub_add_cancel (φ z) z, add_comm (φ z - z), hD _ (hφ z)]]
  simp only [add_sub_cancel]
  by_cases hfin : (Function.support D ∩ L.periodParallelogram a).Finite
  swap
  · -- Both sums have infinite support, since `h = id` and `h = φ` vanish at most once on `P(a)`.
    have hinf {h : ℂ → ℂ} (hh : (h ⁻¹' {0} ∩ L.periodParallelogram a).Subsingleton) :
        (L.periodParallelogram a ∩ Function.support (fun z ↦ (D z : ℂ) * h z)).Infinite := by
      refine Set.Infinite.mono ?_ (Set.Infinite.sdiff hfin hh.finite)
      rintro z ⟨⟨hDz, hz⟩, h0⟩
      exact ⟨hz, mul_ne_zero (by exact_mod_cast hDz) fun h0' ↦ h0 ⟨h0', hz⟩⟩
    rw [finsum_mem_eq_zero_of_infinite (hinf (h := fun z ↦ z) fun z hz w hw ↦ hz.1.trans hw.1.symm),
      finsum_mem_eq_zero_of_infinite (hinf (h := φ) fun z hz w hw ↦
        (L.bijOn_add_fract_sub_periodParallelogram a b).injOn hz.2 hw.2 (hz.1.trans hw.1.symm)),
      sub_zero]
    exact zero_mem _
  rw [TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun _ _ h ↦ by simp [h]) hfin,
    TauCeti.finsum_mem_eq_sum_of_support_inter_finite (fun _ _ h ↦ by simp [h]) hfin,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun z _ ↦ ?_
  have := Submodule.smul_mem _ (D z) (Submodule.neg_mem _ (hφ z))
  rw [zsmul_eq_mul, neg_sub] at this
  simpa only [mul_sub] using this

end PeriodPair
