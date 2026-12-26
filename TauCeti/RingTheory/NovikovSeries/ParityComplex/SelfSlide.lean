/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.ParityComplex.BasisChange
public import TauCeti.RingTheory.NovikovSeries.SelfSlide
import scripts.DocRoles

set_option doc.verso true

/-!
# The parity torsion and the zeta factor of a self-slide

Let $`D` be an index-graded matrix of Novikov series on the deck group $`H`, for an even index
character $`\psi`, an additive homomorphism from $`H` to $`\mathbb{Z}`,, with $`D \cdot D = 0`, and
let $`\tau(D)` be the torsion of its finite parity complex over the Novikov series $`\Lambda` on
$`K = \ker \psi` ({name}`TauCeti.NovikovSeries.parityComplexTorsion`). A *self-slide* (a Type II
slide) of a generator $`a` is a handle slide of $`a` over its own translates by the multiples of a
deck class $`h \in K` of positive period. It changes the basis by multiplying $`a` by a principal
unit $`x = 1 + a_1 e^h + a_2 e^{2h} + \cdots` of $`\Lambda`, supported on the multiples of $`h`, and
so replaces $`D` by $`P_x \cdot D \cdot P_{x^{-1}}`, where
$`P_u = \operatorname{diagonal}(\operatorname{mulSingle}(a, u))`
({name}`Matrix.diagonal`, {name}`Pi.mulSingle`). The parity torsion is multiplied by $`x` when
$`a` has even degree and by $`x^{-1}` when it has odd degree
({name}`TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_of_even`,
{name}`TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_of_odd`).

The zeta function changes at the same event by a principal unit $`y`, also supported on the
multiples of $`h`, and the product of torsion and zeta function is unchanged when $`y` cancels the
torsion factor: $`x \cdot y = 1` in even degree and $`y = x` in odd degree. This file proves this
cancellation to all orders from two inputs, following Hutchings:

* the leading coefficients agree: the $`h`-coefficient of $`y` is $`-a_1` in even degree and $`a_1`
  in odd degree, so that the ratio $`z = x \cdot y`, respectively $`z = x^{-1} \cdot y`, has no term
  in $`e^h`;
* the finite cyclic covers detect the higher coefficients: for a coordinate $`f`, an additive
  homomorphism from $`K` to $`\mathbb{Z}`, with $`f(h) = d > 0` and every $`k \ge 2`, the norm of
  $`z` over the subgroup $`\ker(\operatorname{castZMod}(f, d \cdot k))` of the cover of degree
  $`d \cdot k` agrees with $`1` below some cutoff strictly above $`N (k \cdot h)`.

Both are hypotheses here; in Hutchings's argument the first is a computation at the slide, and the
second comes from the covers, on which the lifted slides whose lift-index differences are not
divisible by $`k` join distinct generators and so change neither the torsion nor the zeta function.
Under these hypotheses $`z = 1`
({name}`TauCeti.NovikovSeries.mul_eq_one_of_forall_algebraNorm_mul_sub_one_mem_periodFiltration`),
and the torsion of the slid matrix times $`y` is the torsion of $`D`
({forward}`TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_even`,
{forward}`TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_odd`).
Multiplying by the zeta function $`\zeta` before the slide, the product $`\tau \cdot \zeta` after
the slide, with zeta function $`y \cdot \zeta`, equals $`\tau \cdot \zeta` before it. The identity
holds in every residue field of the reduced Artinian $`\Lambda`-algebra $`Q`, including those where
the parity complex is not acyclic and the torsion component is $`0`, with no division by the
torsion.

The same cancellation holds for the sign-refined parity torsion
({name}`TauCeti.NovikovSeries.signRefinedParityComplexTorsion`), which a self-slide multiplies by
the same factor $`x` or $`x^{-1}`, with no sign
({forward}`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_even`,
{forward}`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_odd`).
With the Type I slide formula
({name}`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_transvection_mul_mul_transvection`)
and the death and birth identities
({name}`TauCeti.NovikovSeries.exists_signRefinedParityComplexTorsion_mul_algebraMap_eq_of_cancel_odd`),
the sign-refined parity torsion has a formula at each kind of event of Hutchings' generic
one-parameter families: births and deaths of pairs, and handle slides of both types.

## Main results

* {forward}`TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_even`,
  {forward}`TauCeti.NovikovSeries.parityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_odd`: at
  a self-slide of a generator of even, respectively odd, degree, the zeta factor cancels the torsion
  factor.
* {forward}`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_even`,
  {forward}`TauCeti.NovikovSeries.signRefinedParityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_odd`:
  the same cancellation for the sign-refined parity torsion.

## References

* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002),
  §§3.4–3.5 (handle slides from a critical point to its own translates, Lemmas 3.7 and 3.8).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005) (the Floer–Novikov version).
* V. Turaev, _Introduction to combinatorial torsions_, Birkhäuser 2001, §I.18 (sign-refined
  torsions).
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

open Matrix

/-- If the torsion after an event is the torsion before it times a change factor {lean}`u`, and
{lean}`y` is inverse to {lean}`u`, then the torsion after the event times {lean}`y` is the torsion
before it. -/
private theorem mul_algebraMap_eq_of_eq_mul_algebraMap {R K : Type*} [CommRing R]
    [AddCommMonoid K] {N : K →+ ℝ} {Q : Type*} [CommRing Q] [Algebra (NovikovSeries R K N) Q]
    {τ τ' : Q} {u y : nonnegSubring R N} (hτ : τ' = τ * algebraMap _ Q (u : NovikovSeries R K N))
    (huy : u * y = 1) : τ' * algebraMap _ Q (y : NovikovSeries R K N) = τ := by
  rw [hτ, mul_assoc, ← _root_.map_mul]
  simp [← Subring.coe_mul, huy]

universe v

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ)
  {ι : Type v} [Fintype ι] [DecidableEq ι] {g : H} {deg : ι → ℤ}
  {D : Matrix ι ι (NovikovSeries R H N)} (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]
  {f : ψ.ker →+ ℤ} {d : ℕ} [NeZero d] {h : ψ.ker}
  {x : (nonnegSubring R (N.comp ψ.ker.subtype))ˣ} {y : nonnegSubring R (N.comp ψ.ker.subtype)}
  {a : ι}
  {hD' : ∀ i k, (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
      ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))) * D *
    diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
      ((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))))) i k ∈
      gradeBy R N ψ (deg i + 1 - deg k)}
  {hDD' : diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
      ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))) * D *
    diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
      ((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))) *
    (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
      ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))) * D *
    diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
      ((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))))) = 0}

omit [IsArtinianRing Q] [IsReduced Q] in
/-- The cancellation at a self-slide of a generator of even degree, for any torsion {lean}`τ` that
the slide multiplies by {lean}`x`: a principal unit {lean}`y` supported on the multiples of
{lean}`h`, with {lean}`h`-coefficient opposite to that of {lean}`x`, whose product with {lean}`x`
has trivial norms over the cyclic covers below the cutoffs, cancels the factor {lean}`x`. -/
private theorem mul_algebraMap_eq_of_eq_mul_algebraMap_of_selfSlide_of_even {τ τ' : Q}
    (hτ : τ' = τ * algebraMap _ Q ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
      NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))
    (hh : f h = d) (hpos : 0 < N h)
    (hx : (x : nonnegSubring R (N.comp ψ.ker.subtype)) - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hy : y - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hxs : ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
      NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
        (AddSubgroup.zmultiples h : Set ψ.ker))
    (hys : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
      (AddSubgroup.zmultiples h : Set ψ.ker))
    (hfirst : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h =
      -((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N ↑(k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype))
        (((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
          NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * y) - 1 ∈
          periodFiltration R ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype)
            C) :
    τ' * algebraMap _ Q (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) = τ := by
  have hpos' : 0 < (N.comp ψ.ker.subtype) h := by
    simpa only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] using hpos
  exact mul_algebraMap_eq_of_eq_mul_algebraMap hτ
    (mul_eq_one_of_forall_algebraNorm_mul_sub_one_mem_periodFiltration hh hpos' hx hy hxs hys
      hfirst (by simpa only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] using hcut))

omit [IsArtinianRing Q] [IsReduced Q] in
/-- The cancellation at a self-slide of a generator of odd degree, for any torsion {lean}`τ` that
the slide multiplies by $`x^{-1}`: a principal unit {lean}`y` supported on the multiples of
{lean}`h`, with the same {lean}`h`-coefficient as {lean}`x`, whose product with $`x^{-1}` has
trivial norms over the cyclic covers below the cutoffs, cancels the factor $`x^{-1}`. -/
private theorem mul_algebraMap_eq_of_eq_mul_algebraMap_of_selfSlide_of_odd {τ τ' : Q}
    (hτ : τ' = τ * algebraMap _ Q ((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
      NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))
    (hh : f h = d) (hpos : 0 < N h)
    (hx : (x : nonnegSubring R (N.comp ψ.ker.subtype)) - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hy : y - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hxs : ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
      NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
        (AddSubgroup.zmultiples h : Set ψ.ker))
    (hys : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
      (AddSubgroup.zmultiples h : Set ψ.ker))
    (hfirst : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h =
      ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N ↑(k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype))
        (((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
          NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * y) - 1 ∈
          periodFiltration R ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype)
            C) :
    τ' * algebraMap _ Q (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) = τ := by
  have hpos' : 0 < (N.comp ψ.ker.subtype) h := by
    simpa only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] using hpos
  exact mul_algebraMap_eq_of_eq_mul_algebraMap hτ
    (mul_eq_one_of_forall_algebraNorm_mul_sub_one_mem_periodFiltration hh hpos'
      (Ideal.mem_principalUnitGroup.1 (inv_mem (Ideal.mem_principalUnitGroup.2 hx))) hy
      (support_coe_inv_subset hx hxs) hys
      (by rw [coeff_coe_inv_of_support_subset_zmultiples hpos' hx hxs, neg_neg, hfirst])
      (by simpa only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] using hcut))

/-- *Self-slides at a generator of even degree.* Multiplying a generator {lean}`a` of even degree by
a principal unit {lean}`x` of the Novikov series on $`\ker \psi` supported on the multiples of a
class {lean}`h` of positive period multiplies the parity torsion by {lean}`x`. A principal unit
{lean}`y` supported on these multiples, with {lean}`h`-coefficient opposite to that of {lean}`x`,
cancels this factor if, for a coordinate {lean}`f` with $`f(h) = d > 0` and every $`k \ge 2`, the
norm of $`x \cdot y` over the cyclic cover of degree $`d \cdot k` agrees with $`1` below a cutoff
strictly above $`N (k \cdot h)`. -/
theorem parityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_even (ha : Even (deg a))
    (hh : f h = d) (hpos : 0 < N h)
    (hx : (x : nonnegSubring R (N.comp ψ.ker.subtype)) - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hy : y - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hxs : ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
      NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
        (AddSubgroup.zmultiples h : Set ψ.ker))
    (hys : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
      (AddSubgroup.zmultiples h : Set ψ.ker))
    (hfirst : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h =
      -((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N ↑(k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype))
        (((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
          NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * y) - 1 ∈
          periodFiltration R ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype)
            C) :
    parityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
          ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
            NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
            ((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
              NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))))) hg hψ hD' hDD' Q *
        algebraMap _ Q (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q :=
  mul_algebraMap_eq_of_eq_mul_algebraMap_of_selfSlide_of_even ψ Q
    (parityComplexTorsion_diagonal_mulSingle_of_even ψ hg hψ hD hDD Q (by simp [← Subring.coe_mul])
      ha) hh hpos hx hy hxs hys hfirst hcut

/-- *Self-slides at a generator of odd degree.* Multiplying a generator {lean}`a` of odd degree by a
principal unit {lean}`x` of the Novikov series on $`\ker \psi` supported on the multiples of a class
{lean}`h` of positive period multiplies the parity torsion by $`x^{-1}`. A principal unit {lean}`y`
supported on these multiples, with the same {lean}`h`-coefficient as {lean}`x`, cancels this factor
if, for a coordinate {lean}`f` with $`f(h) = d > 0` and every $`k \ge 2`, the norm of
$`x^{-1} \cdot y` over the cyclic cover of degree $`d \cdot k` agrees with $`1` below a cutoff
strictly above $`N (k \cdot h)`. -/
theorem parityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_odd (ha : Odd (deg a))
    (hh : f h = d) (hpos : 0 < N h)
    (hx : (x : nonnegSubring R (N.comp ψ.ker.subtype)) - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hy : y - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hxs : ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
      NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
        (AddSubgroup.zmultiples h : Set ψ.ker))
    (hys : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
      (AddSubgroup.zmultiples h : Set ψ.ker))
    (hfirst : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h =
      ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N ↑(k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype))
        (((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
          NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * y) - 1 ∈
          periodFiltration R ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype)
            C) :
    parityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
          ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
            NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
            ((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
              NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))))) hg hψ hD' hDD' Q *
        algebraMap _ Q (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) =
      parityComplexTorsion ψ g deg D hg hψ hD hDD Q :=
  mul_algebraMap_eq_of_eq_mul_algebraMap_of_selfSlide_of_odd ψ Q
    (parityComplexTorsion_diagonal_mulSingle_of_odd ψ hg hψ hD hDD Q (by simp [← Subring.coe_mul])
      ha) hh hpos hx hy hxs hys hfirst hcut

/-- *Self-slides and the sign-refined torsion, even degree.* Multiplying a generator {lean}`a` of
even degree by a principal unit {lean}`x` of the Novikov series on $`\ker \psi` supported on the
multiples of a class {lean}`h` of positive period multiplies the sign-refined parity torsion by
{lean}`x`. A principal unit {lean}`y` supported on these multiples, with {lean}`h`-coefficient
opposite to that of {lean}`x`, cancels this factor if, for a coordinate {lean}`f` with
$`f(h) = d > 0` and every $`k \ge 2`, the norm of $`x \cdot y` over the cyclic cover of degree
$`d \cdot k` agrees with $`1` below a cutoff strictly above $`N (k \cdot h)`. -/
theorem signRefinedParityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_even
    (ha : Even (deg a))
    (hh : f h = d) (hpos : 0 < N h)
    (hx : (x : nonnegSubring R (N.comp ψ.ker.subtype)) - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hy : y - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hxs : ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
      NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
        (AddSubgroup.zmultiples h : Set ψ.ker))
    (hys : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
      (AddSubgroup.zmultiples h : Set ψ.ker))
    (hfirst : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h =
      -((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N ↑(k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype))
        (((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
          NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * y) - 1 ∈
          periodFiltration R ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype)
            C) :
    signRefinedParityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
          ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
            NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
            ((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
              NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))))) hg hψ hD' hDD' Q *
        algebraMap _ Q (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q :=
  mul_algebraMap_eq_of_eq_mul_algebraMap_of_selfSlide_of_even ψ Q
    (signRefinedParityComplexTorsion_diagonal_mulSingle_of_even ψ hg hψ hD hDD Q
      (by simp [← Subring.coe_mul]) ha) hh hpos hx hy hxs hys hfirst hcut

/-- *Self-slides and the sign-refined torsion, odd degree.* Multiplying a generator {lean}`a` of odd
degree by a principal unit {lean}`x` of the Novikov series on $`\ker \psi` supported on the
multiples of a class {lean}`h` of positive period multiplies the sign-refined parity torsion by
$`x^{-1}`. A principal unit {lean}`y` supported on these multiples, with the same
{lean}`h`-coefficient as {lean}`x`, cancels this factor if, for a coordinate {lean}`f` with
$`f(h) = d > 0` and every $`k \ge 2`, the norm of $`x^{-1} \cdot y` over the cyclic cover of degree
$`d \cdot k` agrees with $`1` below a cutoff strictly above $`N (k \cdot h)`. -/
theorem signRefinedParityComplexTorsion_diagonal_mulSingle_mul_algebraMap_of_odd
    (ha : Odd (deg a))
    (hh : f h = d) (hpos : 0 < N h)
    (hx : (x : nonnegSubring R (N.comp ψ.ker.subtype)) - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hy : y - 1 ∈ posIdeal R (N.comp ψ.ker.subtype))
    (hxs : ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
      NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
        (AddSubgroup.zmultiples h : Set ψ.ker))
    (hys : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).support ⊆
      (AddSubgroup.zmultiples h : Set ψ.ker))
    (hfirst : (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h =
      ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
        NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)).coeff h)
    (hcut : ∀ k : ℕ, 2 ≤ k → ∃ C > N ↑(k • h),
      Algebra.norm (NovikovSeries R (f.castZMod (d * k)).ker
        ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype))
        (((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
          NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) * y) - 1 ∈
          periodFiltration R ((N.comp ψ.ker.subtype).comp (f.castZMod (d * k)).ker.subtype)
            C) :
    signRefinedParityComplexTorsion ψ g deg
        (diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
          ((x : nonnegSubring R (N.comp ψ.ker.subtype)) :
            NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))) * D *
          diagonal (Pi.mulSingle a (algebraMap _ (NovikovSeries R H N)
            ((↑x⁻¹ : nonnegSubring R (N.comp ψ.ker.subtype)) :
              NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))))) hg hψ hD' hDD' Q *
        algebraMap _ Q (y : NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) =
      signRefinedParityComplexTorsion ψ g deg D hg hψ hD hDD Q :=
  mul_algebraMap_eq_of_eq_mul_algebraMap_of_selfSlide_of_odd ψ Q
    (signRefinedParityComplexTorsion_diagonal_mulSingle_of_odd ψ hg hψ hD hDD Q
      (by simp [← Subring.coe_mul]) ha) hh hpos hx hy hxs hys hfirst hcut

end TauCeti.NovikovSeries
