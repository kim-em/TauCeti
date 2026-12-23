/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.PrimaryReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Depth

import TauCeti.Algebra.Group.Primary.Card
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.GroupTheory.Index.PrimaryComponent
import TauCeti.GroupTheory.Index.Map
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.LeadingTerm
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import scripts.DocRoles

set_option doc.verso true

/-!
# The local cokernel of an isogeny at a finite place

Let $`A` be a Dedekind domain with fraction field $`F`, let $`u` be a height-one prime of $`A` with
finite residue field, and let $`f : E_1 \to E_2` be a morphism of elliptic curves over the
completion $`F_u` whose degree $`n` is nonzero in $`A`, with $`O_u` the ring of integers of $`F_u`.
The local factor of $`f` in Cassels' proof that the Birch–Swinnerton-Dyer quotient is an isogeny
invariant is the ratio

$`z(f) = \#(E_2(F_u) / f E_1(F_u)) / \#E_1(F_u)[f]`.

This file shows that it is defined, and that its product with the local factor of the dual
isogeny $`\hat{f}` is the inverse of the normalised absolute value of $`n` at $`u`:

$`\#(E_2(F_u) / f E_1(F_u)) \cdot \#(E_1(F_u) / \hat{f} E_2(F_u)) = \#E_1(F_u)[f] \cdot \#E_2(F_u)[\hat{f}] \cdot \#(O_u / n O_u)`.

This holds also at the places dividing $`n`. Since $`\hat{f} \circ f` is multiplication by $`n`, the
ratios satisfy $`z(\hat{f}) \cdot z(f) = z([n])`
({name}`TauCeti.Isogeny.Hom.index_range_nsmul_mul_card_ker_mul_card_ker_dual`), and
$`z([n]) = \#(O_u / n O_u)` ({name}`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`).
At a place prime to $`n` the last factor is $`1`, so there the local factors of $`f` and $`\hat{f}`
are inverse. Finiteness of the cokernel comes from the same composite: the image of $`f` contains
$`n E_2(F_u)`, which has finite index.

At a place prime to $`n`, the ratio itself is carried by finite torsion. Write $`E(F_u)[n^{\infty}]`
for the $`n`-primary component of $`E(F_u)`, the points killed by a power of $`n`, which is finite.
Then

$`z(f) = \#E_2(F_u)[n^{\infty}] / \#E_1(F_u)[n^{\infty}]`.

Indeed $`E_2(F_u)` has a subgroup of finite index on which $`n` is bijective (the kernel of
reduction of a minimal model), so every point of $`E_2(F_u)` is divisible by $`n`, hence lies in the
image of $`f`, up to an element of $`E_2(F_u)[n^{\infty}]`; and the inverse image of
$`E_2(F_u)[n^{\infty}]` under $`f` is $`E_1(F_u)[n^{\infty}]`, since $`\hat{f} \circ f = [n]`.

At a place of good reduction prime to $`n`, the ratio is $`1`. Reduction identifies
$`E(F_u)[n^{\infty}]` with the $`n`-primary component of the reduced curve over the residue field
$`k`, and isogenous curves with good reduction have reductions with the same number of points over
$`k`, because their Frobenius traces agree. Finite groups of the same order have $`n`-primary
components of the same order, so $`\#(E_2(F_u) / f E_1(F_u)) = \#E_1(F_u)[f]`.

At every finite place, including those dividing $`n`, the ratio can be computed on the deep levels
of the formal groups. Let $`E_1` and $`E_2` be given by integral equations over $`O_u`, write
$`E_k(F_u)` for the image of the level $`\hat{E}(\mathfrak{m}_u^k)` of the formal group, and let
$`\varphi` be an isogeny with $`\varphi^*\omega_2 = c\,\omega_1`, over $`F_u` with $`2 \ne 0`. Then
for all large $`k`, with $`j = k + \operatorname{ord}(c)`,

$`\varphi(E_1,k(F_u)) = E_2,j(F_u)`, $`\varphi` is injective on $`E_1,k(F_u)`, and
$`[E_2(F_u) : \varphi E_1(F_u)] \cdot [E_1(F_u) : E_{1,k}(F_u)] = [E_2(F_u) : E_{2,j}(F_u)] \cdot \#E_1(F_u)[\varphi]`.

Near the point at infinity $`\varphi` divides the valuation of $`x` by $`v c^2`
({name}`TauCeti.Isogeny.exists_valuation_xCoord_pointMap_mul_sq`), and a level is cut out by the
valuation of $`x` ({name}`WeierstrassCurve.mem_formalPointFiltration_iff_valuation_xCoord`), so
$`\varphi(E_1,k) \subseteq E_2,j`; the dual, whose constant $`c'` satisfies $`c c' = n`, carries
$`E_2,j` back into $`E_1,(k+e) = n E_1,k`, where $`n O_u = \mathfrak{m}_u^e`, and the deep levels
have no $`n`-torsion. When the level indices are finite, this splits the local factor into the
differential constant, through $`[E_{2,k} : E_{2,j}] = |c|_u^{-1}` when $`c` is integral, and the
indices $`[E(F_u) : E_k(F_u)]` of the levels, which involve the nonsingular reduction and the
Tamagawa number (Silverman VII.6).

## Main results

* {forward}`TauCeti.Isogeny.Hom.finiteIndex_range_pointMapHom_of_degree_ne_zero`: the image of
  $`E_1(F_u)` has finite index in $`E_2(F_u)`.
* {forward}`TauCeti.Isogeny.Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul`:
  the local cokernel/kernel ratios of $`f` and of $`\hat{f}` multiply to $`\#(O_u / n O_u)`.
* {forward}`TauCeti.Isogeny.Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual`: at
  a place prime to $`n`, they are inverse.
* {forward}`TauCeti.Isogeny.Hom.index_range_mul_card_primaryComponent_of_degree_notMem` and
  {forward}`TauCeti.Isogeny.Hom.index_range_div_card_ker_of_degree_notMem`: the local
  cokernel/kernel ratio of $`f` is the ratio of the orders of the $`\deg f`-primary components.
* {forward}`TauCeti.Isogeny.Hom.index_range_div_card_ker_eq_reduction`: at good reduction prime to
  $`n`, compute this ratio using only the primary components of the finite reduced point groups.
* {forward}`TauCeti.Isogeny.Hom.index_range_eq_card_ker_of_isElliptic`: at good reduction prime to
  $`n`, the ratio is $`1`.
* {forward}`TauCeti.Isogeny.eventually_map_pointMapHom_formalPointFiltration_eq`:
  $`\varphi(E_1,k) = E_2,j` for all large $`k`.
* {forward}`TauCeti.Isogeny.eventually_formalPointFiltration_inf_ker_pointMapHom_eq_bot`: $`\varphi`
  is injective on $`E_1,k` for all large $`k`.
* {forward}`TauCeti.Isogeny.eventually_index_range_pointMapHom_mul_index_formalPointFiltration`: the
  cross-multiplied index identity displayed above; when the level indices are finite, the local
  cokernel/kernel ratio of $`\varphi` is $`[E_2 : E_2,j] / [E_1 : E_1,k]`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.6, IV.4, VII.6 and
  X.4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* E. F. Schaefer, _Class groups and Selmer groups_, J. Number Theory 56 (1996), 79–114,
  Lemma 3.8.
-/

public section

open IsDedekindDomain IsLocalRing

namespace TauCeti.Isogeny.Hom

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A) [Finite (A ⧸ u.asIdeal)] [DecidableEq (u.adicCompletion F)]
  {W₁ W₂ : WeierstrassCurve (u.adicCompletion F)} [W₁.IsElliptic] [W₂.IsElliptic]
  {f : Hom W₁.toAffine W₂.toAffine}

/-- *The local cokernel of a morphism is finite* at a place where its degree is nonzero in
{lean}`A`: the image of $`E_1(F_u)` has finite index in $`E_2(F_u)`, since it contains
$`\deg f \cdot E_2(F_u)`. The place may divide the degree. -/
theorem finiteIndex_range_pointMapHom_of_degree_ne_zero (hf : (f.degree : A) ≠ 0) :
    f.pointMapHom.range.FiniteIndex := by
  have := WeierstrassCurve.finiteIndex_range_nsmul u W₂ hf
  refine AddSubgroup.finiteIndex_of_le (H := (nsmulAddMonoidHom f.degree).range) ?_
  rintro P ⟨Q, rfl⟩
  exact ⟨f.dual.pointMap Q, by simp [pointMap_dual_pointMap]⟩

/-- *The local cokernel/kernel ratios of a morphism and of its dual multiply to
$`\#(O_u / \deg f \cdot O_u)`* at a place where $`n = \deg f` is nonzero in {lean}`A`:

$`\#(E_2(F_u) / f E_1(F_u)) \cdot \#(E_1(F_u) / \hat{f} E_2(F_u)) = \#E_1(F_u)[f] \cdot \#E_2(F_u)[\hat{f}] \cdot \#(O_u / n O_u)`,

all five orders being finite. The last factor is the inverse of the normalised absolute value of
$`n` at {lean}`u`; it is $`1` exactly when {lean}`u` is prime to $`n`. -/
theorem index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul
    (hf : (f.degree : A) ≠ 0) :
    f.pointMapHom.range.index * f.dual.pointMapHom.range.index =
      Nat.card f.pointMapHom.ker * Nat.card f.dual.pointMapHom.ker *
        Nat.card (u.adicCompletionIntegers F ⧸
          Ideal.span {(f.degree : u.adicCompletionIntegers F)}) := by
  have hidx := WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul u W₁ hf
  -- `E₁(F_u)[n]` is finite, as `#(E₁(F_u) ⧸ n E₁(F_u)) = #E₁(F_u)[n] · #(O_u ⧸ n O_u)` is nonzero
  have hT : Nat.card (Submodule.torsionBy ℤ W₁.toAffine.Point f.degree) ≠ 0 :=
    left_ne_zero_of_mul <| hidx ▸ (WeierstrassCurve.finiteIndex_range_nsmul u W₁ hf).index_ne_zero
  -- `z(f̂) · z(f) = z([n])`, and `z([n]) = #(O_u ⧸ n O_u)`
  have h := f.index_range_nsmul_mul_card_ker_mul_card_ker_dual
  rw [TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, hidx] at h
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hT) ?_
  linear_combination h.symm

/-- *The local cokernel/kernel ratios of a morphism and of its dual are inverse* at a place prime to
the degree:
$`\#(E_2(F_u) / f E_1(F_u)) \cdot \#(E_1(F_u) / \hat{f} E_2(F_u)) = \#E_1(F_u)[f] \cdot \#E_2(F_u)[\hat{f}]`,
all four orders being finite. -/
theorem index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual
    (hf : (f.degree : A) ∉ u.asIdeal) :
    f.pointMapHom.range.index * f.dual.pointMapHom.range.index =
      Nat.card f.pointMapHom.ker * Nat.card f.dual.pointMapHom.ker := by
  rw [index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul u
      (ne_of_mem_of_not_mem u.asIdeal.zero_mem hf).symm,
    ← map_natCast (algebraMap A (u.adicCompletionIntegers F)),
    u.natCard_quotient_span_algebraMap_adicCompletionIntegers hf, mul_one]

/-- *The local cokernel of a morphism of degree prime to {lean}`u`, through $`\deg f`-primary
torsion*: with $`n = \deg f`,

$`\#(E_2(F_u) / f E_1(F_u)) \cdot \#E_1(F_u)[n^{\infty}] = \#E_2(F_u)[n^{\infty}] \cdot \#E_1(F_u)[f]`,

where $`E(F_u)[n^{\infty}]` is the $`n`-primary component, the finite group of points killed by a
power of $`n`. -/
theorem index_range_mul_card_primaryComponent_of_degree_notMem
    (hf : (f.degree : A) ∉ u.asIdeal) :
    f.pointMapHom.range.index *
        Nat.card (AddCommGroup.primaryComponent W₁.toAffine.Point f.degree) =
      Nat.card (AddCommGroup.primaryComponent W₂.toAffine.Point f.degree) *
        Nat.card f.pointMapHom.ker := by
  obtain ⟨U, _, hbij⟩ := W₂.exists_finiteIndex_bijective_nsmul u hf
  exact f.pointMapHom.index_range_mul_card_primaryComponent f.dual.pointMapHom
    (fun P ↦ by simp [dual_pointMap_pointMap]) (fun Q ↦ by simp [pointMap_dual_pointMap]) U hbij.2

/-- *The local cokernel/kernel ratio of a morphism of degree prime to {lean}`u`*: with
$`n = \deg f`,

$`\#(E_2(F_u) / f E_1(F_u)) / \#E_1(F_u)[f] = \#E_2(F_u)[n^{\infty}] / \#E_1(F_u)[n^{\infty}]`,

the ratio of the orders of the $`n`-primary components, all four orders being finite. -/
theorem index_range_div_card_ker_of_degree_notMem (hf : (f.degree : A) ∉ u.asIdeal) :
    (f.pointMapHom.range.index : ℚ) / Nat.card f.pointMapHom.ker =
      Nat.card (AddCommGroup.primaryComponent W₂.toAffine.Point f.degree) /
        Nat.card (AddCommGroup.primaryComponent W₁.toAffine.Point f.degree) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf (by simp [degree_zero])
  have := f.finite_ker_pointMapHom hf0
  have := W₁.finite_primaryComponent u (ne_of_mem_of_not_mem u.asIdeal.zero_mem hf).symm
  have hT : (Nat.card (AddCommGroup.primaryComponent W₁.toAffine.Point f.degree) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hK : (Nat.card f.pointMapHom.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [div_eq_div_iff hK hT]
  exact_mod_cast index_range_mul_card_primaryComponent_of_degree_notMem u hf

section GoodReduction

variable {u} {C₁ C₂ : WeierstrassCurve (u.adicCompletionIntegers F)} [C₁.IsElliptic]
  [C₂.IsElliptic]

local notation "R_u" => Valuation.valuationSubring
  (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ)))

/-- At good reduction and away from the degree, the local isogeny ratio is computed by the
primary components of the finite reduced point groups. The numerator belongs to the target
curve and the denominator to the source curve. -/
theorem index_range_div_card_ker_eq_reduction [DecidableEq (ResidueField R_u)]
    (f : Hom (C₁.baseChange (u.adicCompletion F)).toAffine
      (C₂.baseChange (u.adicCompletion F)).toAffine)
    (hf : (f.degree : A) ∉ u.asIdeal) :
    (f.pointMapHom.range.index : ℚ) / Nat.card f.pointMapHom.ker =
      Nat.card (AddCommGroup.primaryComponent
        ((WeierstrassCurve.integralModel R_u (C₂.baseChange (u.adicCompletion F))).map
          (residue R_u)).toAffine.Point f.degree) /
      Nat.card (AddCommGroup.primaryComponent
        ((WeierstrassCurve.integralModel R_u (C₁.baseChange (u.adicCompletion F))).map
          (residue R_u)).toAffine.Point f.degree) := by
  rw [index_range_div_card_ker_of_degree_notMem u hf,
    Nat.card_congr (C₁.primaryReductionAddEquiv hf).toEquiv,
    Nat.card_congr (C₂.primaryReductionAddEquiv hf).toEquiv]

/-- *The local cokernel/kernel ratio of a morphism is $`1` at good reduction* away from its degree:
if $`E_1` and $`E_2` have good reduction at {lean}`u`, given by elliptic equations over $`O_u`, and
$`\deg f` is prime to {lean}`u`, then $`\#(E_2(F_u) / f E_1(F_u)) = \#E_1(F_u)[f]`. -/
theorem index_range_eq_card_ker_of_isElliptic
    (f : Hom (C₁.baseChange (u.adicCompletion F)).toAffine
      (C₂.baseChange (u.adicCompletion F)).toAffine)
    (hf : (f.degree : A) ∉ u.asIdeal) :
    f.pointMapHom.range.index = Nat.card f.pointMapHom.ker := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf (by simp [degree_zero])
  -- the reductions have the same number of points, hence equinumerous primary components
  have hcard := (C₁.natCard_point_reduction_baseChange_adicCompletion).symm.trans
    ((toIsogeny hf0).natCard_point_reduction_eq.trans
      C₂.natCard_point_reduction_baseChange_adicCompletion)
  -- `R_u` is `u.adicCompletionIntegers F` by definition
  have : Finite (ResidueField R_u) :=
    inferInstanceAs (Finite (ResidueField (u.adicCompletionIntegers F)))
  have h := index_range_mul_card_primaryComponent_of_degree_notMem u hf
  rw [Nat.card_congr (C₁.primaryReductionAddEquiv hf).toEquiv,
    Nat.card_congr (C₂.primaryReductionAddEquiv hf).toEquiv,
    TauCeti.AddCommGroup.natCard_primaryComponent_eq_of_natCard_eq hcard f.degree, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

end GoodReduction

end TauCeti.Isogeny.Hom

/-! ### Deep levels of the formal group, at every finite place -/

namespace TauCeti.Isogeny

section FormalLevels

open WeierstrassCurve WithZero Filter

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F] (u : HeightOneSpectrum A)

local notation "O_u" => u.adicCompletionIntegers F
local notation "F_u" => u.adicCompletion F

variable {C₁ C₂ : WeierstrassCurve (u.adicCompletionIntegers F)}
  [(C₁.baseChange (u.adicCompletion F)).IsElliptic]
  [(C₂.baseChange (u.adicCompletion F)).IsElliptic]
  {φ : Isogeny (C₁.baseChange (u.adicCompletion F)).toAffine
    (C₂.baseChange (u.adicCompletion F)).toAffine}

open scoped Classical in
/-- *An isogeny carries a deep level into a level*, read off from the {lean}`x`-coordinate: if
{lean}`φ` multiplies the valuation of {lean}`x` by $`v c^{-2}` on the points with $`R < v(x)`, then
it carries $`E_k(F_u)` into $`E_j(F_u)` for $`v c \cdot \exp j = \exp k`, as soon as
$`R < \exp k^2`.
-/
private theorem map_pointMapHom_formalPointFiltration_le {c : F_u} (hc0 : c ≠ 0) {R : ℤᵐ⁰}
    (hR : ∀ (x y : F_u) (h : (C₁.baseChange F_u).toAffine.Nonsingular x y), R < Valued.v x →
      (Hom.ofIsogeny φ).pointMap (.some x y h) ≠ 0 ∧
        Valued.v (Affine.Point.xCoord ((Hom.ofIsogeny φ).pointMap (.some x y h))) *
          Valued.v c ^ 2 = Valued.v x)
    {k j : ℕ} (hk : k ≠ 0) (hj : j ≠ 0) (hRk : R < exp (k : ℤ) ^ 2)
    (hjk : Valued.v c * exp (j : ℤ) = exp (k : ℤ)) :
    (C₁.formalPointFiltration u k).map
        (Hom.ofIsogeny φ).pointMapHom ≤
      C₂.formalPointFiltration u j := by
  rintro _ ⟨P, hP, rfl⟩
  rw [SetLike.mem_coe, mem_formalPointFiltration_iff_valuation_xCoord u C₁ hk] at hP
  rw [mem_formalPointFiltration_iff_valuation_xCoord u C₂ hj, Hom.pointMapHom_apply]
  rcases hP with rfl | hP
  · exact Or.inl (Hom.pointMap_zero _)
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Affine.Point.xCoord_zero, map_zero] at hP
    exact (pow_ne_zero 2 exp_ne_zero) (nonpos_iff_eq_zero.mp hP)
  obtain ⟨x, y, h, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  rw [Affine.Point.xCoord_some] at hP
  obtain ⟨-, hv⟩ := hR x y h (hRk.trans_le hP)
  -- `exp j ^ 2 · v c ^ 2 = exp k ^ 2 ≤ v x = v (x (φ P)) · v c ^ 2`
  have hc2 : 0 < Valued.v c ^ 2 :=
    pow_pos (pos_iff_ne_zero.mpr ((Valued.v : Valuation F_u ℤᵐ⁰).ne_zero_iff.mpr hc0)) 2
  refine Or.inr (le_of_mul_le_mul_right ?_ hc2)
  rw [hv, ← mul_pow, mul_comm, hjk]
  exact hP

variable (φ) in
open scoped Classical in
/-- *An isogeny is injective on the deep levels*: for all large $`k` the kernel of {lean}`φ` meets
$`E_k(F_u)` trivially, as the kernel is finite. -/
theorem eventually_formalPointFiltration_inf_ker_pointMapHom_eq_bot :
    ∀ᶠ k : ℕ in atTop,
      C₁.formalPointFiltration u k ⊓
        (Hom.ofIsogeny φ).pointMapHom.ker = ⊥ :=
  have := (Hom.ofIsogeny φ).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero φ)
  C₁.eventually_formalPointFiltration_inf_eq_bot u _

open scoped Classical in
/-- *An isogeny maps the deep levels onto levels*: let {lean}`φ` pull the invariant differential
back as $`\varphi^*\omega_2 = c\,\omega_1`, with $`2 \ne 0` in $`F_u` and $`\deg \varphi` nonzero in
{lean}`A`. Then for all large $`k`,

$`\varphi(E_k(F_u)) = E_j(F_u)`, where $`v c \cdot \exp j = \exp k`,

that is, $`j = k + \operatorname{ord}(c)`. -/
theorem eventually_map_pointMapHom_formalPointFiltration_eq {c : F_u}
    (hc : φ.pullbackDifferential (Affine.invariantDifferential _) =
      c • Affine.invariantDifferential _)
    (h2 : (2 : F_u) ≠ 0) (hn : (φ.degree : A) ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Valued.v c * exp (j : ℤ) = exp (k : ℤ) →
      (C₁.formalPointFiltration u k).map
          (Hom.ofIsogeny φ).pointMapHom =
        C₂.formalPointFiltration u j := by
  obtain ⟨e, hne⟩ := u.exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow (K := F) hn
  rw [map_natCast] at hne
  -- the constant `c'` of the dual, with `v c · v c' = v (deg φ) = exp (-e)`
  obtain ⟨c', hc', -⟩ := φ.dual.existsUnique_pullbackDifferential_invariantDifferential_eq_smul
  have hcc' : Valued.v c * Valued.v c' = exp (-(e : ℤ)) := by
    rw [← map_mul, φ.mul_eq_degree_of_pullbackDifferential_eq_smul hc hc',
      ← u.valued_eq_exp_neg_of_span_eq_maximalIdeal_pow hne]
    simp
  have hvc : Valued.v c ≠ 0 := left_ne_zero_of_mul (hcc' ▸ exp_ne_zero)
  have hvc' : Valued.v c' ≠ 0 := right_ne_zero_of_mul (hcc' ▸ exp_ne_zero)
  have hc0 : c ≠ 0 := (Valued.v : Valuation F_u ℤᵐ⁰).ne_zero_iff.mp hvc
  have hc'0 : c' ≠ 0 := (Valued.v : Valuation F_u ℤᵐ⁰).ne_zero_iff.mp hvc'
  obtain ⟨R₁, hR₁⟩ := exists_valuation_xCoord_pointMap_mul_sq hc hc0 h2
    (Valued.v : Valuation F_u ℤᵐ⁰)
  obtain ⟨R₂, hR₂⟩ := exists_valuation_xCoord_pointMap_mul_sq hc' hc'0 h2
    (Valued.v : Valuation F_u ℤᵐ⁰)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (TauCeti.eventually_lt_exp_pow R₁ two_ne_zero)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (TauCeti.eventually_lt_exp_pow R₂ two_ne_zero)
  -- in additive terms, `log (v c) + log (v c') = -e`
  have hlog : log (Valued.v c) + log (Valued.v c') = -e := by
    rw [← exp_inj, exp_add, exp_log hvc, exp_log hvc', hcc']
  filter_upwards [eventually_ge_atTop (N₁ + N₂ + e + 1 + (log (Valued.v c)).natAbs)]
    with k hk j hjk
  have hj : (j : ℤ) = k - log (Valued.v c) := by
    rw [← exp_log hvc, ← exp_add, exp_inj] at hjk
    omega
  refine AddMonoidHom.map_eq_of_map_le_of_map_le_map_nsmul _ (Hom.ofIsogeny φ.dual).pointMapHom
    (fun P ↦ by rw [Hom.pointMapHom_apply, Hom.pointMapHom_apply, pointMap_dual_pointMap])
    (fun Q ↦ by rw [Hom.pointMapHom_apply, Hom.pointMapHom_apply, pointMap_pointMap_dual])
    (map_pointMapHom_formalPointFiltration_le u hc0 hR₁ (by omega) (by omega)
      (hN₁ k (by omega)) hjk)
    ?_ (nsmul_formalPointFiltration_injective u C₂ hne (by omega))
  -- `φ̂ (E_j) ≤ E_(k+e) = n E_k`
  rw [map_nsmul_formalPointFiltration u C₁ hne (by omega)]
  refine map_pointMapHom_formalPointFiltration_le u hc'0 hR₂ (by omega) (by omega)
    (hN₂ j (by omega)) ?_
  rw [← exp_log hvc', ← exp_add, exp_inj]
  push_cast
  omega

open scoped Classical in
/-- *The local cokernel/kernel ratio of an isogeny on deep levels*: let {lean}`φ` pull the invariant
differential back as $`\varphi^*\omega_2 = c\,\omega_1`, with $`2 \ne 0` in $`F_u` and
$`\deg \varphi` nonzero in {lean}`A`. Then for all large $`k`,

$`[E_2(F_u) : \varphi E_1(F_u)] \cdot [E_1(F_u) : E_k(F_u)] = [E_2(F_u) : E_j(F_u)] \cdot \#E_1(F_u)[\varphi]`,

where $`v c \cdot \exp j = \exp k`, that is $`j = k + \operatorname{ord}(c)`. This cross-multiplied
identity holds without finiteness assumptions: indices are read as $`0` when infinite. When the
level indices are finite, it gives the local factor
$`[E_2(F_u) : \varphi E_1(F_u)] / \#E_1(F_u)[\varphi] = [E_2(F_u) : E_j(F_u)] / [E_1(F_u) : E_k(F_u)]`,
including at a place dividing $`\deg \varphi`. For minimal models every formal level has finite
index when the residue field is finite ({name}`WeierstrassCurve.finiteIndex_formalPointFiltration`).
-/
theorem eventually_index_range_pointMapHom_mul_index_formalPointFiltration {c : F_u}
    (hc : φ.pullbackDifferential (Affine.invariantDifferential _) =
      c • Affine.invariantDifferential _)
    (h2 : (2 : F_u) ≠ 0) (hn : (φ.degree : A) ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Valued.v c * exp (j : ℤ) = exp (k : ℤ) →
      (Hom.ofIsogeny φ).pointMapHom.range.index *
          (C₁.formalPointFiltration u k).index =
        (C₂.formalPointFiltration u j).index *
          Nat.card (Hom.ofIsogeny φ).pointMapHom.ker := by
  filter_upwards [eventually_map_pointMapHom_formalPointFiltration_eq u hc h2 hn,
    eventually_formalPointFiltration_inf_ker_pointMapHom_eq_bot u φ] with k hmap hker j hjk
  have h := (Hom.ofIsogeny φ).pointMapHom.index_range_mul_index_mul_card_inf_ker
    (C₁.formalPointFiltration u k)
  rwa [hker, AddSubgroup.card_bot, mul_one, hmap j hjk] at h

end FormalLevels

end TauCeti.Isogeny
