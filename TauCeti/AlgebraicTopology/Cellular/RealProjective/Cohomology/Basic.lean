/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Ext.QuotSMulTop
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cup.SquareModTwo
import TauCeti.RingTheory.QuotSMulTop
import scripts.DocRoles

set_option doc.verso true

/-!
# The singular cohomology of real projective space

Let $`k` be a commutative ring in which $`2 = 0` or $`2` is a unit. Then every singular homology
module $`H_n(\mathrm{RP}^N; k)`, computed from the CW structure of $`\mathrm{RP}^N` in
{module}`TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology`, is either zero or isomorphic
to $`k`, so it is projective. The universal coefficient theorem with projective homology
({name}`TopCat.singularKroneckerEquivOfProjectiveHomology`) then identifies
$`H^d(\mathrm{RP}^N; k, M)` with the dual $`\operatorname{Hom}(H_d(\mathrm{RP}^N; k), M)`. The
answer depends on the characteristic of $`k`:

* if $`2 = 0` in $`k`, then $`H^d(\mathrm{RP}^N; k)` has rank $`1` for every $`d \le N` and rank
  $`0` above;
* if $`2` is a unit in $`k`, for instance $`k = \mathbb{Q}`, then $`H^d(\mathrm{RP}^N; k, M)`
  vanishes in every positive degree $`d`, except in degree $`N` for odd $`N`, and
  $`H^d(\mathrm{RP}^N; k)` has rank $`1` in degree $`0` and, for odd $`N`, in degree $`N`. So over
  such a ring $`\mathrm{RP}^N` has the cohomology of a point for even $`N`, and that of the sphere
  $`S^N` for odd $`N`.

In every case the cohomology of $`\mathrm{RP}^N` vanishes above degree $`N`.

Over a hereditary commutative ring $`k` in which $`2` is not a zero divisor, such as $`\mathbb{Z}`,
the homology is no longer projective: $`H_n(\mathrm{RP}^N; k) \cong k / 2k` for odd $`n < N`, and
$`H_{n+1}(\mathrm{RP}^N; k) = 0`. The universal coefficient sequence
$`0 \to \operatorname{Ext}^1(H_n, M) \to H^{n+1}(\mathrm{RP}^N; k, M) \to \operatorname{Hom}(H_{n+1}, M) \to 0`
then identifies $`H^{n+1}(\mathrm{RP}^N; k, M)` with
$`\operatorname{Ext}^1(k / 2k, M) \cong M / 2M`, computed from the free resolution
$`0 \to k \to k \to k / 2k \to 0` ({name}`ModuleCat.extOneQuotSMulTopEquiv`). With integer
coefficients, $`H^d(\mathrm{RP}^N; \mathbb{Z}) \cong \mathbb{Z}/2` for every even $`d` with
$`0 < d \le N`. In particular, for even $`N \ge 2`, the top integral cohomology
$`H^N(\mathrm{RP}^N; \mathbb{Z})` of the $`N`-manifold $`\mathrm{RP}^N` is not torsion-free,
although $`H_N(\mathrm{RP}^N; \mathbb{Z}) = 0`: the torsion comes from the $`\operatorname{Ext}`
term of the universal coefficient sequence, not from the homology in the same degree.

Over $`\mathbb{F}_2` the cup square of a degree-one class is nonzero when $`N \ge 2`: it is the
Bockstein of the class for
$`0 \longrightarrow \mathbb{Z}/2 \longrightarrow \mathbb{Z}/4 \longrightarrow \mathbb{Z}/2 \longrightarrow 0`,
and $`H_1(\mathrm{RP}^N; \mathbb{Z}) = \mathbb{Z}/2` is killed by $`2`
({name}`TopCat.singularCup_self_eq_zero_iff_of_two_smul_eq_zero`). So the generator $`\alpha` of
$`H^1(\mathrm{RP}^N; \mathbb{F}_2)` has $`\alpha \smile \alpha \ne 0`, the first step of the
computation of the cohomology ring $`\mathbb{F}_2[\alpha] / (\alpha^{N + 1})`.

These are the inputs to the cup length of $`\mathrm{RP}^N`, and so to the cup-length lower bound for
its Lusternik–Schnirelmann category.

## Main declarations

* {forward}`TauCeti.RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero`: the ranks of the
  cohomology of $`\mathrm{RP}^N` when $`2 = 0`.
* {forward}`TauCeti.RealProjectiveSpace.finrank_singularCohomology_of_isUnit_two`: the ranks of the
  cohomology of $`\mathrm{RP}^N` when $`2` is a unit.
* {forward}`TauCeti.RealProjectiveSpace.subsingleton_singularCohomology_of_lt`: when $`2 = 0` or
  $`2` is a unit, the cohomology of $`\mathrm{RP}^N` vanishes above degree $`N`.
* {forward}`TauCeti.RealProjectiveSpace.subsingleton_singularCohomology_of_isUnit_two`: when $`2` is
  a unit, the cohomology of $`\mathrm{RP}^N` vanishes in every positive degree other than an odd
  $`N`.
* {forward}`TauCeti.RealProjectiveSpace.subsingleton_singularCohomology_of_lt`: the cohomology of
  $`\mathrm{RP}^N` vanishes above degree $`N`.
* {forward}`TauCeti.RealProjectiveSpace.singularCup_self_eq_zero_iff`: for $`N \ge 2`, the cup
  square on $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` vanishes only at $`0`.
* {forward}`TauCeti.RealProjectiveSpace.singularCohomologySuccLinearEquivOfOdd`: over a hereditary
  ring in which $`2` is not a zero divisor, $`H^{n+1}(\mathrm{RP}^N; k, M) \cong M / 2M` for odd
  $`n < N`.
* {forward}`TauCeti.RealProjectiveSpace.singularCohomologySuccIntLinearEquivOfOdd`:
  $`H^{n+1}(\mathrm{RP}^N; \mathbb{Z}) \cong \mathbb{Z}/2` for odd $`n < N`.
* {forward}`TauCeti.RealProjectiveSpace.not_isAddTorsionFree_singularCohomology_succ_int`: these
  integral cohomology groups are not torsion-free.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Example 2.42, Section 3.1, Theorem 3.2, and Section 3.2, Theorem 3.12.
-/

public section

noncomputable section

open CategoryTheory Limits Module MonoidalCategory

namespace TauCeti.RealProjectiveSpace

variable {N : ℕ} {k : Type} [CommRing k]

/-- If $`2 = 0` in {lean}`k`, then $`H_n(\mathrm{RP}^N; k) \cong k` for $`n \le N`. -/
private lemma nonempty_singularHomology_linearEquiv_of_two_eq_zero (h2 : (2 : k) = 0) {n : ℕ}
    (hn : n ≤ N) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj (TopCat.of (RealProjectiveSpace N)) ≃ₗ[k] k) := by
  rcases Nat.even_or_odd n with hn' | hn'
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨singularHomologyZeroLinearEquiv k⟩
    · have hker : LinearMap.ker (LinearMap.toSpanSingleton k k 2) = ⊤ := by
        rw [h2, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
      exact ⟨(singularHomologyLinearEquivOfEven k hn' hn0 hn).trans (LinearEquiv.ofTop _ hker)⟩
  · rcases hn.lt_or_eq with hn | rfl
    · have hspan : k ∙ (2 : k) = ⊥ := by rw [h2, Submodule.span_singleton_eq_bot]
      exact ⟨(singularHomologyLinearEquivOfOdd k hn' hn).trans
        (Submodule.quotEquivOfEqBot _ hspan)⟩
    · exact ⟨singularHomologyTopLinearEquivOfOdd k hn'⟩

/-- If $`2` is a unit in {lean}`k`, then $`H_n(\mathrm{RP}^N; k)` vanishes in every positive degree
{lean}`n`, except in degree {lean}`N` when {lean}`N` is odd. -/
private lemma isZero_singularHomology_of_isUnit_two (h2 : IsUnit (2 : k)) {n : ℕ} (hn : n ≠ 0)
    (hnN : n = N → Even N) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj (TopCat.of (RealProjectiveSpace N))) := by
  rcases n.even_or_odd with hn' | hn'
  · exact isZero_singularHomology_of_even k h2.isRegular.right hn' hn
  rcases lt_trichotomy n N with hlt | rfl | hlt
  · have : Subsingleton (k ⧸ k ∙ (2 : k)) :=
      Submodule.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 h2)
    exact ModuleCat.isZero_iff_subsingleton.2
      (singularHomologyLinearEquivOfOdd k hn' hlt).toEquiv.subsingleton
  · exact absurd (hnN rfl) (Nat.not_even_iff_odd.2 hn')
  · exact isZero_singularHomology_of_lt k hlt

/-- If $`2 = 0` or $`2` is a unit in {lean}`k`, then every $`H_n(\mathrm{RP}^N; k)` is projective.
-/
private lemma projective_singularHomology (h2 : (2 : k) = 0 ∨ IsUnit (2 : k)) (n : ℕ) :
    Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj (TopCat.of (RealProjectiveSpace N))) := by
  obtain h2 | h2 := h2
  · rcases le_or_gt n N with hn | hn
    · exact ModuleCat.projective_of_linearEquiv
        (nonempty_singularHomology_linearEquiv_of_two_eq_zero h2 hn).some
    · exact (isZero_singularHomology_of_lt k hn).projective
  · by_cases hn : n = 0 ∨ n = N ∧ Odd N
    · rcases hn with rfl | ⟨rfl, hN⟩
      exacts [ModuleCat.projective_of_linearEquiv (singularHomologyZeroLinearEquiv k),
        ModuleCat.projective_of_linearEquiv (singularHomologyTopLinearEquivOfOdd k hN)]
    · refine (isZero_singularHomology_of_isUnit_two h2 (fun h ↦ hn (.inl h)) fun h ↦ ?_).projective
      exact Nat.not_odd_iff_even.1 fun hN ↦ hn (.inr ⟨h, hN⟩)

/-- If $`2 = 0` or $`2` is a unit in {lean}`k` and $`H_d(\mathrm{RP}^N; k) \cong k`, then
$`H^d(\mathrm{RP}^N; k)` has rank $`1`. -/
private lemma finrank_singularCohomology_eq_one [Nontrivial k]
    (h2 : (2 : k) = 0 ∨ IsUnit (2 : k)) {d : ℕ}
    (e : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) d).obj
      (ModuleCat.of k k)).obj (TopCat.of (RealProjectiveSpace N)) ≃ₗ[k] k) :
    finrank k ((TopCat.of (RealProjectiveSpace N)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) d) = 1 := by
  have := projective_singularHomology (N := N) h2
  rw [((TopCat.of (RealProjectiveSpace N)).singularKroneckerLinearEquivOfProjectiveHomology
    (ModuleCat.of k k) (ModuleCat.of k k) d ≪≫ₗ e.arrowCongr (LinearEquiv.refl k k) ≪≫ₗ
    LinearMap.ringLmapEquivSelf k k k).finrank_eq, finrank_self]

/-- If $`2 = 0` or $`2` is a unit in {lean}`k`, then $`H^d(\mathrm{RP}^N; k, M)` vanishes above
degree {lean}`N`. -/
theorem subsingleton_singularCohomology_of_lt (h2 : (2 : k) = 0 ∨ IsUnit (2 : k))
    (M : ModuleCat.{0} k) {d : ℕ} (hd : N < d) :
    Subsingleton ((TopCat.of (RealProjectiveSpace N)).singularCohomology (ModuleCat.of k k) k M
      d) :=
  ModuleCat.subsingleton_of_isZero <| TopCat.isZero_singularCohomology_of_projective_homology_lt _ M
    (fun j _ ↦ projective_singularHomology h2 j) (isZero_singularHomology_of_lt k hd)

/-- *Cohomology of real projective space in characteristic two.* If $`2 = 0` in the nontrivial
commutative ring {lean}`k`, then $`\operatorname{finrank}_k(H^d(\mathrm{RP}^N; k))` is $`1` for
$`d \le N` and $`0` for $`d > N`. -/
theorem finrank_singularCohomology_of_two_eq_zero [Nontrivial k] (h2 : (2 : k) = 0) (d : ℕ) :
    finrank k ((TopCat.of (RealProjectiveSpace N)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) d) = if d ≤ N then 1 else 0 := by
  split_ifs with hd
  · exact finrank_singularCohomology_eq_one (.inl h2)
      (nonempty_singularHomology_linearEquiv_of_two_eq_zero h2 hd).some
  · have := subsingleton_singularCohomology_of_lt (N := N) (.inl h2) (ModuleCat.of k k)
      (Nat.lt_of_not_le hd)
    exact finrank_zero_of_subsingleton

/-- If $`2` is a unit in {lean}`k`, then $`H^d(\mathrm{RP}^N; k, M)` vanishes in every positive
degree {lean}`d`, except in degree {lean}`N` when {lean}`N` is odd. -/
theorem subsingleton_singularCohomology_of_isUnit_two (h2 : IsUnit (2 : k)) (M : ModuleCat.{0} k)
    {d : ℕ} (hd : d ≠ 0) (hdN : d = N → Even N) :
    Subsingleton ((TopCat.of (RealProjectiveSpace N)).singularCohomology (ModuleCat.of k k) k M
      d) :=
  ModuleCat.subsingleton_of_isZero <| TopCat.isZero_singularCohomology_of_projective_homology_lt _ M
    (fun j _ ↦ projective_singularHomology (.inr h2) j)
    (isZero_singularHomology_of_isUnit_two h2 hd hdN)

/-- *Cohomology of real projective space away from characteristic two.* If $`2` is a unit in the
nontrivial commutative ring {lean}`k`, for instance $`k = \mathbb{Q}`, then
$`\operatorname{finrank}_k(H^d(\mathrm{RP}^N; k))` is $`1` in degree $`0` and, for odd {lean}`N`, in
degree {lean}`N`, and $`0` in every other degree.
-/
theorem finrank_singularCohomology_of_isUnit_two [Nontrivial k] (h2 : IsUnit (2 : k)) (d : ℕ) :
    finrank k ((TopCat.of (RealProjectiveSpace N)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) d) = if d = 0 ∨ d = N ∧ Odd N then 1 else 0 := by
  split_ifs with hd
  · rcases hd with rfl | ⟨rfl, hN⟩
    exacts [finrank_singularCohomology_eq_one (.inr h2) (singularHomologyZeroLinearEquiv k),
      finrank_singularCohomology_eq_one (.inr h2) (singularHomologyTopLinearEquivOfOdd k hN)]
  · have := subsingleton_singularCohomology_of_isUnit_two (N := N) h2 (ModuleCat.of k k)
      (d := d) (fun h ↦ hd (.inl h)) fun h ↦ Nat.not_odd_iff_even.1 fun hN ↦ hd (.inr ⟨h, hN⟩)
    exact finrank_zero_of_subsingleton

/-- *The mod-two cup square on $`H^1(\mathrm{RP}^N)`.* For $`N \ge 2`, a class
$`w \in H^1(\mathrm{RP}^N; \mathbb{F}_2)` has $`w \smile w = 0` only when $`w = 0`. In particular
the generator of $`H^1(\mathrm{RP}^N; \mathbb{F}_2)` has nonzero square. -/
theorem singularCup_self_eq_zero_iff (hN : 2 ≤ N)
    {w : (TopCat.of (RealProjectiveSpace N)).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1} :
    (TopCat.of (RealProjectiveSpace N)).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom 1 1 2 rfl w w =
      0 ↔ w = 0 :=
  TopCat.singularCup_self_eq_zero_iff_of_two_smul_eq_zero _ fun c ↦
    (singularHomologyIntLinearEquivOfOdd odd_one hN).injective <| by
      rw [map_zsmul, map_zero, two_zsmul, CharTwo.add_self_eq_zero]

/-! ### Cohomology when $`2` is not a zero divisor -/

section Regular

variable {k : Type} [CommRing k] [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1] {n : ℕ}

/-- *Even-degree cohomology of real projective space when $`2` is not a zero divisor.* Over a
hereditary commutative ring {lean}`k` in which $`2` is regular, for instance $`\mathbb{Z}`, and for
odd $`n < N`, $`H^{n+1}(\mathrm{RP}^N; k, M) \cong M / 2M` for every {lean}`k`-module {lean}`M`. The
universal coefficient theorem identifies the cohomology with
$`\operatorname{Ext}^1(H_n(\mathrm{RP}^N; k), M) = \operatorname{Ext}^1(k / 2k, M)`, since
$`H_{n+1}(\mathrm{RP}^N; k) = 0`. -/
def singularCohomologySuccLinearEquivOfOdd (h2 : IsRegular (2 : k)) (M : ModuleCat.{0} k)
    (hn : Odd n) (hnN : n < N) :
    (TopCat.of (RealProjectiveSpace N)).singularCohomology (ModuleCat.of k k) k M (n + 1) ≃ₗ[k]
      QuotSMulTop (2 : k) M :=
  (LinearEquiv.ofBijective ((TopCat.of (RealProjectiveSpace N)).singularExtToCohomology _ M n)
    ⟨TopCat.singularExtToCohomology_injective _ _ _ n, fun x ↦
      (TopCat.exact_singularExtToCohomology_singularKronecker _ _ _ n x).1
        ((isZero_singularHomology_of_even k h2.right hn.add_one n.succ_ne_zero).eq_of_src _
          _)⟩).symm ≪≫ₗ
    extLinearEquivOfIso k (singularHomologyLinearEquivOfOdd k hn hnN ≪≫ₗ
      (QuotSMulTop.equivQuotSpanSingleton 2).symm).toModuleIso (Iso.refl M) 1 ≪≫ₗ
    ModuleCat.extOneQuotSMulTopEquiv h2.left M

end Regular

/-- *Even-degree integral cohomology of real projective space.* For odd $`n < N`,
$`H^{n+1}(\mathrm{RP}^N; \mathbb{Z}) \cong \mathbb{Z}/2`. -/
def singularCohomologySuccIntLinearEquivOfOdd {n : ℕ} (hn : Odd n) (hnN : n < N) :
    (TopCat.of (RealProjectiveSpace N)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) (n + 1) ≃ₗ[ℤ] ZMod 2 :=
  singularCohomologySuccLinearEquivOfOdd (isRegular_iff_ne_zero.2 two_ne_zero) _ hn hnN ≪≫ₗ
    QuotSMulTop.equivQuotSpanSingleton 2 ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by rw [Nat.cast_ofNat]) ≪≫ₗ
    (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv

/-- *Integral cohomology of real projective space has torsion.* For odd $`n < N`, the group
$`H^{n+1}(\mathrm{RP}^N; \mathbb{Z}) \cong \mathbb{Z}/2` is not torsion-free. For even $`N \ge 2`
this is the top degree {lean}`N`: the top integral cohomology of a closed manifold need not be
torsion-free. -/
theorem not_isAddTorsionFree_singularCohomology_succ_int {n : ℕ} (hn : Odd n) (hnN : n < N) :
    ¬ IsAddTorsionFree ((TopCat.of (RealProjectiveSpace N)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n + 1)) := by
  intro h
  let e := (singularCohomologySuccIntLinearEquivOfOdd hn hnN).symm
  have h2 : 2 • e 1 = 0 := by
    rw [← map_nsmul, two_nsmul, CharTwo.add_self_eq_zero, map_zero]
  exact one_ne_zero (e.map_eq_zero_iff.1 ((nsmul_eq_zero_iff_right two_ne_zero).1 h2))

end TauCeti.RealProjectiveSpace
