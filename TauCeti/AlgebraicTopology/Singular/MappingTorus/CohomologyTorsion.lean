/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Ext.QuotientRange
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Torsion
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
public import Mathlib.RingTheory.Ideal.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# The torsion of the second cohomology of a mapping torus

Let $`\varphi : F \simeq_{t} F` be a homeomorphism and $`T_{\varphi}` its mapping torus, with
singular homology taken with coefficients in a commutative ring $`k`. The Wang sequence

  $`H_{n+1}(F) \longrightarrow H_{n+1}(F) \longrightarrow H_{n+1}(T_{\varphi}) \longrightarrow H_n(F) \longrightarrow H_n(F)`,

with maps $`\mathbb{1} - \varphi_*`, the fibre inclusion and the Wang connecting morphism $`\delta`,
gives a short exact sequence

  $`0 \longrightarrow H_{n+1}(F) / \operatorname{range}(\mathbb{1} - \varphi_*) \longrightarrow H_{n+1}(T_{\varphi}) \longrightarrow H_n(F) \longrightarrow 0`

whenever $`\delta` is onto ({name}`TauCeti.MappingTorus.wangCokernelShortComplex_shortExact`, in
{module}`TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang`), as it is in degree $`n = 0` for a
path-connected fibre. If moreover $`H_n(F)` is projective, restriction to the
cokernel of $`\mathbb{1} - \varphi_*` is an isomorphism

  $`\operatorname{Ext}^1(H_{n+1}(T_{\varphi}), Y) \simeq \operatorname{Ext}^1(H_{n+1}(F) / \operatorname{range}(\mathbb{1} - \varphi_*), Y)`

for every module $`Y` ({forward}`TauCeti.MappingTorus.extOneHomologySuccEquiv`). In degree $`n = 0`,
$`H_0(F)` is free, so this holds for every path-connected $`F` with no further hypothesis.

Now let $`k` be a principal ideal domain, let $`F` be path-connected, let $`H_1(F; k)` be free of
finite rank, and suppose $`\det(\mathbb{1} - \varphi_*) \ne 0` on it. The presentation
$`0 \to H_1(F) \to H_1(F) \to H_1(F) / \operatorname{range}(\mathbb{1} - \varphi_*) \to 0` computes
$`\operatorname{Ext}^1` of the cokernel as the cokernel of the transpose of
$`\mathbb{1} - \varphi_*` ({name}`LinearMap.extOneQuotientRangeEquiv`), a torsion module of the
cardinality of $`k / (\det(\mathbb{1} - \varphi_*))`. By the universal coefficient theorem the
torsion of $`H^2(T_{\varphi}; k)` is the image of $`\operatorname{Ext}^1(H_1(T_{\varphi}; k), k)`
({name}`TopCat.torsion_singularCohomology_eq_range_singularExtToCohomology`). Hence the torsion
submodule of $`H^2(T_{\varphi}; k)` has the cardinality of $`k / (\det(\mathbb{1} - \varphi_*))`
({forward}`TauCeti.MappingTorus.card_torsion_cohomology_two_eq_card_quotient_span_det`), and over
$`\mathbb{Z}` it is finite of order $`|\det(1 - \varphi_*)|`
({forward}`TauCeti.MappingTorus.card_torsion_cohomology_two_eq_natAbs_det`).

For a closed connected oriented surface $`F` and $`\varphi_*` without eigenvalue one on
$`H_1(F; \mathbb{Z})`, so that $`b_1(Y_{\varphi}) = 1`, this counts the torsion classes in
$`H^2(Y_{\varphi}; \mathbb{Z})`: modulo torsion $`H^2(Y_{\varphi}; \mathbb{Z})` has rank one, and
each of its classes has exactly $`|\det(1 - \varphi_*)|` integral lifts. The same number is the
order of the torsion of $`H_1(Y_{\varphi}; \mathbb{Z})`
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.Torsion")}`TauCeti.MappingTorus.card_torsion_homology_one_eq_natAbs_det`).

## Main results

* {forward}`TauCeti.MappingTorus.extOneHomologySuccEquiv`:
  $`\operatorname{Ext}^1(H_{n+1}(T_{\varphi}), Y)` is $`\operatorname{Ext}^1` of the cokernel of
  $`\mathbb{1} - \varphi_*` when moreover $`H_n(F)` is projective.
* {forward}`TauCeti.MappingTorus.card_torsion_cohomology_two_eq_card_quotient_span_det`: the torsion
  of $`H^2(T_{\varphi}; k)` has the cardinality of $`k / (\det(\mathbb{1} - \varphi_*))`.
* {forward}`TauCeti.MappingTorus.card_torsion_cohomology_two_eq_natAbs_det`: over $`\mathbb{Z}` its
  order is $`|\det(1 - \varphi_*)|`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Example 2.48 (the Wang sequence of a mapping torus), and Section 3.1,
  Theorem 3.2 and Corollary 3.3 (the universal coefficient theorem).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Abelian

universe w

namespace TauCeti.MappingTorus

variable {k : Type w} [CommRing k] {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- *$`\operatorname{Ext}^1` of the homology of a mapping torus.* If the Wang connecting morphism
$`H_{n+1}(T_{\varphi}) \longrightarrow H_n(F)` is onto and $`H_n(F)` is projective, restriction
along the fibre inclusion is an isomorphism
$`\operatorname{Ext}^1(H_{n+1}(T_{\varphi}), Y) \simeq \operatorname{Ext}^1(H_{n+1}(F) / \operatorname{range}(\mathbb{1} - \varphi_*), Y)`,
for every module {lean}`Y`. In degree $`n = 0` both hypotheses hold when {lean}`F` is
path-connected. -/
def extOneHomologySuccEquiv (n : ℕ) [Epi (wangδ φ (ModuleCat.of k k) n)]
    [Projective ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj (ModuleCat.of k k)).obj
      (TopCat.of F)).homology n)] (Y : ModuleCat.{w} k) :
    Ext.{w} ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj (ModuleCat.of k k)).obj
        (TopCat.of (MappingTorus φ))).homology (n + 1)) Y 1 ≃ₗ[k]
      Ext.{w} (ModuleCat.of k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1) ⧸ LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom)))
        Y 1 :=
  -- the third object of `wangCokernelShortComplex φ n` is by definition `Hₙ(F)`
  have : Projective (wangCokernelShortComplex (k := k) φ n).X₃ := ‹_›
  LinearEquiv.ofBijective (Ext.precompOfLinear (Ext.mk₀ (wangCokernelShortComplex φ n).f) k Y
    (zero_add 1))
    ((wangCokernelShortComplex_shortExact φ n).precomp_mk₀_f_bijective_of_projective Y 0)

/-- The isomorphism {name}`TauCeti.MappingTorus.extOneHomologySuccEquiv` is precomposition with the
first map of the Wang short complex. -/
@[simp]
theorem extOneHomologySuccEquiv_apply (n : ℕ) [Epi (wangδ φ (ModuleCat.of k k) n)]
    [Projective ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj (ModuleCat.of k k)).obj
      (TopCat.of F)).homology n)] (Y : ModuleCat.{w} k)
    (e : Ext.{w} ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj (ModuleCat.of k k)).obj
        (TopCat.of (MappingTorus φ))).homology (n + 1)) Y 1) :
    extOneHomologySuccEquiv φ n Y e =
      (Ext.mk₀ (wangCokernelShortComplex φ n).f).comp e (zero_add 1) :=
  (rfl)

variable [IsDomain k] [IsPrincipalIdealRing k] [PathConnectedSpace F]
  [Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
    (ModuleCat.of k k)).obj (TopCat.of F)).homology 1)]
  [Module.Finite k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
    (ModuleCat.of k k)).obj (TopCat.of F)).homology 1)]

/-- *The torsion of the second cohomology of a mapping torus* over a principal ideal domain: if
{lean}`F` is path-connected, $`H_1(F; k)` is free of finite rank and
$`\det(\mathbb{1} - \varphi_*) \ne 0` on it, the torsion submodule of $`H^2(T_{\varphi}; k)` has the
same {name}`Nat.card` as $`k / (\det(\mathbb{1} - \varphi_*))`. Both sides are $`0` when these
modules are infinite. -/
theorem card_torsion_cohomology_two_eq_card_quotient_span_det
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0) :
    Nat.card (Submodule.torsion k ((TopCat.of (MappingTorus φ)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) 2)) =
      Nat.card (k ⧸ Ideal.span {(LinearMap.id -
        (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det}) := by
  have : Projective ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 0) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis k _)
  let e := extOneHomologySuccEquiv φ 0 (ModuleCat.of k k)
  have htors : Module.IsTorsion k (Ext.{w} ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology 1) (ModuleCat.of k k) 1) :=
    (LinearMap.isTorsion_ext_quotient_range (mem_nonZeroDivisors_of_ne_zero hdet)).of_injective
      (f := e.toLinearMap) e.injective
  -- `singularHomologyFunctor` is by definition the homology of the singular chain complex, and
  -- the source `Hₙ₊₁(T_φ)` of `e` at `n = 0` is by definition `H₁(T_φ)`, so `htors` and `e` apply
  -- to the `H₁(T_φ)` of the universal coefficient theorem
  exact ((TopCat.card_torsion_singularCohomology_eq_card_ext (n := 1) htors).trans
    (Nat.card_congr e.toEquiv)).trans
    (LinearMap.card_ext_one_quotient_range_eq_card_quotient_span_det hdet)

section Int

/- Integral cohomology is taken with the `ℤ`-linear structure `ModuleCat.instLinear` of
`ModuleCat ℤ`, the one the universal coefficient theorem is stated with for a general ring, rather
than the structure `Linear.preadditiveIntLinear` of an arbitrary preadditive category. -/
attribute [local instance high] ModuleCat.instLinear

/-- *The order of the torsion of the second cohomology of a mapping torus.* If {lean}`F` is
path-connected, $`H_1(F; \mathbb{Z})` is free of finite rank and $`\det(1 - \varphi_*) \ne 0` on it,
the torsion subgroup of $`H^2(T_{\varphi}; \mathbb{Z})` has order $`|\det(1 - \varphi_*)|`. -/
theorem card_torsion_cohomology_two_eq_natAbs_det {F : Type} [TopologicalSpace F]
    [PathConnectedSpace F] (φ : F ≃ₜ F)
    [Module.Free ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
    [Module.Finite ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0) :
    Nat.card (Submodule.torsion ℤ ((TopCat.of (MappingTorus φ)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)) =
      (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det.natAbs := by
  rw [card_torsion_cohomology_two_eq_card_quotient_span_det φ hdet, ← Int.span_natAbs,
    Int.card_ideal_quot]

end Int

end TauCeti.MappingTorus
