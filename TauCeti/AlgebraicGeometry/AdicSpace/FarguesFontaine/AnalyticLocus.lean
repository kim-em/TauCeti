/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.GaussPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic points of $`\operatorname{Spa}(A_{\mathrm{inf}}, A_{\mathrm{inf}})` outside
$`\mathcal{Y}`

Let $`O` be the ring of integers of a valuation $`v : K \to \mathbb{R}_{\ge 0}` on a field $`K`,
perfect of characteristic $`p`, let $`\varpi \in O` be nonzero with $`v(\varpi) < 1`, and give
$`\mathbb{W} O` the $`(p, [\varpi])`-adic topology; for $`O = \mathcal{O}_F` and a pseudouniformiser
$`\varpi` this is $`A_{\mathrm{inf}}`. The analytic locus of
$`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` is $`D(p) \cup D([\varpi])`
({name}`TauCeti.FarguesFontaine.mem_spaAnalytic_iff_of_isAdic`), and it contains
$`\mathcal{Y} = D(p) \cap D([\varpi])`. This file shows that the containment is strict, with an
analytic point outside $`\mathcal{Y}` on either side.

* The Gauss point $`\eta_0` of radius $`0`, $`\sum_n [x_n] p^n \mapsto v(x_0)`, is the valuation
  $`v` pulled back along the projection $`\mathbb{W} O \to O` to the first coordinate. Its support
  is $`p \mathbb{W} O` ({name}`TauCeti.FarguesFontaine.supp_gaussPoint_zero`), so it kills $`p` but
  not $`[\varpi]`, and lies in $`D([\varpi]) \setminus \mathcal{Y}`.
* A maximal ideal $`\mathfrak{m}` of $`O` contains $`\varpi`, which is not a unit, and the residue
  field $`k = O / \mathfrak{m}` is perfect of characteristic $`p`. This part only uses that $`O` is
  perfect of characteristic $`p` and that $`\varpi` is not a unit. The $`p`-adic valuation of
  $`\mathbb{W} k`, pulled back along $`\mathbb{W} O \to \mathbb{W} k`, kills $`[\varpi]` but not
  $`p`, so it lies in $`D(p) \setminus \mathcal{Y}`. The $`p`-adic valuation
  $`x \mapsto \rho^{\operatorname{ord}_p x}` of $`\mathbb{W} k` is the Gauss valuation
  $`\lambda_\rho` for the trivial valuation of $`k` ({name}`Valuation.integers_self_iff`).

In the usual picture of $`\operatorname{Spa}(A_{\mathrm{inf}}, A_{\mathrm{inf}})` these are the
points written $`x_L` and $`x_{\mathrm{crys}}`.

## Main results

* {forward}`TauCeti.FarguesFontaine.gaussPoint_zero_mem_spaAnalytic` and
  {forward}`TauCeti.FarguesFontaine.gaussPoint_zero_notMem_spaY` : $`\eta_0` is an analytic point
  outside $`\mathcal{Y}`.
* {forward}`TauCeti.FarguesFontaine.exists_mem_spa_natCast_notMem_supp_teichmuller_mem_supp` : some
  point of $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` kills $`[\varpi]` but not $`p`.
* {forward}`TauCeti.FarguesFontaine.spaY_ssubset_spaAnalytic` : $`\mathcal{Y}` is strictly contained
  in the analytic locus.

## References

* L. Fargues and J.-M. Fontaine, _Courbes et fibrés vectoriels en théorie de Hodge p-adique_,
  Astérisque 406 (2018), Chapter 1.
* P. Scholze and J. Weinstein, _Berkeley lectures on p-adic geometry_, Lecture 12.
-/

public section

open scoped NNReal

namespace TauCeti.FarguesFontaine

open TauCeti.ValuationSpectrum _root_.WittVector TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {K O : Type*} [Field K] [CommRing O] [Algebra O K] [CharP O p]
  [PerfectRing O p] {v : Valuation K ℝ≥0} [TopologicalSpace (WittVector p O)] {ϖ : O}

/-- *The Gauss point $`\eta_0` of radius $`0` is analytic*: it lies in
$`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` and does not kill $`[\varpi]`, for a nonzero
{lean}`ϖ` with $`v(\varpi) < 1` and the $`(p, [\varpi])`-adic topology on $`\mathbb{W} O`. -/
theorem gaussPoint_zero_mem_spaAnalytic
    (hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})) (hv : v.Integers O)
    (hϖ₀ : ϖ ≠ 0) (hϖ : v (algebraMap O K ϖ) < 1) :
    gaussPoint p hv 0 zero_lt_one ∈ spaAnalytic (⊤ : Subring (WittVector p O)) := by
  refine (mem_spaAnalytic_iff_of_isAdic hI ⊤ _).mpr
    ⟨gaussPoint_mem_spa hI hv zero_lt_one hϖ, Or.inr ?_⟩
  rw [mem_supp_iff, gaussPoint_vle_iff]
  simp [map_eq_zero_iff _ hv.hom_inj, hϖ₀]

/-- *The Gauss point $`\eta_0` of radius $`0` is not in $`\mathcal{Y}`*: it kills {lean}`p`. -/
theorem gaussPoint_zero_notMem_spaY (hv : v.Integers O) :
    gaussPoint p hv 0 zero_lt_one ∉ spaY p ϖ := fun h ↦
  ((mem_spaY_iff p ϖ _).mp h).2.1 (supp_gaussPoint_zero hv ▸ Ideal.mem_span_singleton_self _)

omit [CharP O p] [PerfectRing O p] in
/-- The point of $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` attached to a ring homomorphism
$`\varphi : O \to k` into a perfect field of characteristic {lean}`p` killing {lean}`ϖ`: the
{lean}`p`-adic valuation $`\lambda_{1/2}(x) = 2^{-\operatorname{ord}_p(x)}` of $`\mathbb{W} k`,
pulled back along $`\mathbb{W} O \to \mathbb{W} k`, kills $`[\varpi]` but not {lean}`p`. -/
private theorem exists_mem_spa_natCast_notMem_supp_teichmuller_mem_supp_of_ringHom {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] (φ : O →+* k) (hφ : φ ϖ = 0)
    (hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})) :
    ∃ x ∈ spa (⊤ : Subring (WittVector p O)),
      (p : WittVector p O) ∉ x.supp ∧ teichmuller p ϖ ∈ x.supp := by
  classical
  -- the Gauss valuation of `𝕎 k` for the trivial valuation of `k`, pulled back to `𝕎 O`
  let w := (gaussValuation p
    (Valuation.integers_self_iff.2 (Valuation.one_apply_le_one (R := k))) 2⁻¹
    (by norm_num)).comap (WittVector.map φ)
  refine ⟨ofValuation w, ?_, ?_, ?_⟩
  · rw [mem_spa_iff, isContinuous_ofValuation_iff]
    refine ⟨Valuation.isContinuous_of_isAdic hI (fun a _ ↦ gaussValuation_le_one _ _ _)
      (c := 2⁻¹) (by norm_num) ?_, fun a _ ↦ ?_⟩
    · rintro t (rfl | rfl) <;> simp [w, hφ]
    · simpa [vle_ofValuation, w] using gaussValuation_le_one _ _ _
  · simp [w]
  · simp [w, hφ]

/-- *A point of $`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)` killing $`[\varpi]` but not
{lean}`p`*, for a perfect ring {lean}`O` of characteristic {lean}`p`, a nonunit $`\varpi \in O` (for
instance $`v(\varpi) < 1` when {lean}`O` is a ring of integers of $`v`), and the
$`(p, [\varpi])`-adic topology on $`\mathbb{W} O`: the {lean}`p`-adic valuation of the Witt vectors
of a residue field of {lean}`O`, pulled back to $`\mathbb{W} O`. It is an analytic point outside
$`\mathcal{Y}`, in $`D(p) \setminus \mathcal{Y}`. -/
theorem exists_mem_spa_natCast_notMem_supp_teichmuller_mem_supp
    (hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})) (hϖ : ¬IsUnit ϖ) :
    ∃ x ∈ spa (⊤ : Subring (WittVector p O)),
      (p : WittVector p O) ∉ x.supp ∧ teichmuller p ϖ ∈ x.supp := by
  -- `ϖ` is not a unit, so it lies in a maximal ideal `𝔪`, whose residue field is perfect
  obtain ⟨𝔪, h𝔪, hϖ𝔪⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hϖ)
  let := Ideal.Quotient.field 𝔪
  have : CharP (O ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔪), CharP.cast_eq_zero, map_zero]
  have : PerfectRing (O ⧸ 𝔪) p := PerfectRing.ofSurjective _ p fun x ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, rfl⟩ := surjective_frobenius O p y
    exact ⟨Ideal.Quotient.mk 𝔪 z, by simp [frobenius_def]⟩
  exact exists_mem_spa_natCast_notMem_supp_teichmuller_mem_supp_of_ringHom (Ideal.Quotient.mk 𝔪)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hϖ𝔪 (Ideal.mem_span_singleton_self ϖ))) hI

/-- *$`\mathcal{Y}` is strictly contained in the analytic locus* of
$`\operatorname{Spa}(\mathbb{W} O, \mathbb{W} O)`, for a nonzero {lean}`ϖ` with $`v(\varpi) < 1` and
the $`(p, [\varpi])`-adic topology on $`\mathbb{W} O`: the Gauss point $`\eta_0` is analytic and not
in $`\mathcal{Y}`. ({name}`exists_mem_spa_natCast_notMem_supp_teichmuller_mem_supp` gives a second
such point, on the other side.) -/
theorem spaY_ssubset_spaAnalytic
    (hI : IsAdic (Ideal.span {(p : WittVector p O), teichmuller p ϖ})) (hv : v.Integers O)
    (hϖ₀ : ϖ ≠ 0) (hϖ : v (algebraMap O K ϖ) < 1) :
    spaY p ϖ ⊂ spaAnalytic (⊤ : Subring (WittVector p O)) :=
  (Set.ssubset_iff_of_subset (spaY_subset_spaAnalytic hI)).mpr
    ⟨_, gaussPoint_zero_mem_spaAnalytic hI hv hϖ₀ hϖ, gaussPoint_zero_notMem_spaY hv⟩

end TauCeti.FarguesFontaine
