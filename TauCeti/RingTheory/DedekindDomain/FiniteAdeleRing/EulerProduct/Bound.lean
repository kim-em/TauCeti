/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.EulerProduct
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.RingTheory.DiscreteValuationRing.Zeta
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing the Euler factors of the submodule zeta functions of $`\hat{O}^{\iota}` and
{forward_lean}`Ô`

Let $`R` be a Dedekind domain with fraction field $`K` and {forward_lean}`Ô` its integral finite
adeles. The submodule zeta function $`\zeta_N(s) = \sum_M [N : M]^{-s}` of $`\hat{O}^{\iota}` is the
supremum of the finite partial products of its local factors $`\zeta_{\mathcal{O}_v^{\iota}}(s)`,
one for each height one prime $`v` of $`R`
({name}`IsDedekindDomain.FiniteAdeleRing.submoduleZeta_pi_integralAdeles_eq_iSup_prod`).

Each $`\mathcal{O}_v` is a discrete valuation ring. For a finite type $`\iota` with $`r` elements,
the local factor $`\zeta_{\mathcal{O}_v^{\iota}}(s)` is $`\sum_e s_v(e) q_v^{-e s}`, where $`s_v(e)`
is the number of submodules of colength $`e` of $`\mathcal{O}_v^{\iota}` and $`q_v` the order of the
residue field
({name (scope := "TauCeti.RingTheory.LocalRing.SubmoduleZeta")}`Module.submoduleZeta_eq_tsum_length`).
As $`s_v(e) \le q_v^{e r}`, the local factor at $`r + \mu` is at most
$`\zeta_{\mathcal{O}_v}(\mu) = \sum_e q_v^{-e \mu}` ({name}`Module.submoduleZeta_finrank_add_le`),
so the Euler products compare factor by factor:
$`\zeta_{\hat{O}^{\iota}}(r + \mu) \le \zeta_{\hat{O}}(\mu)`. This sharpens, for $`r \ge 1`, the
bound $`\zeta_{\hat{O}^{r}}(r + \mu) \le \zeta_{\hat{O}}(\mu)^{r}` that
{name}`Module.submoduleZeta_pi_le` gives over every ring whose ideals of finite index are principal,
since $`\zeta_{\hat{O}}(\mu) \ge 1`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.submoduleZeta_pi_integralAdeles_card_add_le`: for a
  finite type $`\iota`, $`\zeta_{\hat{O}^{\iota}}(|\iota| + \mu) \le \zeta_{\hat{O}}(\mu)`.

## References

* E. Hey, _Analytische Zahlentheorie in Systemen hyperkomplexer Zahlen_, Dissertation,
  Göttingen, 1929 (the local count of sublattices behind the comparison of the Euler factors).
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (K) in
/-- *Sums over the submodules of finite index of $`\hat{O}^{\iota}`.* For a finite type {lean}`ι`
and every {lean}`μ`,
$`\sum_M [\hat{O}^{\iota} : M]^{-(|\iota| + \mu)} \le \sum_I [\hat{O} : I]^{-\mu}`, the sums running
over the submodules of finite index of $`\hat{O}^{\iota}` and over the ideals of finite index of
{forward_lean}`Ô`. -/
theorem submoduleZeta_pi_integralAdeles_card_add_le (ι : Type*) [Fintype ι] (μ : ℕ) :
    Module.submoduleZeta (integralAdeles R K) (ι → integralAdeles R K) (Fintype.card ι + μ) ≤
      Module.submoduleZeta (integralAdeles R K) (integralAdeles R K) μ := by
  rw [submoduleZeta_pi_integralAdeles_eq_iSup_prod, submoduleZeta_integralAdeles_eq_iSup_prod]
  -- Compare the Euler factors place by place.
  refine iSup_mono fun S ↦ Finset.prod_le_prod fun v _ ↦ ?_
  simpa [Module.finrank_fintype_fun_eq_card] using
    Module.submoduleZeta_finrank_add_le (O := v.adicCompletionIntegers K)
      (M := ι → v.adicCompletionIntegers K) μ

end IsDedekindDomain.FiniteAdeleRing
