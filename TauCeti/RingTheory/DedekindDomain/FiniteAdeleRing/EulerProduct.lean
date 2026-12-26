/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Zeta
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SubmoduleLocal
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler product of the submodule zeta function of $`\hat{O}^{\iota}`

Let $`R` be a Dedekind domain with fraction field $`K`, {forward_lean}`Ô` its integral finite
adeles, $`\mathcal{O}_v` the integers of the completion of $`K` at a height one prime $`v` of $`R`,
and $`\iota` any type. The submodules of finite index $`M` of $`\hat{O}^{\iota}` correspond to the
families $`(M_v)_v` of submodules of finite index of the $`\mathcal{O}_v^{\iota}` that are $`\top`
at almost all places ({name}`IsDedekindDomain.FiniteAdeleRing.finiteIndexSubmoduleEquiv`), and
$`[\hat{O}^{\iota} : M] = \prod_v [\mathcal{O}_v^{\iota} : M_v]`
({name}`IsDedekindDomain.FiniteAdeleRing.cardQuot_finiteIndexSubmoduleEquiv_symm_apply`). Since
$`[\mathcal{O}_v^{\iota} : \top] = 1`, the submodule zeta function
$`\zeta_N(s) = \sum_M [N : M]^{-s}` of $`\hat{O}^{\iota}` is therefore the product over the places
of the local zeta functions, read in $`[0, \infty]` as the supremum of the finite partial products
({name}`ENNReal.tsum_finprod_eq_iSup_prod_tsum`):
$`\zeta_{\hat{O}^{\iota}}(s) = \sup_S \prod_{v \in S} \zeta_{\mathcal{O}_v^{\iota}}(s)`. For
$`\iota` with one element this is the Euler product of the ideal zeta function of {forward_lean}`Ô`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.submoduleZeta_pi_integralAdeles_eq_iSup_prod`:
  $`\zeta_{\hat{O}^{\iota}}(s) = \sup_S \prod_{v \in S} \zeta_{\mathcal{O}_v^{\iota}}(s)`, the
  supremum over the finite sets $`S` of places.
* {forward}`IsDedekindDomain.FiniteAdeleRing.submoduleZeta_integralAdeles_eq_iSup_prod`:
  $`\zeta_{\hat{O}}(s) = \sup_S \prod_{v \in S} \zeta_{\mathcal{O}_v}(s)`.

## References

* The folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open IsDedekindDomain HeightOneSpectrum
open scoped ENNReal

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (K) in
/-- The submodule $`\top` of $`\mathcal{O}_v^{\iota}`, as a submodule of finite index. -/
private noncomputable def topFiniteIndex (ι : Type*) (v : HeightOneSpectrum R) :
    {M : Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
      M.cardQuot ≠ 0} :=
  ⟨⊤, by simp⟩

/-- The submodule underlying {lean}`topFiniteIndex K ι v` is $`\top`. -/
private theorem coe_topFiniteIndex (ι : Type*) (v : HeightOneSpectrum R) :
    (topFiniteIndex K ι v).val = ⊤ :=
  rfl

variable (K) in
/-- The families of submodules of finite index of the $`\mathcal{O}_v^{\iota}` that differ from
$`\top` at finitely many places, written as families in the subtypes of submodules of finite index
or as families of submodules with two conditions. -/
private def finiteFamilyEquiv (ι : Type*) :
    {p : ∀ v : HeightOneSpectrum R,
        {M : Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
          M.cardQuot ≠ 0} //
      {v | p v ≠ topFiniteIndex K ι v}.Finite} ≃
    {p : ∀ v : HeightOneSpectrum R,
        Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
      {v | p v ≠ ⊤}.Finite ∧ ∀ v, (p v).cardQuot ≠ 0} where
  toFun p := ⟨fun v ↦ (p.val v).val, by
      simpa only [ne_eq, Subtype.ext_iff, coe_topFiniteIndex] using p.property,
    fun v ↦ (p.val v).property⟩
  invFun p := ⟨fun v ↦ ⟨p.val v, p.property.2 v⟩, by
    simpa only [ne_eq, Subtype.ext_iff, coe_topFiniteIndex] using p.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The submodules of the family {lean}`finiteFamilyEquiv K ι p` are those underlying {lean}`p`. -/
@[simp]
private theorem coe_finiteFamilyEquiv_apply {ι : Type*}
    (p : {p : ∀ v : HeightOneSpectrum R,
        {M : Submodule (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) //
          M.cardQuot ≠ 0} //
      {v | p v ≠ topFiniteIndex K ι v}.Finite}) (v : HeightOneSpectrum R) :
    (finiteFamilyEquiv K ι p).val v = (p.val v).val :=
  rfl

/-- *The Euler product of the submodule zeta function of $`\hat{O}^{\iota}`.* For every type
{lean}`ι` and every {lean}`s`, $`\sum_M [\hat{O}^{\iota} : M]^{-s}`, the sum over the submodules of
finite index of $`\hat{O}^{\iota}`, is the supremum over the finite sets $`S` of height one primes
of $`\prod_{v \in S} \sum_{M_v} [\mathcal{O}_v^{\iota} : M_v]^{-s}`, the inner sums running over the
submodules of finite index of $`\mathcal{O}_v^{\iota}`. -/
theorem submoduleZeta_pi_integralAdeles_eq_iSup_prod (ι : Type*) (s : ℕ) :
    Module.submoduleZeta (integralAdeles R K) (ι → integralAdeles R K) s =
      ⨆ S : Finset (HeightOneSpectrum R), ∏ v ∈ S,
        Module.submoduleZeta (v.adicCompletionIntegers K) (ι → v.adicCompletionIntegers K) s := by
  have h_top (v : HeightOneSpectrum R) :
      ((topFiniteIndex K ι v).val.cardQuot : ℝ≥0∞)⁻¹ ^ s = 1 := by
    simp [coe_topFiniteIndex]
  simp only [Module.submoduleZeta_def]
  refine Eq.trans ?_ (ENNReal.tsum_finprod_eq_iSup_prod_tsum (topFiniteIndex K ι)
    (fun v M ↦ (M.val.cardQuot : ℝ≥0∞)⁻¹ ^ s) h_top)
  rw [← (finiteIndexSubmoduleEquiv K ι).symm.tsum_eq, ← (finiteFamilyEquiv K ι).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  -- Outside the finite set `S` where `p` differs from `⊤`, the local factors are `1`.
  let S := p.property.toFinset
  have h_off {v : HeightOneSpectrum R} (hv : v ∉ S) : p.val v = topFiniteIndex K ι v := by
    simpa [S] using hv
  rw [cardQuot_finiteIndexSubmoduleEquiv_symm_apply _ (S := S) fun v hv ↦ by
      rw [coe_finiteFamilyEquiv_apply, h_off hv, coe_topFiniteIndex],
    finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv ↦ by_contra fun h ↦
      hv ((congrArg (fun M ↦ (M.val.cardQuot : ℝ≥0∞)⁻¹ ^ s) (h_off h)).trans (h_top v))]
  simp only [coe_finiteFamilyEquiv_apply, Nat.cast_prod, Finset.prod_pow]
  rw [ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ .inr (ENNReal.natCast_ne_top _)]

/-- *The Euler product of the ideal zeta function of {forward_lean}`Ô`.* For every {lean}`s`,
$`\sum_I [\hat{O} : I]^{-s}`, the sum over the ideals of finite index of {forward_lean}`Ô`, is the
supremum over the finite sets $`S` of height one primes of
$`\prod_{v \in S} \sum_{I_v} [\mathcal{O}_v : I_v]^{-s}`, the inner sums running over the ideals of
finite index of $`\mathcal{O}_v`. -/
theorem submoduleZeta_integralAdeles_eq_iSup_prod (s : ℕ) :
    Module.submoduleZeta (integralAdeles R K) (integralAdeles R K) s =
      ⨆ S : Finset (HeightOneSpectrum R), ∏ v ∈ S,
        Module.submoduleZeta (v.adicCompletionIntegers K) (v.adicCompletionIntegers K) s := by
  -- `Unit → A` is linearly equivalent to `A`, globally and at every place.
  rw [← Module.submoduleZeta_congr
    (LinearEquiv.funUnique Unit (integralAdeles R K) (integralAdeles R K)) s,
    submoduleZeta_pi_integralAdeles_eq_iSup_prod]
  exact iSup_congr fun S ↦ Finset.prod_congr rfl fun v _ ↦ Module.submoduleZeta_congr
    (LinearEquiv.funUnique Unit (v.adicCompletionIntegers K) (v.adicCompletionIntegers K)) s

end IsDedekindDomain.FiniteAdeleRing
