/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.Topology.Algebra.Group.Subgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral matrices of the $`\operatorname{GL}_2` component groups

For a compact subgroup $`U` of $`\operatorname{GL}_2(\mathbb{A}_f)` and
$`g \in \operatorname{GL}_2(\mathbb{A}_f)`, the congruence group
$`\Gamma_{g,U} = \operatorname{GL}_2(\mathbb{Q})^+ \cap g U g^{-1}` of the component through $`g`
({name}`TauCeti.AdelicExamples.GL2.componentGroup`) meets $`\operatorname{SL}_2(\mathbb{Z})` in a
subgroup of finite index of $`\Gamma_{g,U}`
({forward}`TauCeti.AdelicExamples.GL2.relIndex_range_mapGL_componentGroup_ne_zero`).

The argument is topological. The integral points $`\operatorname{GL}_2(\hat{O})` form an open
subgroup of $`\operatorname{GL}_2(\mathbb{A}_f)`
({name}`IsDedekindDomain.FiniteAdeleRing.isOpenEmbedding_integralGL`), so they meet the compact
group $`g U g^{-1}` in an open subgroup, of finite index in it. Pulling back along the diagonal
embedding, the elements of $`\Gamma_{g,U}` with integral entries have finite index in
$`\Gamma_{g,U}`. A matrix in $`\operatorname{GL}_2(\mathbb{Q})` of determinant $`1` whose diagonal
image is integral comes from $`\operatorname{SL}_2(\mathbb{Z})`
({name}`IsDedekindDomain.FiniteAdeleRing.mem_range_mapGL_of_det_eq_one`). The elements of
$`\Gamma_{g,U}` have determinant $`1`, so those with integral entries are the elements of
$`\operatorname{SL}_2(\mathbb{Z})`.

## Main results

* {forward}`TauCeti.AdelicExamples.GL2.relIndex_range_mapGL_componentGroup_ne_zero`:
  $`\Gamma_{g,U} \cap \operatorname{SL}_2(\mathbb{Z})` has finite index in $`\Gamma_{g,U}`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, revision of 16 September 2017, Lemma 5.13
  with the remarks after it, pp. 57-58.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped Pointwise

namespace TauCeti

namespace AdelicExamples.GL2

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}

/-- *$`\Gamma_{g,U} \cap \operatorname{SL}_2(\mathbb{Z})` has finite index in $`\Gamma_{g,U}`* for
compact {lean}`U`. -/
theorem relIndex_range_mapGL_componentGroup_ne_zero
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ).range.relIndex (componentGroup U g) ≠ 0 := by
  set φ := GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
  set V := MulAut.conj g • U
  set O := (integralGL ℚ (Fin 2) (R := ℤ)).range
  -- `GL₂(Ô)` has finite index in the compact group `gUg⁻¹`, since it is open.
  have hV : IsCompact (V : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :=
    Subgroup.isCompact_conj_smul g hU
  have hO : IsOpen (O : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) :=
    (isOpenEmbedding_integralGL ℚ (Fin 2)).isOpen_range
  have h1 : O.relIndex V ≠ 0 := by
    have : CompactSpace V := isCompact_iff_compactSpace.mp hV
    have := Subgroup.quotient_finite_of_isOpen (O.subgroupOf V) (Subgroup.subgroupOf_isOpen V O hO)
    exact Subgroup.index_ne_zero_of_finite
  -- The diagonal image of `Γ_{g,U}` lies in `gUg⁻¹`.
  have h2 : (componentGroup U g).map φ ≤ V := by
    rintro _ ⟨γ, hγ, rfl⟩
    simpa [V, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def] using
      (mem_componentGroup_iff.mp hγ).2
  have h3 : (O.comap φ ⊓ componentGroup U g).relIndex (componentGroup U g) ≠ 0 := by
    rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_comap]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right h2) h1
  -- An element of `Γ_{g,U}` with integral diagonal image comes from `SL₂(ℤ)`.
  refine mt (Subgroup.relIndex_eq_zero_of_le_left ?_) h3
  rintro γ ⟨hint, hγ⟩
  refine mem_range_mapGL_of_det_eq_one (det_eq_one_of_mem_componentGroup hU hγ) fun i j ↦ ?_
  simpa [φ] using (mem_range_integralGL_iff.mp (Subgroup.mem_comap.mp hint)).1 i j

end AdelicExamples.GL2

end TauCeti
