/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence groups of the $`\operatorname{GL}_2` components

For a compact subgroup $`U` of $`\operatorname{GL}_2(\mathbb{A}_f)` and
$`g \in \operatorname{GL}_2(\mathbb{A}_f)`, the group of the component of the adelic quotient
$`\operatorname{GL}_2(\mathbb{Q})\backslash\operatorname{GL}_2(\mathbb{A})/K_\infty U` through $`g`
is $`\Gamma_{g,U} = \operatorname{GL}_2(\mathbb{Q})^+ \cap gUg^{-1}`, with
$`\operatorname{GL}_2(\mathbb{Q})` embedded diagonally in $`\operatorname{GL}_2(\mathbb{A}_f)`
({forward}`TauCeti.AdelicExamples.GL2.componentGroup`). This file proves that every element of
$`\Gamma_{g,U}` has determinant $`1`, so that
$`\Gamma_{g,U} = \operatorname{SL}_2(\mathbb{Q}) \cap gUg^{-1}`. It also proves the elementary
functoriality of $`\Gamma_{g,U}`: it is monotone in $`U`, and for
$`q \in \operatorname{GL}_2(\mathbb{Q})` and $`u \in U` it satisfies
$`\Gamma_{qgu,U} = q\Gamma_{g,U}q^{-1}`. Finally, if the principal level $`K(M)` (the kernel of
reduction modulo $`M` on the integral points of $`\operatorname{GL}_2(\mathbb{A}_f)`) lies in
$`gUg^{-1}`, then the principal congruence subgroup $`\Gamma(M)` of
$`\operatorname{SL}_2(\mathbb{Z})` lies in $`\Gamma_{g,U}`, so for $`M \ne 0` the integral matrices
of $`\Gamma_{g,U}` form a congruence subgroup, in particular of finite index, of
$`\operatorname{SL}_2(\mathbb{Z})`.

That every element of $`\Gamma_{g,U}` has determinant $`1` is a direct computation with
determinants. The determinants of the compact group $`gUg^{-1}` form a compact subgroup of
$`\mathbb{A}_f^\times`, and every compact subgroup of the finite ideles lies in the
everywhere-integral units $`\hat{O}^\times` ({name}`TauCeti.map_det_le_integralUnits_of_isCompact`,
for any Dedekind domain). A positive rational number whose principal finite idele lies in
$`\hat{O}^\times` is a unit of $`\mathbb{Z}`, hence equal to $`1`
({name}`IsDedekindDomain.FiniteAdeleRing.eq_one_of_pos_of_mem_integralUnits`).

## Main definitions

* {forward_lean}`TauCeti.AdelicExamples.GL2.componentGroup U g`: the group
  $`\Gamma_{g,U} = \operatorname{GL}_2(\mathbb{Q})^+ \cap gUg^{-1}`.

## Main results

* {forward}`TauCeti.AdelicExamples.GL2.det_eq_one_of_mem_componentGroup`: for compact $`U`, every
  element of $`\Gamma_{g,U}` has determinant $`1`.
* {forward}`TauCeti.AdelicExamples.GL2.componentGroup_eq_ker_det_inf`: for compact $`U`,
  $`\Gamma_{g,U} = \operatorname{SL}_2(\mathbb{Q}) \cap gUg^{-1}`.
* {forward}`TauCeti.AdelicExamples.GL2.componentGroup_mono`: $`U' \le U` gives
  $`\Gamma_{g,U'} \le \Gamma_{g,U}`.
* {forward}`TauCeti.AdelicExamples.GL2.relIndex_componentGroup_ne_zero`: for $`U'` open and $`U`
  compact, $`\Gamma_{g,U'}` has finite index in $`\Gamma_{g,U}`.
* {forward}`TauCeti.AdelicExamples.GL2.componentGroup_mul_mul`:
  $`\Gamma_{qgu,U} = q\Gamma_{g,U}q^{-1}`.
* {forward}`TauCeti.AdelicExamples.GL2.mapGL_mem_componentGroup_iff`: an element of
  $`\operatorname{SL}_2(\mathbb{Z})` lies in $`\Gamma_{g,U}` exactly when its diagonal image lies in
  $`gUg^{-1}`.
* {forward}`TauCeti.AdelicExamples.GL2.map_Gamma_le_componentGroup`:
  $`\Gamma(M) \subseteq \Gamma_{g,U}` when $`K(M) \subseteq gUg^{-1}`.
* {forward}`TauCeti.AdelicExamples.GL2.isCongruenceSubgroup_comap_mapGL_componentGroup`: then, for
  $`M \ne 0`, $`\Gamma_{g,U} \cap \operatorname{SL}_2(\mathbb{Z})` is a congruence subgroup of
  $`\operatorname{SL}_2(\mathbb{Z})`, hence of finite index.
* {forward}`TauCeti.AdelicExamples.GL2.mapGL_mem_componentGroup_principalLevel_one_iff`: at
  principal level $`N \ne 0`, the integral matrices of $`\Gamma_{1,K(N)}` form $`\Gamma(N)`.

## References

* J. S. Milne, _Introduction to Shimura varieties_, revision of 16 September 2017, §4 (definition
  of congruence subgroups, p. 42) and Lemma 5.13 with the remarks after it, pp. 57-58.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
open scoped MatrixGroups

namespace TauCeti

namespace AdelicExamples.GL2

/-- The group $`\Gamma_{g,U} = \operatorname{GL}_2(\mathbb{Q})^+ \cap gUg^{-1}` of the component
through {lean}`g` of the adelic quotient
$`\operatorname{GL}_2(\mathbb{Q})\backslash\operatorname{GL}_2(\mathbb{A})/K_\infty U`: the rational
matrices of positive determinant whose diagonal image in $`\operatorname{GL}_2(\mathbb{A}_f)` lies
in the conjugate $`gUg^{-1}`. -/
def componentGroup (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) : Subgroup (GL (Fin 2) ℚ) :=
  GLPos (Fin 2) ℚ ⊓
    (U.map (MulAut.conj g).toMonoidHom).comap
      (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)))

/-- Membership in $`\Gamma_{g,U}`: positive determinant, and diagonal image in $`gUg^{-1}`. -/
@[simp]
theorem mem_componentGroup_iff {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} {γ : GL (Fin 2) ℚ} :
    γ ∈ componentGroup U g ↔
      0 < (GeneralLinearGroup.det γ : ℚ) ∧
        g⁻¹ * GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * g ∈ U := by
  rw [componentGroup, Subgroup.mem_inf, mem_glpos, Subgroup.mem_comap, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply]

/-- $`\Gamma_{g,U}` consists of matrices of positive determinant. -/
theorem componentGroup_le_glpos (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) : componentGroup U g ≤ GLPos (Fin 2) ℚ :=
  inf_le_left

/-- *For compact {lean}`U`, every element of $`\Gamma_{g,U}` has determinant $`1`.* -/
theorem det_eq_one_of_mem_componentGroup {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} {γ : GL (Fin 2) ℚ} (hγ : γ ∈ componentGroup U g) :
    GeneralLinearGroup.det γ = 1 := by
  rw [mem_componentGroup_iff] at hγ
  refine eq_one_of_pos_of_mem_integralUnits hγ.1 ?_
  have hmem := map_det_le_integralUnits_of_isCompact hU
    (Subgroup.mem_map_of_mem GeneralLinearGroup.det hγ.2)
  have hdet : GeneralLinearGroup.det
      (g⁻¹ * GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * g) =
        unitEmbedding ℤ ℚ (GeneralLinearGroup.det γ) := by
    ext
    simp [unitEmbedding_apply, GeneralLinearGroup.val_det_apply, RingHom.map_det, mul_comm]
  rwa [hdet] at hmem

/-- *$`\Gamma_{g,U} = \operatorname{SL}_2(\mathbb{Q}) \cap gUg^{-1}`* for compact {lean}`U`: the
positivity condition on the determinant can be replaced by the condition that it is $`1`. -/
theorem componentGroup_eq_ker_det_inf {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    componentGroup U g =
      GeneralLinearGroup.det.ker ⊓
        (U.map (MulAut.conj g).toMonoidHom).comap
          (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))) := by
  ext γ
  refine ⟨fun h ↦ Subgroup.mem_inf.mpr
    ⟨det_eq_one_of_mem_componentGroup hU h, (Subgroup.mem_inf.mp h).2⟩, fun h ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp h
  refine Subgroup.mem_inf.mpr ⟨?_, h2⟩
  rw [mem_glpos, MonoidHom.mem_ker.mp h1]
  exact zero_lt_one

/-- $`\Gamma_{g,U}` is monotone in {lean}`U`. -/
theorem componentGroup_mono {U U' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (h : U' ≤ U)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) : componentGroup U' g ≤ componentGroup U g := by
  intro γ hγ
  rw [mem_componentGroup_iff] at hγ ⊢
  exact ⟨hγ.1, h hγ.2⟩

/-- *$`\Gamma_{qgu,U} = q\Gamma_{g,U}q^{-1}`* for $`q \in \operatorname{GL}_2(\mathbb{Q})` and
$`u \in U`. Conjugation does not change determinants, so no sign condition on $`\det q` is needed.
-/
theorem componentGroup_mul_mul {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (q : GL (Fin 2) ℚ)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U) :
    componentGroup U (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * g * u) =
      (componentGroup U g).map (MulAut.conj q).toMonoidHom := by
  ext γ
  rw [Subgroup.mem_map_equiv, mem_componentGroup_iff, mem_componentGroup_iff,
    MulAut.conj_symm_apply]
  have hdet : (GeneralLinearGroup.det (q⁻¹ * γ * q) : ℚ) = GeneralLinearGroup.det γ := by
    simp [mul_comm]
  have hconj : (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * g * u)⁻¹ *
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ *
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q * g * u) =
      u⁻¹ * (g⁻¹ * GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (q⁻¹ * γ * q) *
        g) * u := by
    simp only [map_mul, map_inv, _root_.mul_inv_rev]
    group
  rw [hdet, hconj, Subgroup.mul_mem_cancel_right U hu, Subgroup.mul_mem_cancel_left U (inv_mem hu)]

/-- An element of $`\operatorname{SL}_2(\mathbb{Z})` lies in $`\Gamma_{g,U}` exactly when its
diagonal image in $`\operatorname{GL}_2(\mathbb{A}_f)` lies in $`gUg^{-1}`: its determinant $`1` is
automatically positive. -/
theorem mapGL_mem_componentGroup_iff {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} {γ : SL(2, ℤ)} :
    SpecialLinearGroup.mapGL ℚ γ ∈ componentGroup U g ↔
      GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ.toGL ∈
        U.map (MulAut.conj g).toMonoidHom := by
  have himage : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
      (SpecialLinearGroup.mapGL ℚ γ) =
        GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ.toGL := by
    ext i j
    simp [SpecialLinearGroup.mapGL_coe_matrix]
  rw [componentGroup, Subgroup.mem_inf, mem_glpos, SpecialLinearGroup.det_mapGL, Units.val_one,
    Subgroup.mem_comap, himage]
  exact and_iff_right zero_lt_one

/-- *$`\Gamma(M) \subseteq \Gamma_{g,U}`.* If the principal level $`K(M)` of
$`\operatorname{GL}_2(\mathbb{A}_f)` lies in $`gUg^{-1}`, then the image in
$`\operatorname{GL}_2(\mathbb{Q})` of the principal congruence subgroup $`\Gamma(M)` of
$`\operatorname{SL}_2(\mathbb{Z})` lies in $`\Gamma_{g,U}`. -/
theorem map_Gamma_le_componentGroup {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} {M : ℕ}
    (h : principalLevel ℚ (Fin 2) (Ideal.span {(M : ℤ)}) ≤ U.map (MulAut.conj g).toMonoidHom) :
    (CongruenceSubgroup.Gamma M).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) ≤
      componentGroup U g := by
  rintro _ ⟨γ, hγ, rfl⟩
  have hmem : ∀ i j, (γ.toGL : Matrix (Fin 2) (Fin 2) ℤ) i j -
      (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ∈ Ideal.span {(M : ℤ)} := by
    obtain ⟨h00, h01, h10, h11⟩ := CongruenceSubgroup.mem_Gamma_iff_dvd.mp hγ
    simp [Fin.forall_fin_two, Ideal.mem_span_singleton, h00, h01, h10, h11]
  exact mapGL_mem_componentGroup_iff.mpr (h (map_algebraMap_mem_principalLevel hmem))

/-- *At principal level $`N \ne 0`, the elements of $`\operatorname{SL}_2(\mathbb{Z})` in
$`\Gamma_{1,K(N)}` are those of $`\Gamma(N)`*: an element of $`\operatorname{SL}_2(\mathbb{Z})` lies
in $`\Gamma_{1,K(N)}` exactly when it lies in the principal congruence subgroup $`\Gamma(N)`. -/
theorem mapGL_mem_componentGroup_principalLevel_one_iff {N : ℕ} [NeZero N] {γ : SL(2, ℤ)} :
    SpecialLinearGroup.mapGL ℚ γ ∈
        componentGroup (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) 1 ↔
      γ ∈ CongruenceSubgroup.Gamma N := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_Gamma_le_componentGroup (fun x hx ↦ ⟨x, hx, by simp⟩)
    ⟨γ, h, rfl⟩⟩
  replace h : GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) γ.toGL ∈
      principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)}) := by
    simpa using mapGL_mem_componentGroup_iff.mp h
  obtain ⟨hg, -, h⟩ := mem_principalLevel_iff.mp h
  have hN : Ideal.span {(N : ℤ)} ≠ ⊥ := by simp [NeZero.ne N]
  have hentry (i j : Fin 2) : (N : ℤ) ∣ γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    rw [← Ideal.mem_span_singleton, ← algebraMap_mem_completedIdeal_iff (K := ℚ) hN]
    convert h i j using 1
    refine Subtype.ext ?_
    fin_cases i <;> fin_cases j <;> simp
  simpa using CongruenceSubgroup.mem_Gamma_iff_dvd.mpr
    ⟨hentry 0 0, by simpa using hentry 0 1, by simpa using hentry 1 0, hentry 1 1⟩

/-- *$`\Gamma_{g,U} \cap \operatorname{SL}_2(\mathbb{Z})` is a congruence subgroup of
$`\operatorname{SL}_2(\mathbb{Z})`* when the principal level $`K(M)`, $`M \ne 0`, lies in
$`gUg^{-1}`: it contains $`\Gamma(M)`. In particular it has finite index in
$`\operatorname{SL}_2(\mathbb{Z})` ({name}`CongruenceSubgroup.IsCongruenceSubgroup.finiteIndex`). -/
theorem isCongruenceSubgroup_comap_mapGL_componentGroup
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    {M : ℕ} [NeZero M]
    (h : principalLevel ℚ (Fin 2) (Ideal.span {(M : ℤ)}) ≤ U.map (MulAut.conj g).toMonoidHom) :
    CongruenceSubgroup.IsCongruenceSubgroup
      ((componentGroup U g).comap (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ)) :=
  ⟨M, NeZero.ne M, Subgroup.map_le_iff_le_comap.mp (map_Gamma_le_componentGroup h)⟩

/-- *$`\Gamma_{g,U'}` has finite index in $`\Gamma_{g,U}`* whenever {lean}`U'` is an open and
{lean}`U` a compact subgroup of $`\operatorname{GL}_2(\mathbb{A}_f)`; no containment $`U' \le U` is
assumed. -/
theorem relIndex_componentGroup_ne_zero {U U' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U' : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (componentGroup U' g).relIndex (componentGroup U g) ≠ 0 := by
  -- The index is at most that of `gU'g⁻¹` in `gUg⁻¹`, which is that of `U'` in `U`.
  set φ := GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
  set c := (MulAut.conj g).toMonoidHom
  have hc : (U'.map c).relIndex (U.map c) ≠ 0 := by
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
    exact Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hU' hU
  -- `Γ_{g,U'} = φ⁻¹(gU'g⁻¹) ⊓ GL₂(ℚ)^+` and likewise for `U`
  rw [componentGroup, componentGroup, inf_comm (GLPos _ _), inf_comm (GLPos _ _)]
  exact Subgroup.relIndex_inter_ne_zero (Subgroup.relIndex_comap_ne_zero φ hc) _

end AdelicExamples.GL2

end TauCeti
