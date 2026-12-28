/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Cartan
public import TauCeti.NumberTheory.HeckeRing.GLn.PPrimary
public import TauCeti.NumberTheory.HeckeRing.Map.Injective
public import TauCeti.NumberTheory.HeckeRing.Map.SubgroupExtension

import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.Padics.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-local integral Hecke ring of $`\mathrm{GL}_n` as a $`p`-adic double-coset ring

Shimura's $`p`-local subring $`R_p` of the integral Hecke ring of $`\mathrm{GL}_n`
({name}`HeckeRing.GLn.pLocalSubring`) is spanned by the double cosets of $`p`-primary matrices,
and is the Hecke ring {name}`HeckeRing.GLn.PPrimaryHeckeRing` of the triple
$`(\mathrm{SL}_n(\mathbb{Z}), \Delta_p)`. This file identifies it with the integral local Hecke
ring $`H(\mathrm{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \mathrm{GL}_n(\mathbb{Q}_p))` of
{name}`HeckeRing.GLn.PadicIntegralHeckeRing`, sending
$`\mathrm{SL}_n(\mathbb{Z}) \gamma \mathrm{SL}_n(\mathbb{Z})` to
$`\mathrm{GL}_n(\mathbb{Z}_p) \gamma \mathrm{GL}_n(\mathbb{Z}_p)`
(Rhodes–Shemanske, §3.1 Proposition 3.2).

A left coset $`\gamma \mathrm{SL}_n(\mathbb{Z})` of a $`p`-primary $`\gamma`, which has positive
determinant, is determined by the lattice $`\gamma \mathbb{Z}^n \subseteq \mathbb{Z}^n` spanned by
its columns, of $`p`-power index, and $`\gamma \mathrm{GL}_n(\mathbb{Z}_p)` by its
$`\mathbb{Z}_p`-completion $`\gamma \mathbb{Z}_p^n`. The structure constants of both rings are
Shimura's multiplicities, which count left cosets, that is intermediate lattices, in the
decompositions of products; they are matched coset by coset in two steps:

* along the injective embedding $`\mathrm{GL}_n(\mathbb{Q}) \to \mathrm{GL}_n(\mathbb{Q}_p)`,
  which carries the Hecke ring of $`(\mathrm{SL}_n(\mathbb{Z}), \Delta_p)` to that of the image
  triple ({name}`HeckeCosetModule.mapHomRingEquiv`);
* from the image triple to
  $`(\mathrm{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \mathrm{GL}_n(\mathbb{Q}_p))`, by
  {name}`HeckeCosetModule.mapSubgroupRingEquiv`: $`\mathrm{SL}_n(\mathbb{Z})` is the intersection
  of $`\mathrm{GL}_n(\mathbb{Z}_p)` with the group of positive-determinant matrices over
  $`\mathbb{Z}[1/p]`, and every left coset of
  $`\mathrm{GL}_n(\mathbb{Z}_p) \cap g \mathrm{GL}_n(\mathbb{Z}_p) g^{-1}` in
  $`\mathrm{GL}_n(\mathbb{Z}_p)` meets $`\mathrm{SL}_n(\mathbb{Z})`
  ({forward}`HeckeRing.GLn.exists_mem_map_SLnZ_inv_mul_mem_conjAct`).

The last fact is strong approximation for $`\mathrm{SL}_n`
({name}`PadicInt.exists_mapGL_inv_mul_mem_ker_toZModPow`), together with two properties of a
conjugate $`g \mathrm{GL}_n(\mathbb{Z}_p) g^{-1}`: clearing the denominators of $`g` and
$`g^{-1}` shows that it contains a principal congruence subgroup
({name}`HeckeRing.GLn.exists_map_mem_conjAct_of_mem_ker`), and by the Cartan decomposition it
contains a conjugate of every diagonal matrix with unit entries
({name}`TauCeti.exists_conj_diagGL_mem_conjAct`), hence, in positive rank, elements of
$`\mathrm{GL}_n(\mathbb{Z}_p)` of every unit determinant.

## Main definitions

* {forward}`HeckeRing.GLn.pPrimaryPadicRingEquiv` of $`n` and $`p`: the ring isomorphism
  $`H(\mathrm{SL}_n(\mathbb{Z}), \Delta_p) \simeq_{+*}
  H(\mathrm{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \mathrm{GL}_n(\mathbb{Q}_p))`.
* {forward}`HeckeRing.GLn.pLocalSubringPadicEquiv` of $`n` and $`p`: the ring isomorphism from
  $`R_p`.

## Main results

* {forward}`HeckeRing.GLn.pPrimaryPadicRingEquiv_single`: the double coset of a $`p`-primary
  $`\gamma` goes to the double coset of $`\gamma` in $`\mathrm{GL}_n(\mathbb{Q}_p)`.
* {forward}`HeckeRing.GLn.pLocalSubringPadicEquiv_pPrimaryEquivPLocalSubring`: on $`R_p`, read
  through {name}`HeckeRing.GLn.pPrimaryEquivPLocalSubring`, the comparison is
  {forward}`HeckeRing.GLn.pPrimaryPadicRingEquiv`.
* {forward}`HeckeRing.GLn.pLocalSubringPadicEquiv_diagElem`: $`T(p^{e_1}, \ldots, p^{e_n})` goes
  to the double coset of $`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})`; with
  {name}`HeckeRing.GLn.exists_monotone_eq_mk_diagGL`, every double coset of the integral local
  Hecke ring is the image of a Smith representative with respect to $`\mathrm{SL}_n(\mathbb{Z})`.
* {forward}`HeckeRing.GLn.deg_pPrimaryPadicRingEquiv`,
  {forward}`HeckeRing.GLn.deg_pLocalSubringPadicEquiv`: the comparison preserves degrees.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.2.
* {cite "rhodes1999"}[J. A. Rhodes and T. R. Shemanske,
  _Rationality theorems for Hecke operators on GLₙ_], §3.1, Proposition 3.2.
-/

public section

open Matrix Subgroup DoubleCoset TauCeti
open scoped Pointwise HeckeCosetModule

namespace HeckeRing.GLn

section PPowDen

/-- A rational matrix has {lean}`p`-power denominators if a power of {lean}`p` times it has integer
entries. -/
private def HasPPowDen (p : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.map (Int.cast : ℤ → ℚ) = (p : ℚ) ^ k • M

private theorem HasPPowDen.mul {p n : ℕ} {M N : Matrix (Fin n) (Fin n) ℚ}
    (hM : HasPPowDen p M) (hN : HasPPowDen p N) : HasPPowDen p (M * N) := by
  obtain ⟨k, A, hA⟩ := hM
  obtain ⟨l, B, hB⟩ := hN
  refine ⟨k + l, A * B, ?_⟩
  have h : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    map_mul (Int.castRingHom ℚ).mapMatrix A B
  rw [h, hA, hB, smul_mul_smul_comm, pow_add]

private theorem hasPPowDen_of_hasIntEntries {p n : ℕ} {g : GL (Fin n) ℚ}
    (hg : HasIntEntries n g) : HasPPowDen p (g : Matrix (Fin n) (Fin n) ℚ) := by
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hg
  exact ⟨0, A, by rw [pow_zero, one_smul, hA]⟩

/-- The positive-determinant elements of $`\operatorname{GL}_n(\mathbb{Z}[1/p])` inside
$`\operatorname{GL}_n(\mathbb{Q})`. -/
private def posDetPPowDen (p n : ℕ) : Subgroup (GL (Fin n) ℚ) where
  carrier := {g | 0 < (g : Matrix (Fin n) (Fin n) ℚ).det ∧
    HasPPowDen p (g : Matrix (Fin n) (Fin n) ℚ) ∧ HasPPowDen p (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ)}
  one_mem' := ⟨by simp, hasPPowDen_of_hasIntEntries (hasIntEntries_one n),
    by simpa using hasPPowDen_of_hasIntEntries (p := p) (hasIntEntries_one n)⟩
  mul_mem' := by
    rintro a b ⟨ha, ha₁, ha₂⟩ ⟨hb, hb₁, hb₂⟩
    refine ⟨by rw [Units.val_mul, det_mul]; exact mul_pos ha hb, ha₁.mul hb₁, ?_⟩
    rw [_root_.mul_inv_rev, Units.val_mul]
    exact hb₂.mul ha₂
  inv_mem' := by
    rintro a ⟨ha, ha₁, ha₂⟩
    refine ⟨?_, ha₂, by rwa [inv_inv]⟩
    rw [coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.mpr ha

variable {p n : ℕ}

private theorem mem_posDetPPowDen {g : GL (Fin n) ℚ} :
    g ∈ posDetPPowDen p n ↔ 0 < (g : Matrix (Fin n) (Fin n) ℚ).det ∧
      HasPPowDen p (g : Matrix (Fin n) (Fin n) ℚ) ∧
        HasPPowDen p (↑g⁻¹ : Matrix (Fin n) (Fin n) ℚ) :=
  Iff.rfl

private theorem mem_posDetPPowDen_of_mem_pPrimaryInt {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ pPrimaryInt n p) : γ ∈ posDetPPowDen p n := by
  obtain ⟨hint, k, hk⟩ := mem_pPrimaryInt_iff.mp hγ
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hint
  have hp : (p : ℚ) ^ k ≠ 0 := hk ▸ (isUnits_det_units γ).ne_zero
  refine mem_posDetPPowDen.mpr ⟨((mem_posDetInt_iff n).mp (pPrimaryInt_le_posDetInt n p hγ)).2,
    hasPPowDen_of_hasIntEntries hint, k, A.adjugate, ?_⟩
  have h : A.adjugate.map (Int.cast : ℤ → ℚ) = (A.map Int.cast).adjugate :=
    RingHom.map_adjugate (Int.castRingHom ℚ) A
  rw [h, ← hA, coe_units_inv, inv_def, hk, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hp,
    one_smul]

/-- A rational matrix with {lean}`p`-power denominators whose entries are {lean}`p`-adic integers
has integer entries. -/
private theorem hasIntEntries_of_hasPPowDen [Fact p.Prime] {g : GL (Fin n) ℚ}
    (hg : HasPPowDen p (g : Matrix (Fin n) (Fin n) ℚ))
    (hK : GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) g ∈ padicIntEntries (Fin n) p) :
    HasIntEntries n g := by
  obtain ⟨k, A, hA⟩ := hg
  obtain ⟨B, hB⟩ := Matrix.exists_map_intCast_eq_of_pow_smul_eq hA fun i j ↦ by
    simpa [GeneralLinearGroup.map_apply] using mem_padicIntEntries_iff_norm_le_one.mp hK i j
  exact (hasIntEntries_iff n).mpr ⟨B, hB.symm⟩

end PPowDen

variable (n p : ℕ) [Fact p.Prime]

section Integrality

variable {n p}

/-- A rational matrix with integer entries has entries in $`\mathbb{Z}_p`. -/
theorem map_mem_padicIntEntries_of_hasIntEntries {g : GL (Fin n) ℚ} (hg : HasIntEntries n g) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) g ∈ padicIntEntries (Fin n) p := by
  obtain ⟨A, hA⟩ := (hasIntEntries_iff n).mp hg
  refine mem_padicIntEntries_iff_norm_le_one.mpr fun i j ↦ ?_
  rw [GeneralLinearGroup.map_apply, hA, Matrix.map_apply, map_intCast]
  exact Padic.norm_int_le_one _

/-- A {lean}`p`-primary matrix has entries in $`\mathbb{Z}_p`. -/
theorem map_mem_padicIntEntries_of_mem_pPrimaryInt {γ : GL (Fin n) ℚ}
    (hγ : γ ∈ pPrimaryInt n p) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) γ ∈ padicIntEntries (Fin n) p :=
  map_mem_padicIntEntries_of_hasIntEntries (mem_pPrimaryInt_iff.mp hγ).1

variable (n p) in
/-- For every exponent vector {lean}`e`, the diagonal matrix
$`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})` over $`\mathbb{Q}` maps to the diagonal matrix of
the same powers of {lean}`p` over $`\mathbb{Q}_p`. -/
theorem map_natDiagGL_primePowDiag (e : Fin n → ℕ) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (natDiagGL n (primePowDiag n p e)) =
      GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ e i := by
  have hpos (i : Fin n) : 0 < primePowDiag n p e i := by
    rw [primePowDiag_apply]
    exact pow_pos (Fact.out : p.Prime).pos _
  ext i j
  rw [GeneralLinearGroup.map_apply, natDiagGL_coe n _ hpos, GeneralLinearGroup.coe_diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [primePowDiag_apply, coe_padicPrimeUnit]
  · simp [hij]

end Integrality

section Approximation

variable {n p}

/-- *$`\operatorname{SL}_n(\mathbb{Z})` meets every left coset of
$`\operatorname{GL}_n(\mathbb{Z}_p) \cap g \operatorname{GL}_n(\mathbb{Z}_p) g^{-1}` in
$`\operatorname{GL}_n(\mathbb{Z}_p)`*, for every $`g \in \operatorname{GL}_n(\mathbb{Q}_p)`: each
$`u \in \operatorname{GL}_n(\mathbb{Z}_p)` is $`x y` with $`x \in \operatorname{SL}_n(\mathbb{Z})`
and $`y \in g \operatorname{GL}_n(\mathbb{Z}_p) g^{-1}`. This is the stabilizer condition of
{name}`HeckeCosetModule.mapSubgroupRingEquiv` for the {lean}`p`-adic comparison. -/
theorem exists_mem_map_SLnZ_inv_mul_mem_conjAct (g : GL (Fin n) ℚ_[p]) {u : GL (Fin n) ℚ_[p]}
    (hu : u ∈ GLPadicInt (Fin n) p) :
    ∃ x ∈ (SLnZ n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])),
      x⁻¹ * u ∈ ConjAct.toConjAct g • GLPadicInt (Fin n) p := by
  obtain ⟨N, hN⟩ := exists_map_mem_conjAct_of_mem_ker g
  obtain ⟨k, hk⟩ := TauCeti.exists_conj_diagGL_mem_conjAct (R := ℤ_[p]) g
  rw [← integralGL, ← glPadicInt_eq_integralGL] at hk
  rw [glPadicInt_eq_integralGL] at hu
  obtain ⟨U, rfl⟩ := MonoidHom.mem_range.mp hu
  obtain ⟨t, ht⟩ := exists_det_mul_diagGL_eq_one U
  have hdet : GeneralLinearGroup.det (U * (k * GeneralLinearGroup.diagonal t * k⁻¹)) = 1 := by
    simpa only [map_mul, map_inv, mul_inv_cancel_comm] using ht
  obtain ⟨σ, hσ⟩ := PadicInt.exists_mapGL_inv_mul_mem_ker_toZModPow hdet N
  refine ⟨SpecialLinearGroup.mapGL ℚ_[p] σ, ⟨SpecialLinearGroup.mapGL ℚ σ, coe_mem_SLnZ n σ,
    SpecialLinearGroup.map_mapGL_int _ σ⟩, ?_⟩
  convert mul_mem (hN _ hσ) (inv_mem (hk t)) using 1
  simp only [map_mul, map_inv, SpecialLinearGroup.map_mapGL_int]
  group

/-- Right-coset surjectivity for the comparison: every right coset
$`\operatorname{GL}_n(\mathbb{Z}_p) \delta` of an integral {lean}`δ` contains a {lean}`p`-primary
matrix. -/
private theorem exists_mul_mem_map_pPrimaryInt (δ : padicIntEntries (Fin n) p) :
    ∃ u ∈ GLPadicInt (Fin n) p, u * (δ : GL (Fin n) ℚ_[p]) ∈
      (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) := by
  obtain ⟨δ, hδ⟩ := δ
  obtain ⟨e, -, hδ'⟩ := exists_monotone_mem_doubleCoset_diagGL_pow hδ
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hδ'
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ :=
    exists_mem_map_SLnZ_inv_mul_mem_conjAct (GeneralLinearGroup.diagonal fun i ↦
        padicPrimeUnit p ^ e i)⁻¹
      (inv_mem hk₂)
  rw [mem_conjAct_smul_iff, inv_inv] at hx
  refine ⟨_, mul_mem hx (inv_mem hk₁), natDiagGL n (primePowDiag n p e) * σ⁻¹,
    mul_mem (natDiagGL_primePowDiag_mem_pPrimaryInt n p e)
      (SLnZ_le_pPrimaryInt n p (Subgroup.inv_mem _ hσ)), ?_⟩
  rw [map_mul, map_inv, map_natDiagGL_primePowDiag]
  group

end Approximation

section Comparison

/-- The entrywise embedding $`\operatorname{GL}_n(\mathbb{Q}) \to \operatorname{GL}_n(\mathbb{Q}_p)`
is injective. -/
private theorem map_algebraMap_injective :
    Function.Injective (GeneralLinearGroup.map (n := Fin n) (algebraMap ℚ ℚ_[p])) :=
  GeneralLinearGroup.map_injective (algebraMap ℚ ℚ_[p]).injective

/-- $`\operatorname{SL}_n(\mathbb{Z})` is the intersection of $`\operatorname{GL}_n(\mathbb{Z}_p)`
with the positive-determinant elements of $`\operatorname{GL}_n(\mathbb{Z}[1/p])`. -/
private theorem map_SLnZ_eq_inf :
    (SLnZ n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) = GLPadicInt (Fin n) p ⊓
      (posDetPPowDen p n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨?_, g, mem_posDetPPowDen_of_mem_pPrimaryInt (SLnZ_le_pPrimaryInt n p hg), rfl⟩
    obtain ⟨σ, rfl⟩ := (mem_SLnZ_iff n).mp hg
    rw [SpecialLinearGroup.map_mapGL_int,
      ← SpecialLinearGroup.map_mapGL_int (PadicInt.Coe.ringHom (p := p))]
    exact GLPadicInt.map_mem _
  · rintro _ ⟨hK, g, hg, rfl⟩
    obtain ⟨hdet, h₁, h₂⟩ := mem_posDetPPowDen.mp hg
    refine ⟨g, mem_SLnZ_of_hasIntEntries n hdet
      (hasIntEntries_of_hasPPowDen h₁ (glPadicInt_le_padicIntEntries hK))
      (hasIntEntries_of_hasPPowDen h₂ ?_), rfl⟩
    rw [map_inv]
    exact glPadicInt_le_padicIntEntries (Subgroup.inv_mem _ hK)

private theorem map_pPrimaryInt_le_padicIntEntries :
    (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) ≤
      padicIntEntries (Fin n) p := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact map_mem_padicIntEntries_of_mem_pPrimaryInt hγ

private theorem map_pPrimaryInt_le_map_posDetPPowDen :
    (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])) ≤
      ((posDetPPowDen p n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]))).toSubmonoid := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ, mem_posDetPPowDen_of_mem_pPrimaryInt hγ, rfl⟩

/-- The stabilizer condition for the comparison, {name}`exists_mem_map_SLnZ_inv_mul_mem_conjAct`
stated with the binders of {name}`HeckeCosetModule.mapSubgroupRingEquiv`. -/
-- Stating it separately keeps the elaboration of `pPrimaryPadicRingEquiv` fast.
private theorem padicComparison_stab
    (g : (pPrimaryInt n p).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])))
    (u : GL (Fin n) ℚ_[p]) (hu : u ∈ GLPadicInt (Fin n) p) :
    ∃ x ∈ (SLnZ n).map (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])),
      x⁻¹ * u ∈ ConjAct.toConjAct (g : GL (Fin n) ℚ_[p]) • GLPadicInt (Fin n) p :=
  exists_mem_map_SLnZ_inv_mul_mem_conjAct (n := n) (p := p) g.val hu

/-- *The {lean}`p`-adic comparison* (Rhodes–Shemanske, §3.1 Proposition 3.2): the Hecke ring of
$`(\operatorname{SL}_n(\mathbb{Z}), \Delta_p)` is isomorphic to
$`H(\operatorname{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p))`,
the double coset of a {lean}`p`-primary $`\gamma` going to the double coset of $`\gamma` in
$`\operatorname{GL}_n(\mathbb{Q}_p)` ({forward}`pPrimaryPadicRingEquiv_single`). -/
noncomputable def pPrimaryPadicRingEquiv : PPrimaryHeckeRing n p ≃+* PadicIntegralHeckeRing n p :=
  (HeckeCosetModule.mapHomRingEquiv ℤ (map_algebraMap_injective n p)).trans
    (HeckeCosetModule.mapSubgroupRingEquiv ℤ (map_SLnZ_eq_inf n p)
      (map_pPrimaryInt_le_padicIntEntries n p) (map_pPrimaryInt_le_map_posDetPPowDen n p)
      exists_mul_mem_map_pPrimaryInt (padicComparison_stab n p))

/-- {name}`pPrimaryPadicRingEquiv` sends the double coset
$`\operatorname{SL}_n(\mathbb{Z}) \gamma \operatorname{SL}_n(\mathbb{Z})` of a {lean}`p`-primary
{lean}`γ` to $`\operatorname{GL}_n(\mathbb{Z}_p) \gamma \operatorname{GL}_n(\mathbb{Z}_p)`. -/
@[simp]
theorem pPrimaryPadicRingEquiv_single (γ : pPrimaryInt n p) (b : ℤ) :
    pPrimaryPadicRingEquiv n p
        (HeckeCosetModule.single ℤ (HeckeCoset.mk (SLnZ n) (SLnZ n) γ) b) =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) γ,
          map_mem_padicIntEntries_of_mem_pPrimaryInt γ.property⟩) b := by
  rw [pPrimaryPadicRingEquiv, RingEquiv.trans_apply, HeckeCosetModule.mapHomRingEquiv_single,
    HeckeCoset.mapHom_mk, HeckeCosetModule.mapSubgroupRingEquiv_single, HeckeCoset.map_mk]
  exact congrArg (HeckeCosetModule.single ℤ · b)
    (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- *{name}`pPrimaryPadicRingEquiv` preserves degrees.* -/
@[simp]
theorem deg_pPrimaryPadicRingEquiv (f : PPrimaryHeckeRing n p) :
    LeftCosetModule.deg (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) ℤ
        (pPrimaryPadicRingEquiv n p f) =
      LeftCosetModule.deg (pPrimaryInt n p) (SLnZ n) ℤ f := by
  rw [pPrimaryPadicRingEquiv, RingEquiv.trans_apply, HeckeCosetModule.deg_mapSubgroupRingEquiv,
    HeckeCosetModule.deg_mapHomRingEquiv]

/-- *The {lean}`p`-local integral Hecke ring as a {lean}`p`-adic double-coset ring*: Shimura's
{lean}`p`-local subring $`R_p` of the integral Hecke ring of $`\operatorname{GL}_n` is isomorphic to
$`H(\operatorname{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p))`.
-/
noncomputable def pLocalSubringPadicEquiv : pLocalSubring n p ≃+* PadicIntegralHeckeRing n p :=
  (pPrimaryEquivPLocalSubring n p).symm.trans (pPrimaryPadicRingEquiv n p)

/-- On $`R_p`, read through the identification {name}`pPrimaryEquivPLocalSubring` of the
{lean}`p`-primary Hecke ring with $`R_p`, the comparison is {name}`pPrimaryPadicRingEquiv`. -/
@[simp]
theorem pLocalSubringPadicEquiv_pPrimaryEquivPLocalSubring (f : PPrimaryHeckeRing n p) :
    pLocalSubringPadicEquiv n p (pPrimaryEquivPLocalSubring n p f) =
      pPrimaryPadicRingEquiv n p f := by
  rw [pLocalSubringPadicEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]

/-- {name}`pLocalSubringPadicEquiv` sends $`T(p^{e_1}, \ldots, p^{e_n})` to the double coset of
$`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})` in $`\operatorname{GL}_n(\mathbb{Q}_p)`, for every
exponent vector {lean}`e`. -/
@[simp]
theorem pLocalSubringPadicEquiv_diagElem (e : Fin n → ℕ) :
    pLocalSubringPadicEquiv n p ⟨diagElem (primePowDiag n p e),
        diagElem_primePowDiag_mem_pLocalSubring n p e⟩ =
      HeckeCosetModule.single ℤ (HeckeCoset.mk (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)
        ⟨GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ e i,
          diagGL_padicPrimeUnit_pow_mem_padicIntEntries n p e⟩) 1 := by
  have h : (⟨diagElem (primePowDiag n p e),
      diagElem_primePowDiag_mem_pLocalSubring n p e⟩ : pLocalSubring n p) =
        pPrimaryEquivPLocalSubring n p (HeckeCosetModule.single ℤ
          (HeckeCoset.mk (SLnZ n) (SLnZ n)
            ⟨natDiagGL n (primePowDiag n p e), natDiagGL_primePowDiag_mem_pPrimaryInt n p e⟩) 1) :=
    Subtype.ext (by rw [coe_pPrimaryEquivPLocalSubring, pPrimaryToIntegral_single_natDiagGL])
  rw [h, pLocalSubringPadicEquiv_pPrimaryEquivPLocalSubring, pPrimaryPadicRingEquiv_single]
  exact congrArg (HeckeCosetModule.single ℤ · 1)
    (HeckeCoset.mk_congr_val (map_natDiagGL_primePowDiag n p e))

/-- *{name}`pLocalSubringPadicEquiv` preserves degrees*: an element of $`R_p` and its image have the
same degree. -/
@[simp]
theorem deg_pLocalSubringPadicEquiv (x : pLocalSubring n p) :
    LeftCosetModule.deg (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) ℤ
        (pLocalSubringPadicEquiv n p x) =
      LeftCosetModule.deg (posDetInt n) (SLnZ n) ℤ (x : IntegralHeckeRing n) := by
  obtain ⟨f, rfl⟩ := (pPrimaryEquivPLocalSubring n p).surjective x
  rw [pLocalSubringPadicEquiv_pPrimaryEquivPLocalSubring, deg_pPrimaryPadicRingEquiv,
    coe_pPrimaryEquivPLocalSubring, deg_pPrimaryToIntegral]

end Comparison

end HeckeRing.GLn
