/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Line
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.UpperGamma0Line
public import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LevelSubgroup
import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import TauCeti.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of the determinant-$`p` double coset at tame level

Let $`p` be prime, $`N` prime to $`p`, and
$`\Gamma(N) \le \Gamma \le \operatorname{SL}(2, \mathbb{Z})`. Write $`\Gamma_{\mathbb{Q}}` for the
image of $`\Gamma` in $`\operatorname{GL}(2, \mathbb{Q})`, $`H` for the image of $`\Gamma` in
$`\operatorname{GL}(2, \mathbb{Z}/N)`, and $`g = \operatorname{diag}(p, 1)`, both in
$`\operatorname{GL}(2, \mathbb{Q})` and in $`\operatorname{GL}(2, \mathbb{Z}/N)`. The degree of the
double coset $`\Gamma g \Gamma`, that is the relative index
$`[\Gamma_{\mathbb{Q}} : \Gamma_{\mathbb{Q}} \cap g \Gamma_{\mathbb{Q}} g^{-1}]`, is $`p + 1` times
the tame index $`[H : H \cap g H g^{-1}]`
({forward}`CongruenceSubgroup.relIndex_conj_diag_eq_tameIndex_mul`).

For $`\gamma \in \Gamma`, the conjugate $`g^{-1} \gamma g` is integral exactly when $`p` divides the
upper right entry of $`\gamma`. When it is, the reduction of $`g^{-1} \gamma g` modulo $`N` is the
conjugate of the reduction of $`\gamma`, and since $`\Gamma` contains $`\Gamma(N)` it lies in
$`\Gamma` exactly when that reduction lies in $`H`. So the pullback of
$`\Gamma_{\mathbb{Q}} \cap g \Gamma_{\mathbb{Q}} g^{-1}` to $`\Gamma` is the intersection of the
pullback of $`H \cap g H g^{-1}` with the transpose $`\Gamma^0(p)` of $`\Gamma_0(p)`. As
$`\Gamma(N)` lies in the first and $`\Gamma(p)` in the second, the two conditions are independent,
and the index of $`\Gamma^0(p)` contributes the factor $`p + 1`
({name}`CongruenceSubgroup.relIndex_eq_index_of_Gamma_le`).

When $`e = [H : H \cap g H g^{-1}]` exceeds one, the literal double coset therefore has $`e(p + 1)`
left cosets rather than the $`p + 1` branches of the local correspondence at $`p`.

These left cosets are the $`\gamma g \Gamma_{\mathbb{Q}}` for $`\gamma \in \Gamma`, and
$`\gamma g \Gamma_{\mathbb{Q}} = \gamma' g \Gamma_{\mathbb{Q}}` exactly when $`\gamma^{-1} \gamma'`
lies in the subgroup {forward}`CongruenceSubgroup.diagConjSubgroup` at $`p` and $`\Gamma`, the
pullback of $`g \Gamma_{\mathbb{Q}} g^{-1}`
({forward}`CongruenceSubgroup.mk_mapGL_mul_diagonal_eq_mk_iff`). Each one has an integral
determinant-$`p` representative $`M = \gamma g`, and {forward}`CongruenceSubgroup.diagCosetLine`
sends it to the image of $`\operatorname{adj}(M)^T` modulo $`p`, a point of
$`\mathbb{P}^1(\mathbb{F}_p)`: the line through $`(d, -b)` for $`\gamma = [[a, b], [c, d]]`
({forward}`CongruenceSubgroup.diagCosetLine_mk_eq_adjugateLine`). Every other integral
representative $`\gamma g \delta`, with $`\delta \in \Gamma`, gives the same point
({forward}`CongruenceSubgroup.diagCosetLine_mk_eq_adjugateLine_mul`). Two cosets have the same point
exactly when they agree modulo $`\Gamma \cap \Gamma^0(p)`, whose $`p + 1` cosets in $`\Gamma` match
the $`p + 1` points of $`\mathbb{P}^1(\mathbb{F}_p)`
({name}`CongruenceSubgroup.upperCosetLine_bijective`). So the map is surjective
({forward}`CongruenceSubgroup.diagCosetLine_surjective`) and each of its fibers has $`e` elements
({forward}`CongruenceSubgroup.natCard_diagCosetLine_preimage`). By
{name (scope := "TauCeti.NumberTheory.BinaryQuadraticForm.NormalizedAction.Integrality")}`TauCeti.BinaryQuadraticForm.exists_map_eq_normalizedAction_inv_iff`,
for an integral binary form $`Q` the transform $`M^{-1} \cdot Q` is integral exactly when $`Q`
vanishes modulo $`p` at this point.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), Lemma 8.3 (internal pagination p. 58), whose
  full-level coset count this refines by the tame index.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise LinearAlgebra.Projectivization

namespace CongruenceSubgroup

variable {N p : ℕ}

/-- Conjugation by the rational matrix $`\operatorname{diag}(p, 1)`: the conjugate
$`g^{-1} \gamma g` has entries $`a, b / p, p c, d`. -/
private theorem diag_inv_mul_mul_apply (hp : (p : ℚ) ≠ 0) (γ : SL(2, ℤ)) (i j : Fin 2) :
    (((GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ * mapGL ℚ γ *
        GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1] : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) i j =
      ![![(γ 0 0 : ℚ), γ 0 1 / p], ![p * γ 1 0, γ 1 1]] i j := by
  rw [TauCeti.diagGL_inv_mul_mul_apply, mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- If $`\delta = g^{-1} \gamma g` for $`g = \operatorname{diag}(p, 1)`, the entries of {lean}`δ`
are $`a, b / p, p c, d`, stated as identities between integers. -/
private theorem apply_eq_of_mapGL_eq_diag_conj (hp : (p : ℚ) ≠ 0) {γ δ : SL(2, ℤ)}
    (h : mapGL ℚ δ = (GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ *
      mapGL ℚ γ * GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1]) :
    δ 0 0 = γ 0 0 ∧ γ 0 1 = p * δ 0 1 ∧ δ 1 0 = p * γ 1 0 ∧ δ 1 1 = γ 1 1 := by
  have hentry (i j : Fin 2) :=
    congrArg (fun g : GL (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ) i j) h
  simp only [diag_inv_mul_mul_apply, mapGL_coe_matrix] at hentry
  have h00 : ((δ 0 0 : ℤ) : ℚ) = γ 0 0 := by simpa using hentry 0 0
  have h01 : ((γ 0 1 : ℤ) : ℚ) = p * δ 0 1 := by
    have : ((δ 0 1 : ℤ) : ℚ) = γ 0 1 / p := by simpa using hentry 0 1
    rw [eq_div_iff hp] at this
    linear_combination -this
  have h10 : ((δ 1 0 : ℤ) : ℚ) = p * γ 1 0 := by simpa using hentry 1 0
  have h11 : ((δ 1 1 : ℤ) : ℚ) = γ 1 1 := by simpa using hentry 1 1
  exact ⟨by exact_mod_cast h00, by exact_mod_cast h01, by exact_mod_cast h10,
    by exact_mod_cast h11⟩

/-- The conjugate of an integral determinant-one matrix by $`\operatorname{diag}(p, 1)` is integral
exactly when {lean}`p` divides its upper right entry. -/
private theorem exists_mapGL_eq_diag_conj_iff (hp : (p : ℚ) ≠ 0) (γ : SL(2, ℤ)) :
    (∃ δ : SL(2, ℤ), mapGL ℚ δ = (GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ *
        mapGL ℚ γ * GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1]) ↔
      (p : ℤ) ∣ γ 0 1 := by
  constructor
  · rintro ⟨δ, hδ⟩
    exact ⟨δ 0 1, (apply_eq_of_mapGL_eq_diag_conj hp hδ).2.1⟩
  · rintro ⟨b, hb⟩
    refine ⟨TauCeti.conjInvScale p γ b hb, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    simp only [diag_inv_mul_mul_apply, mapGL_coe_matrix]
    have hbQ : (γ 0 1 : ℚ) = p * b := by exact_mod_cast hb
    fin_cases i <;> fin_cases j <;> simp [hbQ, hp]

/-- If $`g^{-1} \gamma g = \delta` for $`g = \operatorname{diag}(p, 1)` over $`\mathbb{Q}`, then the
same holds modulo {lean}`N` for the reductions, with $`g` read in
$`\operatorname{GL}(2, \mathbb{Z}/N)`. -/
private theorem mapGL_zmod_eq_diag_conj (hp : (p : ℚ) ≠ 0) (hpN : p.Coprime N) {γ δ : SL(2, ℤ)}
    (h : mapGL ℚ δ = (GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ *
      mapGL ℚ γ * GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1]) :
    mapGL (ZMod N) δ =
      (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1])⁻¹ * mapGL (ZMod N) γ *
        GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1] := by
  have hpu : (p : ZMod N) * ((ZMod.unitOfCoprime p hpN)⁻¹ : (ZMod N)ˣ) = 1 := by
    rw [← ZMod.coe_unitOfCoprime p hpN]
    exact Units.mul_inv _
  obtain ⟨h00, h01, h10, h11⟩ := apply_eq_of_mapGL_eq_diag_conj hp h
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  rw [TauCeti.diagGL_inv_mul_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h10, h01, ← mul_assoc, mul_comm _ (p : ZMod N), hpu]

/-- The pullback to $`\operatorname{SL}(2, \mathbb{Z})` of
$`\Gamma_{\mathbb{Q}} \cap g \Gamma_{\mathbb{Q}} g^{-1}`, for $`g = \operatorname{diag}(p, 1)`, is
cut out inside {lean}`Γ` by the transpose of $`\Gamma_0(p)` and the pullback of $`H \cap g H g^{-1}`
from $`\operatorname{GL}(2, \mathbb{Z}/N)`. -/
private theorem mem_comap_conj_diag_iff (hp : p.Prime) (hpN : p.Coprime N)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma N ≤ Γ) (γ : SL(2, ℤ)) :
    γ ∈ (ConjAct.toConjAct (GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero), 1]) •
        Γ.map (mapGL ℚ)).comap (mapGL ℚ) ↔
      γ ∈ upperGamma0 p ∧
        γ ∈ (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          Γ.map (mapGL (ZMod N))).comap (mapGL (ZMod N)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv, mem_upperGamma0_iff_dvd]
  constructor
  · rintro ⟨δ, hδΓ, hδ⟩
    refine ⟨(exists_mapGL_eq_diag_conj_iff hp0 γ).mp ⟨δ, hδ⟩, ?_⟩
    rw [← mapGL_zmod_eq_diag_conj hp0 hpN hδ]
    exact ⟨δ, hδΓ, rfl⟩
  · rintro ⟨hdvd, hN⟩
    obtain ⟨δ, hδ⟩ := (exists_mapGL_eq_diag_conj_iff hp0 γ).mpr hdvd
    rw [← mapGL_zmod_eq_diag_conj hp0 hpN hδ] at hN
    -- `Γ(N) ≤ Γ` is the kernel of the reduction, so `Γ` is saturated for it
    exact ⟨δ, (Subgroup.comap_map_eq_self ((TauCeti.ker_mapGL_zmod N).le.trans hΓ)).le hN, hδ⟩

/-- *The degree of the determinant-{lean}`p` double coset at tame level.* Let {lean}`p` be prime,
{lean}`N` prime to {lean}`p`, and $`\Gamma(N) \le \Gamma \le \operatorname{SL}(2, \mathbb{Z})`. Let
$`\Gamma_{\mathbb{Q}}` be the image of {lean}`Γ` in $`\operatorname{GL}(2, \mathbb{Q})`, $`H` the
image of {lean}`Γ` in $`\operatorname{GL}(2, \mathbb{Z}/N)`, and $`g = \operatorname{diag}(p, 1)` in
both groups. Then the degree
$`[\Gamma_{\mathbb{Q}} : \Gamma_{\mathbb{Q}} \cap g \Gamma_{\mathbb{Q}} g^{-1}]` of the double coset
$`\Gamma g \Gamma` is $`p + 1` times the tame index $`[H : H \cap g H g^{-1}]`. -/
theorem relIndex_conj_diag_eq_tameIndex_mul (hp : p.Prime) (hpN : p.Coprime N)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma N ≤ Γ) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero), 1]) •
        Γ.map (mapGL ℚ)).relIndex (Γ.map (mapGL ℚ)) =
      (p + 1) *
        (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
            (Γ.map (map (Int.castRingHom (ZMod N)))).map toGL).relIndex
          ((Γ.map (map (Int.castRingHom (ZMod N)))).map toGL) := by
  have hψ : (toGL.comp (map (Int.castRingHom (ZMod N))) : SL(2, ℤ) →* GL (Fin 2) (ZMod N)) =
      mapGL (ZMod N) := by
    rw [mapGL, algebraMap_int_eq (ZMod N)]
  set L := (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
    Γ.map (mapGL (ZMod N))).comap (mapGL (R := ℤ) (ZMod N))
  -- `Γ(N)` is the kernel of the reduction modulo `N`, so it lies in every pullback `L`
  have hLN : Gamma N ≤ L ⊓ Γ :=
    le_inf ((TauCeti.ker_mapGL_zmod N).ge.trans (Subgroup.ker_le_comap _ _)) hΓ
  have hkey : (ConjAct.toConjAct (GeneralLinearGroup.diagonal
      ![Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero), 1]) • Γ.map (mapGL ℚ)).comap
        (mapGL ℚ) ⊓ Γ = (upperGamma0 p ⊓ L) ⊓ Γ := by
    ext γ
    simp only [Subgroup.mem_inf]
    rw [mem_comap_conj_diag_iff hp hpN hΓ]
  -- Step 1: pull both relative indices back to relative indices in `Γ`, along `mapGL ℚ` on the
  -- left and along the reduction `mapGL (ZMod N)` on the right.
  rw [Subgroup.map_map, hψ, ← Subgroup.relIndex_comap, ← Subgroup.relIndex_comap]
  -- Step 2: the pullback of `Γ_ℚ ∩ g Γ_ℚ g⁻¹` meets `Γ` in `Γ⁰(p) ⊓ L ⊓ Γ` (`hkey`); intersect
  -- with `Γ` to apply it, then drop the intersection again.
  rw [← Subgroup.inf_relIndex_right, hkey, Subgroup.inf_relIndex_right]
  -- Step 3: by the tower law `[Γ : Γ⁰(p) ⊓ L] = [L ⊓ Γ : Γ⁰(p) ⊓ (L ⊓ Γ)] · [Γ : L]`, and the first
  -- factor is `[SL(2, ℤ) : Γ⁰(p)] = p + 1` because `Γ(p) ≤ Γ⁰(p)` and `Γ(N) ≤ L ⊓ Γ`.
  rw [← Subgroup.relIndex_inf_mul_relIndex,
    relIndex_eq_index_of_Gamma_le hpN (Gamma_le_upperGamma0 p) hLN, upperGamma0_prime_index hp]

/-! ### The projective point of a left coset of $`\Gamma g \Gamma` -/

section Cosets

section Stabilizer

variable (p) [NeZero p] (Γ : Subgroup SL(2, ℤ))

/-- For $`g = \operatorname{diag}(p, 1)`, the elements $`\gamma` of
$`\operatorname{SL}(2, \mathbb{Z})` with $`g^{-1} \gamma g \in \Gamma` in
$`\operatorname{GL}(2, \mathbb{Q})`. Inside {lean}`Γ` they form the stabilizer of the left coset
$`g \Gamma`, so the quotient {lean}`Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ` indexes the left cosets
$`\gamma g \Gamma` of the double coset $`\Gamma g \Gamma`. -/
def diagConjSubgroup : Subgroup SL(2, ℤ) :=
  (ConjAct.toConjAct (GeneralLinearGroup.diagonal
      ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1]) •
    Γ.map (mapGL ℚ)).comap (mapGL ℚ)

variable {p Γ}

/-- {lean}`γ` lies in {lean}`diagConjSubgroup p Γ` when $`g^{-1} \gamma g` is the image of an
element of {lean}`Γ`, for $`g = \operatorname{diag}(p, 1)`. -/
theorem mem_diagConjSubgroup_iff {γ : SL(2, ℤ)} :
    γ ∈ diagConjSubgroup p Γ ↔ ∃ δ ∈ Γ, mapGL ℚ δ =
      (GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1])⁻¹ *
        mapGL ℚ γ *
          GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1]
    := by
  simp only [diagConjSubgroup, Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv,
    Subgroup.mem_map]

/-- Two left cosets $`\gamma g \Gamma` and $`\gamma' g \Gamma` of the double coset
$`\Gamma g \Gamma` in $`\operatorname{GL}(2, \mathbb{Q})`, for $`g = \operatorname{diag}(p, 1)`,
agree exactly when $`\gamma^{-1} \gamma'` lies in {lean}`diagConjSubgroup p Γ`. So
$`\gamma \mapsto \gamma g \Gamma` identifies {lean}`Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ` with
the left cosets contained in $`\Gamma g \Gamma`. -/
theorem mk_mapGL_mul_diagonal_eq_mk_iff {γ γ' : SL(2, ℤ)} :
    (QuotientGroup.mk (mapGL ℚ γ * GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1]) :
        GL (Fin 2) ℚ ⧸ Γ.map (mapGL ℚ)) =
      QuotientGroup.mk (mapGL ℚ γ' * GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1]) ↔
      γ⁻¹ * γ' ∈ diagConjSubgroup p Γ := by
  rw [QuotientGroup.eq, mem_diagConjSubgroup_iff, Subgroup.mem_map, map_mul, map_inv]
  simp only [_root_.mul_inv_rev, mul_assoc]

/-- Every element of {lean}`diagConjSubgroup p Γ` has upper right entry divisible by {lean}`p`. -/
theorem diagConjSubgroup_le_upperGamma0 : diagConjSubgroup p Γ ≤ upperGamma0 p := by
  intro γ hγ
  obtain ⟨δ, -, hδ⟩ := mem_diagConjSubgroup_iff.mp hγ
  exact mem_upperGamma0_iff_dvd.mpr ((exists_mapGL_eq_diag_conj_iff _ γ).mp ⟨δ, hδ⟩)

end Stabilizer

variable [hp : Fact p.Prime] {Γ : Subgroup SL(2, ℤ)}

/-- The degree of $`\Gamma g \Gamma` as an index in {lean}`Γ`:
$`[\Gamma : \Gamma \cap \operatorname{diagConjSubgroup}(p, \Gamma)]` is $`p + 1` times the tame
index $`[H : H \cap g H g^{-1}]`. -/
theorem relIndex_diagConjSubgroup (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    (diagConjSubgroup p Γ).relIndex Γ =
      (p + 1) *
        (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
            (Γ.map (map (Int.castRingHom (ZMod N)))).map toGL).relIndex
          ((Γ.map (map (Int.castRingHom (ZMod N)))).map toGL) := by
  rw [diagConjSubgroup, Subgroup.relIndex_comap]
  exact relIndex_conj_diag_eq_tameIndex_mul hp.out hpN hΓ

variable (p Γ) in
/-- *The projective point of a determinant-{lean}`p` coset.* For $`g = \operatorname{diag}(p, 1)`,
the left coset $`\gamma g \Gamma` of the double coset $`\Gamma g \Gamma` is sent to the image modulo
{lean}`p` of $`\operatorname{adj}(M)^T` for any integral representative $`M` of the coset, a point
of $`\mathbb{P}^1(\mathbb{F}_p)`: the line through $`(d, -b)` for $`\gamma = [[a, b], [c, d]]`
({forward}`CongruenceSubgroup.diagCosetLine_mk`,
{forward}`CongruenceSubgroup.diagCosetLine_mk_eq_adjugateLine`,
{forward}`CongruenceSubgroup.diagCosetLine_mk_eq_adjugateLine_mul`). It is
{name}`CongruenceSubgroup.upperCosetLine` composed with the projection to the cosets of
$`\Gamma \cap \Gamma^0(p)` ({forward}`CongruenceSubgroup.diagCosetLine_eq_upperCosetLine`). When
$`p \nmid N` and $`\Gamma(N) \le \Gamma`, it is surjective
({forward}`CongruenceSubgroup.diagCosetLine_surjective`) and each fiber has as many elements as the
tame index $`[H : H \cap g H g^{-1}]`
({forward}`CongruenceSubgroup.natCard_diagCosetLine_preimage`). -/
noncomputable def diagCosetLine :
    Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ → ℙ (ZMod p) (Fin 2 → ZMod p) :=
  upperCosetLine p Γ ∘
    Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono Γ diagConjSubgroup_le_upperGamma0)

/-- The point of a coset $`\gamma g \Gamma` only depends on its image in
$`\Gamma / (\Gamma \cap \Gamma^0(p))`: {name}`diagCosetLine` is {name}`upperCosetLine` composed with
the projection
$`\Gamma / (\Gamma \cap \operatorname{diagConjSubgroup}(p, \Gamma)) \to \Gamma / (\Gamma \cap \Gamma^0(p))`.
-/
theorem diagCosetLine_eq_upperCosetLine
    (c : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) :
    diagCosetLine p Γ c = upperCosetLine p Γ
      (Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono Γ diagConjSubgroup_le_upperGamma0) c) :=
  (rfl)

/-- The point of the coset $`\gamma g \Gamma` is the line through $`(d, -b)` for
$`\gamma = [[a, b], [c, d]]`. -/
@[simp]
theorem diagCosetLine_mk (γ : Γ) :
    diagCosetLine p Γ (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) =
      Projectivization.mk (ZMod p) _
        (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ) := by
  rw [diagCosetLine_eq_upperCosetLine, Subgroup.quotientMapOfLE_apply_mk, upperCosetLine_mk]

/-- The point of the coset $`\gamma g \Gamma` is the image modulo {lean}`p` of
$`\operatorname{adj}(\gamma g)^T`, the adjugate line of the transpose of the integral
determinant-{lean}`p` matrix $`\gamma g = \gamma \operatorname{diag}(p, 1)`. Since
$`\det(\gamma(g)) = p`, the hypotheses {lean}`h0` and {lean}`hdet` are supplied by
{name}`Matrix.map_ne_zero_of_det_eq` (with {name}`Matrix.transpose_eq_zero`) and
{name}`Matrix.det_map_eq_zero_of_det_eq` (with {name}`Matrix.det_transpose`). -/
theorem diagCosetLine_mk_eq_adjugateLine (γ : Γ)
    (h0 : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1]).map
      (Int.castRingHom (ZMod p)))ᵀ ≠ 0)
    (hdet : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1]).map
      (Int.castRingHom (ZMod p)))ᵀ.det = 0) :
    diagCosetLine p Γ (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1]).map
        (Int.castRingHom (ZMod p)))ᵀ.adjugateLine h0 hdet := by
  rw [diagCosetLine_mk]
  refine (adjugateLine_eq_mk _ _ _ ⟨![1, 0], ?_⟩).symm
  ext i
  fin_cases i <;>
    simp [adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

/-- *The point of a coset does not depend on the representative.* Every integral matrix in the left
coset $`\gamma g \Gamma`, for $`g = \operatorname{diag}(p, 1)`, is $`M = \gamma g \delta` with
$`\delta \in \Gamma`, and the point of the coset is the image modulo {lean}`p` of
$`\operatorname{adj}(M)^T`, the adjugate line of $`M^T` modulo {lean}`p`. This holds for every
$`\delta \in \operatorname{SL}(2, \mathbb{Z})`, since right multiplication by {lean}`δ` is
invertible modulo {lean}`p` ({name}`Matrix.adjugateLine_mul_left`, applied to
$`M^T = \delta^T (\gamma g)^T`). -/
theorem diagCosetLine_mk_eq_adjugateLine_mul (γ : Γ) (δ : SL(2, ℤ))
    (h0 : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map
      (Int.castRingHom (ZMod p)))ᵀ ≠ 0)
    (hdet : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map
      (Int.castRingHom (ZMod p)))ᵀ.det = 0) :
    diagCosetLine p Γ (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map
        (Int.castRingHom (ZMod p)))ᵀ.adjugateLine h0 hdet := by
  have hM : ((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1]).det = p := by
    simp [det_diagonal, Fin.prod_univ_two]
  have hM0 := transpose_eq_zero.not.mpr (map_ne_zero_of_det_eq hp.out.one_lt hM)
  have hMdet := (det_transpose _).trans (det_map_eq_zero_of_det_eq hM)
  have hmul : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map
      (Int.castRingHom (ZMod p)))ᵀ = ((δ : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom (ZMod p)))ᵀ * (((γ : Matrix (Fin 2) (Fin 2) ℤ) *
          diagonal ![(p : ℤ), 1]).map (Int.castRingHom (ZMod p)))ᵀ := by
    rw [Matrix.map_mul, transpose_mul]
  rw [diagCosetLine_mk_eq_adjugateLine γ hM0 hMdet,
    ← adjugateLine_mul_left hM0 hMdet (hmul ▸ h0) (hmul ▸ hdet)]
  congr 1
  exact hmul.symm

/-- Every point of $`\mathbb{P}^1(\mathbb{F}_p)` is the point of some left coset of
$`\Gamma g \Gamma`. -/
theorem diagCosetLine_surjective (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    Function.Surjective (diagCosetLine p Γ) := by
  intro x
  obtain ⟨q, rfl⟩ := (upperCosetLine_bijective hpN hΓ).2 x
  obtain ⟨c, rfl⟩ := Subgroup.quotientMapOfLE_surjective
    (Subgroup.subgroupOf_mono Γ (diagConjSubgroup_le_upperGamma0 (Γ := Γ))) q
  exact ⟨c, diagCosetLine_eq_upperCosetLine c⟩

/-- *The fibers of the projective point map have the tame size.* Let {lean}`p` be prime, {lean}`N`
prime to {lean}`p` and $`\Gamma(N) \le \Gamma`. Over each point of $`\mathbb{P}^1(\mathbb{F}_p)` lie
exactly $`e = [H : H \cap g H g^{-1}]` left cosets $`\gamma g \Gamma` of the double coset
$`\Gamma g \Gamma`, where $`H` is the image of {lean}`Γ` in $`\operatorname{GL}(2, \mathbb{Z}/N)`
and $`g = \operatorname{diag}(p, 1)`. -/
theorem natCard_diagCosetLine_preimage (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ)
    (x : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    Nat.card (diagCosetLine p Γ ⁻¹' {x}) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          (Γ.map (map (Int.castRingHom (ZMod N)))).map toGL).relIndex
        ((Γ.map (map (Int.castRingHom (ZMod N)))).map toGL) := by
  have hst : (diagConjSubgroup p Γ).subgroupOf Γ ≤ (upperGamma0 p).subgroupOf Γ :=
    Subgroup.subgroupOf_mono Γ diagConjSubgroup_le_upperGamma0
  obtain ⟨q, rfl⟩ := (upperCosetLine_bijective hpN hΓ).2 x
  -- the fiber is the fiber of `Γ ⧸ (Γ ∩ diagConjSubgroup p Γ) → Γ ⧸ (Γ ∩ Γ⁰(p))` over `q`
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff, diagCosetLine_eq_upperCosetLine,
        upperCosetLine_injective.eq_iff]),
    Subgroup.card_fiber_quotientMapOfLE hst q]
  -- `[Γ ∩ Γ⁰(p) : Γ ∩ diagConjSubgroup p Γ] (p + 1) = [Γ : Γ ∩ diagConjSubgroup p Γ] = (p + 1) e`
  have hs := Subgroup.relIndex_mul_index hst
  rw [index_upperGamma0_subgroupOf p hpN hΓ, ← Subgroup.relIndex,
    relIndex_diagConjSubgroup hpN hΓ, mul_comm] at hs
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) hs

end Cosets

end CongruenceSubgroup
