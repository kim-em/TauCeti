/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LevelSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The mixed levels $`\Gamma_1(N) \cap \Gamma_0(M)`

For $`N \mid M`, the mixed level $`\Gamma_1(N) \cap \Gamma_0(M)` is the subgroup of
$`\operatorname{GL}_2(\mathbb{Z} / M)` of matrices {forward_lean}`!![a, b; c, d]` with $`c = 0` and
$`a \equiv 1 \bmod N`: the intersection of the upper-triangular level
{forward_lean}`TauCeti.GL2Borel (ZMod M)` with the preimage of
{forward_lean}`TauCeti.GL2Gamma1 (ZMod N)` under the reduction
$`\operatorname{GL}_2(\mathbb{Z} / M) \to \operatorname{GL}_2(\mathbb{Z} / N)`. For an elliptic
curve $`E` over an algebraically closed field in which $`M` is invertible, under the adjugate right
action $`(P, Q)^{T} \cdot \begin{pmatrix} a & b \\ c & d \end{pmatrix} = (dP - bQ, -cP + aQ)^{T}` on
column frames of bases of $`E[M]`, it is the stabiliser of the cyclic subgroup $`\langle Q\rangle`
of order $`M` together with the point $`(M / N) Q` of order $`N`.

The preimage of the mixed level in $`\operatorname{SL}(2, \mathbb{Z})` is
$`\Gamma_1(N) \sqcap \Gamma_0(M)`. The upper-left entry maps the upper-triangular level onto
$`(\mathbb{Z} / N)^x` with kernel the mixed level, so its index in
$`\operatorname{GL}_2(\mathbb{Z} / M)` is
$`\varphi(N) [\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(M)] = \varphi(N) \psi(M)`. It contains
$`-1` exactly when $`N \mid 2`, and its determinant image is all of $`(\mathbb{Z} / M)^x`. For
$`N = M` it is the level $`\Gamma_1(N)`, and for $`N = 1` the level $`\Gamma_0(M)`.

## Main definitions

* {forward_lean}`TauCeti.GL2Gamma1Gamma0 h`: the mixed level $`\Gamma_1(N) \cap \Gamma_0(M)` in
  $`\operatorname{GL}_2(\mathbb{Z} / M)`, for $`h : N \mid M`.

## Main results

* {forward}`TauCeti.GL2Gamma1Gamma0.comap_mapGL`: its preimage in
  $`\operatorname{SL}(2, \mathbb{Z})` is $`\Gamma_1(N) \sqcap \Gamma_0(M)`.
* {forward}`TauCeti.GL2Gamma1Gamma0.index_eq`: its index is
  $`\varphi(N) [\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(M)]`.
* {forward}`TauCeti.GL2Gamma1Gamma0.neg_one_mem_iff`: it contains $`-1` exactly when $`N \mid 2`.
* {forward}`TauCeti.GL2Gamma1Gamma0.map_det`: its determinant image is all of $`(\mathbb{Z} / M)^x`.
* {forward}`TauCeti.GL2Gamma1Gamma0.dvd_refl_eq_GL2Gamma1` and
  {forward}`TauCeti.GL2Gamma1Gamma0.one_dvd_eq_GL2Borel`: the cases $`N = M` and $`N = 1`.

## References

* K. Česnavičius, _A modular description of $`X_0(n)`_, Algebra Number Theory 11 (2017), §4.1.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup

open scoped MatrixGroups

namespace TauCeti

variable {N M : ℕ} (h : N ∣ M)

/-- *The mixed level $`\Gamma_1(N) \cap \Gamma_0(M)`* in $`\operatorname{GL}_2(\mathbb{Z} / M)`, for
$`N \mid M`: the upper-triangular matrices whose upper-left entry is $`1` modulo {lean}`N`. -/
def GL2Gamma1Gamma0 : Subgroup (GL (Fin 2) (ZMod M)) :=
  (GL2Gamma1 (ZMod N)).comap (GeneralLinearGroup.map (ZMod.castHom h (ZMod N))) ⊓
    GL2Borel (ZMod M)

namespace GL2Gamma1Gamma0

variable {h}

@[simp]
theorem mem_iff {g : GL (Fin 2) (ZMod M)} :
    g ∈ GL2Gamma1Gamma0 h ↔
      ZMod.castHom h (ZMod N) ((g : Matrix (Fin 2) (Fin 2) (ZMod M)) 0 0) = 1 ∧
        (g : Matrix (Fin 2) (Fin 2) (ZMod M)) 1 0 = 0 := by
  simp only [GL2Gamma1Gamma0, Subgroup.mem_inf, Subgroup.mem_comap, GL2Gamma1.mem_iff,
    GL2Borel.mem_iff, GeneralLinearGroup.map_apply]
  constructor
  · rintro ⟨⟨h₀, -⟩, h₁⟩
    exact ⟨h₀, h₁⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨⟨h₀, by rw [h₁, map_zero]⟩, h₁⟩

variable (h)

theorem le_comap_GL2Gamma1 :
    GL2Gamma1Gamma0 h ≤
      (GL2Gamma1 (ZMod N)).comap (GeneralLinearGroup.map (ZMod.castHom h (ZMod N))) :=
  inf_le_left

theorem le_GL2Borel : GL2Gamma1Gamma0 h ≤ GL2Borel (ZMod M) :=
  inf_le_right

/-- *The preimage of the mixed level in $`\operatorname{SL}(2, \mathbb{Z})` is
$`\Gamma_1(N) \sqcap \Gamma_0(M)`.* -/
@[simp]
theorem comap_mapGL : (GL2Gamma1Gamma0 h).comap (mapGL (ZMod M)) = Gamma1 N ⊓ Gamma0 M := by
  rw [GL2Gamma1Gamma0, Subgroup.comap_inf, Subgroup.comap_comap, map_comp_mapGL_int,
    comap_mapGL_GL2Gamma1, comap_mapGL_GL2Borel]

/-- The upper-left entry modulo {lean}`N` of an upper-triangular matrix, as a homomorphism to
$`(\mathbb{Z} / N)^x`; its kernel is the mixed level. -/
noncomputable def upperLeftHom : GL2Borel (ZMod M) →* (ZMod N)ˣ :=
  (ZMod.unitsMap h).comp ((MonoidHom.fst _ _).comp GL2Borel.diag)

@[simp]
theorem val_upperLeftHom (g : GL2Borel (ZMod M)) :
    (upperLeftHom h g : ZMod N) = ZMod.castHom h (ZMod N)
      (((g : GL (Fin 2) (ZMod M)) : Matrix (Fin 2) (Fin 2) (ZMod M)) 0 0) := by
  simp [upperLeftHom, ZMod.unitsMap_val]

theorem ker_upperLeftHom :
    (upperLeftHom h).ker = (GL2Gamma1Gamma0 h).subgroupOf (GL2Borel (ZMod M)) := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_iff, Units.ext_iff,
    val_upperLeftHom, Units.val_one, GL2Borel.apply_one_zero, and_true]

theorem upperLeftHom_surjective [NeZero M] : Function.Surjective (upperLeftHom h) :=
  (ZMod.unitsMap_surjective h).comp (Prod.fst_surjective.comp GL2Borel.diag_surjective)

/-- *$`[\Gamma_0(M) : \Gamma_1(N) \cap \Gamma_0(M)] = \varphi(N)`* in
$`\operatorname{GL}_2(\mathbb{Z} / M)`. -/
theorem relIndex_GL2Borel [NeZero M] :
    (GL2Gamma1Gamma0 h).relIndex (GL2Borel (ZMod M)) = N.totient := by
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne M) h⟩
  rw [Subgroup.relIndex, ← ker_upperLeftHom, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (upperLeftHom_surjective h), Subgroup.card_top,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- *The index of the mixed level is $`\varphi(N) \psi(M)`*, where
$`\psi(M) = [\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(M)]`. -/
theorem index_eq : (GL2Gamma1Gamma0 h).index = N.totient * (Gamma0 M).index := by
  rw [← Subgroup.relIndex_mul_index (le_GL2Borel h), index_GL2Borel_zmod]
  rcases eq_zero_or_neZero M with rfl | _
  · rw [Gamma0_zero_index, mul_zero, mul_zero]
  · rw [relIndex_GL2Borel]

/-- *$`-1` lies in the mixed level exactly when $`N \mid 2`.* -/
theorem neg_one_mem_iff : (-1 : GL (Fin 2) (ZMod M)) ∈ GL2Gamma1Gamma0 h ↔ N ∣ 2 := by
  rw [GL2Gamma1Gamma0, Subgroup.mem_inf, Subgroup.mem_comap, GeneralLinearGroup.map_neg, map_one,
    GL2Gamma1.neg_one_mem_iff, and_iff_left GL2Borel.neg_one_mem, ZMod.neg_one_eq_one_iff,
    Nat.dvd_prime Nat.prime_two]

/-- *The projective index of the mixed level* is its index for $`N \mid 2`. -/
theorem projectiveIndex_eq_index (hN : N ∣ 2) :
    (GL2Gamma1Gamma0 h).projectiveIndex = (GL2Gamma1Gamma0 h).index :=
  Subgroup.projectiveIndex_eq_index ((neg_one_mem_iff h).mpr hN)

/-- *The projective index of the mixed level* is half its index unless $`N \mid 2`. -/
theorem two_mul_projectiveIndex (hN : ¬N ∣ 2) :
    2 * (GL2Gamma1Gamma0 h).projectiveIndex = (GL2Gamma1Gamma0 h).index :=
  Subgroup.two_mul_projectiveIndex ((neg_one_mem_iff h).not.mpr hN)

/-- *The determinant maps the mixed level onto $`(\mathbb{Z} / M)^x`*:
{forward_lean}`!![1, 0; 0, u]` has determinant $`u`. -/
theorem map_det : (GL2Gamma1Gamma0 h).map GeneralLinearGroup.det = ⊤ :=
  eq_top_iff.mpr fun u _ ↦
    ⟨GL2Borel.mk 1 u 0, mem_iff.mpr ⟨by simp [-ZMod.castHom_apply], by simp⟩, by simp⟩

/-- For $`N = M` the mixed level is $`\Gamma_1(N)`. -/
theorem dvd_refl_eq_GL2Gamma1 : GL2Gamma1Gamma0 (dvd_refl N) = GL2Gamma1 (ZMod N) := by
  rw [GL2Gamma1Gamma0, ZMod.castHom_self, GeneralLinearGroup.map_id, Subgroup.comap_id,
    inf_eq_left]
  exact GL2Gamma1.le_GL2Borel

/-- For $`N = 1` the mixed level is $`\Gamma_0(M)`. -/
theorem one_dvd_eq_GL2Borel : GL2Gamma1Gamma0 (one_dvd M) = GL2Borel (ZMod M) := by
  rw [GL2Gamma1Gamma0, inf_eq_right]
  intro g _
  simp [Subsingleton.elim _ (1 : ZMod 1)]

end GL2Gamma1Gamma0

end TauCeti
