/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `CongruenceSubgroup.Gamma0`, `Gamma1` and `Gamma` occur in the statements below.
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
-- `ZMod.unitsMap` occurs in the statements below.
public import Mathlib.Data.ZMod.Units
-- `TauCeti.GL2Borel` and `TauCeti.GL2Gamma1` occur in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
-- `TauCeti.GL2Mirabolic` occurs in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Mirabolic
-- `Subgroup.projectiveIndex` occurs in the statements below.
public import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups
-- `Matrix.GeneralLinearGroup.map_neg`: reduction commutes with negation.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- The indices of `Γ₀(N)` and `Γ₁(N)` in `SL(2, ℤ)`, and strong approximation for `SL₂`.
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Level subgroups of $`\operatorname{GL}_2(\mathbb{Z} / N)`

A level of a modular curve is a subgroup $`H` of $`\operatorname{GL}_2(\mathbb{Z} / N)`. Over an
algebraically closed field in which $`N` is invertible, a level-$`H` structure on an elliptic curve
$`E` is an $`H`-orbit of ordered bases of $`E[N]`, written as column frames $`F = (P, Q)^T`, on
which a matrix acts on the right by
$`F \cdot \begin{pmatrix} a & b \\ c & d \end{pmatrix} = (d P - b Q, -c P + a Q)^T`, the adjugate of
the matrix applied to $`F`. The standard levels are the following subgroups, whose preimages in
$`\operatorname{SL}(2, \mathbb{Z})` are the congruence subgroups:

* the trivial subgroup, for $`\Gamma(N)` (full level);
* {name}`TauCeti.GL2Gamma1` over $`\mathbb{Z} / N`, which is $`\{a = 1, c = 0\}`, the stabiliser
  of $`Q`, for $`\Gamma_1(N)`;
* {name}`TauCeti.GL2Borel` over $`\mathbb{Z} / N`, which is $`\{c = 0\}`, the stabiliser of the
  line through $`Q`, for $`\Gamma_0(N)`;
* {name}`TauCeti.GL2Mirabolic` over $`\mathbb{Z} / N`, which is $`\{c = 0, d = 1\}`, the level
  $`\Gamma_1^{\mu}(N)`, whose structures are the embeddings $`\mu_N \to E[N]`; this convention
  follows Calegari and Geraghty.

This file checks these against Mathlib's congruence subgroups: the preimage of each under the
reduction $`\operatorname{SL}(2, \mathbb{Z}) \to \operatorname{GL}_2(\mathbb{Z} / N)` is
$`\Gamma(N)`, $`\Gamma_1(N)`, $`\Gamma_0(N)` and $`\Gamma_1(N)` respectively. The reduction has
image $`\operatorname{SL}_2(\mathbb{Z} / N)` (strong approximation), so for a level $`H` whose
determinant is surjective onto $`(\mathbb{Z} / N)^x` the index of $`H` in
$`\operatorname{GL}_2(\mathbb{Z} / N)` is the index of its preimage in
$`\operatorname{SL}(2, \mathbb{Z})`. Hence
$`[\operatorname{GL}_2(\mathbb{Z} / N) : B] = [\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] = N \prod_{p \mid N} (1 + 1/p)`
and
$`[\operatorname{GL}_2(\mathbb{Z} / N) : \Gamma_1] = [\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(N)]`.

The degree of the modular curve $`X_H` over the $`j`-line is the projective index
$`[\operatorname{GL}_2(\mathbb{Z} / N) : \pm H]` ({name}`Subgroup.projectiveIndex`), not the index:
the two agree for $`\Gamma_0`, which contains $`-1`, while for $`\Gamma_1` and $`N \ge 3` the index
is twice the projective index. For a prime $`p` this gives the degrees $`p + 1` of $`X_0(p)` and
$`(p^2 - 1) / 2` of $`X_1(p)` for $`p \ge 3`.

A level at modulus $`n` is also a level at every multiple $`m` of $`n`, through its preimage under
the reduction $`\operatorname{GL}_2(\mathbb{Z} / m) \to \operatorname{GL}_2(\mathbb{Z} / n)`. This
reduction is surjective for $`m \ne 0` ({forward}`TauCeti.GL2.map_castHom_surjective`), so the
preimage has the same index (Mathlib's {name}`Subgroup.index_comap_of_surjective`) and the same
projective index. Its determinant image is the full preimage of that of $`H` under
$`(\mathbb{Z} / m)^x \to (\mathbb{Z} / n)^x` ({forward}`TauCeti.GL2.map_det_comap_map_castHom`);
these are subgroups at different moduli and are not equal in general.

Conjugate levels $`H` and $`g^{-1} H g` have the same index
({name (scope := "TauCeti.GroupTheory.Index.Map")}`Subgroup.index_smul`), the same projective index
({name}`Subgroup.projectiveIndex_pointwise_smul`) and the same determinant image
({name (scope := "TauCeti.GroupTheory.GroupAction.ConjAct")}`Subgroup.map_conjAct_smul`, as $`\det`
takes values in a commutative group).

## Main results

* {forward}`TauCeti.range_mapGL_zmod`: the reduction
  $`\operatorname{SL}(2, \mathbb{Z}) \to \operatorname{GL}_2(\mathbb{Z} / N)` has image
  $`\operatorname{SL}_2(\mathbb{Z} / N)`.
* {forward}`TauCeti.index_comap_mapGL_zmod`: a level whose determinant is surjective has the same
  index as its preimage in $`\operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.comap_mapGL_GL2Borel`, {forward}`TauCeti.comap_mapGL_GL2Gamma1`,
  {forward}`TauCeti.ker_mapGL_zmod`: the preimages of the standard levels are $`\Gamma_0(N)`,
  $`\Gamma_1(N)` and $`\Gamma(N)`.
* {forward}`TauCeti.comap_mapGL_GL2Mirabolic`: the preimage of the level $`\Gamma_1^{\mu}(N)` is
  also $`\Gamma_1(N)`.
* {forward}`TauCeti.index_GL2Borel_zmod`, {forward}`TauCeti.index_GL2Gamma1_zmod`,
  {forward}`TauCeti.index_GL2Mirabolic_zmod`: their indices.
* {forward}`TauCeti.projectiveIndex_GL2Borel_zmod_prime`,
  {forward}`TauCeti.two_mul_projectiveIndex_GL2Gamma1_zmod`: their projective indices;
  {forward}`TauCeti.two_mul_projectiveIndex_GL2Mirabolic_zmod` for $`\Gamma_1^{\mu}(N)`.
* {forward}`TauCeti.GL2.map_castHom_surjective`: the reduction
  $`\operatorname{GL}_2(\mathbb{Z} / m) \to \operatorname{GL}_2(\mathbb{Z} / n)` is surjective for
  $`n \mid m` and $`m \ne 0`.
* {forward}`TauCeti.GL2.projectiveIndex_comap_map_castHom`,
  {forward}`TauCeti.GL2.map_det_comap_map_castHom`: the projective index and the determinant image
  of a level pulled back to a multiple modulus.

## References

* K. Česnavičius, _A modular description of $`X_0(n)`_, Algebra Number Theory 11 (2017), §4.1.
* D. Zywina, *On the possible images of the mod $`\mathcal{l}` representations associated to
  elliptic curves over $`\mathbb{Q}`*, arXiv:1508.07660, §3.2.
* F. Diamond and J. Shurman, _A First Course in Modular Forms_, GTM 228, §1.2 and §3.1.
* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), for the level $`\Gamma_1^{\mu}(N)`.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup

open scoped MatrixGroups

namespace TauCeti

section Reduction

variable (N : ℕ)

/-- *The image of $`\operatorname{SL}(2, \mathbb{Z})` in $`\operatorname{GL}_2(\mathbb{Z} / N)` is
$`\operatorname{SL}_2(\mathbb{Z} / N)`*: the matrices of determinant $`1`. This is strong
approximation for $`\operatorname{SL}_2`,
{name}`Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`. -/
theorem range_mapGL_zmod :
    (mapGL (ZMod N) : SL(2, ℤ) →* GL (Fin 2) (ZMod N)).range = GeneralLinearGroup.det.ker := by
  rw [mapGL, MonoidHom.range_comp, MonoidHom.range_eq_top_of_surjective _ (by
    simpa only [algebraMap_int_eq] using map_intCast_zmod_surjective (d := N)),
    ← MonoidHom.range_eq_map, range_toGL_eq_ker_det]

variable {N}

/-- *A level with surjective determinant has the index of its preimage in
$`\operatorname{SL}(2, \mathbb{Z})`.* If $`\det : H \to (\mathbb{Z} / N)^x` is surjective, then
{lean}`H` meets every coset of $`\operatorname{SL}_2(\mathbb{Z} / N)`, so its index in
$`\operatorname{GL}_2(\mathbb{Z} / N)` is its relative index in
$`\operatorname{SL}_2(\mathbb{Z} / N)`, the image of $`\operatorname{SL}(2, \mathbb{Z})`. -/
theorem index_comap_mapGL_zmod {H : Subgroup (GL (Fin 2) (ZMod N))}
    (hH : H.map GeneralLinearGroup.det = ⊤) :
    (H.comap (mapGL (R := ℤ) (ZMod N))).index = H.index := by
  have hsup : H ⊔ (GeneralLinearGroup.det : GL (Fin 2) (ZMod N) →* _).ker = ⊤ := by
    rw [← Subgroup.comap_map_eq, hH, Subgroup.comap_top]
  rw [Subgroup.index_comap, range_mapGL_zmod,
    ← Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal, hsup,
    Subgroup.relIndex_top_right]

variable (N)

/-- The preimage in $`\operatorname{SL}(2, \mathbb{Z})` of the upper-triangular matrices modulo
{lean}`N` is $`\Gamma_0(N)`. -/
@[simp]
theorem comap_mapGL_GL2Borel : (GL2Borel (ZMod N)).comap (mapGL (ZMod N)) = Gamma0 N := by
  ext γ
  simp [Gamma0_mem]

/-- The preimage in $`\operatorname{SL}(2, \mathbb{Z})` of {lean}`TauCeti.GL2Gamma1 (ZMod N)` is
$`\Gamma_1(N)`. In $`\operatorname{SL}(2, \mathbb{Z})` the two conditions $`a \equiv 1` and
$`c \equiv 0` force the third condition $`d \equiv 1` of $`\Gamma_1(N)` through the determinant. -/
@[simp]
theorem comap_mapGL_GL2Gamma1 : (GL2Gamma1 (ZMod N)).comap (mapGL (ZMod N)) = Gamma1 N := by
  ext γ
  simp only [Subgroup.mem_comap, GL2Gamma1.mem_iff, mapGL_coe_matrix, algebraMap_int_eq,
    map_apply_coe, Matrix.map_apply, Int.coe_castRingHom, Gamma1_mem]
  refine ⟨fun ⟨h₀, h₁⟩ ↦ ⟨h₀, ?_, h₁⟩, fun ⟨h₀, _, h₁⟩ ↦ ⟨h₀, h₁⟩⟩
  simpa [h₀, h₁] using γ.intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N)

/-- The kernel of the reduction
$`\operatorname{SL}(2, \mathbb{Z}) \to \operatorname{GL}_2(\mathbb{Z} / N)`, the preimage of the
trivial level, is $`\Gamma(N)`. -/
@[simp]
theorem ker_mapGL_zmod : (mapGL (R := ℤ) (n := Fin 2) (ZMod N)).ker = Gamma N := by
  ext γ
  simp only [MonoidHom.mem_ker, Gamma_mem, Units.ext_iff, Units.val_one,
    mapGL_coe_matrix, ← Matrix.ext_iff, Fin.forall_fin_two, algebraMap_int_eq, one_apply_eq,
    one_apply_ne zero_ne_one, one_apply_ne one_ne_zero]
  tauto

/-- *$`[\operatorname{GL}_2(\mathbb{Z} / N) : B] =
[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)]`*, which is $`N \prod_{p \mid N} (1 + 1/p)` by
{name}`CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors`. -/
theorem index_GL2Borel_zmod : (GL2Borel (ZMod N)).index = (Gamma0 N).index := by
  rw [← comap_mapGL_GL2Borel, index_comap_mapGL_zmod GL2Borel.map_det]

/-- *$`[\operatorname{GL}_2(\mathbb{Z} / N) : \Gamma_1] =
[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(N)]`*, which is
$`\varphi(N) [\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)]` by
{name}`CongruenceSubgroup.Gamma1_index`. -/
theorem index_GL2Gamma1_zmod : (GL2Gamma1 (ZMod N)).index = (Gamma1 N).index := by
  rw [← comap_mapGL_GL2Gamma1, index_comap_mapGL_zmod GL2Gamma1.map_det]

/-- *The degree of $`X_0(N)` over the $`j`-line*: as $`-1` is upper triangular, the projective index
of the upper-triangular level is its index $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)]`. -/
theorem projectiveIndex_GL2Borel_zmod :
    (GL2Borel (ZMod N)).projectiveIndex = (Gamma0 N).index := by
  rw [Subgroup.projectiveIndex_eq_index GL2Borel.neg_one_mem, index_GL2Borel_zmod]

/-- *The degree of $`X_0(p)` over the $`j`-line is $`p + 1`.* -/
theorem projectiveIndex_GL2Borel_zmod_prime {p : ℕ} (hp : p.Prime) :
    (GL2Borel (ZMod p)).projectiveIndex = p + 1 := by
  rw [projectiveIndex_GL2Borel_zmod, Gamma0_prime_index p hp]

/-- *The degree of $`X_1(N)` over the $`j`-line, for $`N \ge 3`*: there $`-1 \notin \Gamma_1`, so
the index $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(N)]` is twice the projective index. -/
theorem two_mul_projectiveIndex_GL2Gamma1_zmod (hN : 3 ≤ N) :
    2 * (GL2Gamma1 (ZMod N)).projectiveIndex = (Gamma1 N).index := by
  have : Fact (2 < N) := ⟨hN⟩
  rw [Subgroup.two_mul_projectiveIndex (GL2Gamma1.neg_one_mem_iff.not.mpr ZMod.neg_one_ne_one),
    index_GL2Gamma1_zmod]

/-- *The degree of $`X_1(p)` over the $`j`-line is $`(p^2 - 1) / 2`* for an odd prime {lean}`p`. -/
theorem two_mul_projectiveIndex_GL2Gamma1_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * (GL2Gamma1 (ZMod p)).projectiveIndex = (p - 1) * (p + 1) := by
  rw [two_mul_projectiveIndex_GL2Gamma1_zmod p (by have := hp.two_le; omega),
    Gamma1_prime_index p hp]

/-- The preimage in $`\operatorname{SL}(2, \mathbb{Z})` of the level $`\Gamma_1^{\mu}(N)` $`=`
{lean}`TauCeti.GL2Mirabolic (ZMod N)` is $`\Gamma_1(N)`. In $`\operatorname{SL}(2, \mathbb{Z})` the
two conditions $`c \equiv 0` and $`d \equiv 1` force the third condition $`a \equiv 1` of
$`\Gamma_1(N)` through the determinant. -/
@[simp]
theorem comap_mapGL_GL2Mirabolic : (GL2Mirabolic (ZMod N)).comap (mapGL (ZMod N)) = Gamma1 N := by
  ext γ
  simp only [Subgroup.mem_comap, GL2Mirabolic.mem_iff, mapGL_coe_matrix, algebraMap_int_eq,
    map_apply_coe, Matrix.map_apply, Int.coe_castRingHom, Gamma1_mem]
  refine ⟨fun ⟨h₀, h₁⟩ ↦ ⟨?_, h₁, h₀⟩, fun ⟨_, h₁, h₀⟩ ↦ ⟨h₀, h₁⟩⟩
  simpa [h₀, h₁] using γ.intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N)

/-- *$`[\operatorname{GL}_2(\mathbb{Z} / N) : \Gamma_1^{\mu}] =
[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(N)]`*, the index of
{lean}`TauCeti.GL2Gamma1 (ZMod N)`. -/
theorem index_GL2Mirabolic_zmod : (GL2Mirabolic (ZMod N)).index = (Gamma1 N).index := by
  rw [← comap_mapGL_GL2Mirabolic, index_comap_mapGL_zmod GL2Mirabolic.map_det]

/-- *The degree over the $`j`-line of the modular curve of level $`\Gamma_1^{\mu}(N)`, for
$`N \ge 3`*: as for $`\Gamma_1`, there $`-1 \notin \Gamma_1^{\mu}`, so the index
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(N)]` is twice the projective index. -/
theorem two_mul_projectiveIndex_GL2Mirabolic_zmod (hN : 3 ≤ N) :
    2 * (GL2Mirabolic (ZMod N)).projectiveIndex = (Gamma1 N).index := by
  have : Fact (2 < N) := ⟨hN⟩
  rw [Subgroup.two_mul_projectiveIndex (GL2Mirabolic.neg_one_mem_iff.not.mpr ZMod.neg_one_ne_one),
    index_GL2Mirabolic_zmod]

end Reduction

namespace GL2

section ChangeOfLevel

variable {m n : ℕ} (h : n ∣ m)

/-- *Lifting with a prescribed determinant.* An element {lean}`g` of
$`\operatorname{GL}_2(\mathbb{Z} / n)` lifts to an element of $`\operatorname{GL}_2(\mathbb{Z} / m)`
with any prescribed determinant {lean}`u` reducing to $`\det g`. Write {lean}`g` as an element of
$`\operatorname{SL}_2(\mathbb{Z} / n)` times
{lean}`!![(GeneralLinearGroup.det g : ZMod n), 0; 0, 1]`; the first factor lifts through
$`\operatorname{SL}(2, \mathbb{Z})` by strong approximation, and the second lifts to
{forward_lean}`!![u, 0; 0, 1]`. -/
theorem exists_map_castHom_eq_and_det_eq (g : GL (Fin 2) (ZMod n)) {u : (ZMod m)ˣ}
    (hu : ZMod.unitsMap h u = GeneralLinearGroup.det g) :
    ∃ g' : GL (Fin 2) (ZMod m),
      GeneralLinearGroup.map (ZMod.castHom h (ZMod n)) g' = g ∧ GeneralLinearGroup.det g' = u := by
  set f := GeneralLinearGroup.map (n := Fin 2) (ZMod.castHom h (ZMod n))
  have hD (v : (ZMod m)ˣ) : f (GL2Borel.mk v 1 0) = GL2Borel.mk (ZMod.unitsMap h v) 1 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, GeneralLinearGroup.map_apply, ZMod.unitsMap_def, -ZMod.castHom_apply]
  -- The determinant-one factor `s = g * !![det g, 0; 0, 1]⁻¹` lifts through `SL(2, ℤ)`.
  set s := g * (GL2Borel.mk (GeneralLinearGroup.det g) 1 0)⁻¹ with hs
  have hs1 : s ∈ (GeneralLinearGroup.det : GL (Fin 2) (ZMod n) →* _).ker := by
    simp [hs]
  obtain ⟨γ, hγ⟩ := (range_mapGL_zmod n).ge hs1
  have hγ' : f (mapGL (ZMod m) γ) = s := by
    rw [← hγ, map_mapGL_int]
  refine ⟨mapGL (ZMod m) γ * GL2Borel.mk u 1 0, ?_, by simp⟩
  rw [map_mul, hD, hu, hγ', hs, inv_mul_cancel_right]

/-- *The reduction $`\operatorname{GL}_2(\mathbb{Z} / m) \to \operatorname{GL}_2(\mathbb{Z} / n)` is
surjective* for $`n \mid m` and $`m \ne 0`. For $`m = 0` it is the reduction from
$`\operatorname{GL}_2(\mathbb{Z})`, whose determinants are only $`\pm1`. -/
theorem map_castHom_surjective [NeZero m] :
    Function.Surjective (GeneralLinearGroup.map (n := Fin 2) (ZMod.castHom h (ZMod n))) := by
  intro g
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective h (GeneralLinearGroup.det g)
  obtain ⟨g', hg', -⟩ := exists_map_castHom_eq_and_det_eq h g hu
  exact ⟨g', hg'⟩

/-- *Change of level preserves the projective index*: the preimage in
$`\operatorname{GL}_2(\mathbb{Z} / m)` of a level {lean}`H` of
$`\operatorname{GL}_2(\mathbb{Z} / n)` has the projective index of {lean}`H`, for $`n \mid m` and
$`m \ne 0`. The same holds for the index, by {name}`Subgroup.index_comap_of_surjective` and
{name}`TauCeti.GL2.map_castHom_surjective`. -/
theorem projectiveIndex_comap_map_castHom [NeZero m] (H : Subgroup (GL (Fin 2) (ZMod n))) :
    (H.comap (GeneralLinearGroup.map (ZMod.castHom h (ZMod n)))).projectiveIndex =
      H.projectiveIndex :=
  H.projectiveIndex_comap_of_surjective (GeneralLinearGroup.map_neg _) (map_castHom_surjective h)

/-- *The determinant image under change of level*: the determinants of the preimage in
$`\operatorname{GL}_2(\mathbb{Z} / m)` of a level {lean}`H` of
$`\operatorname{GL}_2(\mathbb{Z} / n)` are the units modulo {lean}`m` that reduce into $`\det(H)`.
This holds for $`m = 0` as well. -/
theorem map_det_comap_map_castHom (H : Subgroup (GL (Fin 2) (ZMod n))) :
    (H.comap (GeneralLinearGroup.map (ZMod.castHom h (ZMod n)))).map GeneralLinearGroup.det =
      (H.map GeneralLinearGroup.det).comap (ZMod.unitsMap h) := by
  ext u
  simp only [Subgroup.mem_map, Subgroup.mem_comap]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, hg, by rw [GeneralLinearGroup.map_det, ZMod.unitsMap_def]⟩
  · rintro ⟨g, hg, hgu⟩
    obtain ⟨g', hg', hdet⟩ := exists_map_castHom_eq_and_det_eq h g hgu.symm
    exact ⟨g', hg' ▸ hg, hdet⟩

end ChangeOfLevel

end GL2

end TauCeti
