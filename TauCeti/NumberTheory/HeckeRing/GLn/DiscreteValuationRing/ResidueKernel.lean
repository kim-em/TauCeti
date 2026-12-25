/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true


/-!
# The single cosets of $`\operatorname{GL}_n(R) \eta_j \operatorname{GL}_n(R)` and kernels of
reductions

Let $`R` be a discrete valuation ring with fraction field $`K`, uniformizer $`\varpi` with image
$`\pi` in $`K`, residue field $`k`, and $`K_0 = \operatorname{GL}_n(R)`. For $`0 \le j \le n` let
$`\eta_j = \operatorname{diag}(\pi^{(j)}, 1^{(n - j)})` ({forward}`HeckeRing.GLn.minusculeDiag`
applied to π, n and j). This file describes the double coset $`K_0 \eta_j K_0` and its decomposition
into single cosets $`K_0 g` by the kernel of the reduction $`k^n \to k^n` of an integral
representative of $`g`, written $`\ker g` below:

* {forward}`HeckeRing.GLn.mem_doubleCoset_minusculeDiag_iff`: $`K_0 \eta_j K_0` is the set $`D_j` of
  the $`g` such that $`g` and $`\pi g^{-1}` are integral and $`\det g` has valuation $`j`; in terms
  of an integral matrix $`A` with image $`g`, the conditions are $`A \cdot B = \varpi \cdot 1` for
  an integral $`B` and $`\det A` associated to $`\varpi^j`. In particular $`K_0 g K_0 = D_j` for
  every $`g \in D_j` ({name}`DoubleCoset.doubleCoset_eq_of_mem`), and $`D_j` is empty for $`j > n`
  ({name}`Matrix.le_card_of_associated_det`).
* {forward}`HeckeRing.GLn.mem_doubleCoset_minusculeDiag_iff_forall_mem_range`: the same description
  of $`K_0 \eta_j K_0` by integrality: $`g`, $`\pi g^{-1}` are integral and $`\det g` is $`\pi^j`
  times a unit of $`R`.
* {forward}`HeckeRing.GLn.mul_inv_mem_integralGL_iff_residueKer_eq`: two such $`g, g'` (of any
  valuations) satisfy $`g g'^{-1} \in K_0`, that is $`K_0 g = K_0 g'`, exactly when the reductions
  of their integral representatives have the same kernel; that kernel has dimension $`j` for
  $`g \in D_j` ({name}`Matrix.finrank_residueKer_eq_of_associated_det`).
* {forward}`HeckeRing.GLn.exists_residueKer_minusculeDiagLift_mul_eq`: every $`j`-dimensional
  subspace of $`k^n` is that kernel for some $`\eta_j u` with $`u \in K_0`.
* {forward}`HeckeRing.GLn.exists_mul_eq_smul_one_and_residueKer_eq`: in particular every subspace of
  $`k^n` is the kernel of the reduction of an integral $`A` with $`A B = \varpi 1` for an integral
  $`B`.
* {forward}`HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps`: for $`j \le n` and each
  $`j`-dimensional subspace $`U` of $`k^n` let $`\gamma_U` be the image of an integral $`A` with
  $`A B = \varpi 1` for an integral $`B` and with $`\ker \bar{A} = U`; then the left cosets
  $`\gamma_U^T K_0` are distinct and their union is $`K_0 \eta_j K_0`, since transposition preserves
  $`K_0 \eta_j K_0` and swaps left and right cosets
  ({name}`HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`,
  {name}`HeckeRing.GLn.transpose_inv_mul_transpose_mem_integralGL_iff`).

Together, $`K_0 g \mapsto \ker g` is a bijection from the single cosets
$`K_0 g \subseteq K_0 \eta_j K_0` to the $`j`-dimensional subspaces of $`k^n`, with representatives
$`\eta_j u`. The number of left cosets $`g K_0 \subseteq K_0 \eta_j K_0`, which index the
split-place Hecke operators $`T^{(j)}`, is computed by {name}`HeckeRing.GLn.degree_minusculeCoset`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.2, Proposition 3.16.
* I. G. Macdonald, _Symmetric functions and Hall polynomials_, 2nd ed., Oxford (1995),
  Chapter V, §2.

The description of $`K_0 \eta_j K_0` and of its single cosets by the kernel of the reduction is
adapted from grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), the file Lib/Weil/Unramified/HeckeGL.lean, declarations the source's lemma
identifying the basic double coset, the source's lemma on membership of a quotient in the local
integral GL, the source's basic coset representative and the source's lemma on membership of the
basic coset representatives and the residue kernel. The coset system of transposed representatives
{forward}`HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps` is adapted from the coverage and
distinctness arguments of the source's lemma on the Hecke function of the inverse basic double coset
and the source's lemma expressing the Hecke operator as a sum in the same file.
-/

public section

open Matrix Module IsLocalRing DoubleCoset TauCeti

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R}

/-- *The single cosets $`\operatorname{GL}_n(R) g` and the kernel of the reduction.* Let
$`g, g' \in \operatorname{GL}_n(K)` have integral representatives $`A, A'` with
$`A \cdot B = \varpi \cdot 1` and $`A' \cdot B' = \varpi \cdot 1` for integral $`B, B'`, that is,
{lean}`g`, {lean}`g'`, $`\pi g^{-1}` and $`\pi g'^{-1}` are integral. Then
$`g g'^{-1} \in \operatorname{GL}_n(R)` exactly when the reductions of {lean}`A` and {lean}`A'` have
the same kernel. -/
theorem mul_inv_mem_integralGL_iff_residueKer_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hϖ : Irreducible ϖ) (hinj : Function.Injective (algebraMap R K)) {g g' : GL ι K}
    {A B A' B' : Matrix ι ι R} (hA : A.map (algebraMap R K) = g) (h : A * B = ϖ • 1)
    (hA' : A'.map (algebraMap R K) = g') (h' : A' * B' = ϖ • 1) :
    g * g'⁻¹ ∈ integralGL R K ι ↔ A.residueKer = A'.residueKer := by
  rw [eq_comm, ← exists_eq_mul_iff_residueKer_eq hϖ h' h]
  rw [MonoidHom.mem_range]
  refine exists_congr fun U ↦ ?_
  rw [eq_mul_inv_iff_mul_eq, eq_comm]
  simp only [Units.ext_iff, Units.val_mul, GeneralLinearGroup.val_map_apply, ← hA, ← hA',
    ← Matrix.map_mul]
  exact (Matrix.map_injective hinj).eq_iff

variable {π : Kˣ} {n : ℕ}

/-- *Representatives of the single cosets of $`K_0 \eta_j K_0`.* For every subspace {lean}`W` of
$`k^n` of dimension {lean}`j`, the integral representative
$`\operatorname{diag}(\varpi^{(j)}, 1^{(n - j)})\, u` of $`\eta_j u` has reduction with kernel
{lean}`W` for some $`u \in \operatorname{GL}_n(R)`. -/
theorem exists_residueKer_minusculeDiagLift_mul_eq (hϖ : Irreducible ϖ) {j : ℕ}
    {W : Submodule (ResidueField R) (Fin n → ResidueField R)}
    (hW : finrank (ResidueField R) W = j) :
    ∃ U : GL (Fin n) R,
      (minusculeDiagLift ϖ n j * (U : Matrix (Fin n) (Fin n) R)).residueKer = W := by
  have hj : j ≤ n := by simpa [hW] using Submodule.finrank_le W
  refine exists_residueKer_mul_eq (minusculeDiagLift ϖ n j) ?_
  rw [hW, finrank_residueKer_eq_of_associated_det hϖ
    (minusculeDiagLift_mul_minusculeDiagLiftCompl ϖ n j) (by rw [det_minusculeDiagLift ϖ hj])]

/-- *Representatives for the subspaces of the residue space.* For a uniformizer {lean}`ϖ`, every
subspace {lean}`W` of $`k^n` is the kernel of the reduction of an integral matrix $`A` with
$`A B = \varpi 1` for an integral $`B`: for {lean}`W` of dimension $`j`, take
$`A = \operatorname{diag}(\varpi^{(j)}, 1^{(n - j)})\, u` with $`u \in \operatorname{GL}_n(R)`. -/
theorem exists_mul_eq_smul_one_and_residueKer_eq (hϖ : Irreducible ϖ)
    (W : Submodule (ResidueField R) (Fin n → ResidueField R)) :
    ∃ A B : Matrix (Fin n) (Fin n) R, A * B = ϖ • 1 ∧ A.residueKer = W := by
  obtain ⟨u, hu⟩ := exists_residueKer_minusculeDiagLift_mul_eq hϖ (W := W) rfl
  refine ⟨_, ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
    minusculeDiagLiftCompl ϖ n (finrank (ResidueField R) W), ?_, hu⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin n) (Fin n) R), ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.one_mul, minusculeDiagLift_mul_minusculeDiagLiftCompl]

/-- *The double coset $`K_0 \eta_j K_0`.* For $`j \le n`, an element $`g \in \operatorname{GL}_n(K)`
lies in $`\operatorname{GL}_n(R) \eta_j \operatorname{GL}_n(R)` exactly when it is the image of an
integral matrix $`A` with $`A \cdot B = \varpi \cdot 1` for some integral $`B` (so that
$`\pi g^{-1}` is integral) and $`\det A` associated to $`\varpi^j`. -/
theorem mem_doubleCoset_minusculeDiag_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {j : ℕ} (hj : j ≤ n) (g : GL (Fin n) K) :
    g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      ∃ A B : Matrix (Fin n) (Fin n) R,
        A.map (algebraMap R K) = g ∧ A * B = ϖ • 1 ∧ Associated A.det (ϖ ^ j) := by
  set D := minusculeDiagLift ϖ n j
  set D' := minusculeDiagLiftCompl ϖ n j
  have hDD' : D * D' = ϖ • 1 := minusculeDiagLift_mul_minusculeDiagLiftCompl ϖ n j
  -- `g = u η_j v` lifts to `u D v`, and `π g⁻¹ = v⁻¹ (π η_j⁻¹) u⁻¹` to `v⁻¹ D' u⁻¹`
  have hlift (u v : GL (Fin n) R) :
      ((u : Matrix (Fin n) (Fin n) R) * D * v) * ((v⁻¹ : GL (Fin n) R) * D' * (u⁻¹ : GL _ R)) =
        ϖ • 1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD']
  have hmap (u v : GL (Fin n) R) :
      ((u : Matrix (Fin n) (Fin n) R) * D * v).map (algebraMap R K) =
      ((GeneralLinearGroup.map (algebraMap R K) u * minusculeDiag π n j *
        GeneralLinearGroup.map (algebraMap R K) v : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    simp [D, Matrix.map_mul, map_minusculeDiagLift hπ]
  constructor
  · rintro hg
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := mem_doubleCoset.mp hg
    refine ⟨_, _, hmap u v, hlift u v, ?_⟩
    rw [det_mul, det_mul, det_minusculeDiagLift ϖ hj, mul_assoc]
    exact (associated_unit_mul_left _ _ (isUnits_det_units u)).trans
      (associated_mul_unit_left _ _ (isUnits_det_units v))
  · rintro ⟨A, B, hA, h, hdet⟩
    -- `D u` has the kernel of `Ā` for some `u`, and then `A = v (D u)` for some `v`
    obtain ⟨u, hu⟩ := exists_residueKer_minusculeDiagLift_mul_eq hϖ
      (finrank_residueKer_eq_of_associated_det hϖ h hdet)
    have hDu : D * (u : Matrix (Fin n) (Fin n) R) * ((u⁻¹ : GL (Fin n) R) * D') = ϖ • 1 := by
      simp [Matrix.mul_assoc, hDD']
    obtain ⟨v, hv⟩ := (exists_eq_mul_iff_residueKer_eq hϖ hDu h).mpr hu
    refine mem_doubleCoset.mpr ⟨_, ⟨v, rfl⟩, _, ⟨u, rfl⟩, Units.ext ?_⟩
    rw [← hA, hv, ← Matrix.mul_assoc, hmap v u]

/-- *The double coset $`K_0 \eta_j K_0` by integrality.* For $`j \le n`, an element
$`g \in \operatorname{GL}_n(K)` lies in $`\operatorname{GL}_n(R) \eta_j \operatorname{GL}_n(R)`,
where $`\eta_j = \operatorname{diag}(\pi^{(j)}, 1^{(n - j)})`, exactly when the entries of {lean}`g`
and of $`\pi g^{-1}` lie in {lean}`R` and $`\det g` is $`\pi^j` times a unit of {lean}`R`. -/
theorem mem_doubleCoset_minusculeDiag_iff_forall_mem_range (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n) (g : GL (Fin n) K) :
    g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      (∀ a b, (g : Matrix (Fin n) (Fin n) K) a b ∈ (algebraMap R K).range) ∧
      (∀ a b, (π : K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
        (algebraMap R K).range) ∧
      ∃ u : Rˣ, (g : Matrix (Fin n) (Fin n) K).det = algebraMap R K u * (π : K) ^ j := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible (K := K) hϖ hπ
  -- the image of the scalar matrix `ϖ • 1` is `π • 1`
  have hscalar : (ϖ • (1 : Matrix (Fin n) (Fin n) R)).map (algebraMap R K) =
      (π : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    ext a b
    by_cases hab : a = b <;> simp [hab, hπ]
  have hg : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hg' : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
  constructor
  · rintro ⟨A, B, hA, hAB, u, hu⟩
    -- `B` is an integral representative of `π g⁻¹`
    have hB : B.map (algebraMap R K) =
        (π : K) • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      have h := congrArg (fun M ↦
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M.map (algebraMap R K)) hAB
      simp only [Matrix.map_mul, hA, hscalar, ← Matrix.mul_assoc, hg', Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    refine ⟨fun a b ↦ ⟨A a b, by rw [← hA, map_apply]⟩,
      fun a b ↦ ⟨B a b, by rw [← smul_eq_mul, ← Matrix.smul_apply, ← hB, map_apply]⟩,
      u⁻¹, ?_⟩
    have hdet : A.det = ↑u⁻¹ * ϖ ^ j := by rw [Units.eq_inv_mul_iff_mul_eq, mul_comm, hu]
    rw [← hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_mul, map_pow, hπ]
  · rintro ⟨hA, hB, u, hu⟩
    choose A hA using fun a b ↦ RingHom.mem_range.mp (hA a b)
    choose B hB using fun a b ↦ RingHom.mem_range.mp (hB a b)
    have hAg : (Matrix.of A).map (algebraMap R K) = g := by
      ext a b
      simp [hA]
    have hBg : (Matrix.of B).map (algebraMap R K) =
        (π : K) • ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      ext a b
      simp [hB]
    refine ⟨Matrix.of A, Matrix.of B, hAg, Matrix.map_injective hinj ?_, ⟨u⁻¹, ?_⟩⟩
    · dsimp only
      rw [Matrix.map_mul, hAg, hBg, hscalar, Matrix.mul_smul, hg]
    · have hdet : (Matrix.of A).det = u * ϖ ^ j := hinj (by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hAg, hu, map_mul, map_pow, hπ])
      rw [hdet, mul_comm (u : R), _root_.mul_assoc, Units.mul_inv, mul_one]

/-- *The single cosets of $`K_0 \eta_j K_0` indexed by subspaces.* Let $`j \le n`, and for each
{lean}`j`-dimensional subspace $`U` of $`k^n` let $`\gamma_U \in \operatorname{GL}_n(K)` be the
image of an integral matrix $`A` with $`A B = \varpi 1` for an integral $`B` and with
$`\ker \bar{A} = U`. Then the cosets $`\gamma_U^T K_0`, one for each such $`U`, are distinct and
their union is $`K_0 \eta_j K_0`. -/
theorem isCosetSystem_minusculeDiag_transpose_reps (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ : ∀ U : Submodule (ResidueField R) (Fin n → ResidueField R),
      finrank (ResidueField R) U = j → ∃ A B : Matrix (Fin n) (Fin n) R,
        A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    Subgroup.IsCosetSystem (integralGL R K (Fin n)) (integralGL R K (Fin n)) (minusculeDiag π n j)
      fun U : {U : Submodule (ResidueField R) (Fin n → ResidueField R) //
          finrank (ResidueField R) U = j} ↦
        (GeneralLinearGroup.transposeMulEquiv (Fin n) (γ U)).unop := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  set K₀ := integralGL R K (Fin n)
  set tr : GL (Fin n) K → GL (Fin n) K := fun g ↦ (GeneralLinearGroup.transposeMulEquiv _ g).unop
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun g hg ↦ ?_, fun ⟨U, hU⟩ ⟨U', hU'⟩ h ↦ Subtype.ext ?_⟩
  · -- each `γ_Uᵀ` lies in `K₀ η_j K₀`, as `det A` is associated to `ϖ ^ dim U = ϖ ^ j`
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ U hU
    rw [transpose_mem_doubleCoset_minusculeDiag_iff, mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
    refine ⟨A, B, hA, hAB, ?_⟩
    have hdet := associated_det_pow_finrank_residueKer hϖ hAB
    rwa [hker, hU] at hdet
  · -- every `g ∈ K₀ η_j K₀` lies in `γ_Uᵀ K₀` for `U` the kernel of `gᵀ`
    have hg' : tr g ∈ doubleCoset (minusculeDiag π n j) K₀ K₀ :=
      (transpose_mem_doubleCoset_minusculeDiag_iff π j g).2 hg
    obtain ⟨A', B', hA', hAB', hdet⟩ := (mem_doubleCoset_minusculeDiag_iff hϖ hπ hj _).1 hg'
    have hU : finrank (ResidueField R) A'.residueKer = j :=
      finrank_residueKer_eq_of_associated_det hϖ hAB' hdet
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ _ hU
    refine Set.mem_iUnion.2 ⟨⟨_, hU⟩, (mem_leftCoset_iff _).2 (SetLike.mem_coe.2 ?_)⟩
    have hgg : tr (tr g) = g := GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv g
    rw [← hgg, transpose_inv_mul_transpose_mem_integralGL_iff,
      mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB, hker]
  · -- distinct subspaces give distinct cosets `γ_Uᵀ K₀`
    obtain ⟨A, B, hA, hAB, rfl⟩ := hγ U hU
    obtain ⟨A', B', hA', hAB', rfl⟩ := hγ U' hU'
    have h' := QuotientGroup.eq.mp h
    rw [transpose_inv_mul_transpose_mem_integralGL_iff,
      mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB] at h'
    exact h'.symm

end HeckeRing.GLn
