/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Pi
import TauCeti.Algebra.Algebra.IsUnit
import scripts.DocRoles

set_option doc.verso true

/-!
# The filtration of the special fibre defined by a lattice

Let $`B` be a commutative ring, $`\xi \in B`, and $`K` a $`B`-algebra in which $`\xi` becomes
invertible; the motivating case is $`B = B^+_{\mathrm{dR}}`, $`K = B_{\mathrm{dR}}` and $`\xi` a
generator of the kernel of $`\theta`, so that $`B / \xi` is the residue field. For a $`B`-submodule
$`\Lambda \subseteq K^n` and $`m \in \mathbb{Z}` this file defines
$`\operatorname{Fil}^m \Lambda \subseteq (B / \xi)^n` ({forward}`Submodule.latticeFiltration`) as
the reduction modulo $`\xi` of $`B^n \cap \xi^{-m} \Lambda`, that is, of the vectors $`x \in B^n`
with $`\xi^m x \in \Lambda`. When $`B \to K` is injective this image is the quotient
$`(B^n \cap \xi^{-m} \Lambda) / (\xi B^n \cap \xi^{-m} \Lambda)` in which Caraiani–Scholze write the
filtration describing the Bialynicki-Birula map from the affine Grassmannian of
$`\operatorname{GL}_n` to a flag variety. It increases with $`m` and with $`\Lambda`, and it is
equivariant for $`\operatorname{GL}_n(B)`.

For a cocharacter $`\mu = (k_i)` of the diagonal torus, {forward}`TauCeti.diagonalLattice` k is the
lattice $`\mu(\xi) B^n = \oplus \xi^{k_i} B`. If $`B \to K` is injective and
$`g \in \operatorname{GL}_n(B)`, the filtration of the translated lattice $`g \mu(\xi) B^n` is the
image under the reduction of $`g` modulo $`\xi` of the coordinate subspace spanned by the $`e_i`
with $`k_i \le m`. Hence it is a direct summand of $`(B / \xi)^n`, free of rank
$`\#\{i \mid k_i \le m\}` when $`\xi` is not a unit, and its formation commutes with base change
along any ring map $`B \to B'` for which $`B'` also embeds in its coefficient algebra.

## Main definitions

* {forward}`Submodule.latticeFiltration` Λ hξ m: the filtration
  $`\operatorname{Fil}^m \Lambda \subseteq (B / \xi)^n`.
* {forward}`TauCeti.diagonalLattice` k hξ: the lattice $`\mu(\xi) B^n \subseteq K^n` of the
  cocharacter $`\mu = (k_i)`.

## Main results

* {forward}`TauCeti.pow_smul_mem_diagonalLattice_iff`: $`\xi^m v \in \mu(\xi) B^n` exactly when $`v`
  lies in the lattice of the cocharacter $`\mu - m`.
* {forward}`TauCeti.fg_diagonalLattice`, {forward}`TauCeti.span_diagonalLattice`: the lattice of a
  cocharacter is finitely generated and spans $`K^n`.
* {forward}`Submodule.monotone_latticeFiltration`:
  $`\operatorname{Fil}^m \Lambda \subseteq \operatorname{Fil}^{m'} \Lambda` for $`m \le m'`.
* {forward}`Submodule.latticeFiltration_map_mulVecLin`:
  $`\operatorname{Fil}^m (g \Lambda) = (g \bmod \xi) \operatorname{Fil}^m \Lambda` for
  $`g \in \operatorname{GL}_n(B)`.
* {forward}`Submodule.latticeFiltration_diagonalLattice`: $`\operatorname{Fil}^m (\mu(\xi) B^n)`
  consists of the vectors vanishing at every $`i` with $`m < k_i`.
* {forward}`Submodule.latticeFiltration_map_diagonalLattice_eq`:
  $`\operatorname{Fil}^m (g \mu(\xi) B^n)` is the image under $`g \bmod \xi` of the coordinate
  subspace spanned by the $`e_i` with $`k_i \le m`.
* {forward}`Submodule.finrank_latticeFiltration_map_diagonalLattice`:
  $`\operatorname{Fil}^m (g \mu(\xi) B^n)` has rank $`\#\{i \mid k_i \le m\}`.
* {forward}`Submodule.exists_isCompl_latticeFiltration_map_diagonalLattice`:
  $`\operatorname{Fil}^m (g \mu(\xi) B^n)` is a direct summand of $`(B / \xi)^n`.
* {forward}`Submodule.latticeFiltration_map_diagonalLattice_eq_span_image`: for a ring map
  $`\varphi : B \to B'`, the filtration of $`\varphi(g) \mu(\varphi \xi) B'^n` is spanned by the
  image of that of $`g \mu(\xi) B^n`.

## References

* A. Caraiani, P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), Proposition 3.4.3 and its proof.
* L. Fargues, P. Scholze, _Geometrization of the local Langlands correspondence_, §VI.2.
-/

public section

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] {n : Type*} {ξ : B}

namespace Submodule

/-- *The filtration of the special fibre defined by a lattice.* For a {lean}`B`-submodule
$`\Lambda \subseteq K^n`, an element $`\xi \in B` that is invertible in {lean}`K`, and
$`m \in \mathbb{Z}`, $`\operatorname{Fil}^m \Lambda` is the image in $`(B / \xi)^n` of the vectors
$`x \in B^n` with $`\xi^m x \in \Lambda`, i.e. of $`B^n \cap \xi^{-m} \Lambda`. -/
def latticeFiltration (Λ : Submodule B (n → K)) (hξ : IsUnit (algebraMap B K ξ)) (m : ℤ) :
    Submodule (B ⧸ Ideal.span {ξ}) (n → B ⧸ Ideal.span {ξ}) where
  carrier := {y | ∃ x : n → B, (hξ.unit ^ m) • (fun i ↦ algebraMap B K (x i)) ∈ Λ ∧
    (fun i ↦ Ideal.Quotient.mk _ (x i)) = y}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
    refine ⟨x + x', ?_, by ext; simp⟩
    convert Λ.add_mem hx hx' using 1
    ext i
    simp [Units.smul_def]
  zero_mem' := ⟨0, by convert Λ.zero_mem; ext; simp, by ext; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨b • x, ?_, by ext; simp⟩
    convert Λ.smul_mem b hx using 1
    rw [smul_comm b]
    exact congrArg _ (funext fun i ↦ (map_mul (algebraMap B K) b (x i)).trans
      (Algebra.smul_def _ _).symm)

@[simp]
theorem mem_latticeFiltration {Λ : Submodule B (n → K)} {hξ : IsUnit (algebraMap B K ξ)}
    {m : ℤ} {y : n → B ⧸ Ideal.span {ξ}} :
    y ∈ Λ.latticeFiltration hξ m ↔ ∃ x : n → B,
      (hξ.unit ^ m) • (fun i ↦ algebraMap B K (x i)) ∈ Λ ∧
        (fun i ↦ Ideal.Quotient.mk _ (x i)) = y :=
  Iff.rfl

/-- The filtration increases with the lattice. -/
theorem latticeFiltration_mono {Λ Λ' : Submodule B (n → K)} (h : Λ ≤ Λ')
    (hξ : IsUnit (algebraMap B K ξ)) (m : ℤ) :
    Λ.latticeFiltration hξ m ≤ Λ'.latticeFiltration hξ m := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/-- *The filtration is increasing*:
$`\operatorname{Fil}^m \Lambda \subseteq \operatorname{Fil}^{m'} \Lambda` for $`m \le m'`. -/
theorem monotone_latticeFiltration (Λ : Submodule B (n → K)) (hξ : IsUnit (algebraMap B K ξ)) :
    Monotone (Λ.latticeFiltration hξ) := by
  rintro m m' h _ ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  convert Λ.smul_mem (ξ ^ (m' - m).toNat) hx using 1
  rw [Units.smul_def, Units.smul_def, hξ.val_unit_zpow_eq_mul_algebraMap_pow_of_le h, mul_smul,
    algebraMap_smul, smul_comm]

open Matrix

/-- *Equivariance of the filtration.* For $`g \in \operatorname{GL}_n(B)`, the filtration of the
translated lattice $`g \Lambda` is the image of the filtration of {lean}`Λ` under the reduction of
{lean}`g` modulo {lean}`ξ`. -/
theorem latticeFiltration_map_mulVecLin [Fintype n] [DecidableEq n] (g : GL n B)
    (Λ : Submodule B (n → K)) (hξ : IsUnit (algebraMap B K ξ)) (m : ℤ) :
    (Λ.map (((g : Matrix n n B).map (algebraMap B K)).mulVecLin.restrictScalars B)
        ).latticeFiltration hξ m =
      (Λ.latticeFiltration hξ m).map
        ((g : Matrix n n B).map (Ideal.Quotient.mk (Ideal.span {ξ}))).mulVecLin := by
  ext y
  constructor
  · rintro ⟨x, ⟨l, hl, hxl⟩, rfl⟩
    simp only [LinearMap.restrictScalars_apply, mulVecLin_apply] at hxl
    refine ⟨_, ⟨(g : Matrix n n B)⁻¹ *ᵥ x, ?_, rfl⟩, ?_⟩
    · -- `ξ^m g⁻¹ x = g⁻¹ (ξ^m x) = g⁻¹ g l = l`.
      have hinv : (fun i ↦ algebraMap B K (((g : Matrix n n B)⁻¹ *ᵥ x) i)) =
          (g : Matrix n n B)⁻¹.map (algebraMap B K) *ᵥ fun i ↦ algebraMap B K (x i) :=
        funext (RingHom.map_mulVec _ _ _)
      simpa [hinv, ← mulVec_smul, ← hxl, mulVec_mulVec,
        GeneralLinearGroup.coe_map_inv_mul_map] using hl
    · ext i
      simp [RingHom.map_mulVec, mulVec_mulVec, GeneralLinearGroup.coe_map_mul_map_inv]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨g *ᵥ x, ⟨_, hx, ?_⟩, funext (RingHom.map_mulVec _ _ _)⟩
    rw [LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_smul]
    exact congrArg _ (funext (RingHom.map_mulVec _ _ _)).symm

end Submodule

namespace TauCeti

/-- *The lattice of a diagonal cocharacter.* For $`k : n \to \mathbb{Z}`, the {lean}`B`-lattice
$`\mu(\xi) B^n = \{v \in K^n \mid v(i) \in \xi^{k(i)} B \text{ for all } i\}` of the cocharacter
$`\mu = (k_i)` of the diagonal torus, evaluated at {lean}`ξ`. -/
noncomputable def diagonalLattice (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    Submodule B (n → K) :=
  Submodule.pi Set.univ fun i ↦ Submodule.span B {((hξ.unit ^ k i : Kˣ) : K)}

@[simp]
theorem mem_diagonalLattice {k : n → ℤ} {hξ : IsUnit (algebraMap B K ξ)} {v : n → K} :
    v ∈ diagonalLattice k hξ ↔ ∀ i, ∃ b : B, v i = (hξ.unit ^ k i : Kˣ) * algebraMap B K b := by
  simp only [diagonalLattice, Submodule.mem_pi, Set.mem_univ, true_imp_iff,
    Submodule.mem_span_singleton, Algebra.smul_def]
  exact forall_congr' fun i ↦ exists_congr fun b ↦ by rw [mul_comm, eq_comm]

section Displacement

variable [Fintype n]

open Matrix

/-- A matrix divisible entrywise by $`\xi^m` raises the constant diagonal bound by {lean}`m`. -/
theorem mulVec_mem_diagonalLattice_const_add (hξ : IsUnit (algebraMap B K ξ)) (a : ℤ) (m : ℕ)
    {A : Matrix n n B} (hA : ∀ i j, ξ ^ m ∣ A i j) {v : n → K}
    (hv : v ∈ diagonalLattice (fun _ : n ↦ a) hξ) :
    A.map (algebraMap B K) *ᵥ v ∈ diagonalLattice (fun _ : n ↦ a + m) hξ := by
  choose C hC using hA
  choose w hw using mem_diagonalLattice.mp hv
  refine mem_diagonalLattice.mpr fun i ↦ ⟨∑ j, C i j * w j, ?_⟩
  have hp := hξ.val_unit_zpow_eq_mul_algebraMap_pow_of_le
    (m := a) (n := a + m) (by omega)
  simp only [add_sub_cancel_left, Int.toNat_natCast] at hp
  simp only [mulVec, dotProduct, Matrix.map_apply, hC, hw, map_mul, map_sum, Finset.mul_sum, hp]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- A matrix congruent to the identity modulo $`\xi^m` displaces vectors of $`\xi^a B^n` into
$`\xi^{a + m} B^n`. Invertibility is not required for this estimate. -/
theorem mulVec_sub_mem_diagonalLattice_const_add [DecidableEq n]
    (hξ : IsUnit (algebraMap B K ξ)) (a : ℤ) (m : ℕ)
    {A : Matrix n n B} (hA : ∀ i j, ξ ^ m ∣ (A - 1) i j)
    {v : n → K} (hv : v ∈ diagonalLattice (fun _ : n ↦ a) hξ) :
    A.map (algebraMap B K) *ᵥ v - v ∈
      diagonalLattice (fun _ : n ↦ a + m) hξ := by
  have h := mulVec_mem_diagonalLattice_const_add hξ a m hA hv
  simpa [Matrix.map_sub, Matrix.map_one, sub_mulVec] using h

end Displacement

/-- Multiplying by $`\xi^m` shifts the lattice of a cocharacter by {lean}`m`. -/
theorem pow_smul_mem_diagonalLattice_iff (hξ : IsUnit (algebraMap B K ξ))
    (k : n → ℤ) (m : ℕ) {v : n → K} :
    ξ ^ m • v ∈ diagonalLattice k hξ ↔ v ∈ diagonalLattice (fun i ↦ k i - m) hξ := by
  simp only [mem_diagonalLattice]
  refine forall_congr' fun i ↦ exists_congr fun b ↦ ?_
  have h₁ : (ξ ^ m • v) i = ((hξ.unit ^ m : Kˣ) : K) * v i := by
    simp [Algebra.smul_def, Units.val_pow_eq_pow_val]
  have h₂ : hξ.unit ^ k i = hξ.unit ^ m * hξ.unit ^ (k i - m) := by
    rw [← zpow_natCast, ← zpow_add, add_sub_cancel]
  rw [h₁, h₂, Units.val_mul, mul_assoc, Units.mul_right_inj]

/-- The lattice of a cocharacter is finitely generated. -/
theorem fg_diagonalLattice [Finite n] (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    (diagonalLattice k hξ).FG :=
  Submodule.fg_pi fun _ ↦ Submodule.fg_span_singleton _

/-- The lattice of a cocharacter spans $`K^n`: it contains $`\xi^k_i e_i`, a unit multiple of the
coordinate vector $`e_i`. -/
theorem span_diagonalLattice [Finite n] (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    Submodule.span K (diagonalLattice k hξ : Set (n → K)) = ⊤ := by
  classical
  refine eq_top_iff.mpr (((Pi.basisFun K n).unitsSMul fun i ↦ hξ.unit ^ k i).span_eq.ge.trans
    (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  have hmem : Pi.single i ((hξ.unit ^ k i : Kˣ) : K) ∈ diagonalLattice k hξ := by
    rw [mem_diagonalLattice]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hj]⟩
  rw [Module.Basis.unitsSMul_apply, Pi.basisFun_apply, ← Pi.single_smul,
    Units.smul_def, smul_eq_mul, mul_one]
  exact Submodule.subset_span hmem

end TauCeti

namespace Submodule

open Matrix TauCeti

/-- *The filtration of a diagonal lattice.* If $`B \to K` is injective,
$`\operatorname{Fil}^m (\mu(\xi) B^n)` consists of the vectors of $`(B / \xi)^n` vanishing at every
$`i` with $`m < k(i)`; it is the coordinate subspace spanned by the $`e_i` with $`k i \le m`. -/
theorem latticeFiltration_diagonalLattice (hinj : Function.Injective (algebraMap B K))
    (hξ : IsUnit (algebraMap B K ξ)) (k : n → ℤ) (m : ℤ) :
    (diagonalLattice k hξ).latticeFiltration hξ m = pi {i | m < k i} fun _ ↦ ⊥ := by
  ext y
  simp only [mem_pi, mem_bot, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ i hi
    -- `ξ^m x_i ∈ ξ^{k_i} B` with `m < k_i` forces `x_i ∈ ξ^{k_i - m} B ⊆ ξ B`.
    obtain ⟨b, hb⟩ := mem_diagonalLattice.1 hx i
    have hx' : x i = ξ ^ (k i - m).toNat * b := by
      apply hinj
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul,
        hξ.val_unit_zpow_eq_mul_algebraMap_pow_of_le hi.le, mul_assoc] at hb
      simpa only [map_mul] using (Units.mul_right_inj _).1 hb
    dsimp only
    rw [hx', Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (dvd_pow_self ξ (by omega)).mul_right b
  · intro hy
    -- Lift `y`, choosing the lift `0` at the coordinates where `y` must vanish.
    choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    classical
    refine ⟨fun i ↦ if m < k i then 0 else x i, mem_diagonalLattice.2 fun i ↦ ?_,
      funext fun i ↦ ?_⟩
    · simp only [Pi.smul_apply]
      split_ifs with h
      · exact ⟨0, by simp⟩
      · refine ⟨ξ ^ (m - k i).toNat * x i, ?_⟩
        simp [Units.smul_def, hξ.val_unit_zpow_eq_mul_algebraMap_pow_of_le (not_lt.1 h),
          mul_assoc]
    · dsimp only
      split_ifs with h
      · simp [hy i h]
      · exact hx i

variable [Fintype n] [DecidableEq n]

/-- *The filtration of a translated diagonal lattice.* If $`B \to K` is injective, the filtration of
$`g \mu(\xi) B^n` is the image of the coordinate subspace of the $`e_i` with $`k i \le m` under the
reduction of {lean}`g` modulo {lean}`ξ`, written as {name}`mulVecLin` of the reduced matrix as in
{name}`latticeFiltration_map_mulVecLin`. -/
theorem latticeFiltration_map_diagonalLattice_eq
    (hinj : Function.Injective (algebraMap B K)) (hξ : IsUnit (algebraMap B K ξ)) (g : GL n B)
    (k : n → ℤ) (m : ℤ) :
    ((diagonalLattice k hξ).map
        (((g : Matrix n n B).map (algebraMap B K)).mulVecLin.restrictScalars B)).latticeFiltration
        hξ m = (pi {i | m < k i} fun _ ↦ ⊥).map
          ((g : Matrix n n B).map (Ideal.Quotient.mk (Ideal.span {ξ}))).mulVecLin := by
  rw [latticeFiltration_map_mulVecLin, latticeFiltration_diagonalLattice hinj]

/-- {name}`latticeFiltration_map_diagonalLattice_eq` with the reduced matrix written as the linear
equivalence {name}`GeneralLinearGroup.toLin` of the reduction of {lean}`g`, for the rank and
complement theorems. -/
private theorem latticeFiltration_map_diagonalLattice_eq_map_linearEquiv
    (hinj : Function.Injective (algebraMap B K)) (hξ : IsUnit (algebraMap B K ξ)) (g : GL n B)
    (k : n → ℤ) (m : ℤ) :
    ((diagonalLattice k hξ).map
        (((g : Matrix n n B).map (algebraMap B K)).mulVecLin.restrictScalars B)).latticeFiltration
        hξ m = (pi {i | m < k i} fun _ ↦ ⊥).map
          (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ (GeneralLinearGroup.toLin
            (GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {ξ})) g)) :
              (n → B ⧸ Ideal.span {ξ}) →ₗ[B ⧸ Ideal.span {ξ}] n → B ⧸ Ideal.span {ξ}) := by
  rw [latticeFiltration_map_diagonalLattice_eq hinj, ← GeneralLinearGroup.val_map_apply,
    ← GeneralLinearGroup.coe_toLin, ← LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap]

/-- *Rank of the filtration of a translated diagonal lattice.* If $`B \to K` is injective and
{lean}`ξ` is not a unit of {lean}`B`, the filtration $`\operatorname{Fil}^m (g \mu(\xi) B^n)` has
rank {lean}`Fintype.card {i // k i ≤ m}` over $`B / \xi`. -/
theorem finrank_latticeFiltration_map_diagonalLattice [Nontrivial (B ⧸ Ideal.span {ξ})]
    (hinj : Function.Injective (algebraMap B K)) (hξ : IsUnit (algebraMap B K ξ)) (g : GL n B)
    (k : n → ℤ) (m : ℤ) :
    Module.finrank (B ⧸ Ideal.span {ξ})
        (((diagonalLattice k hξ).map
          (((g : Matrix n n B).map (algebraMap B K)).mulVecLin.restrictScalars B)).latticeFiltration
          hξ m) = Fintype.card {i // k i ≤ m} := by
  classical
  have hd : Disjoint {i | k i ≤ m} {i | m < k i} :=
    Set.disjoint_left.2 fun i (hi : k i ≤ m) (hi' : m < k i) ↦ (not_lt.2 hi) hi'
  have hu : Set.univ ⊆ {i | k i ≤ m} ∪ {i | m < k i} := fun i _ ↦ le_or_gt (k i) m
  have h : (pi {i | m < k i} fun _ ↦ ⊥ : Submodule (B ⧸ Ideal.span {ξ}) (n → B ⧸ Ideal.span {ξ})) =
      ⨅ i ∈ {i | m < k i}, LinearMap.ker
        (LinearMap.proj i : (n → B ⧸ Ideal.span {ξ}) →ₗ[B ⧸ Ideal.span {ξ}] _) := by
    ext; simp
  rw [latticeFiltration_map_diagonalLattice_eq_map_linearEquiv hinj, LinearEquiv.finrank_map_eq, h,
    (LinearMap.iInfKerProjEquiv (B ⧸ Ideal.span {ξ}) (fun _ ↦ B ⧸ Ideal.span {ξ}) hd
    hu).finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)

/-- *The filtration of a translated diagonal lattice is a direct summand.* If $`B \to K` is
injective, $`\operatorname{Fil}^m (g \mu(\xi) B^n)` has a complement in $`(B / \xi)^n`, namely the
image under the reduction of {lean}`g` modulo {lean}`ξ` of the coordinate subspace spanned by the
$`e_i` with $`m < k(i)`. -/
theorem exists_isCompl_latticeFiltration_map_diagonalLattice
    (hinj : Function.Injective (algebraMap B K)) (hξ : IsUnit (algebraMap B K ξ)) (g : GL n B)
    (k : n → ℤ) (m : ℤ) :
    ∃ C : Submodule (B ⧸ Ideal.span {ξ}) (n → B ⧸ Ideal.span {ξ}),
      IsCompl (((diagonalLattice k hξ).map
        (((g : Matrix n n B).map (algebraMap B K)).mulVecLin.restrictScalars B)).latticeFiltration
          hξ m) C := by
  rw [latticeFiltration_map_diagonalLattice_eq_map_linearEquiv hinj]
  exact ⟨_, isCompl_map _ (isCompl_pi_bot_compl _)⟩

/-- *Base change of the filtration.* For a ring map $`\varphi : B \to B'` and
$`g \in \operatorname{GL}_n(B)`, the filtration of the base-changed lattice
$`\varphi(g) \mu(\varphi \xi) B'^n` is the $`B' / \varphi \xi`-span of the image of the filtration
of $`g \mu(\xi) B^n` under reduction of {lean}`φ`, provided $`B \to K` and $`B' \to K'` are
injective. -/
theorem latticeFiltration_map_diagonalLattice_eq_span_image {B' K' : Type*} [CommRing B']
    [CommRing K'] [Algebra B' K'] (φ : B →+* B') (hinj : Function.Injective (algebraMap B K))
    (hinj' : Function.Injective (algebraMap B' K')) (hξ : IsUnit (algebraMap B K ξ))
    (hξ' : IsUnit (algebraMap B' K' (φ ξ))) (g : GL n B) (k : n → ℤ) (m : ℤ) :
    ((diagonalLattice k hξ').map
        (((GeneralLinearGroup.map φ g : Matrix n n B').map
          (algebraMap B' K')).mulVecLin.restrictScalars B')).latticeFiltration hξ' m =
      span (B' ⧸ Ideal.span {φ ξ})
        ((fun (y : n → B ⧸ Ideal.span {ξ}) i ↦ Ideal.quotientMap (Ideal.span {φ ξ}) φ
            (Ideal.span_singleton_le_iff_mem _ |>.2 (Ideal.mem_span_singleton_self _)) (y i)) ''
          ((diagonalLattice k hξ).map
            (((g : Matrix n n B).map (algebraMap B K)).mulVecLin.restrictScalars B)
              ).latticeFiltration hξ m) := by
  set φbar := Ideal.quotientMap (Ideal.span {φ ξ}) φ
    (Ideal.span_singleton_le_iff_mem _ |>.2 (Ideal.mem_span_singleton_self _))
  set F : (n → B ⧸ Ideal.span {ξ}) → n → B' ⧸ Ideal.span {φ ξ} := fun v i ↦ φbar (v i)
  -- Reduction of `φ` intertwines the two reductions of `g`.
  have hcomm (v : n → B ⧸ Ideal.span {ξ}) :
      F (((g : Matrix n n B).map (Ideal.Quotient.mk (Ideal.span {ξ}))).mulVecLin v) =
        (((GeneralLinearGroup.map φ g : Matrix n n B').map
          (Ideal.Quotient.mk (Ideal.span {φ ξ}))).mulVecLin) (F v) := by
    -- Entrywise, reducing `g` modulo `ξ` and then applying `φbar` is reducing `φ g` modulo `φ ξ`.
    have hmat : ((g : Matrix n n B).map (Ideal.Quotient.mk (Ideal.span {ξ}))).map φbar =
        (GeneralLinearGroup.map φ g : Matrix n n B').map
          (Ideal.Quotient.mk (Ideal.span {φ ξ})) := by
      ext a b
      simp only [map_apply, GeneralLinearGroup.map_apply, φbar, Ideal.quotientMap_mk]
    ext i
    simp only [F, mulVecLin_apply, RingHom.map_mulVec, hmat, Function.comp_def]
  rw [latticeFiltration_map_diagonalLattice_eq hinj, latticeFiltration_map_diagonalLattice_eq hinj',
    map_coe, Set.image_comm hcomm, span_image, span_image_map_pi_bot]

end Submodule
