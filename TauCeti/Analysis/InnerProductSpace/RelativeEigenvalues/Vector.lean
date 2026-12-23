/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalue vectors of a Hermitian form relative to a Hermitian form

Let $`E` be a finite-dimensional vector space of dimension $`n` over $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}`, $`h` a positive definite Hermitian form on $`E` and $`a` a Hermitian form. A vector
$`\mu \in \mathbb{R}^n` is an *eigenvalue vector of $`a` relative to $`h`*
(the proposition {forward}`TauCeti.IsRelEigenvalueVector` applied to $`h`, $`a` and $`\mu`) when
there is a family $`b_1, \ldots, b_n` with $`h(b_i, b_j) = \delta_{ij}` and
$`a(b_i, b_j) = \mu_i\cdot\delta_{ij}`: an $`h`-orthonormal basis diagonalizing $`a`. Such a
family exists by simultaneous diagonalization, and the $`\mu` it gives are exactly
the reorderings of the relative eigenvalue vector $`\lambda[a]` of $`a` for the inner product $`h`
({name}`LinearMap.IsSymm.relEigenvalues`). This is how the eigenvalues of
$`\chi + i \partial\partial\operatorname{bar}(\varphi)` relative to a Hermitian metric enter a
complex Hessian equation, where only symmetric functions of $`\mu` occur.

The forms are plain functions $`E \to E \to \mathbb{k}`, so that the Hermitian form of a real
two-form which is not of type (1,1) still has a meaning; the results take sesquilinear forms.

## Main definitions

* {forward}`TauCeti.IsRelEigenvalueVector` (applied to $`h`, $`a` and $`\mu`): $`\mu` is an
  eigenvalue vector of $`a` relative to $`h`.

## Main results

* {forward}`TauCeti.IsRelEigenvalueVector.comp_perm`: eigenvalue vectors are closed under
  reordering.
* {forward}`TauCeti.IsRelEigenvalueVector.add_smul_self`,
  {forward}`TauCeti.IsRelEigenvalueVector.smul_right` and
  {forward}`TauCeti.IsRelEigenvalueVector.smul_left`: the eigenvalue vectors of $`a + t\cdot h`, of
  $`s\cdot a`, and of $`a` relative to $`s\cdot h`.
* {forward}`LinearMap.IsSymm.isRelEigenvalueVector_relEigenvalues`: relative to an inner product,
  $`\lambda[a]` is an eigenvalue vector of $`a`.
* {forward}`TauCeti.exists_isRelEigenvalueVector`: for $`h` positive definite Hermitian and $`a`
  Hermitian, there is a decreasingly sorted eigenvalue vector.
* {forward}`TauCeti.IsRelEigenvalueVector.eq_of_antitone`: it is unique.
* {forward}`TauCeti.IsRelEigenvalueVector.isSymm_left`,
  {forward}`TauCeti.IsRelEigenvalueVector.re_apply_self_pos` and
  {forward}`TauCeti.IsRelEigenvalueVector.isSymm_right`: conversely, in finite dimension, an
  eigenvalue vector forces $`h` to be positive definite Hermitian and $`a` to be Hermitian.
* {forward}`TauCeti.IsRelEigenvalueVector.forall_pos_iff`: an eigenvalue vector has positive entries
  exactly when $`a` is positive definite.
* {forward}`TauCeti.IsRelEigenvalueVector.exists_perm_eq` and
  {forward}`TauCeti.IsRelEigenvalueVector.isRelEigenvalueVector_iff_exists_perm`: any two eigenvalue
  vectors are reorderings of each other, and the eigenvalue vectors are exactly the reorderings of
  one of them.
* {forward}`TauCeti.isRelEigenvalueVector_smul_iff`: for any $`h`, the eigenvalue vectors of
  $`s\cdot h` relative to $`h` are $`s\cdot e`, where $`e = (1, \ldots, 1)` is one for $`h` relative
  to itself.
* {forward}`TauCeti.isRelEigenvalueVector_smul_self_iff`,
  {forward}`TauCeti.isRelEigenvalueVector_self_iff`: $`s\cdot h` has the eigenvalue vector
  $`s\cdot e`, $`e = (1, \ldots, 1)`, relative to $`h`, and $`h` has $`e`.

## Implementation notes

The proofs equip $`E` with the inner product $`h` ({name}`LinearMap.IsSymm.innerProductCore`) and
apply the spectral theory of {name}`LinearMap.IsSymm.relEigenvalues`. The statements only involve
the module structure of $`E`, so they apply to a normed space such as the model space of a complex
manifold, whose own norm plays no role.

## References

* G. Székelyhidi, _Fully non-linear elliptic equations on compact Hermitian manifolds_,
  J. Differential Geom. 109 (2018), Section 2.
* B. Guo, D. H. Phong and F. Tong, _On L∞ estimates for complex Monge–Ampère equations_,
  Ann. of Math. 198 (2023), Section 2.
-/

public section

open Module (finrank)
open scoped ComplexConjugate

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- {lean}`μ` is an *eigenvalue vector of the form {lean}`a` relative to the form {lean}`h`*: there
is a family $`b_1, \ldots, b_n`, $`n = \dim E`, with $`h(b_i, b_j) = \delta_{ij}` and
$`a(b_i, b_j) = \mu_i\cdot\delta_{ij}`. For a positive definite Hermitian {lean}`h` and a Hermitian
{lean}`a` on a finite-dimensional {lean}`E`, such a family is an {lean}`h`-orthonormal basis
diagonalizing {lean}`a`, and {lean}`μ` is determined up to the order of its entries
({forward}`IsRelEigenvalueVector.isRelEigenvalueVector_iff_exists_perm`). When {lean}`E` is
infinite-dimensional, {lean}`finrank 𝕜 E = 0`, so the family and {lean}`μ` are empty and the
condition holds trivially. -/
def IsRelEigenvalueVector (h a : E → E → 𝕜) (μ : Fin (finrank 𝕜 E) → ℝ) : Prop :=
  ∃ b : Fin (finrank 𝕜 E) → E, ∀ i j,
    h (b i) (b j) = (if i = j then 1 else 0) ∧ a (b i) (b j) = (if i = j then (μ i : 𝕜) else 0)

/-- Unfolding lemma for {name}`IsRelEigenvalueVector`. -/
theorem isRelEigenvalueVector_def (h a : E → E → 𝕜) (μ : Fin (finrank 𝕜 E) → ℝ) :
    IsRelEigenvalueVector h a μ ↔ ∃ b : Fin (finrank 𝕜 E) → E, ∀ i j,
      h (b i) (b j) = (if i = j then 1 else 0) ∧ a (b i) (b j) = (if i = j then (μ i : 𝕜) else 0) :=
  Iff.rfl

/-- *Eigenvalue vectors are closed under reordering.* -/
theorem IsRelEigenvalueVector.comp_perm {h a : E → E → 𝕜} {μ : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector h a μ) (σ : Equiv.Perm (Fin (finrank 𝕜 E))) :
    IsRelEigenvalueVector h a (μ ∘ σ) := by
  obtain ⟨b, hb⟩ := hμ
  exact ⟨b ∘ σ, fun i j ↦ by simpa [σ.injective.eq_iff] using hb (σ i) (σ j)⟩

/-- *Shifting by a multiple of {lean}`h` shifts the eigenvalues*: $`a + t\cdot h` has the eigenvalue
vector $`\mu + t\cdot e` relative to {lean}`h`. -/
theorem IsRelEigenvalueVector.add_smul_self {h a : E → E → 𝕜} {μ : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector h a μ) (t : ℝ) :
    IsRelEigenvalueVector h (fun u v ↦ a u v + (t : 𝕜) * h u v) (μ + fun _ ↦ t) := by
  obtain ⟨b, hb⟩ := hμ
  refine ⟨b, fun i j ↦ ⟨(hb i j).1, ?_⟩⟩
  beta_reduce
  rw [(hb i j).1, (hb i j).2]
  split_ifs <;> simp

/-- *Scaling the form scales the eigenvalues*: $`s\cdot a` has the eigenvalue vector $`s\cdot\mu`
relative to {lean}`h`. -/
theorem IsRelEigenvalueVector.smul_right {h a : E → E → 𝕜} {μ : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector h a μ) (s : ℝ) :
    IsRelEigenvalueVector h (fun u v ↦ (s : 𝕜) * a u v) (s • μ) := by
  obtain ⟨b, hb⟩ := hμ
  refine ⟨b, fun i j ↦ ⟨(hb i j).1, ?_⟩⟩
  beta_reduce
  rw [(hb i j).2]
  split_ifs <;> simp

variable {h a : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}

/-- *Scaling the reference form scales the eigenvalues inversely*: for $`s > 0`, {lean}`a` has the
eigenvalue vector $`s^{-1}\cdot\mu` relative to $`s\cdot h`, through the family $`s^{-1/2}\cdot b`.
-/
theorem IsRelEigenvalueVector.smul_left {μ : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) {s : ℝ} (hs : 0 < s) :
    IsRelEigenvalueVector (fun u v ↦ (s : 𝕜) * h u v) (a · ·) (s⁻¹ • μ) := by
  obtain ⟨b, hb⟩ := hμ
  -- the family `c • b`, `c = s^{-1/2}`, with `c² = s⁻¹`
  have hc : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hs.le]
  refine ⟨fun i ↦ (((Real.sqrt s)⁻¹ : ℝ) : 𝕜) • b i, fun i j ↦ ⟨?_, ?_⟩⟩
  · split_ifs with hij
    · subst hij
      have hc' : (s : 𝕜) * (((Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ : ℝ) : 𝕜) = 1 := by
        rw [hc, RCLike.ofReal_inv, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 hs.ne')]
      simpa [(hb i i).1, mul_assoc] using hc'
    · simp [(hb i j).1, hij]
  · split_ifs with hij
    · subst hij
      simp [(hb i i).2, ← mul_assoc, ← hc]
    · simp [(hb i j).2, hij]

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- In a finite-dimensional inner product space, the relative eigenvalue vector $`\lambda[a]` of a
Hermitian form {lean}`a` is an eigenvalue vector of {lean}`a` relative to the inner product, through
the basis {name}`LinearMap.IsSymm.relEigenvectorBasis`. -/
theorem _root_.LinearMap.IsSymm.isRelEigenvalueVector_relEigenvalues
    {a : F →ₗ⋆[𝕜] F →ₗ[𝕜] 𝕜} (ha : a.IsSymm) :
    IsRelEigenvalueVector (fun u v ↦ inner 𝕜 u v) (a · ·) (ha.relEigenvalues rfl) :=
  ⟨ha.relEigenvectorBasis rfl, fun i j ↦
    ⟨(ha.relEigenvectorBasis rfl).inner_eq_ite i j, ha.apply_relEigenvectorBasis rfl i j⟩⟩

end InnerProductSpace

/-- *Simultaneous diagonalization.* For a positive definite Hermitian {lean}`h` and a Hermitian
{lean}`a`, there is, in finite dimension, an {lean}`h`-orthonormal basis diagonalizing {lean}`a`
with decreasing diagonal entries. When {lean}`E` is infinite-dimensional, {lean}`finrank 𝕜 E = 0`
and the statement is vacuous: the family and $`\mu` are empty. -/
theorem exists_isRelEigenvalueVector (hh : h.IsSymm) (hpos : ∀ v, v ≠ 0 → 0 < RCLike.re (h v v))
    (ha : a.IsSymm) : ∃ μ, Antitone μ ∧ IsRelEigenvalueVector (h · ·) (a · ·) μ := by
  by_cases hE : FiniteDimensional 𝕜 E
  · let : NormedAddCommGroup E := (hh.innerProductCore hpos).toNormedAddCommGroup
    let : InnerProductSpace 𝕜 E := InnerProductSpace.ofCore (hh.innerProductCore hpos).toCore
    exact ⟨_, ha.relEigenvalues_antitone rfl,
      funext₂ (hh.inner_ofCore_innerProductCore hpos) ▸ ha.isRelEigenvalueVector_relEigenvalues⟩
  · have : IsEmpty (Fin (finrank 𝕜 E)) :=
      Module.isEmpty_of_card_eq_finrank_of_not_finite (Fintype.card_fin _) hE
    exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, isEmptyElim, fun i ↦ isEmptyElim i⟩

/-- In finite dimension, the family of an eigenvalue vector is a basis: it is {lean}`h`-orthonormal,
hence linearly independent, and has $`\dim E` members. -/
private theorem IsRelEigenvalueVector.exists_basis [FiniteDimensional 𝕜 E]
    {μ : Fin (finrank 𝕜 E) → ℝ} (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) :
    ∃ bs : Module.Basis (Fin (finrank 𝕜 E)) 𝕜 E, ∀ i j,
      h (bs i) (bs j) = (if i = j then ((1 : ℝ) : 𝕜) else 0) ∧
        a (bs i) (bs j) = (if i = j then (μ i : 𝕜) else 0) := by
  obtain ⟨b, hb⟩ := hμ
  simp only at hb
  have hli : LinearIndependent 𝕜 b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simpa [map_sum, (hb i _).1] using congrArg (h (b i)) hg
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' b hli (Fintype.card_fin _),
    fun i j ↦ by simpa using hb i j⟩

open scoped ComplexOrder in
/-- An eigenvalue vector forces {lean}`h` to be a positive definite Hermitian form and {lean}`a` to
be Hermitian: in the basis $`b` of the definition, the matrix of {lean}`h` is the identity and that
of {lean}`a` is real diagonal. -/
private theorem IsRelEigenvalueVector.isSymm_pos [FiniteDimensional 𝕜 E]
    {μ : Fin (finrank 𝕜 E) → ℝ} (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) :
    h.IsSymm ∧ (∀ v, v ≠ 0 → 0 < RCLike.re (h v v)) ∧ a.IsSymm := by
  obtain ⟨bs, hb⟩ := hμ.exists_basis
  have hh (i j) : h (bs i) (bs j) = if i = j then ((1 : ℝ) : 𝕜) else 0 := (hb i j).1
  refine ⟨LinearMap.isSymm_of_basis_diag bs hh, fun v hv ↦ ?_,
    LinearMap.isSymm_of_basis_diag bs (w := μ) fun i j ↦ (hb i j).2⟩
  have h1 : LinearMap.toMatrix₂ bs bs h = 1 := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, hh, Matrix.one_apply, RCLike.ofReal_one]
  rw [apply_eq_star_dotProduct_toMatrix₂_mulVec bs, h1]
  exact Matrix.PosDef.one.re_dotProduct_pos (by simpa using hv)

open scoped ComplexOrder in
/-- *Positive eigenvalues are positive definiteness.* If {lean}`μ` is an eigenvalue vector of
{lean}`a` relative to {lean}`h`, its entries are all positive exactly when {lean}`a` is positive
definite: in the basis of the definition, the matrix of {lean}`a` is the diagonal matrix of
{lean}`μ`. -/
theorem IsRelEigenvalueVector.forall_pos_iff [FiniteDimensional 𝕜 E]
    {μ : Fin (finrank 𝕜 E) → ℝ} (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) :
    (∀ i, 0 < μ i) ↔ ∀ v, v ≠ 0 → 0 < RCLike.re (a v v) := by
  obtain ⟨bs, hb⟩ := hμ.exists_basis
  refine ⟨fun hpos v hv ↦ ?_, fun hpos i ↦ ?_⟩
  · have hdiag : LinearMap.toMatrix₂ bs bs a = Matrix.diagonal fun i ↦ (μ i : 𝕜) := by
      ext i j
      rw [LinearMap.toMatrix₂_apply, (hb i j).2, Matrix.diagonal_apply]
    rw [apply_eq_star_dotProduct_toMatrix₂_mulVec bs, hdiag]
    exact (Matrix.posDef_diagonal_iff.2 fun i ↦ RCLike.ofReal_pos.2 (hpos i)).re_dotProduct_pos
      (by simpa using hv)
  · have h0 : bs i ≠ 0 := bs.ne_zero i
    simpa [(hb i i).2] using hpos (bs i) h0

/-- *An eigenvalue vector forces a Hermitian reference form.* -/
theorem IsRelEigenvalueVector.isSymm_left [FiniteDimensional 𝕜 E] {μ : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) : h.IsSymm :=
  hμ.isSymm_pos.1

/-- *An eigenvalue vector forces a positive definite reference form.* -/
theorem IsRelEigenvalueVector.re_apply_self_pos [FiniteDimensional 𝕜 E]
    {μ : Fin (finrank 𝕜 E) → ℝ} (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) {v : E}
    (hv : v ≠ 0) : 0 < RCLike.re (h v v) :=
  hμ.isSymm_pos.2.1 v hv

/-- *An eigenvalue vector forces a Hermitian form.* -/
theorem IsRelEigenvalueVector.isSymm_right [FiniteDimensional 𝕜 E] {μ : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) : a.IsSymm :=
  hμ.isSymm_pos.2.2

/-- *Uniqueness of the sorted eigenvalue vector.* Two decreasingly sorted eigenvalue vectors of
{lean}`a` relative to {lean}`h` are equal. -/
theorem IsRelEigenvalueVector.eq_of_antitone {μ ν : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) (hμa : Antitone μ)
    (hν : IsRelEigenvalueVector (h · ·) (a · ·) ν) (hνa : Antitone ν) : μ = ν := by
  by_cases hE : FiniteDimensional 𝕜 E
  swap
  · have : IsEmpty (Fin (finrank 𝕜 E)) :=
      Module.isEmpty_of_card_eq_finrank_of_not_finite (Fintype.card_fin _) hE
    exact funext fun i ↦ isEmptyElim i
  obtain ⟨hh, hpos, ha⟩ := hμ.isSymm_pos
  let : NormedAddCommGroup E := (hh.innerProductCore hpos).toNormedAddCommGroup
  let : InnerProductSpace 𝕜 E := InnerProductSpace.ofCore (hh.innerProductCore hpos).toCore
  have key {μ : Fin (finrank 𝕜 E) → ℝ} (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ)
      (hμa : Antitone μ) : ha.relEigenvalues rfl = μ := by
    obtain ⟨b, hb⟩ := hμ
    have hon : Orthonormal 𝕜 b := orthonormal_iff_ite.2 fun i j ↦
      (hh.inner_ofCore_innerProductCore hpos _ _).trans (hb i j).1
    obtain ⟨w, rfl⟩ := hon.exists_orthonormalBasis_coe_eq (Fintype.card_fin _).symm
    exact ha.relEigenvalues_eq_of_orthonormalBasis rfl w hμa fun i j ↦ (hb i j).2
  exact (key hμ hμa).symm.trans (key hν hνa)

/-- *Eigenvalue vectors are unique up to reordering.* Any two eigenvalue vectors of {lean}`a`
relative to {lean}`h` are reorderings of each other. -/
theorem IsRelEigenvalueVector.exists_perm_eq {μ ν : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ)
    (hν : IsRelEigenvalueVector (h · ·) (a · ·) ν) :
    ∃ σ : Equiv.Perm (Fin (finrank 𝕜 E)), ν = μ ∘ σ := by
  have he := (hμ.comp_perm (Tuple.sortDesc μ)).eq_of_antitone (Tuple.antitone_sortDesc μ)
    (hν.comp_perm (Tuple.sortDesc ν)) (Tuple.antitone_sortDesc ν)
  refine ⟨Tuple.sortDesc μ * (Tuple.sortDesc ν)⁻¹, ?_⟩
  ext i
  simpa using (congrFun he ((Tuple.sortDesc ν)⁻¹ i)).symm

/-- *The eigenvalue vectors are the reorderings of one of them.* -/
theorem IsRelEigenvalueVector.isRelEigenvalueVector_iff_exists_perm {μ ν : Fin (finrank 𝕜 E) → ℝ}
    (hμ : IsRelEigenvalueVector (h · ·) (a · ·) μ) :
    IsRelEigenvalueVector (h · ·) (a · ·) ν ↔ ∃ σ : Equiv.Perm (Fin (finrank 𝕜 E)), ν = μ ∘ σ := by
  refine ⟨hμ.exists_perm_eq, ?_⟩
  rintro ⟨σ, rfl⟩
  exact hμ.comp_perm σ

/-- *A multiple of a form relative to the form, unbundled.* For any {lean}`h`, $`s\cdot h` has the
eigenvalue vector {lean}`μ` relative to {lean}`h` exactly when {lean}`h` has the eigenvalue vector
$`e = (1, \ldots, 1)` relative to itself and $`\mu = s\cdot e`. -/
theorem isRelEigenvalueVector_smul_iff {h : E → E → 𝕜} (s : ℝ) {μ : Fin (finrank 𝕜 E) → ℝ} :
    IsRelEigenvalueVector h (fun u v ↦ (s : 𝕜) * h u v) μ ↔
      IsRelEigenvalueVector h h 1 ∧ μ = fun _ ↦ s := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨⟨b, fun i j ↦ ⟨(hb i j).1, by simpa using (hb i j).1⟩⟩, funext fun i ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hb i i
    simp only [ite_true] at h₁ h₂
    rw [h₁, mul_one] at h₂
    exact_mod_cast h₂.symm
  · rintro ⟨⟨b, hb⟩, rfl⟩
    refine ⟨b, fun i j ↦ ⟨(hb i j).1, ?_⟩⟩
    beta_reduce
    rw [(hb i j).1]
    split_ifs <;> simp

/-- *A multiple of a form relative to the form.* For a positive definite Hermitian form {lean}`h`
and $`s \in \mathbb{R}`, $`s\cdot h` has the eigenvalue vector $`s\cdot e` relative to {lean}`h`,
and no other. -/
theorem isRelEigenvalueVector_smul_self_iff (hh : h.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < RCLike.re (h v v)) (s : ℝ) {μ : Fin (finrank 𝕜 E) → ℝ} :
    IsRelEigenvalueVector (h · ·) (fun u v ↦ (s : 𝕜) * h u v) μ ↔ μ = fun _ ↦ s := by
  rw [isRelEigenvalueVector_smul_iff]
  refine and_iff_right ?_
  obtain ⟨_, _, b, hb⟩ := exists_isRelEigenvalueVector hh hpos hh
  exact ⟨b, fun i j ↦ ⟨(hb i j).1, by simpa using (hb i j).1⟩⟩

/-- *A form relative to itself.* A positive definite Hermitian form {lean}`h` has the eigenvalue
vector $`e = (1, \ldots, 1)` relative to itself, and no other. -/
theorem isRelEigenvalueVector_self_iff (hh : h.IsSymm) (hpos : ∀ v, v ≠ 0 → 0 < RCLike.re (h v v))
    {μ : Fin (finrank 𝕜 E) → ℝ} : IsRelEigenvalueVector (h · ·) (h · ·) μ ↔ μ = 1 := by
  simpa [Pi.one_def] using isRelEigenvalueVector_smul_self_iff hh hpos 1 (μ := μ)

end TauCeti
