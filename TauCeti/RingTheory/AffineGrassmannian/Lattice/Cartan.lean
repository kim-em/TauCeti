/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Filtration
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Group.Action.End
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbits of $`\operatorname{GL}_n` of the integers on lattices

Let $`B` be a commutative ring, $`K` a $`B`-algebra with $`B \to K` injective, and $`\xi \in B` an
element that becomes a unit in $`K`. For an exponent vector $`k : n \to \mathbb{Z}`, the lattice
$`\operatorname{diagonalLattice}(k, h_\xi) = \bigoplus_i \xi^{k_i} B` of the cocharacter
$`\mu = (k_i)` of the diagonal torus is the image $`\operatorname{diag}(\xi^k) B^n` of the standard
lattice, so it is a finite projective lattice ({forward}`TauCeti.ProjectiveLattice.diagonal`). When
$`\xi` is not a unit of $`B`, these lattices are ordered by the reverse of the pointwise order of
the exponents.

For a discrete valuation ring $`R` with fraction field $`K` and uniformizer $`\varpi`, the Cartan
decomposition of $`\operatorname{GL}_n(K)`
({name}`TauCeti.existsUnique_monotone_mem_doubleCoset_diagGL_zpow`) becomes the classification of
the lattices in $`K^n` up to $`\operatorname{GL}_n(R)`: since $`\operatorname{GL}_n(K)` acts
transitively on lattices with stabilizer $`\operatorname{GL}_n(R)` at the standard lattice
({name}`TauCeti.ProjectiveLattice.exists_GL_smul_standard_eq`,
{name}`TauCeti.ProjectiveLattice.stabilizer_standard`), every lattice lies in the
$`\operatorname{GL}_n(R)`-orbit of exactly one lattice $`\operatorname{diag}(\varpi^a) R^n` with
$`a_0 \le \cdots \le a_{n-1}`. For a field $`F`, $`R = F[[X]]` and $`K = F(\!(X)\!)` with the
algebra structure of Mathlib, for which $`K` is the fraction field of $`R`, and $`\varpi = X`, these
are the rational points of the loop Grassmannian of $`\operatorname{GL}_n` and the indexing of the
orbits of the positive loop group by the dominant coweights. Moreover, the lattice of the orbit of
$`a` lies between $`\varpi^N R^n` and $`\varpi^{-N} R^n` exactly when every $`|a_i| \le N`.

## Main definitions

* {forward}`TauCeti.ProjectiveLattice.diagonal` applied to $`k` and hξ: the lattice
  $`\operatorname{diag}(\xi^k) B^n`, whose underlying submodule is {name}`TauCeti.diagonalLattice`
  applied to $`k` and hξ.

## Main results

* {forward}`TauCeti.ProjectiveLattice.diagonal_le_diagonal_iff`: if $`\xi` is not a unit of $`B`,
  then $`\operatorname{diag}(\xi^a) B^n \subseteq \operatorname{diag}(\xi^b) B^n` exactly when
  $`b \le a`; in particular $`\operatorname{diag}(\xi^a) B^n` determines $`a`
  ({forward}`TauCeti.ProjectiveLattice.diagonal_inj`).
* {forward}`TauCeti.ProjectiveLattice.map_smul_diagonal_mem_Icc_iff`:
  $`g \operatorname{diag}(\xi^a) B^n` for $`g \in \operatorname{GL}_n(B)` lies between $`\xi^N B^n`
  and $`\xi^{-N} B^n` exactly when every $`|a_i| \le N`.
* {forward}`TauCeti.ProjectiveLattice.existsUnique_monotone_map_smul_diagonal_eq`: over a discrete
  valuation ring, every lattice is $`g \operatorname{diag}(\varpi^a) R^n` for some
  $`g \in \operatorname{GL}_n(R)` and exactly one monotone $`a`.

## References

* X. Zhu, _An introduction to affine Grassmannians and the geometric Satake equivalence_, in
  _Geometry of Moduli Spaces and Representation Theory_, IAS/Park City Math. Ser. 24 (2017),
  §1.1 and §2.1.
* I. G. Macdonald, _Spherical Functions on a Group of p-adic Type_, Ramanujan Institute (1971),
  Chapter II, §2.6.
-/

public section

open Matrix DoubleCoset

namespace TauCeti.ProjectiveLattice

section Diagonal

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {n : Type*} [Fintype n] [DecidableEq n] {ξ : B}

/-- *The lattice of a diagonal cocharacter* as a finite projective lattice: for
$`k : n \to \mathbb{Z}` and $`\xi \in B` invertible in {lean}`K`, the image
$`\operatorname{diag}(\xi^k) B^n` of the standard lattice. Its underlying submodule is
{lean}`TauCeti.diagonalLattice k hξ` ({forward}`TauCeti.ProjectiveLattice.toSubmodule_diagonal`). -/
noncomputable def diagonal (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    ProjectiveLattice B K (n → K) :=
  GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ k i) • standard B K n

theorem diagGL_smul_standard (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ k i) • standard B K n = diagonal k hξ :=
  (rfl)

@[simp]
theorem mem_diagonal {k : n → ℤ} {hξ : IsUnit (algebraMap B K ξ)} {v : n → K} :
    v ∈ diagonal k hξ ↔ ∀ i, ∃ b : B, v i = (hξ.unit ^ k i : Kˣ) * algebraMap B K b := by
  rw [← diagGL_smul_standard, mem_GL_smul, ← map_inv, GeneralLinearGroup.coe_diagonal_apply,
      mem_standard]
  simp only [mulVec_diagonal, Set.mem_range]
  refine forall_congr' fun i ↦ exists_congr fun b ↦ ?_
  rw [eq_comm, Pi.inv_apply, Units.inv_mul_eq_iff_eq_mul]

@[simp]
theorem toSubmodule_diagonal (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    (diagonal k hξ).toSubmodule = diagonalLattice k hξ := by
  ext v
  rw [mem_toSubmodule, mem_diagonal, mem_diagonalLattice]

/-- The lattice of the zero cocharacter is the standard lattice. -/
@[simp]
theorem diagonal_zero (hξ : IsUnit (algebraMap B K ξ)) :
    diagonal (0 : n → ℤ) hξ = standard B K n := by
  rw [← diagGL_smul_standard]
  simp

/-- The lattice of a constant cocharacter {lean}`m` is $`\xi^m` times the standard lattice. -/
theorem diagonal_const (m : ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    diagonal (fun _ : n ↦ m) hξ = GeneralLinearGroup.scalar n (hξ.unit ^ m) • standard B K n := by
  rw [← diagGL_smul_standard, diagGL_const]

/-- $`\operatorname{diag}(\xi^a)` sends the lattice of {lean}`b` to the lattice of $`a + b`. -/
theorem diagGL_smul_diagonal (a b : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ a i) • diagonal b hξ = diagonal (a + b) hξ := by
  rw [← diagGL_smul_standard, ← diagGL_smul_standard, smul_smul, ← map_mul]
  congr 2
  funext i
  simp [_root_.zpow_add]

/-- The image of $`\operatorname{GL}_n(B)` fixes the lattice $`\xi^m B^n` of a constant cocharacter.
-/
@[simp]
theorem map_smul_diagonal_const (A : GL n B) (m : ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    GeneralLinearGroup.map (algebraMap B K) A • diagonal (fun _ : n ↦ m) hξ =
      diagonal (fun _ : n ↦ m) hξ := by
  rw [diagonal_const, smul_smul, ← GeneralLinearGroup.scalar_commute, mul_smul,
    map_smul_standard]

/-- Increasing the exponents decreases the diagonal lattice, even when {lean}`ξ` is a unit. -/
theorem diagonal_antitone (hξ : IsUnit (algebraMap B K ξ)) :
    Antitone (fun k : n → ℤ ↦ diagonal k hξ) := by
  intro a b hab v hv
  refine mem_diagonal.mpr fun i ↦ ?_
  obtain ⟨c, hc⟩ := mem_diagonal.mp hv i
  exact ⟨ξ ^ (b i - a i).toNat * c, by
    rw [hc, IsUnit.val_unit_zpow_eq_mul_algebraMap_pow_of_le hξ (hab i), mul_assoc, map_mul]⟩

/-- If {lean}`ξ` is not a unit of {lean}`B`, then
$`\operatorname{diag}(\xi^a) B^n \subseteq \operatorname{diag}(\xi^b) B^n` exactly when $`b \le a`
pointwise. -/
@[simp]
theorem diagonal_le_diagonal_iff (hξ' : ¬IsUnit ξ) {a b : n → ℤ}
    (hξ : IsUnit (algebraMap B K ξ)) : diagonal a hξ ≤ diagonal b hξ ↔ b ≤ a := by
  refine ⟨fun h i ↦ ?_, fun h ↦ diagonal_antitone hξ h⟩
  · by_contra hlt
    rw [not_le] at hlt
    -- `ξ^{a i} e_i` lies in `diag(ξ^a) Bⁿ`, hence `ξ^{a i} ∈ ξ^{b i} B`, making `ξ` a unit.
    have hv : Pi.single i ((hξ.unit ^ a i : Kˣ) : K) ∈ diagonal a hξ := mem_diagonal.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hj]⟩
    obtain ⟨c, hc⟩ := mem_diagonal.mp (h hv) i
    rw [Pi.single_eq_same, IsUnit.val_unit_zpow_eq_mul_algebraMap_pow_of_le hξ hlt.le,
      mul_assoc, ← map_mul] at hc
    have h1 : ξ ^ (b i - a i).toNat * c = 1 := FaithfulSMul.algebraMap_injective B K <|
      ((Units.mul_right_inj _).mp (by rw [mul_one]; exact hc.symm)).trans (map_one _).symm
    have hlt' : a i < b i := hlt
    have hm : (b i - a i).toNat ≠ 0 := by omega
    exact hξ' ((isUnit_pow_iff hm).mp (.of_mul_eq_one _ h1))

/-- If {lean}`ξ` is not a unit of {lean}`B`, a diagonal lattice determines its exponent vector. -/
@[simp]
theorem diagonal_inj (hξ' : ¬IsUnit ξ) {a b : n → ℤ} (hξ : IsUnit (algebraMap B K ξ)) :
    diagonal a hξ = diagonal b hξ ↔ a = b := by
  rw [le_antisymm_iff, diagonal_le_diagonal_iff hξ', diagonal_le_diagonal_iff hξ', and_comm,
    ← le_antisymm_iff]

/-- A lattice translated by $`\operatorname{GL}_n(B)` contains $`\xi^m B^n` exactly when the lattice
does. -/
@[simp]
theorem diagonal_const_le_map_smul_iff (A : GL n B) (m : ℤ) (hξ : IsUnit (algebraMap B K ξ))
    (Λ : ProjectiveLattice B K (n → K)) :
    diagonal (fun _ : n ↦ m) hξ ≤ GeneralLinearGroup.map (algebraMap B K) A • Λ ↔
      diagonal (fun _ : n ↦ m) hξ ≤ Λ := by
  rw [← map_smul_diagonal_const A m hξ, ProjectiveLattice.smul_le_smul_iff,
    map_smul_diagonal_const]

/-- A lattice translated by $`\operatorname{GL}_n(B)` lies in $`\xi^m B^n` exactly when the lattice
does. -/
@[simp]
theorem map_smul_le_diagonal_const_iff (A : GL n B) (m : ℤ) (hξ : IsUnit (algebraMap B K ξ))
    (Λ : ProjectiveLattice B K (n → K)) :
    GeneralLinearGroup.map (algebraMap B K) A • Λ ≤ diagonal (fun _ : n ↦ m) hξ ↔
      Λ ≤ diagonal (fun _ : n ↦ m) hξ := by
  rw [← map_smul_diagonal_const A m hξ, ProjectiveLattice.smul_le_smul_iff,
    map_smul_diagonal_const]

/-- The integral general linear group acts on the interval between constant diagonal lattices.
The endpoints need not be distinct, and an empty interval is allowed. -/
noncomputable def diagonalIntervalAction (hξ : IsUnit (algebraMap B K ξ)) (a b : ℤ) :
    GL n B →* Equiv.Perm
      (Set.Icc (diagonal (fun _ : n ↦ b) hξ) (diagonal (fun _ : n ↦ a) hξ)) := by
  letI := MulAction.compHom (ProjectiveLattice B K (n → K))
    (GeneralLinearGroup.map (n := n) (algebraMap B K))
  let S : SubMulAction (GL n B) (ProjectiveLattice B K (n → K)) :=
    { carrier := Set.Icc (diagonal (fun _ : n ↦ b) hξ) (diagonal (fun _ : n ↦ a) hξ)
      smul_mem' := fun g L hL ↦
        ⟨(diagonal_const_le_map_smul_iff g b hξ L).2 hL.1,
          (map_smul_le_diagonal_const_iff g a hξ L).2 hL.2⟩ }
  exact MulAction.toPermHom (GL n B) S

/-- The action on the interval is the usual matrix action on its underlying lattice. -/
@[simp]
theorem val_diagonalIntervalAction_apply (hξ : IsUnit (algebraMap B K ξ)) (a b : ℤ)
    (g : GL n B) (L : Set.Icc (diagonal (fun _ : n ↦ b) hξ)
      (diagonal (fun _ : n ↦ a) hξ)) :
    (diagonalIntervalAction hξ a b g L).val =
      GeneralLinearGroup.map (algebraMap B K) g • L.val := (rfl)

/-- A congruence element fixes a lattice between constant diagonal bounds when its level is
at least the width of the interval. -/
theorem map_smul_eq_of_congruent (hξ : IsUnit (algebraMap B K ξ)) {a b : ℤ} {m : ℕ}
    (hm : b ≤ a + m) {g : GL n B}
    (hg : ∀ i j, ξ ^ m ∣ ((g : Matrix n n B) - 1) i j)
    {L : ProjectiveLattice B K (n → K)}
    (hL : L ∈ Set.Icc (diagonal (fun _ : n ↦ b) hξ) (diagonal (fun _ : n ↦ a) hξ)) :
    GeneralLinearGroup.map (algebraMap B K) g • L = L := by
  have preserves (u : GL n B) (hu : ∀ i j, ξ ^ m ∣ ((u : Matrix n n B) - 1) i j)
      {v : n → K} (hv : v ∈ L) : (u : Matrix n n B).map (algebraMap B K) *ᵥ v ∈ L := by
    have hd := TauCeti.mulVec_sub_mem_diagonalLattice_const_add hξ a m hu
      (by simpa only [← toSubmodule_diagonal, mem_toSubmodule] using hL.2 hv)
    rw [← toSubmodule_diagonal, mem_toSubmodule] at hd
    have hd := hL.1 (diagonal_antitone hξ (fun _ ↦ hm) hd)
    simpa using add_mem hd hv
  let I : Ideal B := Ideal.span {ξ ^ m}
  have kernel_iff (u : GL n B) :
      u ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker ↔
        ∀ i j, ξ ^ m ∣ ((u : Matrix n n B) - 1) i j := by
    simp only [GeneralLinearGroup.mem_ker_map_quotientMk_iff, I, Ideal.mem_span_singleton,
      Matrix.sub_apply]
  have hgi := (kernel_iff g⁻¹).1 (((GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker).inv_mem
    ((kernel_iff g).2 hg))
  apply le_antisymm
  · intro v hv
    have hi : (g⁻¹ : GL n B).val.map (algebraMap B K) *ᵥ v ∈ L := by
      rwa [mem_GL_smul, ← map_inv, GeneralLinearGroup.val_map_apply] at hv
    simpa [mulVec_mulVec, ← Matrix.map_mul] using preserves g hg hi
  · intro v hv
    rw [mem_GL_smul, ← map_inv, GeneralLinearGroup.val_map_apply]
    exact preserves g⁻¹ hgi hv

/-- *Bounded lattices.* If {lean}`ξ` is not a unit of {lean}`B` and $`g \in \operatorname{GL}_n(B)`,
the lattice $`g \operatorname{diag}(\xi^a) B^n` lies between $`\xi^N B^n` and $`\xi^{-N} B^n`
exactly when every $`|a_i| \le N`. -/
theorem map_smul_diagonal_mem_Icc_iff (hξ' : ¬IsUnit ξ) (hξ : IsUnit (algebraMap B K ξ))
    (A : GL n B) (a : n → ℤ) (N : ℤ) :
    GeneralLinearGroup.map (algebraMap B K) A • diagonal a hξ ∈
        Set.Icc (diagonal (fun _ : n ↦ N) hξ) (diagonal (fun _ : n ↦ -N) hξ) ↔ ∀ i, |a i| ≤ N := by
  rw [Set.mem_Icc, diagonal_const_le_map_smul_iff, map_smul_le_diagonal_const_iff,
    diagonal_le_diagonal_iff hξ', diagonal_le_diagonal_iff hξ']
  simp only [Pi.le_def, abs_le]
  exact ⟨fun h i ↦ ⟨h.2 i, h.1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩

end Diagonal

/-- The lattice of a cocharacter is projective, as the underlying submodule of the finite
projective lattice {name}`TauCeti.ProjectiveLattice.diagonal`. -/
instance _root_.TauCeti.instProjectiveDiagonalLattice {B K : Type*} [CommRing B] [CommRing K]
    [Algebra B K] [FaithfulSMul B K] {n : Type*} [Finite n] {ξ : B} (k : n → ℤ)
    (hξ : IsUnit (algebraMap B K ξ)) : Module.Projective B (diagonalLattice k hξ) := by
  classical
  have := Fintype.ofFinite n
  rw [← toSubmodule_diagonal]
  exact (diagonal k hξ).projective

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {n : ℕ}

/-- *Existence of the Cartan invariant of a lattice.* Over a discrete valuation ring {lean}`R` with
fraction field {lean}`K` and uniformizer {lean}`ϖ`, every lattice in $`K^n` is
$`g \operatorname{diag}(\varpi^a) R^n` for some $`g \in \operatorname{GL}_n(R)` and some monotone
$`a`. -/
theorem exists_monotone_map_smul_diagonal_eq (hϖ : Irreducible ϖ)
    (hξ : IsUnit (algebraMap R K ϖ)) (Λ : ProjectiveLattice R K (Fin n → K)) :
    ∃ a : Fin n → ℤ, Monotone a ∧
      ∃ g : GL (Fin n) R, GeneralLinearGroup.map (algebraMap R K) g • diagonal a hξ = Λ := by
  obtain ⟨h, rfl⟩ := exists_GL_smul_standard_eq (ι := Fin n) (nonZeroDivisors R) Λ
  obtain ⟨a, ha, hh⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ hξ.unit_spec.symm h
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := mem_doubleCoset.mp hh
  exact ⟨a, ha, x, by rw [mul_smul, mul_smul, map_smul_standard, diagGL_smul_standard]⟩

/-- *Uniqueness of the Cartan invariant of a lattice.* Over a discrete valuation ring with
uniformizer {lean}`ϖ`, if
$`g \operatorname{diag}(\varpi^a) R^n = g' \operatorname{diag}(\varpi^b) R^n` for
$`g, g' \in \operatorname{GL}_n(R)` and monotone {lean}`a`, {lean}`b`, then $`a = b`. -/
theorem eq_of_monotone_of_map_smul_diagonal_eq (hϖ : Irreducible ϖ)
    (hξ : IsUnit (algebraMap R K ϖ)) {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b)
    {g g' : GL (Fin n) R}
    (h : GeneralLinearGroup.map (algebraMap R K) g • diagonal a hξ =
      GeneralLinearGroup.map (algebraMap R K) g' • diagonal b hξ) : a = b := by
  set φ := GeneralLinearGroup.map (n := Fin n) (algebraMap R K)
  -- `diag(ϖ^b)⁻¹ (φ g')⁻¹ (φ g) diag(ϖ^a)` fixes the standard lattice, so it is integral.
  have hs : (GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ b i)⁻¹ * (φ g')⁻¹ * φ g *
      GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ a i) ∈
      MulAction.stabilizer (GL (Fin n) K) (standard R K (Fin n)) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, mul_smul, diagGL_smul_standard, h,
      smul_smul (φ g')⁻¹, inv_mul_cancel, one_smul, ← diagGL_smul_standard, inv_smul_smul]
  rw [stabilizer_standard] at hs
  obtain ⟨s, hs⟩ := hs
  refine eq_of_monotone_of_mem_doubleCoset_diagGL_zpow hϖ hξ.unit_spec.symm ha hb
    (mem_doubleCoset_self _ _ _) (mem_doubleCoset.mpr ⟨φ (g⁻¹ * g'), ⟨_, rfl⟩, φ s, ⟨s, rfl⟩, ?_⟩)
  rw [hs, map_mul, map_inv]
  group

/-- *The Cartan decomposition for lattices.* Over a discrete valuation ring {lean}`R` with fraction
field {lean}`K` and uniformizer {lean}`ϖ`, every lattice in $`K^n` lies in the
$`\operatorname{GL}_n(R)`-orbit of $`\operatorname{diag}(\varpi^a) R^n` for exactly one monotone
exponent vector $`a`. -/
theorem existsUnique_monotone_map_smul_diagonal_eq (hϖ : Irreducible ϖ)
    (hξ : IsUnit (algebraMap R K ϖ)) (Λ : ProjectiveLattice R K (Fin n → K)) :
    ∃! a : Fin n → ℤ, Monotone a ∧
      ∃ g : GL (Fin n) R, GeneralLinearGroup.map (algebraMap R K) g • diagonal a hξ = Λ :=
  let ⟨a, ha, g, hg⟩ := exists_monotone_map_smul_diagonal_eq hϖ hξ Λ
  ⟨a, ⟨ha, g, hg⟩, fun _ ⟨hb, _, hg'⟩ ↦
    (eq_of_monotone_of_map_smul_diagonal_eq hϖ hξ ha hb (hg.trans hg'.symm)).symm⟩

end DiscreteValuationRing

end TauCeti.ProjectiveLattice
