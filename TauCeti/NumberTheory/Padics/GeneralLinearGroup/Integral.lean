/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `ℤ_[p]`, `ℚ_[p]` and the inclusion `PadicInt.Coe.ringHom` occur in the statements below.
public import Mathlib.NumberTheory.Padics.PadicIntegers
-- The reduction `PadicInt.toZModPow` occurs in the statement of
-- `PadicInt.exists_eq_one_add_pow_smul_of_mem_ker`.
public import Mathlib.NumberTheory.Padics.RingHoms
-- `Matrix.GeneralLinearGroup.map` and the `GL` notation occur in the statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- The topology of `GL n ℚ_[p]` as the unit group of the matrix ring occurs in the statements of
-- `TauCeti.GLPadicInt.isOpen` and `TauCeti.GLPadicInt.isCompact`.
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
-- `TauCeti.CompactOpenSubgroup` packages `GLₙ(ℤ_p)` as a compact open subgroup below.
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
-- Non-public: the compactness of `ℤ_[p]` is used only in the compactness proof, and the
-- ultrametric determinant bound only in `TauCeti.GLPadicInt.mem_iff_inv`.
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Analysis.Matrix.Ultra.Basic
-- Non-public: injectivity of `Matrix.GeneralLinearGroup.map` along an injective ring hom, used only
-- to build `TauCeti.GLPadicInt.mulEquiv`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- Non-public: `PadicInt.toZModPow_eq_iff_dvd_sub`, used only in the proof of
-- `PadicInt.exists_eq_one_add_pow_smul_of_mem_ker`.
import TauCeti.NumberTheory.Padics.RingHoms
-- Non-public: the surjectivity of `SLₙ(ℤ) → SLₙ(ℤ/p^N)`, used only in the proof of
-- `PadicInt.exists_mapGL_inv_mul_mem_ker_toZModPow`.
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral subgroup $`\operatorname{GL}_n(\mathbb{Z}_p)` of $`\operatorname{GL}_n(\mathbb{Q}_p)`

The group $`\operatorname{GL}_n(\mathbb{Z}_p)` of invertible matrices over the $`p`-adic integers is
a subgroup of $`\operatorname{GL}_n(\mathbb{Q}_p)` through the entrywise inclusion
$`\mathbb{Z}_p \subseteq \mathbb{Q}_p`. For $`n = 2` it is the maximal compact subgroup
$`K = \operatorname{GL}_2(\mathbb{Z}_p)` of $`\operatorname{GL}_2(\mathbb{Q}_p)`, whose product
$`KZ` with the centre is the stabiliser of the standard vertex of the Bruhat–Tits tree, and from
which the representations $`\operatorname{c-Ind}_{KZ}^G \sigma` of
$`\operatorname{GL}_2(\mathbb{Q}_p)` are compactly induced.

The subgroup is defined as the image of {name}`Matrix.GeneralLinearGroup.map` applied to
{name}`PadicInt.Coe.ringHom`; the main result describes it intrinsically. An invertible matrix over
$`\mathbb{Q}_p` comes from $`\operatorname{GL}_n(\mathbb{Z}_p)` exactly when all of its entries have
norm at most $`1` and its determinant has norm $`1`. Integrality of the entries alone is not enough:
{forward_lean}`!![p, 0; 0, 1]` has integral entries, but its inverse does not.

## Main definitions

* {forward}`TauCeti.GLPadicInt` applied to $`n` and $`p`: the subgroup
  $`\operatorname{GL}_n(\mathbb{Z}_p)` of $`\operatorname{GL} n \mathbb{Q}_p`.
* {forward}`TauCeti.GLPadicInt.mulEquiv`: the isomorphism
  $`\operatorname{GL}(n, \mathbb{Z}_p) \simeq_{*} \operatorname{GLPadicInt}(n, p)`.
* {forward}`TauCeti.GLPadicInt.openSubgroup` applied to $`p`: the subgroup
  $`\operatorname{GL}_n(\mathbb{Z}_p)` of $`\operatorname{GL} n \mathbb{Q}_p`, packaged as an open
  subgroup, and {forward}`TauCeti.GLPadicInt.compactOpenSubgroup` applied to $`p`: the same subgroup
  packaged as a compact open subgroup.

## Main results

* {forward}`TauCeti.GLPadicInt.mem_iff`: $`g \in \operatorname{GL}_n(\mathbb{Z}_p)` if and only if
  every entry of $`g` has norm at most $`1` and $`\|\det g\| = 1`.
* {forward}`TauCeti.GLPadicInt.mem_iff_inv`: $`g \in \operatorname{GL}_n(\mathbb{Z}_p)` if and only
  if $`g` and $`g^{-1}` have integral entries.
* {forward}`TauCeti.GLPadicInt.isOpen`, {forward}`TauCeti.GLPadicInt.isCompact`:
  $`\operatorname{GL}_n(\mathbb{Z}_p)` is open and compact.
* {forward}`TauCeti.GLPadicInt.isCompact_openSubgroup`: the set underlying
  {forward}`TauCeti.GLPadicInt.openSubgroup` applied to $`p` is compact.
* {forward}`PadicInt.exists_eq_one_add_pow_smul_of_mem_ker`: an invertible matrix over
  $`\mathbb{Z}_p` that reduces to $`1` modulo $`p^m` is $`1 + p^m C` for a matrix $`C` over
  $`\mathbb{Z}_p`.
* {forward}`PadicInt.exists_mapGL_inv_mul_mem_ker_toZModPow`: strong approximation for
  $`\operatorname{SL}_n`, every element of $`\operatorname{GL}_n(\mathbb{Z}_p)` of determinant one
  is congruent modulo $`p^N` to an element of $`\operatorname{SL}_n(\mathbb{Z})`.

## References

* P. Colmez, _Représentations de $`\operatorname{GL}_2(\mathbb{Q}_p)` et
  $`(\varphi, \Gamma)`-modules_, Astérisque 330 (2010), §III.1.1.
-/

universe u

public section

namespace TauCeti

open Matrix

variable (n : Type*) [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]

/-- The subgroup $`\operatorname{GL}_n(\mathbb{Z}_p)` of $`\operatorname{GL}_n(\mathbb{Q}_p)`: the
image of the invertible matrices over $`\mathbb{Z}_p` under the entrywise inclusion
$`\mathbb{Z}_p \subseteq \mathbb{Q}_p`. -/
noncomputable def GLPadicInt : Subgroup (GL n ℚ_[p]) :=
  (GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := p))).range

namespace GLPadicInt

variable {n p}

/-- Membership in $`\operatorname{GL}_n(\mathbb{Z}_p)` is coming from an invertible matrix over
$`\mathbb{Z}_p`. -/
theorem mem_iff_exists_map {g : GL n ℚ_[p]} :
    g ∈ GLPadicInt n p ↔ ∃ γ : GL n ℤ_[p], GeneralLinearGroup.map PadicInt.Coe.ringHom γ = g :=
  Iff.rfl

/-- An invertible matrix over $`\mathbb{Z}_p` lies in $`\operatorname{GL}_n(\mathbb{Z}_p)`. -/
theorem map_mem (γ : GL n ℤ_[p]) :
    GeneralLinearGroup.map PadicInt.Coe.ringHom γ ∈ GLPadicInt n p :=
  ⟨γ, rfl⟩

/-- *The integral subgroup, intrinsically.* An invertible matrix over $`\mathbb{Q}_p` lies in
$`\operatorname{GL}_n(\mathbb{Z}_p)` exactly when all of its entries have norm at most $`1` and its
determinant has norm $`1`. -/
theorem mem_iff {g : GL n ℚ_[p]} :
    g ∈ GLPadicInt n p ↔
      (∀ i j, ‖(g : Matrix n n ℚ_[p]) i j‖ ≤ 1) ∧ ‖(g : Matrix n n ℚ_[p]).det‖ = 1 := by
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [GeneralLinearGroup.map_apply, PadicInt.Coe.ringHom_apply, PadicInt.norm_coe]
      exact PadicInt.norm_le_one _
    · rw [← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det]
      simpa [PadicInt.norm_coe] using PadicInt.isUnit_iff.mp (GeneralLinearGroup.det γ).isUnit
  · rintro ⟨h, hdet⟩
    -- The entries of `g` lift to `ℤ_p`, and the lifted matrix has a unit determinant.
    let A : Matrix n n ℤ_[p] := Matrix.of fun i j ↦ Padic.lift ((g : Matrix n n ℚ_[p]) i j) (h i j)
    have hA : PadicInt.Coe.ringHom.mapMatrix A = g := by
      ext i j
      simp [A]
    have hu : IsUnit A.det := by
      rw [PadicInt.isUnit_iff, ← PadicInt.norm_coe, ← PadicInt.Coe.ringHom_apply,
        RingHom.map_det, hA, hdet]
    refine ⟨GeneralLinearGroup.mk'' A hu, ?_⟩
    ext i j
    simp [A]

/-- *$`\operatorname{GL}_n(\mathbb{Z}_p)` is the stabiliser of the standard lattice*: an element of
$`\operatorname{GL}_n(\mathbb{Q}_p)` lies in $`\operatorname{GL}_n(\mathbb{Z}_p)` exactly when it
and its inverse have integral entries. -/
theorem mem_iff_inv {g : GL n ℚ_[p]} :
    g ∈ GLPadicInt n p ↔ (∀ i j, ‖(g : Matrix n n ℚ_[p]) i j‖ ≤ 1) ∧
      ∀ i j, ‖((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]) i j‖ ≤ 1 := by
  refine ⟨fun hg ↦ ⟨(mem_iff.mp hg).1, (mem_iff.mp (Subgroup.inv_mem _ hg)).1⟩, ?_⟩
  rintro ⟨hg, hg'⟩
  refine mem_iff.mpr ⟨hg, ?_⟩
  -- `det g * det g⁻¹ = 1` with both factors integral forces `‖det g‖ = 1`.
  have h1 : ‖(g : Matrix n n ℚ_[p]).det‖ * ‖((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det‖ = 1 := by
    simp [(Matrix.isUnits_det_units g).ne_zero]
  -- By the ultrametric inequality an integral matrix has integral determinant.
  have h2 : ‖(g : Matrix n n ℚ_[p]).det‖ ≤ 1 := by
    simpa using Matrix.norm_det_le_prod_of_norm_le (c := fun _ ↦ 1) hg
  have h3 : ‖((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det‖ ≤ 1 := by
    simpa using Matrix.norm_det_le_prod_of_norm_le (c := fun _ ↦ 1) hg'
  nlinarith [norm_nonneg ((g : Matrix n n ℚ_[p]).det),
    norm_nonneg (((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det)]

variable (n p) in
/-- $`\operatorname{GL}_n(\mathbb{Z}_p)` is open in $`\operatorname{GL}_n(\mathbb{Q}_p)`. -/
theorem isOpen : IsOpen (GLPadicInt n p : Set (GL n ℚ_[p])) := by
  have hball : IsOpen (Metric.closedBall (0 : ℚ_[p]) 1) :=
    IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hset : (GLPadicInt n p : Set (GL n ℚ_[p])) =
      (⋂ (i : n) (j : n), (fun g : GL n ℚ_[p] ↦
        (g : Matrix n n ℚ_[p]) i j) ⁻¹' Metric.closedBall 0 1) ∩
      ⋂ (i : n) (j : n), (fun g : GL n ℚ_[p] ↦
        ((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]) i j) ⁻¹' Metric.closedBall 0 1 := by
    ext g
    simp [mem_iff_inv]
  rw [hset]
  refine IsOpen.inter
    (isOpen_iInter_of_finite (ι := n) fun i ↦ isOpen_iInter_of_finite (ι := n) fun j ↦
      hball.preimage ?_)
    (isOpen_iInter_of_finite (ι := n) fun i ↦ isOpen_iInter_of_finite (ι := n) fun j ↦
      hball.preimage ?_)
  · exact Units.continuous_val.matrix_elem i j
  · exact (Units.continuous_val.comp continuous_inv).matrix_elem i j

variable (n p) in
/-- $`\operatorname{GL}_n(\mathbb{Z}_p)` is compact: it is the continuous image of the compact group
$`\operatorname{GL}_n(\mathbb{Z}_p)`. -/
theorem isCompact : IsCompact (GLPadicInt n p : Set (GL n ℚ_[p])) := by
  have hcont : Continuous
      (GeneralLinearGroup.map (n := n) (PadicInt.Coe.ringHom (p := p))) :=
    Continuous.units_map _ (continuous_id.matrix_map continuous_subtypeVal)
  -- `Matrix` is a type synonym for a function type, so instance search does not find its
  -- compactness, which the compactness instance of the unit group `GL n ℤ_[p]` needs.
  have : CompactSpace (Matrix n n ℤ_[p]) := inferInstanceAs (CompactSpace (n → n → ℤ_[p]))
  exact isCompact_range hcont

variable (n p) in
/-- $`\operatorname{GL}_n(\mathbb{Z}_p)` is isomorphic to its image in
$`\operatorname{GL}_n(\mathbb{Q}_p)`: the entrywise inclusion $`\mathbb{Z}_p \subseteq \mathbb{Q}_p`
is injective. -/
noncomputable def mulEquiv : GL n ℤ_[p] ≃* GLPadicInt n p :=
  MonoidHom.ofInjective (GeneralLinearGroup.map_injective (f := PadicInt.Coe.ringHom (p := p))
    Subtype.val_injective)

@[simp]
theorem coe_mulEquiv_apply (γ : GL n ℤ_[p]) :
    ((mulEquiv n p γ : GLPadicInt n p) : GL n ℚ_[p]) =
      GeneralLinearGroup.map PadicInt.Coe.ringHom γ :=
  (rfl)

end GLPadicInt

end TauCeti

namespace TauCeti

namespace GLPadicInt

open Matrix

/-- The subgroup {lean}`GL n ℤ_[p]` of {lean}`GL n ℚ_[p]`, packaged as an open subgroup. -/
noncomputable def openSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] : OpenSubgroup (GL n ℚ_[p]) where
  toSubgroup := TauCeti.GLPadicInt n p
  isOpen' := TauCeti.GLPadicInt.isOpen n p

/-- The subgroup underlying {lean}`openSubgroup (n := n) p` is {lean}`TauCeti.GLPadicInt n p`. -/
theorem toSubgroup_openSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    (openSubgroup (n := n) p).toSubgroup = TauCeti.GLPadicInt n p := (rfl)

/-- {lean}`GL n ℤ_[p]` as a compact open subgroup of {lean}`GL n ℚ_[p]`. -/
noncomputable def compactOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] : TauCeti.CompactOpenSubgroup (GL n ℚ_[p]) where
  toOpenSubgroup := openSubgroup (n := n) p
  isCompact' := by exact TauCeti.GLPadicInt.isCompact n p

/-- The open subgroup underlying {lean}`compactOpenSubgroup (n := n) p` is
{lean}`openSubgroup (n := n) p`. -/
@[simp]
theorem toOpenSubgroup_compactOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    (compactOpenSubgroup (n := n) p).toOpenSubgroup = openSubgroup p := (rfl)

/-- The set underlying {lean}`openSubgroup (n := n) p` is compact. -/
theorem isCompact_openSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    IsCompact (openSubgroup (n := n) p : Set (GL n ℚ_[p])) :=
  (compactOpenSubgroup (n := n) p).isCompact

/-- {lean}`GL n ℤ_[p]`, as the subtype of {lean}`openSubgroup (n := n) p`, is a compact space. -/
instance instCompactSpaceOpenSubgroup {n : Type u} [Fintype n]
    [DecidableEq n] (p : ℕ) [Fact p.Prime] :
    CompactSpace ↥(openSubgroup (n := n) p) :=
  TauCeti.CompactOpenSubgroup.compactSpace_toSubgroup (compactOpenSubgroup p)

end GLPadicInt

end TauCeti

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- An invertible matrix over $`\mathbb{Z}_p` that reduces to $`1` modulo $`p^m`, that is, an
element of the principal congruence subgroup of level $`p^m`, is $`1 + p^m C` for a matrix $`C` over
$`\mathbb{Z}_p`. -/
theorem exists_eq_one_add_pow_smul_of_mem_ker {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {γ : GL n ℤ_[p]} (hγ : γ ∈ (Matrix.GeneralLinearGroup.map (toZModPow (p := p) m)).ker) :
    ∃ C : Matrix n n ℤ_[p], (γ : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ m • C := by
  have hentry (i j : n) :
      (p : ℤ_[p]) ^ m ∣ (γ : Matrix n n ℤ_[p]) i j - (1 : Matrix n n ℤ_[p]) i j := by
    have h := congrArg (fun x : GL n (ZMod (p ^ m)) ↦ (x : Matrix n n (ZMod (p ^ m))) i j)
      (MonoidHom.mem_ker.mp hγ)
    simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_one] at h
    refine (toZModPow_eq_iff_dvd_sub m).mp ?_
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  choose C hC using hentry
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hC, add_sub_cancel]

/-- *Strong approximation for $`\operatorname{SL}_n`*: every element of
$`\operatorname{GL}_n(\mathbb{Z}_p)` of determinant one is congruent modulo $`p^N` to an element of
$`\operatorname{SL}_n(\mathbb{Z})`. -/
theorem exists_mapGL_inv_mul_mem_ker_toZModPow {n : Type*} [Fintype n] [DecidableEq n]
    {V : GL n ℤ_[p]} (hV : Matrix.GeneralLinearGroup.det V = 1) (N : ℕ) :
    ∃ σ : Matrix.SpecialLinearGroup n ℤ, (Matrix.SpecialLinearGroup.mapGL ℤ_[p] σ)⁻¹ * V ∈
      (Matrix.GeneralLinearGroup.map (toZModPow (p := p) N)).ker := by
  let V' : Matrix.SpecialLinearGroup n (ZMod (p ^ N)) :=
    ⟨(toZModPow N).mapMatrix (V : Matrix n n ℤ_[p]), by
      rw [← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, hV, Units.val_one,
        map_one]⟩
  obtain ⟨σ, hσ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective V'
  have h (i j : n) : (((σ : Matrix n n ℤ) i j : ℤ) : ZMod (p ^ N)) =
      toZModPow N ((V : Matrix n n ℤ_[p]) i j) := by
    simpa [V'] using congrArg (fun M : Matrix.SpecialLinearGroup n (ZMod (p ^ N)) ↦
      (M : Matrix n n (ZMod (p ^ N))) i j) hσ
  refine ⟨σ, ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix, h]

end PadicInt
