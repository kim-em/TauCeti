/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Parahoric types

Let $`R` be a local ring with residue field $`k`, $`\iota` a finite index type, and $`\sigma` a
representation of $`\operatorname{GL}_{\iota}(R)` on $`W`. Blocks
$`b : \iota \to \operatorname{Fin}(s + 1)` give the parahoric subgroup of the
$`g \in \operatorname{GL}_{\iota}(R)` whose reduction is block upper triangular for $`b`, i.e.
{name}`TauCeti.parahoricSubgroup` for the levels $`\operatorname{toDual} \circ b` (in the dual
order) and the ideal {name}`IsLocalRing.maximalIdeal` of $`R`. With block $`0` numbered by
$`e : r \hookrightarrow \iota`, $`v` has the *parahoric type* $`(\psi, \chi, F)` when each such $`g`
with block $`0` equal to $`x` sends $`v` to
$`\prod_{l} \chi_l(\det g_{l+1}) \cdot \psi(\det x) \cdot F(x)`.

Parahoric types describe depth-zero vectors: a vector of a parahoric type is fixed by the principal
congruence subgroup
({forward}`Representation.HasParahoricType.apply_eq_self_of_map_residue_eq_one`), so the action of
$`\operatorname{GL}_{\iota}(R)` on it factors through $`\operatorname{GL}_{\iota}(k)` (a finite
group when $`k` is finite), and the type prescribes the action of the block parabolic subgroup of
$`\operatorname{GL}_{\iota}(k)`.

## Main definitions

* {forward}`Representation.HasParahoricType`: $`v` has the parahoric type $`(\psi, \chi, F)`.

## Main results

* {forward}`Representation.HasParahoricType.apply_eq_of_mem`: the action law for a parahoric
  element.
* {forward}`Representation.HasParahoricType.F_one`: for a vector $`v` with a parahoric type,
  $`F(1) = v`.
* {forward}`Representation.HasParahoricType.apply_eq_self_of_map_residue_eq_one`: a vector with a
  parahoric type is fixed by the matrices with trivial reduction.
* {forward}`Representation.hasParahoricType_one_iff_forall_mem_parahoricSubgroup`: the trivial type
  means fixed by the parahoric subgroup; {forward}`Representation.hasParahoricType_one_iff` is one
  block.

## References

Adapted from the source's parahoric-type structure (with the step
[h\_ker][LocalFormTypes-316] of the source's product-label lemma) in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). There the group is
$`\operatorname{GL}_n(\mathcal{O}_w)` acting on forms through a split place $`w`; here it is
$`\operatorname{GL}_{\iota}(R)` for any local ring $`R`.

[LocalFormTypes-316]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean#L316
-/

public section

open IsLocalRing Matrix TauCeti TauCeti.BlockTriangularGroup

variable {A W R ι r : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [CommRing R]
  [IsLocalRing R] [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r] {s : ℕ}
  {e : r ↪ ι} {b : ι → Fin (s + 1)}

namespace Representation

/-- {lean}`v` has the *parahoric type* $`(\psi, \chi, F)`. The function {lean}`b` cuts the indices
into blocks $`0, \ldots, s`, and {lean}`e` numbers block $`0`. A matrix $`k` whose reduction is
block upper triangular for {lean}`b`, so that $`k` lies in
{lean}`parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal R)`, and whose reduced block $`0`,
numbered by {lean}`e`, is $`x`, sends {lean}`v` to $`\prod_{l} \chi_l(\det k_{l+1})` times
$`\psi(\det x)` times $`F(x)`, where $`k_{l+1}` is the reduced diagonal block $`l + 1` of $`k`. -/
structure HasParahoricType (σ : Representation A (GL ι R) W) (v : W) (e : r ↪ ι)
    (b : ι → Fin (s + 1)) (ψ : MulChar (ResidueField R) A) (χ : Fin s → MulChar (ResidueField R) A)
    (F : GL r (ResidueField R) → W) : Prop where
  /-- Block $`0` is the image of {lean}`e`. -/
  eq_zero_iff_mem_range : ∀ i, b i = 0 ↔ i ∈ Set.range e
  /-- A matrix with block upper triangular reduction and block $`0` equal to {lean}`x` acts on
  {lean}`v` through the characters $`\chi l` of the other blocks, {lean}`ψ` and {lean}`F x`. -/
  apply_eq : ∀ (k : GL ι R) (x : GL r (ResidueField R))
    (hk : GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b),
    (GeneralLinearGroup.map (residue R) k : Matrix ι ι _).submatrix e e = x.val →
    σ k v = ((detProdCharOn b (Finset.univ.erase 0) (fun a ↦
      (χ (Fin.pred a.val (Finset.ne_of_mem_erase a.property))).toUnitHom) ⟨_, hk⟩ : Aˣ) : A) •
      ψ x.det.val • F x

variable {σ : Representation A (GL ι R) W} {v : W} {ψ : MulChar (ResidueField R) A}
  {χ : Fin s → MulChar (ResidueField R) A} {F : GL r (ResidueField R) → W}

/-- The action law of a parahoric type for a matrix {lean}`k` with block upper triangular reduction,
with $`x` the reduced block $`0` of {lean}`k`. -/
theorem HasParahoricType.apply_eq_of_mem (h : σ.HasParahoricType v e b ψ χ F) (k : GL ι R)
    (hk : GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b) :
    σ k v = ((detProdCharOn b (Finset.univ.erase 0) (fun a ↦
      (χ (Fin.pred a.val (Finset.ne_of_mem_erase a.property))).toUnitHom) ⟨_, hk⟩ : Aˣ) : A) •
      ψ (reindexDiagBlock h.eq_zero_iff_mem_range ⟨_, hk⟩).det.val •
        F (reindexDiagBlock h.eq_zero_iff_mem_range ⟨_, hk⟩) :=
  h.apply_eq k _ hk (coe_reindexDiagBlock h.eq_zero_iff_mem_range ⟨_, hk⟩).symm

/-- A matrix with trivial reduction sends a vector with a parahoric type to {lean}`F 1`. -/
private theorem HasParahoricType.apply_eq_of_map_residue_eq_one
    (h : σ.HasParahoricType v e b ψ χ F) {k : GL ι R}
    (hk : GeneralLinearGroup.map (residue R) k = 1) : σ k v = F 1 := by
  have hk' : GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b := hk ▸ one_mem _
  have hone : (⟨_, hk'⟩ : blockTriangularGroup _ b) = 1 := Subtype.ext hk
  rw [h.apply_eq k 1 hk' (by simp [hk])]
  simp [hone]

/-- For a vector {lean}`v` with a parahoric type $`(\psi, \chi, F)`, {lean}`F 1 = v`. -/
@[grind →] theorem HasParahoricType.F_one (h : σ.HasParahoricType v e b ψ χ F) : F 1 = v := by
  simpa using (h.apply_eq_of_map_residue_eq_one (k := 1) (map_one _)).symm

/-- A vector with a parahoric type is fixed by every matrix whose reduction is trivial. -/
@[grind →]
theorem HasParahoricType.apply_eq_self_of_map_residue_eq_one
    (h : σ.HasParahoricType v e b ψ χ F) {k : GL ι R}
    (hk : GeneralLinearGroup.map (residue R) k = 1) : σ k v = v := by
  rw [h.apply_eq_of_map_residue_eq_one hk, h.F_one]

/-- If block $`0` is the image of {lean}`e`, then {lean}`v` has the trivial parahoric type
{lean}`((1 : MulChar (ResidueField R) A), (1 : MulChar (ResidueField R) A), fun _ : GL r (ResidueField R) ↦ v)`
exactly when every element of the parahoric subgroup of {lean}`b` fixes {lean}`v`. -/
theorem hasParahoricType_one_iff_forall_mem_parahoricSubgroup
    (he : ∀ i, b i = 0 ↔ i ∈ Set.range e) :
    σ.HasParahoricType v e b 1 (fun _ ↦ 1) (fun _ ↦ v) ↔
      ∀ k ∈ parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal R), σ k v = v := by
  have hmem (k : GL ι R) : GeneralLinearGroup.map (residue R) k ∈ blockTriangularGroup _ b ↔
      k ∈ parahoricSubgroup (OrderDual.toDual ∘ b) (maximalIdeal R) :=
    SetLike.ext_iff.mp (comap_generalLinearGroupMap_residue_blockTriangularGroup
      (τ := OrderDual.toDual ∘ b)) k
  refine ⟨fun h k hk ↦ (h.apply_eq_of_mem k ((hmem k).2 hk)).trans ?_,
    fun h ↦ ⟨he, fun k x hk _ ↦ (h k ((hmem k).1 hk)).trans ?_⟩⟩
  all_goals simp only [MulChar.toUnitHom_one, detProdCharOn_one, MulChar.one_apply_coe,
    MonoidHom.one_apply, Units.val_one, one_smul]

/-- {lean}`v` has the trivial parahoric type $`(1, 1, \_ \mapsto v)` for the one-block decomposition
of the indices exactly when $`\operatorname{GL}_{\iota}(R)` fixes {lean}`v`. -/
@[simp]
theorem hasParahoricType_one_iff :
    σ.HasParahoricType v (Function.Embedding.refl ι) (fun _ ↦ (0 : Fin 1)) 1 (fun _ ↦ 1)
        (fun _ ↦ v) ↔
      ∀ k, σ k v = v := by
  rw [hasParahoricType_one_iff_forall_mem_parahoricSubgroup (by simp)]
  simp [Function.comp_def, parahoricSubgroup_const]

end Representation
