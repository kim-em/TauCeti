/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Label
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import scripts.DocRoles

set_option doc.verso true

/-!
# The newspace named by a label prefix

The Galois conjugates of a newform $`f` have the label prefix of $`f`
({name}`HeckeRing.GL2.Newform.labelPrefix_smul`), so the newforms with a given prefix $`N.k.a` are a
union of Galois orbits ({forward}`TauCeti.NewformLabelPrefix.newforms`). The prefix names the
newspace $`S_k^{new}(N, [\chi])`, the sum of the new subspaces $`S_k(N, \psi)^{new}` over the
characters $`\psi` in the Galois orbit $`[\chi]` ({forward}`TauCeti.NewformLabelPrefix.newspace`).
The newforms of nebentypus $`\psi` span $`S_k(N, \psi)^{new}`, so the newforms with the prefix span
the newspace ({forward}`TauCeti.NewformLabelPrefix.newspace_eq_span`). They are linearly
independent, so its dimension is their number
({forward}`TauCeti.NewformLabelPrefix.finrank_newspace`), and the degrees of their orbits sum to it
({forward}`TauCeti.NewformLabelPrefix.sum_natCard_orbit_eq_finrank_newspace`).

## Main definitions

* {forward}`TauCeti.NewformLabelPrefix.newforms` $`N` $`k` $`p`: the newforms of level $`N` and
  weight $`k` with label prefix $`p`, permuted by the automorphisms of $`\mathbb{C}`.
* {forward}`TauCeti.NewformLabelPrefix.newspace` $`N` $`k` $`p`: the newspace
  $`S_k^{new}(N, [\chi])` named by $`p`, the sum of $`S_k(\Gamma_1(N))^{new} \sqcap S_k(N, \chi)`
  over the characters $`\chi` of its Galois orbit.

## Main results

* {forward}`TauCeti.NewformLabelPrefix.newspace_le_iff`: the newspace named by $`p` lies in a
  subspace exactly when each of its summands $`S_k(N, \chi)^{new}` does.
* {forward}`TauCeti.NewformLabelPrefix.newspace_eq_span`: the newforms with label prefix $`p` span
  the newspace named by $`p`, so it is the least subspace containing them
  ({forward}`TauCeti.NewformLabelPrefix.newspace_le_iff_forall_toCuspForm_mem`).
* {forward}`TauCeti.NewformLabelPrefix.newspace_mk_zero`: the prefix $`N.k.a` of the trivial orbit
  names the new part of $`S_k(N, 1)`.
* {forward}`TauCeti.NewformLabelPrefix.finrank_newspace`: the dimension of the newspace is the
  number of newforms with the prefix, so it is $`1` exactly when one newform has the prefix
  ({forward}`TauCeti.NewformLabelPrefix.finrank_newspace_eq_one_iff`).
* {forward}`TauCeti.NewformLabelPrefix.sum_natCard_orbit_eq_finrank_newspace`: the degrees
  $`[K_g : \mathbb{Q}]` of the Galois orbits of the newforms with label prefix $`p` sum to the
  dimension of the newspace, so orbits whose degrees reach it are all of them
  ({forward}`TauCeti.NewformLabelPrefix.eq_univ_of_sum_natCard_orbit_eq_finrank_newspace`).

## References

* The LMFDB Collaboration, _Labels for classical modular forms_,
  {url}`https://www.lmfdb.org/knowledge/show/cmf.label`.
-/

public section

noncomputable section

namespace TauCeti.NewformLabelPrefix

open HeckeRing.GL2 Module CongruenceSubgroup Matrix.SpecialLinearGroup

variable {N : ℕ} [NeZero N] {k : ℤ}

variable (N k) in
/-- The newforms of level {lean}`N` and weight {lean}`k` with label prefix {lean}`p`. The
automorphisms of $`\mathbb{C}` permute them ({name}`HeckeRing.GL2.Newform.labelPrefix_smul`). -/
def newforms (p : NewformLabelPrefix) : SubMulAction (ℂ ≃ₐ[ℚ] ℂ) (Newform N k) where
  carrier := {g | g.labelPrefix = p}
  smul_mem' σ g hg := (Newform.labelPrefix_smul σ g).trans hg

/-- A newform is one of the newforms with label prefix {lean}`p` exactly when its prefix is
{lean}`p`. -/
@[simp]
theorem mem_newforms {p : NewformLabelPrefix} {g : Newform N k} :
    g ∈ p.newforms N k ↔ g.labelPrefix = p :=
  Iff.rfl

variable (N k) in
/-- *The newspace $`S_k^{new}(N, [\chi])` named by the label prefix {lean}`p`*: the sum of the new
subspaces $`S_k(N, \chi)^{new} = S_k(\Gamma_1(N))^{new} \sqcap S_k(N, \chi)` over the characters
$`\chi` modulo {lean}`N` whose prefix $`N.k.a`, with $`a` the index of the Galois orbit of $`\chi`,
is {lean}`p`. It is $`\bot` unless {lean}`p` has level {lean}`N` and weight {lean}`k`. -/
def newspace (p : NewformLabelPrefix) : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  ⨆ (χ : (ZMod N)ˣ →* ℂˣ)
    (_ : (⟨N, k, DirichletCharacter.galoisOrbitIndex (MulChar.ofUnitHom χ)⟩ :
      NewformLabelPrefix) = p),
    cuspFormsNew N k ⊓ cuspFormCharSpace k χ

/-- *The newspace named by {lean}`p` lies in a subspace {lean}`S` exactly when each of its summands
does*: $`S_k(N, \chi)^{new} \le S` for every character $`\chi` modulo {lean}`N` with prefix
{lean}`p`. -/
theorem newspace_le_iff {p : NewformLabelPrefix}
    {S : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)} :
    p.newspace N k ≤ S ↔ ∀ χ : (ZMod N)ˣ →* ℂˣ,
      (⟨N, k, DirichletCharacter.galoisOrbitIndex (MulChar.ofUnitHom χ)⟩ : NewformLabelPrefix) =
        p → cuspFormsNew N k ⊓ cuspFormCharSpace k χ ≤ S := by
  rw [newspace, iSup₂_le_iff]

/-- *The newforms with label prefix {lean}`p` span the newspace named by {lean}`p`*: the newforms of
nebentypus $`\chi` span $`S_k(N, \chi)^{new}`
({name}`HeckeRing.GL2.Newform.span_image_toCuspForm_eq_cuspFormsNew_inf_cuspFormCharSpace`), and a
newform has prefix {lean}`p` exactly when its nebentypus is one of the characters of {lean}`p`. -/
theorem newspace_eq_span (p : NewformLabelPrefix) :
    p.newspace N k = Submodule.span ℂ ((fun g : Newform N k ↦ g.toCuspForm) '' p.newforms N k) := by
  -- a newform has prefix `p` exactly when its nebentypus has prefix `p`
  have hp : (p.newforms N k : Set (Newform N k)) = ⋃ (χ : (ZMod N)ˣ →* ℂˣ)
      (_ : (⟨N, k, DirichletCharacter.galoisOrbitIndex (MulChar.ofUnitHom χ)⟩ :
        NewformLabelPrefix) = p), {g | g.χ = χ} := by
    ext g
    simp only [SetLike.mem_coe, mem_newforms, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    have hg : (⟨N, k, DirichletCharacter.galoisOrbitIndex (MulChar.ofUnitHom g.χ)⟩ :
        NewformLabelPrefix) = g.labelPrefix :=
      NewformLabelPrefix.ext g.labelPrefix_level.symm g.labelPrefix_weight.symm
        (by rw [Newform.labelPrefix_charOrbit, Newform.dirichletLift_def])
    refine ⟨fun h ↦ ⟨g.χ, hg.trans h, rfl⟩, fun ⟨χ, h, hχ⟩ ↦ ?_⟩
    subst hχ
    exact hg.symm.trans h
  rw [newspace, hp, Set.image_iUnion₂, Submodule.span_iUnion₂]
  simp_rw [Newform.span_image_toCuspForm_eq_cuspFormsNew_inf_cuspFormCharSpace]

/-- A newform with label prefix {lean}`p` lies in the newspace named by {lean}`p`. -/
theorem toCuspForm_mem_newspace {p : NewformLabelPrefix} {g : Newform N k}
    (hg : g.labelPrefix = p) : g.toCuspForm ∈ p.newspace N k := by
  rw [newspace_eq_span]
  exact Submodule.subset_span ⟨g, mem_newforms.mpr hg, rfl⟩

/-- *The newspace named by {lean}`p` is the least subspace containing the newforms with prefix
{lean}`p`*: it lies in a subspace {lean}`S` exactly when every newform with prefix {lean}`p` does.
-/
theorem newspace_le_iff_forall_toCuspForm_mem {p : NewformLabelPrefix}
    {S : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)} :
    p.newspace N k ≤ S ↔ ∀ g : Newform N k, g.labelPrefix = p → g.toCuspForm ∈ S := by
  rw [newspace_eq_span, Submodule.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe, mem_newforms]

/-- *The dimension of the newspace named by {lean}`p` is the number of newforms with prefix
{lean}`p`*: they span it ({name}`newspace_eq_span`) and are linearly independent
({name}`HeckeRing.GL2.Newform.linearIndependent_toCuspForm`). -/
theorem finrank_newspace (p : NewformLabelPrefix) :
    finrank ℂ (p.newspace N k) = Nat.card (p.newforms N k) := by
  have : Fintype (p.newforms N k) := Fintype.ofFinite _
  rw [newspace_eq_span, Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (Newform.linearIndependent_toCuspForm.comp _ Subtype.val_injective)

/-- *The newspace named by {lean}`p` is a line exactly when one newform has prefix {lean}`p`*
({name}`finrank_newspace`). -/
theorem finrank_newspace_eq_one_iff {p : NewformLabelPrefix} :
    finrank ℂ (p.newspace N k) = 1 ↔ ∃! g : Newform N k, g.labelPrefix = p := by
  rw [finrank_newspace, Nat.card_eq_one_iff_unique, ← unique_iff_subsingleton_and_nonempty]
  exact (unique_subtype_iff_existsUnique _).trans (existsUnique_congr fun _ ↦ mem_newforms)

/-- *The newspace of the trivial orbit*: the label prefix $`N.k.a` names the new part of
$`S_k(N, 1)`, as a newform has this prefix exactly when its nebentypus is trivial. -/
theorem newspace_mk_zero :
    (⟨N, k, 0⟩ : NewformLabelPrefix).newspace N k = cuspFormsNew N k ⊓ cuspFormCharSpace k 1 := by
  have h : ((⟨N, k, 0⟩ : NewformLabelPrefix).newforms N k : Set (Newform N k)) = {g | g.χ = 1} :=
    Set.ext fun g ↦ by
      rw [SetLike.mem_coe, mem_newforms, Newform.labelPrefix_eq_mk_zero_iff, Set.mem_ofPred_eq]
  rw [newspace_eq_span, h, Newform.span_image_toCuspForm_eq_cuspFormsNew_inf_cuspFormCharSpace]

/-- The Galois orbit of a newform among the newforms with its label prefix is its whole Galois
orbit, with $`[K_g : \mathbb{Q}]` elements ({name}`HeckeRing.GL2.Newform.natCard_orbit`). -/
theorem natCard_orbit_newforms {p : NewformLabelPrefix} (g : p.newforms N k) :
    Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) g) = finrank ℚ (CoefficientField (g : Newform N k)) := by
  rw [← Newform.natCard_orbit, ← SubMulAction.val_image_orbit,
    Nat.card_image_of_injective Subtype.val_injective]

/-- *The degrees of the Galois orbits of the newforms with label prefix {lean}`p` sum to the
dimension of the newspace named by {lean}`p`*: the orbits have $`[K_g : \mathbb{Q}]` elements
({name}`natCard_orbit_newforms`) and partition these newforms, whose number is the dimension of the
newspace ({name}`finrank_newspace`). -/
theorem sum_natCard_orbit_eq_finrank_newspace (p : NewformLabelPrefix)
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))] :
    ∑ ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k),
      Nat.card ω.orbit = finrank ℂ (p.newspace N k) := by
  rw [finrank_newspace, MulAction.sum_natCard_orbit]

/-- *Orbits whose degrees fill the newspace are all of the orbits*, since every orbit is
nonempty ({name}`MulAction.eq_univ_of_sum_natCard_orbit_eq`). -/
theorem eq_univ_of_sum_natCard_orbit_eq_finrank_newspace {p : NewformLabelPrefix}
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))]
    {S : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))}
    (h : ∑ ω ∈ S, Nat.card ω.orbit = finrank ℂ (p.newspace N k)) : S = Finset.univ :=
  MulAction.eq_univ_of_sum_natCard_orbit_eq (h.trans (finrank_newspace p))

end TauCeti.NewformLabelPrefix
