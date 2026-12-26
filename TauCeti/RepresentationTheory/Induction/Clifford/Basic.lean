/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Induction.Conjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction to a normal subgroup preserves semisimplicity

Let $`N` be a normal subgroup of $`G` and let $`\rho` be an irreducible representation of $`G`.
Cutting the group down to $`N` does not preserve irreducibility, but it does preserve
semisimplicity: the restriction of $`\rho` to $`N` is a sum of irreducibles, as soon as there is a
minimal nonzero $`N`-stable subspace to start from — which for a finite-dimensional $`\rho` there
always is.

The mechanism is a single observation. If $`U \subseteq V` is stable under $`N`, then so is
$`\rho g '' U` for every $`g : G`, because $`\rho(n)(\rho(g)(u)) = \rho(g)(\rho(g^{-1} n g)(u))` and
$`g^{-1} n g` lies in $`N` by normality. Translation by $`\rho g` therefore acts on the lattice of
$`N`-subrepresentations ({forward}`Representation.conjSubrep`), by order isomorphisms
({forward}`Representation.conjSubrepOrderIso`), so it preserves atoms; and it identifies $`U` with
its translate not as representations of $`N` on the nose but after twisting the action of $`N` by
conjugation ({forward}`Representation.conjSubrepEquiv`). That twist is exactly the conjugation
action {name}`TauCeti.conjNormalRep` on representations of $`N` built in
{module}`TauCeti.RepresentationTheory.Induction.Conjugate`, whose stabilisers are the inertia groups
of {module -checked}`TauCeti.RepresentationTheory.Induction.Inertia`.

Two theorems come out of it. First, the translates of a single nonzero $`N`-subrepresentation span:
their sum is stable under all of $`G`, so irreducibility of $`\rho` forces it to be everything
({forward}`Representation.iSup_conjSubrep_eq_top`). Second, if the subrepresentation being
translated is _minimal_, the span exhibits $`V` as a sum of simple $`N`-submodules, so the
restriction to $`N` is semisimple
({forward}`Representation.isSemisimpleRepresentation_comp_subtype_of_isAtom`) -- and this needs no
invertibility of {forward_lean}`Nat.card N`, so it is not Maschke's theorem in disguise.

Throughout, an irreducible constituent is presented as an *atom* of the lattice of
$`N`-subrepresentations rather than as an abstract irreducible representation of $`N` mapping in.
That is what keeps the argument free of finiteness hypotheses: no dimension count and no counting of
conjugates enters.  Finite-dimensionality is used only to _produce_ an atom, in
{forward}`Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible`.

The file stops at semisimplicity: nothing below mentions a decomposition, an isotypic component, a
multiplicity or a $`G`-orbit of constituents. The translation machinery the semisimplicity statement
is proved from is also what *Clifford's theorem* runs on; its single-orbit form is
{module -checked}`TauCeti.RepresentationTheory.Induction.Clifford.Orbit.Basic`.

## Main definitions

* {forward}`Representation.conjSubrep`: the translate $`\rho g '' U` of an $`N`-subrepresentation
  $`U`.
* {forward}`Representation.conjSubrepOrderIso`: translation as an order isomorphism of the lattice
  of $`N`-subrepresentations, and {forward}`Representation.conjSubrepHom`: the resulting action of
  $`G` by order automorphisms.
* {forward}`Representation.conjSubrepEquiv`: translation by $`\rho g` as an equivalence from $`U`,
  with its action of $`N` twisted by conjugation, onto the translate.

## Main statements

* {forward}`Representation.iSup_conjSubrep_eq_top`: the translates of a nonzero
  $`N`-subrepresentation of an irreducible representation span.
* {forward}`Representation.iSup_asSubmodule_conjSubrep_eq_top`: the same statement read in the
  lattice of $`k[N]`-submodules of the restriction.
* {forward}`Representation.apply_eq_smul_of_ne_bot`: if $`N` acts on one nonzero
  $`N`-subrepresentation through conjugation-invariant scalars, it acts on everything through them.
* {forward}`Representation.isSemisimpleRepresentation_comp_subtype_of_isAtom`: if some
  $`N`-subrepresentation of an irreducible representation {name}`IsAtom`, then the restriction to
  $`N` is semisimple.
* {forward}`Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible`: the same
  conclusion for a *finite-dimensional* irreducible representation, where such an atom is automatic
  ({name}`Representation.exists_isAtom`).

## Implementation notes

The three constructions above are opaque: their bodies are not exported, and everything downstream
goes through their characteristic lemmas
{forward (full := Representation.toSubmodule_conjSubrep)}`toSubmodule_conjSubrep`,
{forward (full := Representation.conjSubrepOrderIso_apply)}`conjSubrepOrderIso_apply`,
{forward (full := Representation.conjSubrepOrderIso_symm_apply)}`conjSubrepOrderIso_symm_apply`,
{forward (full := Representation.coe_conjSubrepEquiv_apply)}`coe_conjSubrepEquiv_apply` and
{forward (full := Representation.coe_conjSubrepEquiv_symm_apply)}`coe_conjSubrepEquiv_symm_apply`
instead. The first four are proved by {lean}`(rfl)` rather than by {name}`rfl`: a bare {name}`rfl`
body asks in addition that the equation stay true by {name}`rfl` _outside_ this file, which for an
unexposed definition it is not. The parenthesized form checks the proof here, where the bodies are
visible, and exports only the statement.

## References

The mathematics is the classical argument of C. W. Curtis and I. Reiner, *Representation Theory of
Finite Groups and Associative Algebras*, §49.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section Translate

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  {N : Subgroup G} [N.Normal] (ρ : Representation k G V)

/-- The *translate* of an {lean}`N`-subrepresentation {lean}`σ` by $`g : G`: the image of {lean}`σ`
under {lean}`ρ g`, again stable under {lean}`N` because {lean}`N` is normal.

For $`g \in N` this is {lean}`σ` itself; in general it is a possibly different subspace, carrying
the representation of {lean}`N` obtained from {lean}`σ` by conjugating with {lean}`g`
({forward}`conjSubrepEquiv`).

The carrier is {lean}`σ.toSubmodule.map (ρ g)` ({forward}`toSubmodule_conjSubrep`), which is how
everything below reasons about a translate: through the submodule lattice rather than through this
definition. -/
def conjSubrep (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    Subrepresentation (ρ.comp N.subtype) where
  toSubmodule := σ.toSubmodule.map (ρ g)
  apply_mem_toSubmodule := by
    rintro n _ ⟨v, hv, rfl⟩
    exact ⟨_, σ.apply_mem_toSubmodule (MulAut.conjNormal g⁻¹ n) hv,
      ρ.apply_conjNormal_inv g n v⟩

variable {ρ}

@[simp]
theorem toSubmodule_conjSubrep (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    (conjSubrep ρ g σ).toSubmodule = σ.toSubmodule.map (ρ g) :=
  (rfl)

@[simp]
theorem mem_conjSubrep_iff {g : G} {σ : Subrepresentation (ρ.comp N.subtype)} {v : V} :
    v ∈ conjSubrep ρ g σ ↔ ρ g⁻¹ v ∈ σ := by
  refine ⟨?_, fun h => ⟨_, h, ρ.self_inv_apply g v⟩⟩
  rintro ⟨u, hu, rfl⟩
  rwa [Representation.inv_self_apply]

/-- Translating by an element of {lean}`N` itself does nothing: an {lean}`N`-subrepresentation is
already stable under {lean}`N`, and under {lean}`N`-inverses. -/
@[simp]
theorem conjSubrep_eq_self_of_mem {g : G} (hg : g ∈ N)
    (σ : Subrepresentation (ρ.comp N.subtype)) : conjSubrep ρ g σ = σ := by
  refine Subrepresentation.toSubmodule_injective (le_antisymm ?_ ?_)
  · rw [toSubmodule_conjSubrep]
    rintro _ ⟨v, hv, rfl⟩
    simpa using σ.apply_mem_toSubmodule ⟨g, hg⟩ hv
  · intro v hv
    rw [toSubmodule_conjSubrep]
    exact ⟨ρ g⁻¹ v, by simpa using σ.apply_mem_toSubmodule ⟨g⁻¹, inv_mem hg⟩ hv,
      ρ.self_inv_apply g v⟩

/-- Translation is an action: translating by $`1` does nothing.  Not a {tactic}`simp` lemma, since
{name}`conjSubrep_eq_self_of_mem` already rewrites this way once it discharges $`(1 : G) \in N`. -/
theorem conjSubrep_one (σ : Subrepresentation (ρ.comp N.subtype)) : conjSubrep ρ 1 σ = σ :=
  conjSubrep_eq_self_of_mem (one_mem N) σ

@[simp]
theorem conjSubrep_conjSubrep (g h : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    conjSubrep ρ g (conjSubrep ρ h σ) = conjSubrep ρ (g * h) σ :=
  Subrepresentation.toSubmodule_injective <| by
    rw [toSubmodule_conjSubrep, toSubmodule_conjSubrep, toSubmodule_conjSubrep,
      ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]

/-- Translating back by $`g^{-1}` undoes translating by {lean}`g`. Not a {tactic}`simp` lemma:
{tactic}`simp` already proves it from {name}`conjSubrep_conjSubrep` and
{name}`conjSubrep_eq_self_of_mem`. -/
theorem conjSubrep_inv_conjSubrep (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    conjSubrep ρ g⁻¹ (conjSubrep ρ g σ) = σ := by
  rw [conjSubrep_conjSubrep, inv_mul_cancel, conjSubrep_one]

/-- Translating by {lean}`g` undoes translating back by $`g^{-1}`. Not a {tactic}`simp` lemma, for
the same reason as {name}`conjSubrep_inv_conjSubrep`. -/
theorem conjSubrep_conjSubrep_inv (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    conjSubrep ρ g (conjSubrep ρ g⁻¹ σ) = σ := by
  rw [conjSubrep_conjSubrep, mul_inv_cancel, conjSubrep_one]

@[simp]
theorem conjSubrep_bot (g : G) : conjSubrep ρ g (⊥ : Subrepresentation (ρ.comp N.subtype)) = ⊥ :=
  Subrepresentation.toSubmodule_injective <| by
    rw [toSubmodule_conjSubrep, Subrepresentation.toSubmodule_bot, Submodule.map_bot]

@[simp]
theorem conjSubrep_top (g : G) : conjSubrep ρ g (⊤ : Subrepresentation (ρ.comp N.subtype)) = ⊤ :=
  Subrepresentation.toSubmodule_injective <| by
    rw [toSubmodule_conjSubrep, Subrepresentation.toSubmodule_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (ρ.apply_bijective g).surjective

variable (ρ) in
/-- Translation by {lean}`ρ g` is an order isomorphism of the lattice of
{lean}`N`-subrepresentations, with inverse translation by {lean}`ρ g⁻¹`. In particular it takes
atoms to atoms ({forward}`isAtom_conjSubrep_iff`). -/
def conjSubrepOrderIso (g : G) :
    Subrepresentation (ρ.comp N.subtype) ≃o Subrepresentation (ρ.comp N.subtype) where
  toFun := conjSubrep ρ g
  invFun := conjSubrep ρ g⁻¹
  left_inv := conjSubrep_inv_conjSubrep g
  right_inv := conjSubrep_conjSubrep_inv g
  map_rel_iff' {σ τ} := by
    simp only [Equiv.coe_fn_mk, ← Subrepresentation.toSubmodule_le_toSubmodule,
      toSubmodule_conjSubrep]
    exact Submodule.map_le_map_iff_of_injective (ρ.apply_bijective g).injective _ _

@[simp]
theorem conjSubrepOrderIso_apply (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    conjSubrepOrderIso ρ g σ = conjSubrep ρ g σ :=
  (rfl)

@[simp]
theorem conjSubrepOrderIso_symm_apply (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    (conjSubrepOrderIso ρ g).symm σ = conjSubrep ρ g⁻¹ σ :=
  (rfl)

@[simp]
theorem isAtom_conjSubrep_iff {g : G} {σ : Subrepresentation (ρ.comp N.subtype)} :
    IsAtom (conjSubrep ρ g σ) ↔ IsAtom σ := by
  rw [← conjSubrepOrderIso_apply g σ]
  exact (conjSubrepOrderIso ρ g).isAtom_iff σ

variable (ρ) in
/-- *{lean}`G` acts on the {lean}`N`-subrepresentations by translation*, through order
automorphisms: the value at $`g` is {lean}`conjSubrepOrderIso (N := N) ρ` at $`g`, and the action
laws are {name}`conjSubrep_one` and {name}`conjSubrep_conjSubrep`. -/
def conjSubrepHom :
    G →* (Subrepresentation (ρ.comp N.subtype) ≃o Subrepresentation (ρ.comp N.subtype)) where
  toFun := conjSubrepOrderIso ρ
  map_one' := RelIso.ext conjSubrep_one
  map_mul' g h := RelIso.ext fun σ ↦ (conjSubrep_conjSubrep g h σ).symm

@[simp]
theorem conjSubrepHom_apply (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    conjSubrepHom ρ g σ = conjSubrep ρ g σ :=
  (rfl)

variable (ρ) in
/-- Translation by {lean}`ρ g` identifies {lean}`σ`, with its action of {lean}`N` twisted by
conjugation by {lean}`g`, with the translate {lean}`conjSubrep ρ g σ`.

The twist is unavoidable: the two subspaces are exchanged by {lean}`ρ g`, which does not commute
with {lean}`N` but conjugates it. The twisted source is the conjugate representation
{name}`TauCeti.conjNormalRep` at {lean}`g` of
{module}`TauCeti.RepresentationTheory.Induction.Conjugate`, unbundled: it is the {name}`Rep.ρ` field
of {name (full := TauCeti.conjNormalRep)}`conjNormalRep` at {lean}`g` applied to {name}`Rep.of` of
{lean}`σ.toRepresentation` by {name}`TauCeti.conjNormalRep_ρ`. It is written here as the plain
composition rather than through {name}`Rep.of`, which would need {lean}`V` to be an
{name}`AddCommGroup` where this section asks only for an {name}`AddCommMonoid`. Read on isomorphism
classes, this says that {lean}`conjSubrep ρ g σ` represents the image of the class of {lean}`σ`
under the conjugation action of {lean}`g` on representations of {lean}`N`.

The underlying map is {lean}`ρ g` ({forward}`coe_conjSubrepEquiv_apply`), and its inverse is
{lean}`ρ g⁻¹` ({forward}`coe_conjSubrepEquiv_symm_apply`). -/
noncomputable def conjSubrepEquiv (g : G) (σ : Subrepresentation (ρ.comp N.subtype)) :
    Representation.Equiv
      (σ.toRepresentation.comp ((MulAut.conjNormal g⁻¹ : MulAut N) : N →* N))
      (conjSubrep ρ g σ).toRepresentation :=
  Representation.Equiv.mk
    (σ.toSubmodule.equivMapOfInjective (ρ g) (ρ.apply_bijective g).injective)
    (fun n => by
      ext u
      exact ρ.apply_conjNormal_inv g n u)

@[simp]
theorem coe_conjSubrepEquiv_apply (g : G) (σ : Subrepresentation (ρ.comp N.subtype))
    (u : σ.toSubmodule) : (conjSubrepEquiv ρ g σ u : V) = ρ g (u : V) :=
  (rfl)

/-- The inverse of {name}`conjSubrepEquiv` is translation back by {lean}`ρ g⁻¹`. -/
@[simp]
theorem coe_conjSubrepEquiv_symm_apply (g : G) (σ : Subrepresentation (ρ.comp N.subtype))
    (v : (conjSubrep ρ g σ).toSubmodule) :
    ((conjSubrepEquiv ρ g σ).symm v : V) = ρ g⁻¹ (v : V) := by
  refine (ρ.apply_bijective g).injective ?_
  rw [Representation.self_inv_apply, ← coe_conjSubrepEquiv_apply g σ]
  exact congrArg Subtype.val ((conjSubrepEquiv ρ g σ).apply_symm_apply v)

end Translate

section Clifford

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {N : Subgroup G} [N.Normal] (ρ : Representation k G V)

/-- *The translates of a nonzero {lean}`N`-subrepresentation of an irreducible representation span.*
Their sum is a subspace stable under every $`\rho h`, hence a subrepresentation of {lean}`ρ` itself,
and it is nonzero, so irreducibility leaves it no choice. -/
theorem iSup_conjSubrep_eq_top [ρ.IsIrreducible]
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : σ ≠ ⊥) :
    ⨆ g : G, (conjSubrep ρ g σ).toSubmodule = ⊤ := by
  have hmap : ∀ h : G, (⨆ g : G, (conjSubrep ρ g σ).toSubmodule).map (ρ h)
      ≤ ⨆ g : G, (conjSubrep ρ g σ).toSubmodule := by
    intro h
    rw [Submodule.map_iSup]
    refine iSup_le fun g => ?_
    rw [← toSubmodule_conjSubrep h (conjSubrep ρ g σ), conjSubrep_conjSubrep]
    exact le_iSup (fun g : G => (conjSubrep ρ g σ).toSubmodule) (h * g)
  -- the sum of the translates is stable under all of `G`, not just under `N`
  let τ : Subrepresentation ρ :=
    { toSubmodule := ⨆ g : G, (conjSubrep ρ g σ).toSubmodule
      apply_mem_toSubmodule := fun h v hv => hmap h ⟨v, hv, rfl⟩ }
  have hτσ : σ.toSubmodule ≤ τ.toSubmodule := by
    refine le_iSup_of_le 1 ?_
    rw [toSubmodule_conjSubrep, map_one, Module.End.one_eq_id, Submodule.map_id]
  rcases IsSimpleOrder.eq_bot_or_eq_top τ with h | h
  · refine absurd (Subrepresentation.toSubmodule_injective ?_) hσ
    have hbot : τ.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h
    rw [Subrepresentation.toSubmodule_bot]
    exact le_bot_iff.mp (hbot ▸ hτσ)
  · exact congrArg Subrepresentation.toSubmodule h

/-- *The translates of a nonzero {lean}`N`-subrepresentation of an irreducible representation span,
as $`k[N]`-submodules.* This is {name}`Representation.iSup_conjSubrep_eq_top` read in the lattice of
$`k[N]`-submodules of {lean}`Representation.asModule (ρ.comp N.subtype)` instead of the lattice of
{lean}`k`-subspaces of {lean}`V`; the two lattices are exchanged by
{name}`Subrepresentation.subrepresentationSubmoduleOrderIso`, and this is the only place the
exchange is performed. -/
theorem iSup_asSubmodule_conjSubrep_eq_top [ρ.IsIrreducible]
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : σ ≠ ⊥) :
    ⨆ g : G, (conjSubrep ρ g σ).asSubmodule = ⊤ := by
  -- The lattice of subrepresentations is only a `BoundedOrder`, with no suprema of its own, so the
  -- supremum is formed on the submodule side and pulled back, rather than pushed forward.
  set S : Subrepresentation (ρ.comp N.subtype) :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.symm
      (⨆ g : G, (conjSubrep ρ g σ).asSubmodule) with hS
  have hSeq : S.asSubmodule = ⨆ g : G, (conjSubrep ρ g σ).asSubmodule := by
    rw [hS, ← Subrepresentation.subrepresentationSubmoduleOrderIso_apply,
      OrderIso.apply_symm_apply]
  have hle : ∀ g : G, conjSubrep ρ g σ ≤ S := fun g => by
    rw [← Subrepresentation.subrepresentationSubmoduleOrderIso.le_iff_le,
      Subrepresentation.subrepresentationSubmoduleOrderIso_apply,
      Subrepresentation.subrepresentationSubmoduleOrderIso_apply, hSeq]
    exact le_iSup (fun g : G => (conjSubrep ρ g σ).asSubmodule) g
  have htop : S = ⊤ := by
    refine Subrepresentation.toSubmodule_injective (le_antisymm le_top ?_)
    rw [Subrepresentation.toSubmodule_top, ← iSup_conjSubrep_eq_top ρ hσ]
    exact iSup_le fun g => hle g
  rw [← hSeq, htop, ← Subrepresentation.subrepresentationSubmoduleOrderIso_apply,
    OrderIso.map_top]

/-- *Restriction to a normal subgroup is semisimple, from a minimal constituent.* If an irreducible
representation has a minimal nonzero {lean}`N`-stable subspace, then its restriction to {lean}`N` is
semisimple: the translates of that subspace are again minimal and they span, so the restriction is a
sum of simple {lean}`N`-submodules.

No hypothesis relating {lean}`Nat.card N` to the characteristic is needed; irreducibility of the
ambient representation does the work Maschke's theorem would otherwise do. -/
theorem isSemisimpleRepresentation_comp_subtype_of_isAtom [ρ.IsIrreducible]
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ) :
    Representation.IsSemisimpleRepresentation (ρ.comp N.subtype) := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  refine IsSemisimpleModule.of_sSup_simples_eq_top (eq_top_iff.mpr ?_)
  rw [← iSup_asSubmodule_conjSubrep_eq_top ρ hσ.1]
  refine iSup_le fun g => le_sSup ?_
  rw [Set.mem_ofPred_eq]
  exact Subrepresentation.isSimpleModule_asSubmodule_iff.mpr (isAtom_conjSubrep_iff.mpr hσ)

/-- *Restriction to a normal subgroup preserves semisimplicity.* The restriction to a normal
subgroup of a finite-dimensional irreducible representation is semisimple. -/
theorem isSemisimpleRepresentation_comp_subtype_of_isIrreducible [ρ.IsIrreducible]
    [FiniteDimensional k V] :
    Representation.IsSemisimpleRepresentation (ρ.comp N.subtype) := by
  have : Nontrivial V := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  obtain ⟨σ, hσ⟩ := Representation.exists_isAtom (ρ.comp N.subtype)
  exact isSemisimpleRepresentation_comp_subtype_of_isAtom ρ hσ

/-- *Scalars on one constituent are scalars everywhere.* Suppose that {lean}`N` acts on a nonzero
{lean}`N`-subrepresentation {lean}`σ` of an irreducible {lean}`ρ` through scalars $`c : N \to k`,
and that {lean}`c` is invariant under conjugation by {lean}`G`. Then {lean}`N` acts on all of
{lean}`V` through the same scalars: the translates $`\rho g \sigma` span {lean}`V`
({name}`Representation.iSup_conjSubrep_eq_top`), and {lean}`n` acts on $`\rho g \sigma` by
$`c(g^{-1} n g) = c(n)`. -/
theorem apply_eq_smul_of_ne_bot [ρ.IsIrreducible] {σ : Subrepresentation (ρ.comp N.subtype)}
    (hσ : σ ≠ ⊥) (c : N → k) (hc : ∀ n : N, ∀ v ∈ σ, ρ n v = c n • v)
    (hconj : ∀ (g : G) (n : N), c (MulAut.conjNormal g n) = c n) (n : N) (v : V) :
    ρ n v = c n • v := by
  have hle : (⊤ : Submodule k V) ≤ LinearMap.ker (ρ n - c n • LinearMap.id) := by
    rw [← iSup_conjSubrep_eq_top ρ hσ]
    refine iSup_le fun g => ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, ← ρ.apply_conjNormal_inv, hc _ u hu, map_smul, hconj]
  simpa [sub_eq_zero] using hle (Submodule.mem_top (x := v))

end Clifford

end Representation
