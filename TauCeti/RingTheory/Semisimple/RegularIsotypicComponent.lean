/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Mathlib.RingTheory.FiniteLength` is imported for the instance chain that makes a semisimple
-- ring Noetherian over itself, which is what supplies `Finite (isotypicComponents R R)` in
-- `TauCeti.finite_of_pairwise_not_linearEquiv`.
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.SimpleModule.Isotypic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotypic components of the regular module as an invariant of abstract simple modules

Mathlib's $`\operatorname{isotypicComponent}(R, N, S)` is the sum of all submodules of $`N`
isomorphic to $`S`, and $`\operatorname{isotypicComponents}(R, N)` is the set of its nontrivial
values as $`S` ranges over the simple _submodules_ of $`N`. For $`N = R` the latter is a set of left
ideals, and it is what indexes the Artin-Wedderburn decomposition of a semisimple ring. Calling
those indices the isomorphism classes of simple $`R`-modules is a theorem, not a rename: an abstract
simple module carries no relation to $`R` beyond its action.

Mathlib supplies the input, {name}`IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule`:
every simple module over a semisimple ring is isomorphic to a left ideal, necessarily a minimal one.
This file turns that realization into the statement that
$`M \mapsto \operatorname{isotypicComponent}(R, R, M)`, which Mathlib already defines for an
abstract $`M`, is a complete isomorphism invariant of simple modules whose values are exactly
$`\operatorname{isotypicComponents}(R, R)`.

## Main results

* {forward}`TauCeti.le_isotypicComponent_iff_nonempty_linearEquiv`: a simple submodule lies in the
  $`S`-isotypic component exactly when it is a copy of the simple module $`S`. The isotypic
  component therefore sees no simple module other than $`S`; this holds in any ambient module, with
  no hypothesis on the ring.
* {forward}`TauCeti.isotypicComponent_eq_iff`: *the block ⇆ simple-module dictionary.* Two simple
  modules over a semisimple ring cut out the same isotypic component of $`R` if and only if they are
  isomorphic — the injectivity half.
* {forward}`TauCeti.isotypicComponent_mem_isotypicComponents`: the isotypic component cut out by an
  abstract simple module is one of the isotypic components of the regular module, so the map above
  is well defined into $`\operatorname{isotypicComponents}(R, R)`. Surjectivity needs no lemma: by
  definition every element of $`\operatorname{isotypicComponents}(R, R)` is
  $`\operatorname{isotypicComponent}(R, R, I)` for a simple left ideal $`I`.
* {forward}`TauCeti.simpleSubmoduleClassesEquiv`: *the bijection.* The isomorphism classes of simple
  submodules of $`M`, as the quotient type {forward}`TauCeti.SimpleSubmoduleClasses` of $`R` and
  $`M`, correspond to the isotypic components of $`M`, the class of $`N` going to the $`N`-isotypic
  component. This needs no hypothesis on the ring; for $`M = R` it is the bijection with the
  Artin-Wedderburn blocks.
* {forward}`TauCeti.isotypicComponent_eq_isotypicComponent_iff`: two simple submodules have the same
  isotypic component exactly when they are isomorphic.
* {forward}`TauCeti.simpleModuleClass`: over a semisimple ring, the class in
  {forward}`TauCeti.SimpleSubmoduleClasses` of $`R` and $`R` of the simple left ideals realizing an
  abstract simple module. Its fibres are the isomorphism classes
  ({forward}`TauCeti.simpleModuleClass_eq_iff`) and it hits every class
  ({forward}`TauCeti.simpleModuleClass_coe`), so {forward}`TauCeti.SimpleSubmoduleClasses` of
  $`R` and $`R` is a universe-safe type of isomorphism classes of simple $`R`-modules.
* {forward}`TauCeti.finite_of_pairwise_not_linearEquiv`: a semisimple ring has only finitely many
  isomorphism classes of simple modules.

## Implementation notes

Isomorphism classes of _abstract_ simple modules cannot be a type: they range over every universe.
They are therefore handled in two ways here. The relational lemmas
{forward}`TauCeti.isotypicComponent_eq_iff` and
{forward}`TauCeti.isotypicComponent_mem_isotypicComponents` state injectivity and well-definedness
of $`M \mapsto \operatorname{isotypicComponent}(R, R, M)` without naming a type of classes at all.
The bundled bijection instead uses {forward}`TauCeti.SimpleSubmoduleClasses` of $`R` and $`R`, the
classes of simple _left ideals_, which is a type in {forward_lean}`Type u`; over a semisimple ring
{forward}`TauCeti.simpleModuleClass` identifies it with the classes of abstract simple modules. It
is used through {forward}`TauCeti.SimpleSubmoduleClasses.mk`,
{forward}`TauCeti.SimpleSubmoduleClasses.mk_eq_mk_iff` and the eliminators
{forward}`TauCeti.SimpleSubmoduleClasses.lift` (into {lean}`Sort`, with its defining equation
{forward}`TauCeti.SimpleSubmoduleClasses.lift_mk`) and {forward}`TauCeti.SimpleSubmoduleClasses.ind`
(into {lean}`Prop`), which is a complete API: nothing downstream has to know it is a quotient.

Each proof over a semisimple ring realizes the abstract module as a left ideal and transports along
that realization; nothing here redoes the isotypic theory.

## References

See T. Y. Lam, _A First Course in Noncommutative Rings_, GTM 131, §3, and C. W. Curtis and
I. Reiner, _Representation Theory of Finite Groups and Associative Algebras_, §25.
-/

public section

namespace TauCeti

universe u v w

variable {R : Type u} [Ring R]

section IsotypicComponent

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- A simple submodule lies in the {lean}`S`-isotypic component of {lean}`M` exactly when it is a
copy of the simple module {lean}`S`. Unlike Mathlib's {name}`Submodule.le_isotypicComponent`, the
module {lean}`S` cutting out the component is an arbitrary simple {lean}`R`-module rather than a
submodule of {lean}`M`. -/
theorem le_isotypicComponent_iff_nonempty_linearEquiv {S : Type w} [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] (N : Submodule R M) [IsSimpleModule R N] :
    N ≤ isotypicComponent R M S ↔ Nonempty (N ≃ₗ[R] S) :=
  ⟨fun h ↦ isIsotypicOfType_submodule_iff.mp (.isotypicComponent R M S) N h, fun e ↦ le_sSup e⟩

variable (R M) in
/-- The isomorphism classes of simple submodules of {lean}`M`. Unlike the isomorphism classes of
abstract simple modules, which range over every universe, this is a type; over a semisimple ring the
two agree for $`M = R`, by {forward}`TauCeti.simpleModuleClass`.

That this is a quotient of the simple submodules by linear isomorphism is an implementation detail:
build a class with {forward}`TauCeti.SimpleSubmoduleClasses.mk`, compare classes with
{forward}`TauCeti.SimpleSubmoduleClasses.mk_eq_mk_iff`, and eliminate with
{forward}`TauCeti.SimpleSubmoduleClasses.lift` into {lean}`Sort` or
{forward}`TauCeti.SimpleSubmoduleClasses.ind` into {lean}`Prop`. The bodies stay unexposed: the
defining equations {forward}`TauCeti.SimpleSubmoduleClasses.lift_mk` and
{forward}`TauCeti.coe_simpleSubmoduleClassesEquiv_mk` are stated as ordinary theorems, so nothing
downstream depends on the quotient by definitional unfolding. -/
def SimpleSubmoduleClasses : Type _ :=
  Quot fun N N' : {N : Submodule R M // IsSimpleModule R N} ↦ Nonempty (N.val ≃ₗ[R] N'.val)

namespace SimpleSubmoduleClasses

/-- The isomorphism class of a simple submodule of {lean}`M`. -/
def mk (N : Submodule R M) [IsSimpleModule R N] : SimpleSubmoduleClasses R M := Quot.mk _ ⟨N, ‹_›⟩

/-- Two simple submodules have the same isomorphism class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {N N' : Submodule R M} [IsSimpleModule R N] [IsSimpleModule R N'] :
    mk N = mk N' ↔ Nonempty (N ≃ₗ[R] N') :=
  Quot.eq.trans <| Equivalence.eqvGen_iff
    ⟨fun _ ↦ ⟨.refl R _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Every isomorphism class is the class of a simple submodule: the eliminator into {lean}`Prop`. -/
@[elab_as_elim]
theorem ind {motive : SimpleSubmoduleClasses R M → Prop}
    (mk : ∀ (N : Submodule R M) (_ : IsSimpleModule R N), motive (.mk N))
    (c : SimpleSubmoduleClasses R M) : motive c :=
  Quot.ind (fun N ↦ mk N.val N.property) c

/-- *The eliminator into {lean}`Sort`.* To define data on the isomorphism classes of simple
submodules of {lean}`M` it suffices to give a value on each simple submodule and to check that
isomorphic simple submodules get the same value; the value on a class is then read off by
{forward}`TauCeti.SimpleSubmoduleClasses.lift_mk`. -/
def lift {α : Sort*} (f : ∀ (N : Submodule R M) [IsSimpleModule R N], α)
    (hf : ∀ (N N' : Submodule R M) [IsSimpleModule R N] [IsSimpleModule R N'],
      Nonempty (N ≃ₗ[R] N') → f N = f N')
    (c : SimpleSubmoduleClasses R M) : α :=
  Quot.lift (fun N ↦ @f N.val N.property) (fun N N' h ↦ @hf N.val N'.val N.property N'.property h) c

/-- The defining equation of {name}`TauCeti.SimpleSubmoduleClasses.lift`. -/
@[simp]
theorem lift_mk {α : Sort*} {f : ∀ (N : Submodule R M) [IsSimpleModule R N], α} {hf}
    (N : Submodule R M) [IsSimpleModule R N] : lift f hf (mk N) = f N := (rfl)

end SimpleSubmoduleClasses

variable (R M) in
/-- *Isomorphism classes of simple submodules biject with isotypic components.* The class of a
simple submodule $`N` of {lean}`M` corresponds to the $`N`-isotypic component of {lean}`M`. -/
noncomputable def simpleSubmoduleClassesEquiv :
    SimpleSubmoduleClasses R M ≃ isotypicComponents R M :=
  Equiv.ofBijective
    (SimpleSubmoduleClasses.lift
      (fun N hN ↦ (⟨isotypicComponent R M N, N, hN, rfl⟩ : isotypicComponents R M))
      fun _ _ _ _ ⟨e⟩ ↦ Subtype.ext e.isotypicComponent_eq)
    ⟨by
      refine SimpleSubmoduleClasses.ind fun N _ ↦ SimpleSubmoduleClasses.ind fun N' _ h ↦ ?_
      have h' : isotypicComponent R M N = isotypicComponent R M N' := congrArg Subtype.val h
      exact SimpleSubmoduleClasses.mk_eq_mk_iff.mpr <|
        (le_isotypicComponent_iff_nonempty_linearEquiv N).mp (h' ▸ N.le_isotypicComponent),
     by rintro ⟨_, N, _, rfl⟩; exact ⟨.mk N, rfl⟩⟩

@[simp]
theorem coe_simpleSubmoduleClassesEquiv_mk (N : Submodule R M) [IsSimpleModule R N] :
    (simpleSubmoduleClassesEquiv R M (.mk N) : Submodule R M) = isotypicComponent R M N := (rfl)

/-- Two simple submodules have the same isotypic component exactly when they are isomorphic. -/
theorem isotypicComponent_eq_isotypicComponent_iff {N N' : Submodule R M} [IsSimpleModule R N]
    [IsSimpleModule R N'] :
    isotypicComponent R M N = isotypicComponent R M N' ↔ Nonempty (N ≃ₗ[R] N') := by
  rw [← SimpleSubmoduleClasses.mk_eq_mk_iff, ← (simpleSubmoduleClassesEquiv R M).injective.eq_iff,
    Subtype.ext_iff, coe_simpleSubmoduleClassesEquiv_mk, coe_simpleSubmoduleClassesEquiv_mk]

/-- A Noetherian module has only finitely many isomorphism classes of simple submodules. -/
instance [IsNoetherian R M] : Finite (SimpleSubmoduleClasses R M) :=
  .of_equiv _ (simpleSubmoduleClassesEquiv R M).symm

variable (R M)

/-- Over a semisimple ring, the isotypic component of the regular module cut out by an abstract
simple module really is one of the isotypic components of {lean}`R`, which are indexed by the simple
_left ideals_. -/
theorem isotypicComponent_mem_isotypicComponents [IsSemisimpleRing R] [IsSimpleModule R M] :
    isotypicComponent R R M ∈ isotypicComponents R R := by
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R M
  exact ⟨I, .congr e.symm, e.isotypicComponent_eq⟩

variable {R M}

/-- *The isotypic component of the regular module is a complete isomorphism invariant of a simple
module.* Over a semisimple ring, two simple modules cut out the same isotypic component of {lean}`R`
if and only if they are isomorphic.

Together with {name}`TauCeti.isotypicComponent_mem_isotypicComponents` and the fact that every
element of {lean}`isotypicComponents R R` is by definition an isotypic component of a simple left
ideal, this is the bijection between isomorphism classes of simple {lean}`R`-modules and the
isotypic components of {lean}`R`; the latter index the blocks of an Artin-Wedderburn decomposition.
-/
theorem isotypicComponent_eq_iff [IsSemisimpleRing R] {N : Type w} [AddCommGroup N] [Module R N]
    [IsSimpleModule R M] [IsSimpleModule R N] :
    isotypicComponent R R M = isotypicComponent R R N ↔ Nonempty (M ≃ₗ[R] N) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ e.isotypicComponent_eq⟩
  obtain ⟨I, ⟨f⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R N
  have : IsSimpleModule R I := .congr f.symm
  obtain ⟨e⟩ := (le_isotypicComponent_iff_nonempty_linearEquiv I).mp <|
    (Submodule.le_isotypicComponent I).trans_eq (f.isotypicComponent_eq.symm.trans h.symm)
  exact ⟨e.symm.trans f.symm⟩

variable (R M) in
/-- Over a semisimple ring, the isomorphism class of the simple left ideals realizing an abstract
simple module {lean}`M`; see {forward}`TauCeti.simpleModuleClass_eq_mk_iff`. -/
noncomputable def simpleModuleClass [IsSemisimpleRing R] [IsSimpleModule R M] :
    SimpleSubmoduleClasses R R :=
  (simpleSubmoduleClassesEquiv R R).symm
    ⟨isotypicComponent R R M, isotypicComponent_mem_isotypicComponents R M⟩

@[simp]
theorem coe_simpleSubmoduleClassesEquiv_simpleModuleClass [IsSemisimpleRing R]
    [IsSimpleModule R M] :
    (simpleSubmoduleClassesEquiv R R (simpleModuleClass R M) : Submodule R R) =
      isotypicComponent R R M :=
  congrArg Subtype.val ((simpleSubmoduleClassesEquiv R R).apply_symm_apply _)

/-- *The dictionary as a map to a type of classes.* Over a semisimple ring, two simple modules
have the same class of realizing left ideals if and only if they are isomorphic.

With {forward}`TauCeti.simpleModuleClass_coe` this says that {lean}`SimpleSubmoduleClasses R R`,
which {name}`TauCeti.simpleSubmoduleClassesEquiv` identifies with the isotypic components of
{lean}`R`, is a type of isomorphism classes of simple {lean}`R`-modules. -/
theorem simpleModuleClass_eq_iff [IsSemisimpleRing R] {N : Type w} [AddCommGroup N] [Module R N]
    [IsSimpleModule R M] [IsSimpleModule R N] :
    simpleModuleClass R M = simpleModuleClass R N ↔ Nonempty (M ≃ₗ[R] N) := by
  rw [← (simpleSubmoduleClassesEquiv R R).apply_eq_iff_eq, ← Subtype.coe_inj,
    coe_simpleSubmoduleClassesEquiv_simpleModuleClass,
    coe_simpleSubmoduleClassesEquiv_simpleModuleClass]
  exact isotypicComponent_eq_iff

/-- Every isomorphism class of simple left ideals is the class of an abstract simple module, namely
of the ideal itself: {name}`TauCeti.simpleModuleClass` is surjective. -/
@[simp]
theorem simpleModuleClass_coe [IsSemisimpleRing R] (I : Submodule R R) [IsSimpleModule R I] :
    simpleModuleClass R I = .mk I :=
  (simpleSubmoduleClassesEquiv R R).injective <| Subtype.ext <| by simp

/-- The class of an abstract simple module is the class of a simple left ideal exactly when the two
are isomorphic, which is what makes {name}`TauCeti.simpleModuleClass` a realization of {lean}`M`. -/
theorem simpleModuleClass_eq_mk_iff [IsSemisimpleRing R] [IsSimpleModule R M]
    (I : Submodule R R) [IsSimpleModule R I] :
    simpleModuleClass R M = .mk I ↔ Nonempty (M ≃ₗ[R] I) := by
  rw [← simpleModuleClass_coe, simpleModuleClass_eq_iff]

/-- A semisimple ring has only finitely many isomorphism classes of simple modules: a family of
pairwise non-isomorphic simple {lean}`R`-modules is indexed by a finite type. -/
theorem finite_of_pairwise_not_linearEquiv [IsSemisimpleRing R] {ι : Type*} (S : ι → Type v)
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, IsSimpleModule R (S i)]
    (h : ∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) : Finite ι :=
  Finite.of_injective (fun i ↦ simpleModuleClass R (S i)) fun i j hij ↦
    h i j (simpleModuleClass_eq_iff.mp hij)

end IsotypicComponent

end TauCeti
