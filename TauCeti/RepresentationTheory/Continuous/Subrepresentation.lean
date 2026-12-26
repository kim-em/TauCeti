/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting a continuous representation to an invariant submodule

This file restricts a continuous representation of a monoid to a submodule preserved by every action
operator, the continuous counterpart of Mathlib's {name}`Representation.subrepresentation`, and
descends it to the quotient by such a submodule, the continuous counterpart of
{name}`Representation.quotient`. In particular an intertwining map acts on its kernel and on the
quotient by its range, the representations underlying
{name (scope := "TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel")}`TopRep.ker` and
{name (scope := "TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel")}`TopRep.coker`.

## Main definitions

* {forward}`ContRepresentation.subrepresentation`: the restriction of a continuous representation to
  an invariant submodule.
* {forward}`ContRepresentation.subrepresentationInclusion`: the continuous intertwiner including a
  subrepresentation into its ambient representation.
* {forward}`ContRepresentation.quotient`: a continuous representation descended to the quotient by
  an invariant submodule, the continuous counterpart of {name}`Representation.quotient`.
* {forward}`ContIntertwiningMap.kerRepresentation`: the action on the kernel of an intertwining map.
* {forward}`ContIntertwiningMap.cokerRepresentation`: the action on the quotient by its range.

## Main results

* {forward}`Subrepresentation.contRepresentation_apply_mem_toSubmodule`: a subrepresentation of the
  underlying representation is stable under the continuous operators.
* {forward}`ContRepresentation.mem_invariants_subrepresentation`: a vector of the submodule is
  invariant for the restricted representation exactly when it is invariant for the ambient one.
* {forward}`ContRepresentation.toRepresentation_subrepresentation`: the underlying representation of
  a restricted continuous representation is the restriction of the underlying representation.
* {forward}`Subrepresentation.toRepresentation_subrepresentation_toSubmodule`: restricting to the
  submodule a subrepresentation carries has that subrepresentation's own representation underneath.
* {forward}`ContRepresentation.toRepresentation_quotient`: the underlying representation of a
  descended continuous representation is the descended underlying representation.
* {forward}`ContRepresentation.continuous_subrepresentation`: the restriction of a continuous
  representation to an invariant submodule is again continuous.
-/

public section

namespace ContRepresentation

section Restriction

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V]

/-- The restriction of a continuous representation to an invariant submodule. This is the
continuous counterpart of {name}`Representation.subrepresentation`. -/
def subrepresentation (π : ContRepresentation R G V) (W : Submodule R V)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) : ContRepresentation R G W :=
  .ofMonoidHom
    { toFun g := (π g).restrict (hW g)
      map_one' := by ext v; simp
      map_mul' g h := by ext v; simp }

variable {π : ContRepresentation R G V} {W : Submodule R V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

/-- The restricted action is the ambient action, read on the underlying vectors. -/
@[simp]
theorem coe_subrepresentation_apply (g : G) (v : W) :
    ((subrepresentation π W hW g v : W) : V) = π g (v : V) :=
  (rfl)

/-- A subrepresentation of the underlying representation of {lean}`π` is stable under the continuous
operators {lean}`π g`. This is {name}`Subrepresentation.apply_mem_toSubmodule` with
{lean}`(π.toRepresentation : Representation R G V) g` read as {lean}`π g`, in the shape of the
stability hypothesis of {name}`ContRepresentation.subrepresentation`; the two operators agree
only after unfolding {name}`ContRepresentation.toRepresentation`, so passing this lemma, rather
than {name}`Subrepresentation.apply_mem_toSubmodule` itself, keeps the restricted representation
type-correct at the transparency at which {tactic}`rw` and {tactic}`simp` check their motives. -/
theorem _root_.Subrepresentation.contRepresentation_apply_mem_toSubmodule
    (σ : Subrepresentation π.toRepresentation) (g : G) (v : V) (hv : v ∈ σ.toSubmodule) :
    π g v ∈ σ.toSubmodule :=
  σ.apply_mem_toSubmodule g hv

/-- The inclusion of a subrepresentation into its ambient continuous representation, packaged as a
continuous intertwiner. -/
noncomputable def subrepresentationInclusion
    (π : ContRepresentation R G V) (σ : Subrepresentation π.toRepresentation) :
    ContIntertwiningMap
      (subrepresentation π σ.toSubmodule
        (fun g _ hv ↦ σ.apply_mem_toSubmodule g hv)) π :=
  { toContinuousLinearMap := σ.toSubmodule.subtypeL
    isIntertwining' := fun g ↦ by
      ext v
      rfl }

/-- The subrepresentation inclusion sends a vector to the same vector in the ambient space. -/
@[simp]
theorem subrepresentationInclusion_apply (π : ContRepresentation R G V)
    (σ : Subrepresentation π.toRepresentation) (v : σ.toSubmodule) :
    π.subrepresentationInclusion σ v = (v : V) :=
  (rfl)

-- Not `@[simp]`: Mathlib's `@[simp] ContRepresentation.mem_invariants` already rewrites the
-- left-hand side to `∀ g, subrepresentation π W hW g x = x`, so the attribute would be a `simpNF`
-- violation ("Left-hand side simplifies … using `ContRepresentation.mem_invariants`"). This is the
-- `rw`-usable form of that normalization, as `ContRepresentation.mem_invariants_restrict` is for
-- the restriction along a subgroup.
/-- A vector of an invariant submodule is invariant for the restricted representation exactly when
it is invariant for the ambient one: the restricted action is the ambient action. -/
theorem mem_invariants_subrepresentation {x : W} :
    x ∈ (subrepresentation π W hW).invariants ↔ (x : V) ∈ π.invariants := by
  simp [ContRepresentation.mem_invariants, Subtype.ext_iff]

/-- The underlying representation of a restricted continuous representation is the restriction of
the underlying representation. -/
@[simp]
theorem toRepresentation_subrepresentation : (subrepresentation π W hW).toRepresentation
      = π.toRepresentation.subrepresentation W fun g _ hv => hW g _ hv := by
  rfl

-- Not `@[simp]`: `toRepresentation_subrepresentation` already rewrites the left-hand side to
-- `π.toRepresentation.subrepresentation σ.toSubmodule _`, so the attribute would be a `simpNF`
-- violation. This is the one-step form, which is what an argument about a subrepresentation of
-- `π.toRepresentation` needs.
/-- Restricting {lean}`π` to the submodule a subrepresentation {lean}`σ` of
{lean}`π.toRepresentation` carries has {lean}`σ.toRepresentation` as its underlying representation:
both restrict the ambient action to the same submodule. -/
theorem _root_.Subrepresentation.toRepresentation_subrepresentation_toSubmodule
    (σ : Subrepresentation π.toRepresentation) :
    (subrepresentation π σ.toSubmodule
      (fun g _ hv ↦ σ.apply_mem_toSubmodule g hv)).toRepresentation = σ.toRepresentation := by
  exact toRepresentation_subrepresentation.trans (by ext g v; rfl)

end Restriction

section Quotient

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V]

/-- A continuous representation descended to the quotient by an invariant submodule, which carries
the quotient topology. This is the continuous counterpart of {name}`Representation.quotient`. -/
def quotient (π : ContRepresentation R G V) (W : Submodule R V)
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) : ContRepresentation R G (V ⧸ W) :=
  .ofMonoidHom
    { toFun g := W.liftQL (W.mkQL ∘L π g) fun v hv ↦ by simpa using hW g v hv
      map_one' := by
        ext v
        obtain ⟨v, rfl⟩ := W.mkQ_surjective v
        simp
      map_mul' g h := by
        ext v
        obtain ⟨v, rfl⟩ := W.mkQ_surjective v
        simp }

variable {π : ContRepresentation R G V} {W : Submodule R V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

/-- The descended action on the class of {lean}`v` is the class of the ambient action on {lean}`v`.
-/
@[simp]
theorem quotient_apply_mk (g : G) (v : V) :
    quotient π W hW g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (π g v) :=
  (rfl)

/-- The underlying representation of a descended continuous representation is the descended
underlying representation. -/
@[simp]
theorem toRepresentation_quotient : (quotient π W hW).toRepresentation
      = π.toRepresentation.quotient W fun g _ hv => hW g _ hv := by
  ext g v
  rfl

end Quotient

section Continuity

variable {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G] [TopologicalSpace G] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {W : Submodule 𝕜 V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

/-- Restricting a continuous representation to an invariant submodule preserves continuity: from
continuity of $`g \mapsto \pi g` as a map into the continuous linear endomorphisms of {lean}`V`, the
restricted action {lean}`fun g ↦ subrepresentation π W hW g` is continuous into those of {lean}`W`.
This supplies the continuity argument that the matrix coefficient construction and the rest of the
continuous-representation API take explicitly, so a subrepresentation can be used wherever a
continuous representation is expected. -/
theorem continuous_subrepresentation (hπ : Continuous π) :
    Continuous (subrepresentation π W hW) := by
  rw [(ContinuousLinearMap.isInducing_postcomp W.subtypeL
    Topology.IsInducing.subtypeVal).continuous_iff]
  exact (ContinuousLinearMap.continuous_precomp W.subtypeL).comp hπ

end Continuity

end ContRepresentation

namespace ContIntertwiningMap

variable {R G V W : Type*} [Ring R] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] [AddCommGroup W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [Module R W]
  {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}
  (T : ContIntertwiningMap π ρ)

/-- The action of {lean}`G` on the kernel of an intertwining map $`T` from $`\pi` to $`\rho`: the
restriction of {lean}`π` to the invariant submodule $`\ker T`, as in Mathlib's
{name}`Representation.IntertwiningMap.ker`. -/
def kerRepresentation : ContRepresentation R G T.toContinuousLinearMap.ker :=
  π.subrepresentation _ fun g _ hv ↦ T.toIntertwiningMap.ker.apply_mem_toSubmodule g hv

/-- The kernel representation acts as {lean}`π` on the underlying vectors. -/
@[simp]
theorem coe_kerRepresentation_apply (g : G) (v : T.toContinuousLinearMap.ker) :
    ((T.kerRepresentation g v : T.toContinuousLinearMap.ker) : V) = π g v :=
  ContRepresentation.coe_subrepresentation_apply g v

/-- The kernel representation is the restriction of {lean}`π` to $`\ker T`, so the API of
{name}`ContRepresentation.subrepresentation` applies to it. -/
theorem kerRepresentation_eq_subrepresentation :
    T.kerRepresentation = π.subrepresentation _ fun g _ hv ↦
      T.toIntertwiningMap.ker.apply_mem_toSubmodule g hv :=
  (rfl)

/-- The action of {lean}`G` on the cokernel of an intertwining map $`T` from $`\pi` to $`\rho`: the
descent of {lean}`ρ` to the quotient by the invariant submodule $`\operatorname{range} T`, as in
Mathlib's {name}`Representation.IntertwiningMap.range`. -/
def cokerRepresentation : ContRepresentation R G (W ⧸ T.toContinuousLinearMap.range) :=
  ρ.quotient _ fun g _ hw ↦ T.toIntertwiningMap.range.apply_mem_toSubmodule g hw

/-- The cokernel representation acts on the class of {lean}`w` as {lean}`ρ` acts on {lean}`w`. -/
@[simp]
theorem cokerRepresentation_apply_mk (g : G) (w : W) :
    T.cokerRepresentation g (Submodule.Quotient.mk w) = Submodule.Quotient.mk (ρ g w) :=
  ContRepresentation.quotient_apply_mk g w

/-- The cokernel representation is the descent of {lean}`ρ` to the quotient by
$`\operatorname{range} T`, so the API of {name}`ContRepresentation.quotient` applies to it. -/
theorem cokerRepresentation_eq_quotient :
    T.cokerRepresentation = ρ.quotient _ fun g _ hw ↦
      T.toIntertwiningMap.range.apply_mem_toSubmodule g hw :=
  (rfl)

end ContIntertwiningMap
