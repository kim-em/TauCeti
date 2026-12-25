/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Base
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.Basic
public import TauCeti.LinearAlgebra.RootSystem.Flip
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting two-colourings of the Dynkin diagram

A two-colouring of the Dynkin diagram of a base $`b` restricts to the Dynkin diagram of each
component base {name}`RootPairing.Base.componentBase` of $`b` for $`C`, and transports to the Dynkin
diagram of the coroot flip
{name (scope := "TauCeti.LinearAlgebra.RootSystem.Flip")}`RootPairing.Base.flip` of $`b`, whose
simple roots are identified with those of $`b` by $`\operatorname{flipSupportEquiv}(b)`.

## Main definitions

* {forward}`RootPairing.Base.coloringComponent`: restriction of a two-colouring to an irreducible
  component.
* {forward}`RootPairing.Base.coloringFlip`: transport of a two-colouring to the coroot flip.

## Main results

* {forward}`RootPairing.Base.weylGroupToPerm_colorClassProd_coloringFlip`: the colour-class products
  for $`c` and {forward}`RootPairing.Base.coloringFlip` of $`b` applied to $`c` permute the root
  indices in the same way.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti

section Component

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic]
  [P.IsRootSystem] (b : P.Base)

/-- Restrict a two-colouring of the Dynkin diagram to an irreducible component base. -/
def coloringComponent (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (C : P.Component) :
    (coxeterMatrixOfBase (P.componentPairing C) (b.componentBase C)).graph.Coloring Bool :=
  SimpleGraph.Coloring.mk
    (fun i ↦ c ⟨i.val.val, (b.mem_support_componentBase C).mp i.property⟩)
    fun {i j} hij ↦ by
      rw [RootPairing.graph_coxeterMatrixOfBase, diagramGraph_adj] at hij
      refine c.valid ?_
      rw [RootPairing.graph_coxeterMatrixOfBase, diagramGraph_adj]
      refine ⟨fun h ↦ hij.1 (Subtype.ext (Subtype.ext (Subtype.mk.inj h))), ?_⟩
      simpa only [← b.cartanMatrix_componentBase C] using hij.2

/-- The restricted colouring of a simple root of {lean}`b.componentBase C` is its colour for
{lean}`b`. -/
@[simp]
theorem coloringComponent_apply (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (C : P.Component) (i : (b.componentBase C).support) :
    b.coloringComponent c C i = c ⟨i.val.val, (b.mem_support_componentBase C).mp i.property⟩ :=
  (rfl)

end Component

section Flip

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic]
  (b : P.Base)

/-- Transport a two-colouring of the Dynkin diagram of {lean}`b` to the Dynkin diagram of the coroot
flip {lean}`b.flip`: both diagrams are the non-orthogonality graph on the simple roots
({name}`RootPairing.Base.diagramGraph_cartanMatrix_eq_comap`,
{name}`RootPairing.nonorthogonalGraph_flip`). -/
def coloringFlip (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    (coxeterMatrixOfBase P.flip b.flip).graph.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun i ↦ c (b.flipSupportEquiv i)) fun {i j} hij ↦ c.valid <| by
    rw [graph_coxeterMatrixOfBase, b.flip.diagramGraph_cartanMatrix_eq_comap,
      SimpleGraph.comap_adj, P.nonorthogonalGraph_flip] at hij
    rwa [graph_coxeterMatrixOfBase, b.diagramGraph_cartanMatrix_eq_comap, SimpleGraph.comap_adj,
      coe_flipSupportEquiv_apply, coe_flipSupportEquiv_apply]

/-- The transported colouring of a simple root of {lean}`b.flip` is its colour for {lean}`b`. -/
@[simp]
theorem coloringFlip_apply (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (i : b.flip.support) :
    b.coloringFlip c i = c (b.flipSupportEquiv i) :=
  (rfl)

variable [P.IsReduced] [P.flip.IsReduced] in
/-- The colour-class product of the transported colouring {lean}`b.coloringFlip c` acts on root
indices as the colour-class product of {lean}`c`: both are products of the reflections in the same
simple roots, and {lean}`P.flip` permutes root indices by the same reflections as {lean}`P`. -/
theorem weylGroupToPerm_colorClassProd_coloringFlip
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) :
    P.flip.weylGroupToPerm ((weylCoxeterSystem P.flip b.flip).colorClassProd (b.coloringFlip c) x) =
      P.weylGroupToPerm ((weylCoxeterSystem P b).colorClassProd c x) := by
  classical
  have hset : (Finset.univ.filter fun i : b.flip.support ↦ b.coloringFlip c i = x).map
      b.flipSupportEquiv.toEmbedding = Finset.univ.filter fun i : b.support ↦ c i = x := by
    ext i
    simp [Finset.mem_map_equiv, coloringFlip_apply]
  rw [CoxeterSystem.colorClassProd_def, CoxeterSystem.colorClassProd_def,
    Finset.map_noncommProd, Finset.map_noncommProd]
  simp only [weylCoxeterSystem_simple]
  rw [Finset.noncommProd_congr (β := Equiv.Perm ι) hset.symm (fun _ _ ↦ rfl)]
  simp only [Finset.noncommProd, Finset.map_val, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  ext j
  simp only [Function.comp_apply, weylGroupToPerm_ofIdx_apply, P.flip_reflectionPerm,
    Equiv.coe_toEmbedding, coe_flipSupportEquiv_apply]

end Flip

end RootPairing.Base
