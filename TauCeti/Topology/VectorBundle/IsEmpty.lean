/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Topology.FiberBundle.Empty
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector bundles over an empty base

Any {name}`FiberBundle` of topological modules with fiber $`F` and total space $`E` over an empty
base $`B` ({forward_lean}`[IsEmpty B]`) is vacuously a a {name}`VectorBundle` over 𝕜 with fiber
$`F` and total space $`E`
({forward}`VectorBundle.ofIsEmpty`). Together with {name}`FiberBundle.ofIsEmpty` from
{module}`TauCeti.Topology.FiberBundle.Empty`, this equips empty rank strata of variable-rank vector
bundles with {name}`FiberBundle` and {name}`VectorBundle` instances.
-/

public section

open Bundle

/-- Any {lean}`FiberBundle F E` of topological modules over an empty base is vacuously a
{name}`VectorBundle`. -/
theorem VectorBundle.ofIsEmpty {B : Type*} [TopologicalSpace B] [IsEmpty B] (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (E : B → Type*) [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] :
    VectorBundle 𝕜 F E where
  trivialization_linear' _ _ := ⟨isEmptyElim⟩
  continuousOn_coordChange' _ _ _ _ := isEmptyElim
