/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic topological lemmas on partial linear maps

General topological lemmas on {name}`LinearPMap` that Mathlib does not provide.

## Main results

* {forward}`LinearPMap.IsClosed.isClosed_ker`: a closed partial linear map has a closed kernel, the
  preimage of its graph under $`x \mapsto (x, 0)`.
* {forward}`LinearPMap.IsClosed.isClosed_graph_toFun`: a closed partial linear map has a closed
  graph as a linear map on its domain.
-/

public section

namespace LinearPMap

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

/-- The kernel of a closed partial linear map is closed: it is the preimage of the graph under the
continuous map $`x \mapsto (x, 0)` ({name}`LinearPMap.mem_ker_iff_mem_graph`). -/
theorem IsClosed.isClosed_ker {f : E →ₗ.[R] F} (hf : f.IsClosed) :
    _root_.IsClosed (f.ker : Set E) := by
  have h : (f.ker : Set E) = (fun x : E ↦ (x, (0 : F))) ⁻¹' f.graph := by
    ext x
    exact mem_ker_iff_mem_graph f
  rw [h]
  exact hf.preimage (continuous_id.prodMk continuous_const)

/-- The graph of a closed partial linear map, viewed as a linear map on its domain, is closed: it is
the preimage of the graph of {lean}`f` under the continuous map
{lean}`fun ((x, y) : f.domain × F) ↦ ((↑x : E), y)`. -/
theorem IsClosed.isClosed_graph_toFun {f : E →ₗ.[R] F} (hf : f.IsClosed) :
    _root_.IsClosed (f.toFun.graph : Set (f.domain × F)) := by
  have h : (f.toFun.graph : Set (f.domain × F)) =
      Prod.map Subtype.val id ⁻¹' (f.graph : Set (E × F)) := by
    ext ⟨x, y⟩
    exact (f.toFun.mem_graph_iff _).trans (image_iff x.property)
  rw [h]
  exact hf.preimage (continuous_subtypeVal.prodMap continuous_id)

end LinearPMap
