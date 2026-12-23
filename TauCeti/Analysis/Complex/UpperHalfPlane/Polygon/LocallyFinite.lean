/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
public import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Topology.LocallyFinite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local finiteness of the translates of a compact convex polygon

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` act properly discontinuously on the upper
half-plane, as every discrete subgroup does. The carrier of a compact convex hyperbolic polygon $`P`
is compact, so the family of translates
$`\{\gamma \cdot \operatorname{carrier}(P) \mid \gamma \in \Gamma\}` is locally finite in the sense
of Katok. The same holds for the translated sides and vertices, indexed by pairs $`(\gamma, i)`,
since each lies in the corresponding translated carrier; and the union of the translates of the
carrier is closed. Conversely, local finiteness of the carrier translates already implies that
$`\Gamma` is discrete. This is the discreteness step used when a polygon construction first produces
a locally finite tessellation and only afterwards identifies its transformation group as Fuchsian.

## Main results

* {forward (full := TauCeti.UpperHalfPlane.CompactConvexPolygon.locallyFinite_smul_carrier)}`CompactConvexPolygon.locallyFinite_smul_carrier`:
  the translates of the carrier are locally finite.
* {forward (full := TauCeti.UpperHalfPlane.CompactConvexPolygon.discreteTopology_of_locallyFinite_smul_carrier)}`CompactConvexPolygon.discreteTopology_of_locallyFinite_smul_carrier`:
  local finiteness of the carrier translates implies discreteness of the acting subgroup.
* {forward (full := TauCeti.UpperHalfPlane.CompactConvexPolygon.locallyFinite_smul_side)}`CompactConvexPolygon.locallyFinite_smul_side`,
  {forward (full := TauCeti.UpperHalfPlane.CompactConvexPolygon.locallyFinite_singleton_smul_vertex)}`CompactConvexPolygon.locallyFinite_singleton_smul_vertex`:
  the translates of the sides, respectively of the vertices, are locally finite.
* {forward (full := TauCeti.UpperHalfPlane.CompactConvexPolygon.isClosed_iUnion_smul_carrier)}`CompactConvexPolygon.isClosed_iUnion_smul_carrier`:
  the union of the translates of the carrier is closed.

These are the polygon cases of {name}`TauCeti.locallyFinite_smul_of_isCompact`,
{name}`LocallyFinite.comp_fst` and {name}`TauCeti.isClosed_iUnion_smul_of_isCompact`.

## Source

Katok, *Fuchsian groups, geodesic flows on surfaces of constant negative curvature and symbolic
coding of geodesics*, Clay Math. Proc. 10 (2010), Definition 8.2, p. 27 (locally finite family of
subsets) and Definition 11.1, p. 37 (locally finite fundamental region: its tessellation
$`\{T(F) \mid T \in \Gamma\}` is locally finite).
-/
public section

open Matrix.ProjectiveSpecialLinearGroup Set UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace TauCeti.UpperHalfPlane

namespace CompactConvexPolygon

variable {n : ℕ} [NeZero n] (Γ : Subgroup PSL(2, ℝ)) (P : CompactConvexPolygon n)

/-- *A subgroup whose translates of a compact convex polygon are locally finite is discrete.* This
is the specialization of {name}`TauCeti.discreteTopology_of_locallyFinite_smul` used for locally
finite polygon tessellations. -/
theorem discreteTopology_of_locallyFinite_smul_carrier
    (hlocal : LocallyFinite fun γ : Γ ↦ (γ : PSL(2, ℝ)) • P.carrier) :
    DiscreteTopology Γ :=
  TauCeti.discreteTopology_of_locallyFinite_smul (fun _ ↦ by fun_prop)
    ⟨P.vertex 0, P.vertex_mem_carrier 0⟩ hlocal

variable [ProperlyDiscontinuousSMul Γ ℍ]

-- The action of `γ : Γ` on `ℍ` and on its subsets is that of `(γ : PSL(2, ℝ))`
-- (`Subgroup.smul_def`), definitionally; the statements use the ambient action.

/-- *The translates of a compact convex polygon under a properly discontinuous
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` are locally finite*, in the sense of Katok,
Definition 8.2, p. 27: every point has a neighbourhood meeting only finitely many of them. -/
theorem locallyFinite_smul_carrier : LocallyFinite fun γ : Γ ↦ (γ : PSL(2, ℝ)) • P.carrier :=
  locallyFinite_smul_of_isCompact P.isCompact_carrier

/-- The translates of the sides of a compact convex polygon under a properly discontinuous
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`, indexed by $`(\gamma, i) \in` {lean}`Γ × Fin n`,
are locally finite. -/
theorem locallyFinite_smul_side :
    LocallyFinite fun p : Γ × Fin n ↦ (p.1 : PSL(2, ℝ)) • P.side p.2 :=
  (P.locallyFinite_smul_carrier Γ).comp_fst.subset fun p ↦ smul_set_mono (P.side_subset_carrier p.2)

/-- The translates of the vertices of a compact convex polygon under a properly discontinuous
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})`, as singletons indexed by $`(\gamma, i) \in`
{lean}`Γ × Fin n`, are locally finite. -/
theorem locallyFinite_singleton_smul_vertex :
    LocallyFinite fun p : Γ × Fin n ↦ ({(p.1 : PSL(2, ℝ)) • P.vertex p.2} : Set ℍ) :=
  (P.locallyFinite_smul_carrier Γ).comp_fst.subset fun p ↦
    singleton_subset_iff.2 (smul_mem_smul_set (P.vertex_mem_carrier p.2))

/-- The union of the translates of a compact convex polygon under a properly discontinuous
$`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` is closed. -/
theorem isClosed_iUnion_smul_carrier : IsClosed (⋃ γ : Γ, (γ : PSL(2, ℝ)) • P.carrier) :=
  isClosed_iUnion_smul_of_isCompact P.isCompact_carrier P.isClosed_carrier

end CompactConvexPolygon

end TauCeti.UpperHalfPlane
