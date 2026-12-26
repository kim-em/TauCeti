/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.GroupAction.Quotient.Basic
public import TauCeti.Topology.LocallyClosed
import TauCeti.Topology.Algebra.MulAction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally closed orbits are embedded

Let a topological group $`G` act continuously on a Hausdorff space $`X`, and let $`f : G / H \to X`
be an injective $`G`-equivariant map out of a coset space, for instance the orbit map
$`[g] \mapsto g \cdot x` of $`G / G_x` ({name}`MulAction.ofQuotientStabilizer`). Its range is the
orbit of $`f([1])` ({name}`TauCeti.range_eq_orbit`). This file shows that, for a σ-compact locally
compact group acting on a locally compact space, $`f` is a topological embedding exactly when that
orbit is locally closed.

* *Embedded orbits are locally closed.* If $`G` is locally compact, so is $`G / H`, and the image
  of an embedding of a locally compact space into a Hausdorff space is locally closed
  ({name}`Topology.IsEmbedding.isLocallyClosed_range`).
* *Locally closed orbits are embedded.* A locally closed subset of a locally compact Hausdorff space
  is locally compact, hence a Baire space, and $`G` acts on the orbit transitively. By the open
  mapping theorem for σ-compact groups ({name}`isOpenMap_smul_of_sigmaCompact`) the orbit map
  $`G \to G \cdot x` is open, so the continuous bijection $`G / H \to G \cdot x` it induces is a
  homeomorphism ({forward}`TauCeti.isEmbedding_of_isLocallyClosed_range`).

For the orbit map of a point this gives {forward}`TauCeti.isEmbedding_ofQuotientStabilizer_iff`. The
σ-compactness is needed: the real line with the discrete topology acting on $`\mathbb{R}` by
translation has the closed orbit $`\mathbb{R}`, but its orbit map is the identity of $`\mathbb{R}`
from the discrete topology, which is not an embedding. Orbits need not be locally closed: the
irrational line $`t \mapsto (t, \sqrt{2} t)` in the torus $`\mathbb{R}^2 / \mathbb{Z}^2` is an
injective orbit map of $`\mathbb{R}` whose image is dense but not open, hence not locally closed, so
it is not an embedding.

## Main results

* {forward}`TauCeti.isEmbedding_of_isLocallyClosed_range`: an equivariant injection $`G / H \to X`
  with locally closed range is an embedding, for $`G` σ-compact and $`X` locally compact Hausdorff.
* {forward}`TauCeti.isEmbedding_iff_isLocallyClosed_range`: for $`G` also locally compact, it is an
  embedding exactly when its range is locally closed.
* {forward}`TauCeti.isEmbedding_ofQuotientStabilizer_iff`: the orbit map $`G / G_x \to X` is an
  embedding exactly when the orbit of $`x` is locally closed.

## References

* J. Glimm, _Locally compact transformation groups_, Transactions of the American Mathematical
  Society 101 (1961), 124–138, Theorem 1.
* Sigurdur Helgason, _Differential Geometry, Lie Groups, and Symmetric Spaces_, Academic Press,
  1978, Chapter II, §3 (the open mapping theorem for homogeneous spaces).
-/

public section

open Set Function Topology MulAction

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} {f : G ⧸ H → X}
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

/-- *Locally closed orbits are embedded.* Let a σ-compact topological group {lean}`G` act
continuously on a locally compact Hausdorff space {lean}`X`. An injective {lean}`G`-equivariant map
$`f : G / H \to X` whose range, the orbit of $`f([1])`, is locally closed is a topological
embedding. The orbit is then locally compact, hence a Baire space, so by the open mapping theorem
({name}`isOpenMap_smul_of_sigmaCompact`) the orbit map onto it is open, and {lean}`f` is a
homeomorphism onto its range. -/
theorem isEmbedding_of_isLocallyClosed_range [SigmaCompactSpace G] [LocallyCompactSpace X]
    [T2Space X] (hf : Injective f) (hsmul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q)
    (h : IsLocallyClosed (range f)) : IsEmbedding f := by
  set x := f (1 : G)
  -- `f` sends the coset of `g` to `g • x`, so it is continuous; its range is the orbit of `x`.
  have hcont : Continuous f := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 <| by
    rw [show f ∘ QuotientGroup.mk = fun g : G ↦ g • x from funext (apply_mk_eq_smul hsmul)]
    exact continuous_id.smul continuous_const
  have hrange : range f = orbit G x := range_eq_orbit hsmul
  rw [hrange] at h
  have : LocallyCompactSpace (orbit G x) := h.locallyCompactSpace
  -- The corestriction `φ` of `f` to the orbit: its composite with `G → G ⧸ H` is the orbit map of
  -- the transitive action on the orbit, which is open.
  have hmem (q : G ⧸ H) : f q ∈ orbit G x := hrange ▸ mem_range_self q
  let φ : G ⧸ H → orbit G x := fun q ↦ ⟨f q, hmem q⟩
  have hφ (g : G) : φ g = g • (⟨x, mem_orbit_self x⟩ : orbit G x) :=
    Subtype.ext (apply_mk_eq_smul hsmul g)
  have hopen : IsOpenMap φ := QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.2 <| by
    simpa only [comp_def, hφ] using
      isOpenMap_smul_of_sigmaCompact (G := G) (⟨x, mem_orbit_self x⟩ : orbit G x)
  have hφemb : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap (hcont.subtype_mk hmem)
    (fun q q' hqq' ↦ hf (congrArg Subtype.val hqq')) hopen
  exact IsEmbedding.subtypeVal.comp hφemb.isEmbedding

/-- *An equivariant injection of a coset space is an embedding exactly when its range is locally
closed.* For a σ-compact locally compact group {lean}`G` acting continuously on a locally compact
Hausdorff space {lean}`X`, an injective {lean}`G`-equivariant map $`G / H \to X` is a topological
embedding if and only if its range, an orbit of {lean}`G`, is locally closed. -/
theorem isEmbedding_iff_isLocallyClosed_range [LocallyCompactSpace G] [SigmaCompactSpace G]
    [LocallyCompactSpace X] [T2Space X] (hf : Injective f)
    (hsmul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q) :
    IsEmbedding f ↔ IsLocallyClosed (range f) :=
  ⟨IsEmbedding.isLocallyClosed_range, isEmbedding_of_isLocallyClosed_range hf hsmul⟩

/-- *An orbit is embedded exactly when it is locally closed.* For a σ-compact locally compact group
{lean}`G` acting continuously on a locally compact Hausdorff space {lean}`X`, the orbit map
$`[g] \mapsto g \cdot x` of $`G / G_x` is a topological embedding if and only if the orbit of
{lean}`x` is locally closed. -/
theorem isEmbedding_ofQuotientStabilizer_iff [LocallyCompactSpace G] [SigmaCompactSpace G]
    [LocallyCompactSpace X] [T2Space X] (x : X) :
    IsEmbedding (ofQuotientStabilizer G x) ↔ IsLocallyClosed (orbit G x) := by
  rw [isEmbedding_iff_isLocallyClosed_range (injective_ofQuotientStabilizer G x)
    (ofQuotientStabilizer_smul G x), range_eq_orbit (ofQuotientStabilizer_smul G x),
    ofQuotientStabilizer_mk, one_smul]

end TauCeti
