/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Lie.Adjoint.Splitting
public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant splitting of the Lie algebra at a point with compact stabilizer

Let a Lie group $`G` act on $`(M, \sigma)` with a coadjoint-equivariant moment map
$`\mu : M \to \mathfrak{g}^*`, and fix $`p \in M` with moment value $`\nu = \mu(p)`. Write
$`H = G_p` for the stabilizer of $`p`, $`K = G_{\nu}` for the coadjoint stabilizer of $`\nu`,
$`\mathfrak{h} = \mathfrak{g}_p` for the isotropy algebra and $`\mathfrak{k} = \mathfrak{g}_{\nu}`
for the infinitesimal coadjoint stabilizer. Equivariance gives $`H \le K`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_le_stabilizer_coadjointRepresentation`)
and, as its cocycle vanishes at $`p`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_eq_zero`),
$`\mathfrak{h} \le \mathfrak{k}`
({name}`TauCeti.SmoothTwoForm.isotropy_le_lieAnnihilator_of_momentCocycle_eq_zero`). Both
$`\mathfrak{h}` and $`\mathfrak{k}` are subrepresentations of the adjoint representation of $`H`
({name}`TauCeti.isotropySubrepresentation`, {name}`TauCeti.Lie.lieAnnihilatorSubrepresentation`), so
$`\mathfrak{h} \le \mathfrak{k}` also holds as subrepresentations, as their carriers are the
isotropy algebra and the infinitesimal coadjoint stabilizer
({name}`TauCeti.mem_isotropySubrepresentation_iff`,
{name}`TauCeti.Lie.mem_lieAnnihilatorSubrepresentation_iff`).

When $`H` is compact, as it is for a proper action, $`\mathfrak{g}` therefore splits as

$`\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m} \oplus \mathfrak{q}`,
$`\mathfrak{h} \oplus \mathfrak{m} = \mathfrak{k}`,

with $`\operatorname{Ad}(H)`-invariant $`\mathfrak{m}` and $`\mathfrak{q}`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_isotropySubrepresentation_sup_eq_lieAnnihilatorSubrepresentation_and_isCompl_of_isCompact)}`exists_isotropySubrepresentation_sup_eq_lieAnnihilatorSubrepresentation_and_isCompl_of_isCompact`
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). No
$`\operatorname{Ad}(G)`-invariant inner product is used, and $`G` need be neither compact nor
connected. The point-level splitting
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LinearNormalForm")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_subrepresentation_complements`
gives such complements under other hypotheses: a nondegenerate two-form preserved by $`H` and a
vanishing moment cocycle at $`p`, from which the symplectic linear algebra at $`p` gives
$`\mathfrak{g}_p \le \mathfrak{g}_{\mu(p)}`. Here coadjoint equivariance of $`\mu` alone gives that
inclusion, and $`\sigma` need not be nondegenerate. This is the splitting of the
Marle–Guillemin–Sternberg local model $`G \times_H (\mathfrak{m}^* \times V)` of the action near the
orbit of $`p`: $`\mathfrak{m}^*` is included into $`\mathfrak{g}^*` by extending forms by zero on
$`\mathfrak{h} \oplus \mathfrak{q}`, which is equivariant for the coadjoint action
({name}`Subrepresentation.isIntertwiningMap_projectionOnto` applied to $`h`, followed by
{name}`LinearMap.dualMap`, rewritten by {name}`TauCeti.Lie.coadjointRepresentation_def` and
{name}`Representation.dual_comp`), and the $`\mathfrak{q}`-summand carries the
Kirillov–Kostant–Souriau form of the coadjoint orbit of $`\nu`.

## Main results

The following is in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`:

* For a compact stabilizer $`G_p`, $`\operatorname{Ad}(G_p)`-invariant complements
  $`\mathfrak{g} = \mathfrak{g}_p \oplus \mathfrak{m} \oplus \mathfrak{q}` with
  $`\mathfrak{g}_p \oplus \mathfrak{m} = \mathfrak{g}_{\mu(p)}`:
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_isotropySubrepresentation_sup_eq_lieAnnihilatorSubrepresentation_and_isCompl_of_isCompact)}`exists_isotropySubrepresentation_sup_eq_lieAnnihilatorSubrepresentation_and_isCompl_of_isCompact`

## References

* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin and S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics*, Math. Phys. Stud. 6, Reidel (1984), 161–175.
* J.-P. Ortega and T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in
  Mathematics 222, Birkhäuser (2004), Section 7.2.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- A smooth Lie group has the finite regularity {lean}`minSmoothness ℝ 3` at which equivariant
moment maps are stated. -/
local instance lieGroupMinSmoothness : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (I := I) (G := G) (n := ∞) (by simp)


namespace IsEquivariantMomentMap

/-- *The invariant splitting of the Lie algebra at a point with compact stabilizer.* For a
coadjoint-equivariant moment map {lean}`μ` and a point {lean}`p` whose stabilizer $`H = G_p` is
compact, there are subrepresentations $`\mathfrak{m}` and $`\mathfrak{q}` of the adjoint
representation of {lean}`H` such that $`\mathfrak{m}` complements the isotropy algebra
$`\mathfrak{g}_p` in the coadjoint stabilizer $`\mathfrak{g}_{\mu(p)}` and $`\mathfrak{q}`
complements $`\mathfrak{g}_{\mu(p)}` in $`\mathfrak{g}`. Thus
$`\mathfrak{g} = \mathfrak{g}_p \oplus \mathfrak{m} \oplus \mathfrak{q}`, with each summand
complementary to the sum of the other two. -/
theorem
    exists_isotropySubrepresentation_sup_eq_lieAnnihilatorSubrepresentation_and_isCompl_of_isCompact
    (h : σ.IsEquivariantMomentMap μ) (p : M) (hp : IsCompact (MulAction.stabilizer G p : Set G)) :
    ∃ 𝔪 𝔮 : Subrepresentation
        ((Lie.adjointRepresentation ℝ I G).comp (MulAction.stabilizer G p).subtype),
      isotropySubrepresentation I I' p le_rfl ⊔ 𝔪 =
          Lie.lieAnnihilatorSubrepresentation (μ p)
            (h.stabilizer_le_stabilizer_coadjointRepresentation p) ∧
        IsCompl (Lie.lieAnnihilatorSubrepresentation (μ p)
          (h.stabilizer_le_stabilizer_coadjointRepresentation p)) 𝔮 ∧
        IsCompl (isotropySubrepresentation I I' p le_rfl) (𝔪 ⊔ 𝔮) ∧
        IsCompl 𝔪 (isotropySubrepresentation I I' p le_rfl ⊔ 𝔮) :=
  Lie.exists_sup_eq_and_isCompl_of_isCompact hp fun _ hξ ↦
    Lie.mem_lieAnnihilatorSubrepresentation_iff.mpr
      (isotropy_le_lieAnnihilator_of_momentCocycle_eq_zero (h.momentCocycle_eq_zero p)
        (mem_isotropySubrepresentation_iff.mp hξ))

end IsEquivariantMomentMap

end TauCeti.SmoothTwoForm
