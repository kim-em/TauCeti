/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear algebra of symplectic cross-sections: orbit directions with nondegenerate Kirillov form

Let $`Z \mapsto Z_M` be an infinitesimal action of a Lie algebra $`\mathfrak{g}` on a manifold $`M`
with a nondegenerate two-form $`\sigma`, let $`\mu : M \to \mathfrak{g}^*` be a moment map for it,
and let $`x \in M` be a point where the cocycle of $`\mu` vanishes, as it does for a
coadjoint-equivariant moment map. There $`\sigma(Z_M x, Z'_M x) = \mu(x)[Z, Z']`, the
Kirillov–Kostant–Souriau form of $`\mu(x)`. This file proves, for any subspace $`S` of
$`\mathfrak{g}` on which that form is nondegenerate, the linear algebra which makes the level of
$`y \mapsto \mu(y)|_S` through $`x` a symplectic submanifold.

* *The orbit directions of $`S`.* The map $`Z \mapsto Z_M x` is injective on $`S`
  ({forward}`TauCeti.SmoothTwoForm.injective_domRestrict_eval_of_momentCocycle_eq_zero`), and its
  image $`W = S \cdot x` is a symplectic subspace of $`T_x M` of dimension $`\dim S`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_map_eval`,
  {forward}`TauCeti.SmoothTwoForm.finrank_map_eval_of_momentCocycle_eq_zero`).
* *The symplectic complement.* The $`\sigma_x`-orthogonal $`K = W^{\sigma}` is therefore a
  symplectic complement of $`W` ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isCompl_map_eval`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_orthogonal_map_eval`), of dimension
  $`\dim M - \dim S`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.finrank_orthogonal_map_eval_add_finrank`). By the
  moment map identity, $`K` is the space of tangent vectors $`v` whose image $`d\mu_x(v)` vanishes
  on $`S` ({name}`TauCeti.SmoothTwoForm.IsMomentMap.mem_orthogonal_map_eval_iff`), and $`\sigma`
  restricts to a symplectic form on it.
* *Transversality.* The map $`v \mapsto d\mu_x(v)|_S` from $`T_x M` to $`S^*` is surjective
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.surjective_dualRestrict_comp_differential`): this is
  the hypothesis of the regular value theorem for $`y \mapsto \mu(y)|_S` at $`x`, whose level
  through $`x` has tangent space $`K`.
* *Orthogonal directions.* The orbit directions of a subspace $`S'` with $`\mu(x)[S', S] = 0` lie
  in $`K` ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.map_eval_le_orthogonal_map_eval`).

The cocycle condition and nondegeneracy of $`\sigma` are the only hypotheses on the action; neither
closedness of $`\sigma`, nor a group action, nor compactness enters.

## The principal cross-section

Let $`B` be an invariant form on $`\mathfrak{g}` and $`\mathfrak{g} = t + \Sigma F_i` a root-plane
decomposition
({name (scope := "TauCeti.Algebra.Lie.Coadjoint.Height")}`TauCeti.IsRootPlaneDecomposition`) over an
abelian $`t`, with roots $`\alpha_i`, rotations $`J_i` and $`B` positive definite on each plane, as
for a maximal torus of a compact Lie group, and write $`\mathfrak{m} = \sup_i F_i`. The *principal
symplectic cross-section* of a Hamiltonian action of a compact connected group is the part of $`M`
that $`\mu` sends to the covectors $`B q` with $`q` in the interior of a Weyl chamber; the
nonabelian convexity theorem of Kirwan is proved by restricting the action to such cross-sections
(Guillemin–Sternberg; Lerman–Meinrenken–Tolman–Woodward). The covectors $`B q`, $`q \in t`, vanish
on $`\mathfrak{m}`, so at a point with $`\mu(x) = B p` the space $`K` for $`S = \mathfrak{m}` is the
candidate tangent space of the cross-section. The results above apply to it when $`p` is regular,
$`\alpha_i(p) \ne 0` for every $`i`: the Kirillov form of $`B p` is then nondegenerate on
$`\mathfrak{m}`
({name (scope := "TauCeti.Algebra.Lie.Coadjoint.Height")}`TauCeti.IsRootPlaneDecomposition.eq_zero_of_forall_apply_lie_eq_zero`).
The torus directions $`t \cdot x` lie in $`K` even without regularity, because $`B p` pairs $`t`
with $`\mathfrak{m}` to zero
({name (scope := "TauCeti.Algebra.Lie.Coadjoint.Height")}`TauCeti.IsRootPlaneDecomposition.apply_lie_eq_zero_of_mem_iSup`).
Positivity of $`B` on the root planes replaces the compactness of the group.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_map_eval`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_orthogonal_map_eval`: the orbit
  directions of $`S` and their symplectic complement are symplectic.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.finrank_orthogonal_map_eval_add_finrank`: the
  complement has dimension $`\dim M - \dim S`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.surjective_dualRestrict_comp_differential`:
  transversality.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.map_eval_le_orthogonal_map_eval`: orbit directions
  orthogonal for the Kirillov form lie in $`K`.

## References

* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping, II_, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, _Nonabelian convexity by symplectic cuts_,
  Topology 37 (1998), 245–259 (arXiv:dg-ga/9603015).
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Dual ℝ 𝔤} {x : M}
  {S : Submodule ℝ 𝔤}

/-! ### The form on the orbit directions -/

section Cocycle

variable (hc : σ.momentCocycle a μ x = 0) (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0)

include hc hS

/-- *Nondegeneracy on the orbit directions.* Where the cocycle of {lean}`μ` vanishes and the
Kirillov form of $`\mu(x)` is nondegenerate on {lean}`S`, an element $`Z \in S` whose generated
vector pairs to zero with the generated vectors of all of {lean}`S` is zero. -/
theorem eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero {Z : 𝔤} (hZ : Z ∈ S)
    (h : ∀ Z' ∈ S, SmoothBundleForm.eval₂ σ x (a Z x) (a Z' x) = 0) : Z = 0 :=
  hS Z hZ fun Z' hZ' ↦ by rw [← momentCocycle_eq_zero_iff.1 hc, h Z' hZ']

/-- *The orbit map is injective.* Where the cocycle of {lean}`μ` vanishes and the Kirillov form of
$`\mu(x)` is nondegenerate on {lean}`S`, no nonzero element of {lean}`S` generates a vector
vanishing at {lean}`x`. -/
theorem injective_domRestrict_eval_of_momentCocycle_eq_zero :
    Function.Injective ((a.eval x).domRestrict S) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro Z hZ
  rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, InfinitesimalAction.eval_apply] at hZ
  refine (Submodule.mk_eq_zero _ _).2 <|
    eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero hc hS Z.property fun Z' _ ↦ ?_
  rw [hZ, SmoothBundleForm.eval₂_zero_left]

/-- The orbit map identifies {lean}`S` with its orbit directions: $`\dim (S \cdot x) = \dim S` where
the cocycle of {lean}`μ` vanishes and the Kirillov form of $`\mu(x)` is nondegenerate on {lean}`S`.
-/
theorem finrank_map_eval_of_momentCocycle_eq_zero :
    finrank ℝ (S.map (a.eval x)) = finrank ℝ S := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (injective_domRestrict_eval_of_momentCocycle_eq_zero hc hS)

end Cocycle

/-! ### The symplectic complement $`K` of the orbit directions -/

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate) (hc : σ.momentCocycle a μ x = 0)

include hc in
/-- *Orthogonal orbit directions lie in $`K`.* Where the cocycle of {lean}`μ` vanishes and
$`\mu(x)[Z', Z] = 0` for $`Z' \in S'` and $`Z \in S`, the orbit directions $`S' \cdot x` lie in the
$`\sigma_x`-orthogonal $`K` of the orbit directions $`S \cdot x`. -/
theorem map_eval_le_orthogonal_map_eval {S' : Submodule ℝ 𝔤}
    (h : ∀ Z' ∈ S', ∀ Z ∈ S, μ x ⁅Z', Z⁆ = 0) :
    S'.map (a.eval x) ≤ (hσ.symplecticFormAt x).orthogonal (S.map (a.eval x)) := by
  rintro _ ⟨Z', hZ', rfl⟩
  rw [SymplecticForm.mem_orthogonal_iff']
  rintro _ ⟨Z, hZ, rfl⟩
  rw [symplecticFormAt_apply, InfinitesimalAction.eval_apply, InfinitesimalAction.eval_apply,
    momentCocycle_eq_zero_iff.1 hc, h Z' hZ' Z hZ]

section Nondegenerate

variable (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0)

include hc hS

/-- *The orbit directions form a symplectic subspace.* Where the cocycle of {lean}`μ` vanishes and
the Kirillov form of $`\mu(x)` is nondegenerate on {lean}`S`, the orbit directions $`S \cdot x` form
a symplectic subspace of $`(T_x M, \sigma_x)`. -/
theorem isSymplectic_map_eval : (hσ.symplecticFormAt x).IsSymplectic (S.map (a.eval x)) := by
  rw [SymplecticForm.isSymplectic_iff_disjoint, Submodule.disjoint_def]
  rintro _ ⟨Z, hZ, rfl⟩ horth
  have hZ0 : Z = 0 := by
    refine eq_zero_of_forall_eval₂_eq_zero_of_momentCocycle_eq_zero hc hS hZ fun Z' hZ' ↦ ?_
    have h0 := (SymplecticForm.mem_orthogonal_iff.1 horth) (a.eval x Z')
      (Submodule.mem_map_of_mem hZ')
    rw [symplecticFormAt_apply, InfinitesimalAction.eval_apply,
      InfinitesimalAction.eval_apply] at h0
    rw [← neg_eq_zero, ← SmoothBundleForm.eval₂_swap, h0]
  rw [hZ0, map_zero]

/-- *The $`\sigma_x`-orthogonal of the orbit directions is symplectic.* Where the cocycle of
{lean}`μ` vanishes and the Kirillov form of $`\mu(x)` is nondegenerate on {lean}`S`, the
$`\sigma_x`-orthogonal $`K` of the orbit directions $`S \cdot x` is a symplectic subspace of
$`(T_x M, \sigma_x)`. -/
theorem isSymplectic_orthogonal_map_eval [FiniteDimensional ℝ E] :
    (hσ.symplecticFormAt x).IsSymplectic
      ((hσ.symplecticFormAt x).orthogonal (S.map (a.eval x))) :=
  (isSymplectic_map_eval hσ hc hS).orthogonal

/-- Where the cocycle of {lean}`μ` vanishes and the Kirillov form of $`\mu(x)` is nondegenerate on
{lean}`S`, the tangent space $`T_x M` is the direct sum of the orbit directions $`S \cdot x` and
their $`\sigma_x`-orthogonal $`K`. -/
theorem isCompl_map_eval [FiniteDimensional ℝ E] :
    IsCompl (S.map (a.eval x)) ((hσ.symplecticFormAt x).orthogonal (S.map (a.eval x))) :=
  (isSymplectic_map_eval hσ hc hS).isCompl

/-- *The dimension of $`K`.* Where the cocycle of {lean}`μ` vanishes and the Kirillov form of
$`\mu(x)` is nondegenerate on {lean}`S`, the $`\sigma_x`-orthogonal $`K` of the orbit directions
$`S \cdot x` has dimension $`\dim M - \dim S`. -/
theorem finrank_orthogonal_map_eval_add_finrank [FiniteDimensional ℝ E] :
    finrank ℝ ((hσ.symplecticFormAt x).orthogonal (S.map (a.eval x))) + finrank ℝ S =
      finrank ℝ E := by
  rw [← finrank_map_eval_of_momentCocycle_eq_zero hc hS, add_comm,
    ← finrank_tangentSpace (I := I) x]
  exact (hσ.symplecticFormAt x).finrank_add_finrank_orthogonal _

end Nondegenerate

end IsNondegenerate

/-! ### Transversality of the moment map -/

namespace IsMomentMap

variable (h : σ.IsMomentMap a μ)

/-- *Transversality of the moment map.* Where the cocycle of {lean}`μ` vanishes and the Kirillov
form of $`\mu(x)` is nondegenerate on {lean}`S`, on a finite-dimensional manifold every linear form
on {lean}`S` is the restriction to {lean}`S` of $`d\mu_x(v)` for some tangent vector $`v`:
$`y \mapsto \mu(y)|_S` is a submersion at {lean}`x`, that is, {lean}`μ` is transverse at {lean}`x`
to the affine subspace $`\mu(x) + S^{\circ}`. When $`\mu(x)` vanishes on {lean}`S`, as for
$`\mu(x) = B p` and $`S = \mathfrak{m}` in the principal case, this is transversality to the
annihilator $`S^{\circ}`. -/
theorem surjective_dualRestrict_comp_differential [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) (hc : σ.momentCocycle a μ x = 0)
    (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ x ⁅Z, Z'⁆ = 0) → Z = 0) :
    Function.Surjective (S.dualRestrict ∘ₗ h.differential x) := by
  set W := S.map (a.eval x)
  -- `S` embeds into the finite-dimensional tangent space.
  have hinj := injective_domRestrict_eval_of_momentCocycle_eq_zero hc hS
  have : FiniteDimensional ℝ S := Module.Finite.of_injective _ hinj
  -- Restricted to `W = S · x`, the map is injective, since `W` is symplectic, and its source and
  -- target have the same dimension.
  let Φ := (S.dualRestrict ∘ₗ h.differential x) ∘ₗ W.subtype
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hmem : (w : TangentSpace I x) ∈ (hσ.symplecticFormAt x).orthogonal W :=
      (h.mem_orthogonal_map_eval_iff hσ).2 fun Z hZ ↦ by
        have hwZ := congr($hw ⟨Z, hZ⟩)
        simp only [Φ, LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.dualRestrict_apply, LinearMap.zero_apply] at hwZ
        exact hwZ
    have h0 := Submodule.disjoint_def.1 (SymplecticForm.isSymplectic_iff_disjoint.1
      (hσ.isSymplectic_map_eval hc hS)) _ w.property hmem
    exact (Submodule.mk_eq_zero _ _).2 h0
  have hdim : finrank ℝ W = finrank ℝ (Dual ℝ S) := by
    rw [Subspace.dual_finrank_eq, finrank_map_eval_of_momentCocycle_eq_zero hc hS]
  intro ν
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΦ ν
  refine ⟨w, ?_⟩
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    ← LinearMap.comp_apply] at hw

end IsMomentMap

end SmoothTwoForm

end TauCeti
