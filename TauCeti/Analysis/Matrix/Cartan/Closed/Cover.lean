/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Topology.Algebra.Group.CartanLift
public import TauCeti.Topology.Instances.Matrix.LocallyConvex
public import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Algebra.Group.Covering
import TauCeti.Topology.Algebra.Group.Subgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan decomposition of a covering group of a closed matrix group

Let $`H` be a closed subgroup of $`\operatorname{GL}(n, \mathbb{k})`, for $`\mathbb{k} = \mathbb{R}`
or $`\mathbb{C}`, stable under the conjugate transpose and with finitely many connected components,
and let $`\pi \colon G \to H` be a covering homomorphism of topological groups. The global Cartan
decomposition $`K_H \times \mathfrak{p}_H \to H`, a homeomorphism, $`(k, X) \mapsto k \cdot \exp X`
({name}`Subgroup.cartanHomeomorphOfIsClosed`), with $`K_H = H \cap U(n)` and $`\mathfrak{p}_H` the
Hermitian part of the Lie algebra of $`H`, lifts to $`G`:

* the exponential $`X \mapsto \exp X` of $`\mathfrak{p}_H` lifts through $`\pi` to a continuous
  $`X \mapsto \widetilde{\exp}\, X` with $`\widetilde{\exp}\, 0 = 1`
  ({forward}`Subgroup.coverExpOfIsClosed`), since $`\mathfrak{p}_H` is a real vector space;
* $`(k, X) \mapsto k \cdot \widetilde{\exp}\, X` is a homeomorphism from
  $`\pi^{-1}(K_H) \times \mathfrak{p}_H` onto $`G`
  ({forward}`Subgroup.coverCartanHomeomorphOfIsClosed`);
* the Cartan involution $`h \mapsto (h^{\mathsf{H}})^{-1}` of $`H` lifts to the continuous
  involutive automorphism
  $`k \cdot \widetilde{\exp}\, X \mapsto k \cdot (\widetilde{\exp}\, X)^{-1}` of $`G`
  ({forward}`Subgroup.coverCartanInvolutionOfIsClosed`), which fixes the whole preimage
  $`\pi^{-1}(K_H)` pointwise, kernel included, and has exactly that preimage as its fixed points. It
  is the only continuous map $`G \to G` lifting $`h \mapsto (h^{\mathsf{H}})^{-1}` that fixes
  $`\pi^{-1}(K_H)` pointwise;
* when $`\pi` is continuous and surjective and $`\pi^{-1}(K_H)` is compact, for instance for a
  finite cover, $`\pi^{-1}(K_H)` is a maximal compact subgroup of $`G`
  ({forward}`Subgroup.maximal_isCompact_comap_unitarySubgroup_subgroupOf_of_isClosed`).

These are the global Cartan decomposition and Cartan involution of a finite central cover $`G` of a
closed transpose-stable matrix group $`H`, the matrix-cover models of real reductive groups; the
general mechanism is {name}`TauCeti.cartanLiftHomeomorph` and {name}`TauCeti.cartanLiftInvolution`,
and
{name (scope := "TauCeti.Analysis.Matrix.Cartan.Cover")}`Matrix.GeneralLinearGroup.coverCartanHomeomorph`
is the case $`H = \operatorname{GL}(n, \mathbb{k})`.

The Cartan decomposition of $`H` with its compact factor $`K_H` the subgroup
$`\operatorname{unitarySubgroup}(\operatorname{GL}(n, \mathbb{k}))` restricted to $`H` by
{name}`Subgroup.subgroupOf` of $`H` is {name}`Subgroup.subgroupOfCartanHomeomorphOfIsClosed`, and
the Cartan involution $`h \mapsto (h^{\mathsf{H}})^{-1}` of $`H` is
{name}`Subgroup.restrictStarInv`.

## Main definitions

* {forward}`Subgroup.coverExpOfIsClosed`: the lift of $`X \mapsto \exp X` along a covering
  homomorphism, an instance of {name}`IsCoveringMap.cartanLift`.
* {forward}`Subgroup.coverCartanHomeomorphOfIsClosed`: the lifted Cartan decomposition.
* {forward}`Subgroup.coverCartanInvolutionOfIsClosed`: the lifted Cartan involution.

## Main results

* {forward}`Subgroup.coverCartanInvolutionOfIsClosed_of_mem_comap` and
  {forward}`Subgroup.coverCartanInvolutionOfIsClosed_eq_self_iff`: the lifted involution fixes
  exactly $`\pi^{-1}(K_H)`, and {forward}`Subgroup.eq_coverCartanInvolutionOfIsClosed` is its
  uniqueness.
* {forward}`Subgroup.maximal_isCompact_comap_unitarySubgroup_subgroupOf_of_isClosed`:
  $`\pi^{-1}(K_H)` is a maximal compact subgroup when it is compact and $`\pi` is continuous and
  surjective.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (Theorem 6.31, the Cartan decomposition on the
  group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Subgroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {H : Subgroup (GL n 𝕜)}
  (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
  (hfin : Finite (ConnectedComponents H))

/-! ### Lifting along a covering homomorphism -/

section Cover

variable {G : Type*} [Group G] [TopologicalSpace G] {π : G →* H}

/-- The lift $`\widetilde{\exp}` of the exponential $`X \mapsto \exp X` of $`\mathfrak{p}_H` along a
covering homomorphism {lean}`π : G →* H`, normalized by $`\widetilde{\exp}\, 0 = 1`. -/
def coverExpOfIsClosed (hcov : IsCoveringMap π) : H.hermitianLieSubmodule → G :=
  hcov.cartanLift (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin) (x₀ := 0) <|
    Subtype.ext <| Units.ext <| by simp

variable (hcov : IsCoveringMap π)

/-- The lifted exponential is continuous. -/
theorem continuous_coverExpOfIsClosed : Continuous (coverExpOfIsClosed hH hstar hfin hcov) :=
  hcov.continuous_cartanLift _

/-- The lifted exponential sends $`0` to $`1`. -/
@[simp]
theorem coverExpOfIsClosed_zero : coverExpOfIsClosed hH hstar hfin hcov 0 = 1 :=
  hcov.cartanLift_eq_one _

/-- The lifted exponential lies over $`\exp X`. -/
@[simp]
theorem map_coverExpOfIsClosed (X : H.hermitianLieSubmodule) :
    π (coverExpOfIsClosed hH hstar hfin hcov X) =
      H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X) :=
  hcov.map_cartanLift _ X

/-- The lifted exponential lies over $`\exp X`, as matrices. -/
theorem val_map_coverExpOfIsClosed (X : H.hermitianLieSubmodule) :
    ((π (coverExpOfIsClosed hH hstar hfin hcov X) : GL n 𝕜) : Matrix n n 𝕜) =
      NormedSpace.exp (X : Matrix n n 𝕜) := by
  simp

/-- *Uniqueness of the lifted exponential.* A continuous lift {lean}`ε` of $`X \mapsto \exp X` along
{lean}`π` with {lean}`ε 0 = 1` is {name}`coverExpOfIsClosed`. -/
theorem eq_coverExpOfIsClosed {ε : H.hermitianLieSubmodule → G} (hεc : Continuous ε)
    (hε₀ : ε 0 = 1)
    (hε : ∀ X, ((π (ε X) : GL n 𝕜) : Matrix n n 𝕜) = NormedSpace.exp (X : Matrix n n 𝕜)) :
    ε = coverExpOfIsClosed hH hstar hfin hcov :=
  hcov.eq_cartanLift _ hεc hε₀ fun X ↦ Subtype.ext <| Units.ext <| by simp [hε]

variable [IsTopologicalGroup G]

/-- *The Cartan decomposition of a covering group of a closed matrix group.* For a covering
homomorphism {lean}`π : G →* H`, the map $`(k, X) \mapsto k \cdot \widetilde{\exp}\, X` is a
homeomorphism from the product of $`\pi^{-1}(K_H)` and $`\mathfrak{p}_H` onto {lean}`G`. -/
def coverCartanHomeomorphOfIsClosed :
    ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π × H.hermitianLieSubmodule ≃ₜ G :=
  TauCeti.cartanLiftHomeomorph π (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin)
    (coverExpOfIsClosed hH hstar hfin hcov)
    (subgroupOfCartanHomeomorphOfIsClosed_apply_eq_mul hH hstar hfin)
    (map_coverExpOfIsClosed hH hstar hfin hcov) hcov.continuous
    (continuous_coverExpOfIsClosed hH hstar hfin hcov)

/-- The lifted Cartan decomposition sends $`(k, X)` to $`k \cdot \widetilde{\exp}\, X`. -/
@[simp]
theorem coverCartanHomeomorphOfIsClosed_apply
    (p : ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π × H.hermitianLieSubmodule) :
    coverCartanHomeomorphOfIsClosed hH hstar hfin hcov p =
      p.1 * coverExpOfIsClosed hH hstar hfin hcov p.2 :=
  TauCeti.cartanLiftHomeomorph_apply _ _ _ _ p

/-- The $`\mathfrak{p}_H`-coordinate of {lean}`g` in the lifted Cartan decomposition is that of
{lean}`π g`. -/
@[simp]
theorem coverCartanHomeomorphOfIsClosed_symm_apply_snd (g : G) :
    ((coverCartanHomeomorphOfIsClosed hH hstar hfin hcov).symm g).2 =
      ((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin).symm (π g)).2 :=
  TauCeti.cartanLiftHomeomorph_symm_apply_snd _ _ _ _ g

/-- The $`\pi^{-1}(K_H)`-coordinate of {lean}`g` in the lifted Cartan decomposition is
$`g \cdot (\widetilde{\exp}\, X)^{-1}`, for $`X` the $`\mathfrak{p}_H`-coordinate of {lean}`π g`. -/
@[simp]
theorem coe_coverCartanHomeomorphOfIsClosed_symm_apply_fst (g : G) :
    (((coverCartanHomeomorphOfIsClosed hH hstar hfin hcov).symm g).1 : G) =
      g * (coverExpOfIsClosed hH hstar hfin hcov
        ((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin).symm (π g)).2)⁻¹ :=
  TauCeti.coe_cartanLiftHomeomorph_symm_apply_fst _ _ _ _ g

/-- *The Cartan involution of a covering group of a closed matrix group*: the continuous involutive
automorphism $`k \cdot \widetilde{\exp}\, X \mapsto k \cdot (\widetilde{\exp}\, X)^{-1}`, lifting
$`h \mapsto (h^{\mathsf{H}})^{-1}` and fixing $`\pi^{-1}(K_H)` pointwise. -/
def coverCartanInvolutionOfIsClosed : G ≃* G :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution π (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin)
    (coverExpOfIsClosed hH hstar hfin hcov)
    (subgroupOfCartanHomeomorphOfIsClosed_apply_eq_mul hH hstar hfin)
    (map_coverExpOfIsClosed hH hstar hfin hcov) hcov.continuous
    (continuous_coverExpOfIsClosed hH hstar hfin hcov) (coverExpOfIsClosed_zero hH hstar hfin hcov)
    (H.restrictStarInv hstar).toMonoidHom
    (restrictStarInv_mul_subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin)

/-- The lifted Cartan involution sends $`k \cdot \widetilde{\exp}\, X` to
$`k \cdot (\widetilde{\exp}\, X)^{-1}`, for {lean}`k` over $`K_H`.
-/
@[simp]
theorem coverCartanInvolutionOfIsClosed_mul_coverExpOfIsClosed
    (k : ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π) (X : H.hermitianLieSubmodule) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov
        (k * coverExpOfIsClosed hH hstar hfin hcov X) =
      k * (coverExpOfIsClosed hH hstar hfin hcov X)⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_mul_cartanLift _ _ _ _ _ _ _ k X

/-- The lifted Cartan involution sends $`\widetilde{\exp}\, X` to $`(\widetilde{\exp}\, X)^{-1}`. -/
@[simp]
theorem coverCartanInvolutionOfIsClosed_coverExpOfIsClosed (X : H.hermitianLieSubmodule) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov (coverExpOfIsClosed hH hstar hfin hcov X) =
      (coverExpOfIsClosed hH hstar hfin hcov X)⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_cartanLift _ _ _ _ _ _ _ X

/-- The lifted Cartan involution is its own inverse. -/
@[simp]
theorem coverCartanInvolutionOfIsClosed_symm :
    (coverCartanInvolutionOfIsClosed hH hstar hfin hcov).symm =
      coverCartanInvolutionOfIsClosed hH hstar hfin hcov :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_symm _ _ _ _ _ _ _

/-- The lifted Cartan involution lifts $`h \mapsto (h^{\mathsf{H}})^{-1}`. -/
@[simp]
theorem map_coverCartanInvolutionOfIsClosed (g : G) :
    π (coverCartanInvolutionOfIsClosed hH hstar hfin hcov g) =
      H.restrictStarInv hstar (π g) :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.map_cartanLiftInvolution _ _ _ _ _ _ _ g

/-- The lifted Cartan involution fixes $`\pi^{-1}(K_H)` pointwise, including the kernel of
{lean}`π`. -/
theorem coverCartanInvolutionOfIsClosed_of_mem_comap {k : G}
    (hk : k ∈ ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov k = k :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_of_mem_comap _ _ _ _ _ _ _ hk

/-- The lifted Cartan involution is continuous. -/
theorem continuous_coverCartanInvolutionOfIsClosed :
    Continuous (coverCartanInvolutionOfIsClosed hH hstar hfin hcov) :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.continuous_cartanLiftInvolution _ _ _ _ _ _ _

/-- The lifted Cartan involution is involutive. -/
@[simp]
theorem coverCartanInvolutionOfIsClosed_coverCartanInvolutionOfIsClosed (g : G) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov
        (coverCartanInvolutionOfIsClosed hH hstar hfin hcov g) = g :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_cartanLiftInvolution _ _ _ _ _ _ _ g

/-- The fixed points of the lifted Cartan involution are exactly $`\pi^{-1}(K_H)`. -/
theorem coverCartanInvolutionOfIsClosed_eq_self_iff (g : G) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov g = g ↔
      g ∈ ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_eq_self_iff _ _ _ _ _ _ _
    (fun h hh ↦ (restrictStarInv_eq_self_iff hstar h).1 hh) g

/-- *Uniqueness of the lifted Cartan involution.* A continuous map $`G \to G` lifting
$`h \mapsto (h^{\mathsf{H}})^{-1}` that fixes $`\pi^{-1}(K_H)` pointwise is
{name}`coverCartanInvolutionOfIsClosed`. -/
theorem eq_coverCartanInvolutionOfIsClosed {θ : G → G} (hθc : Continuous θ)
    (hθπ : ∀ g, π (θ g) = H.restrictStarInv hstar (π g))
    (hθK : ∀ k ∈ ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π, θ k = k) :
    θ = coverCartanInvolutionOfIsClosed hH hstar hfin hcov :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.eq_cartanLiftInvolution _ _ _ _ _ _ _ hθc hθπ hθK

omit [IsTopologicalGroup G] in
include hH hstar hfin in
/-- *The preimage of $`K_H` is a maximal compact subgroup* of {lean}`G`, for any continuous
surjective homomorphism {lean}`π : G →* H` whose preimage of $`K_H` is compact, for instance a
finite cover. -/
theorem maximal_isCompact_comap_unitarySubgroup_subgroupOf_of_isClosed
    (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hK : IsCompact ((((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π : Subgroup G) : Set G)) :
    Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G))
      (((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π) :=
  maximal_isCompact_comap hπ hsurj
    (maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed hH hstar hfin) hK

end Cover

end Subgroup
