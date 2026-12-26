/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Open kernels from finitely many discrete coordinates

Let $`\rho` be a homomorphism out of a topological group $`W`, and let $`I` be an open set. Finitely
many functions of $`\rho w` into discrete spaces that are continuous on $`I`, and that separate
$`\rho w` from $`1` for $`w \in I`, make $`I \cap \ker \rho` open. So $`\ker \rho` is open and
$`\rho` is continuous when $`1 \in I`. The topology of the target of $`\rho` plays no role. Typical
use: $`W` is the Weil group, $`I` is inertia and the $`f_j` are invariant functions with values in a
discrete coefficient ring.

## Main results

* {forward}`MonoidHom.isOpen_inter_ker_of_discrete_coordinates`: if finitely many discrete
  coordinates $`f_j(\rho(w))` are continuous on an open set $`I`, and they detect $`\rho w = 1` for
  $`w \in I`, then $`I \cap \ker \rho` is open.
* {forward}`MonoidHom.continuous_of_discrete_coordinates`: if in addition $`1 \in I`, then $`\rho`
  is continuous for every topology on its target.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021), Proposition VIII.3.8.
* G. Böckle, M. Harris, C. Khare and J. Thorne, *$`\hat{G}`-local systems on smooth projective
  curves are potentially automorphic*, Acta Math. 223 (2019), 1–111, Proposition 4.7.
-/

public section

namespace MonoidHom

variable {W J : Type*} [TopologicalSpace W] [MulOneClass J]

/-- Let {lean}`ρ : W →* J` and let {lean}`I` be an open subset of {lean}`W`. Let $`f j : J \to X j`
be finitely many functions into discrete spaces such that each $`w \mapsto f_j(\rho(w))` is
continuous on {lean}`I`. If $`f_j(\rho(w)) = f_j(1)` for all $`j` forces $`\rho w = 1` for
$`w \in I`, then {lean}`I ∩ ker ρ` is open. The index type is finite and there is no topology on
{lean}`J`. -/
@[to_additive /-- Let {lean}`ρ : W →+ J` and let {lean}`I` be an open subset of {lean}`W`. Let
$`f j : J \to X j` be finitely many functions into discrete spaces such that each
$`w \mapsto f_j(\rho(w))` is continuous on {lean}`I`. If $`f_j(\rho(w)) = f_j(0)` for all $`j`
forces $`\rho w = 0` for $`w \in I`, then $`I \cap \ker \rho` is open. The index type is finite and
there is no topology on {lean}`J`.
-/]
theorem isOpen_inter_ker_of_discrete_coordinates [Group W] {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ j, TopologicalSpace (X j)] [∀ j, DiscreteTopology (X j)] (ρ : W →* J)
    {I : Set W}
    (hI : IsOpen I) (f : ∀ j, J → X j) (hcont : ∀ j, ContinuousOn (fun w ↦ f j (ρ w)) I)
    (hsep : ∀ w ∈ I, (∀ j, f j (ρ w) = f j 1) → ρ w = 1) :
    IsOpen (I ∩ (ρ.ker : Set W)) := by
  have hF : ContinuousOn (fun w j ↦ f j (ρ w)) I := continuousOn_pi.2 hcont
  convert hF.isOpen_inter_preimage hI (isOpen_discrete {fun j ↦ f j 1}) using 1
  refine Set.ext fun w ↦ and_congr_right fun hw ↦ ⟨fun hk ↦ ?_, fun h ↦ hsep w hw (congrFun h)⟩
  exact funext fun j ↦ congrArg (f j) (MonoidHom.mem_ker.1 hk)

/-- Let {lean}`ρ : W →* J` be a homomorphism from a group with separately continuous multiplication,
and let {lean}`I` be an open neighbourhood of $`1`. If finitely many discrete coordinates
$`f_j(\rho(w))` are continuous on {lean}`I` and detect $`\rho w = 1` for $`w \in I`, then {lean}`ρ`
is continuous on all of {lean}`W`, for every topology on {lean}`J`. -/
@[to_additive /-- Let {lean}`ρ : W →+ J` be a homomorphism from an additive group with separately
continuous addition, and let {lean}`I` be an open neighbourhood of $`0`. If finitely many discrete
coordinates $`f_j(\rho(w))` are continuous on {lean}`I` and detect $`\rho w = 0` for $`w \in I`,
then {lean}`ρ` is continuous on all of {lean}`W`, for every topology on {lean}`J`. -/]
theorem continuous_of_discrete_coordinates [Group W] [SeparatelyContinuousMul W]
    [TopologicalSpace J] {ι : Type*} [Finite ι] {X : ι → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, DiscreteTopology (X j)] (ρ : W →* J) {I : Set W} (hI : IsOpen I) (h1 : 1 ∈ I)
    (f : ∀ j, J → X j) (hcont : ∀ j, ContinuousOn (fun w ↦ f j (ρ w)) I)
    (hsep : ∀ w ∈ I, (∀ j, f j (ρ w) = f j 1) → ρ w = 1) : Continuous ρ :=
  continuous_of_isOpen_ker ρ <| ρ.ker.isOpen_of_mem_nhds <|
    Filter.mem_of_superset ((ρ.isOpen_inter_ker_of_discrete_coordinates hI f hcont hsep).mem_nhds
      ⟨h1, one_mem ρ.ker⟩) Set.inter_subset_right

end MonoidHom
