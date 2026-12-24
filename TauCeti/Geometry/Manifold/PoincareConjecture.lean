/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.PoincareConjecture
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.Topology.Homotopy.TotallyDisconnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological properties forced by homotopy equivalence to a sphere

In {module}`Mathlib.Geometry.Manifold.PoincareConjecture`, the smooth $`n`-dimensional Poincaré
statement {name}`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere` for $`M` and $`n` asks
whether every Hausdorff smooth $`n`-manifold $`M` without boundary equipped with a homotopy
equivalence $`M \simeq_{h} \mathbb{S}^n` is diffeomorphic to $`\mathbb{S}^n`; neither compactness,
second countability, nor simple connectedness of $`M` is assumed a priori.

Combined with the sphere homotopy-equivalence connectivity results in
{module}`TauCeti.AlgebraicTopology.Sphere.SimplyConnected`, this file proves that a homotopy
equivalence $`e \colon M \simeq_{h} S` from a Hausdorff topological $`n`-manifold $`M` without
boundary to the unit sphere $`S` of an $`(n + 1)`-dimensional real normed space automatically forces
the closed-manifold hypotheses:

* *Dimension zero:* both $`M` and $`S^0` are discrete, so $`e` upgrades to a homeomorphism onto the
  two-point sphere ({forward}`ContinuousMap.HomotopyEquiv.toHomeomorphOfSphereZero`), which supplies
  the $`n = 0` case of compactness.
* *Compactness and second countability (all $`n : \mathbb{N}`):* for $`n = d + 1`, $`M` is path
  connected and $`H_{d+1}(M; \mathbb{Z}) \cong H_{d+1}(S^{d+1}; \mathbb{Z}) \cong \mathbb{Z}` is
  nontrivial, whereas Hatcher's Proposition 3.29
  ({name}`TauCeti.compactSpace_of_nontrivial_singularHomology`) forces any preconnected Hausdorff
  $`(d + 1)`-manifold with nontrivial top singular homology to be compact; hence $`M` is compact
  ({forward}`ContinuousMap.HomotopyEquiv.compactSpace_of_sphere`) and second countable
  ({forward}`ContinuousMap.HomotopyEquiv.secondCountableTopology_of_sphere`).

Consequently, for $`2 \le n`, proving {name}`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`
for $`M` and $`n` (or its topological counterpart
$`M \simeq_{h} \mathbb{S}^n \to \operatorname{Nonempty}(M \simeq_{t} \mathbb{S}^n)`) reduces to the
closed simply connected case where {name}`CompactSpace` $`M`, {name}`SecondCountableTopology` $`M`,
and {name}`SimplyConnectedSpace` $`M` are already available
({forward}`ContinuousMap.HomotopyEquiv.nonemptyDiffeomorphSphere_of_compactSpace_simplyConnectedSpace_imp`
and
{forward}`ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere_of_compactSpace_simplyConnectedSpace_imp`).

The final section records non-vacuity and sharpness: no noncompact Hausdorff $`n`-manifold is
homotopy equivalent to $`S^n` ({forward}`TauCeti.isEmpty_homotopyEquiv_sphere_of_noncompactSpace`),
and in particular $`\mathbb{R}^{n+1}` is not homotopy equivalent to $`S^{n+1}`
({forward}`TauCeti.isEmpty_homotopyEquiv_normedSpace_sphere`). By contrast, for a nontrivial real
normed space $`F`, the cylinder $`\operatorname{sphere}(0 : F, 1) \times \mathbb{R}` is homotopy
equivalent to $`\operatorname{sphere}(0 : F, 1)` yet noncompact: when $`\dim F = n + 1`, its
manifold dimension is $`n + 1` rather than $`n`, so
{forward}`ContinuousMap.HomotopyEquiv.compactSpace_of_sphere` does not apply without matching the
manifold and sphere dimensions.

For $`1 \le n`, both statements are moreover equivalent to their restrictions to compact, path
connected, second countable manifolds
({forward}`ContinuousMap.HomotopyEquiv.nonemptyDiffeomorphSphere_iff_of_one_le` and
{forward}`ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere_of_homotopyEquiv_iff_of_one_le`),
and for $`2 \le n` to their restrictions to compact, simply connected, second countable manifolds
({forward}`ContinuousMap.HomotopyEquiv.nonemptyDiffeomorphSphere_iff_of_two_le` and
{forward}`ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere_of_homotopyEquiv_iff_of_two_le`).

## Main definitions and results

* {forward}`ContinuousMap.HomotopyEquiv.toHomeomorphOfSphereZero`: upgrades a homotopy equivalence
  from a $`0`-manifold to $`S^0` to a homeomorphism.
* {forward}`ContinuousMap.HomotopyEquiv.compactSpace_of_topCatSphere`,
  {forward}`ContinuousMap.HomotopyEquiv.compactSpace_of_sphere`, and
  {forward}`ContinuousMap.HomotopyEquiv.secondCountableTopology_of_sphere`: compactness and second
  countability of a Hausdorff $`n`-manifold without boundary homotopy equivalent to $`S^n`.
* {forward}`ContinuousMap.HomotopyEquiv.nonemptyDiffeomorphSphere_of_compactSpace_simplyConnectedSpace_imp`
  and
  {forward}`ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere_of_compactSpace_simplyConnectedSpace_imp`:
  reduction of the smooth and topological Poincaré statements for $`2 \le n` to compact, second
  countable, simply connected manifolds.
* {forward}`ContinuousMap.HomotopyEquiv.nonemptyDiffeomorphSphere_iff_of_one_le`,
  {forward}`ContinuousMap.HomotopyEquiv.nonemptyDiffeomorphSphere_iff_of_two_le`,
  {forward}`ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere_of_homotopyEquiv_iff_of_one_le`,
  and
  {forward}`ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere_of_homotopyEquiv_iff_of_two_le`:
  the corresponding equivalences with the restricted statements.
* {forward}`TauCeti.isEmpty_homotopyEquiv_sphere_of_noncompactSpace`,
  {forward}`TauCeti.isEmpty_homotopyEquiv_normedSpace_sphere`, and
  {forward}`TauCeti.isEmpty_homotopyEquiv_euclideanSpace_sphere`: nonexistence of homotopy
  equivalences from noncompact $`n`-manifolds (and $`(n + 1)`-dimensional normed/Euclidean spaces)
  to spheres of the same dimension.
* {forward}`TauCeti.isEmpty_homotopyEquiv_sphere_of_isOpen_ne_univ`: no proper open subset of a
  preconnected Hausdorff $`n`-manifold is homotopy equivalent to $`S^n`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Proposition 3.29, p. 239.
-/

public section

open AlgebraicTopology CategoryTheory Metric Module
open scoped ContinuousMap Manifold ContDiff

universe u

namespace ContinuousMap.HomotopyEquiv

section DimensionZero

variable {M : Type*} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- *Zero-dimensional topological Poincaré theorem.* Upgrade a homotopy equivalence
{lean}`e : M ≃ₕ sphere (0 : F) 1` from a $`0`-dimensional manifold {lean}`M` to the unit sphere
$`S^0` of a $`1`-dimensional real normed space to a homeomorphism with the same underlying forward
and inverse maps. -/
def toHomeomorphOfSphereZero (e : M ≃ₕ sphere (0 : F) 1) (hE : finrank ℝ E = 0)
    (hF : finrank ℝ F = 1) : M ≃ₜ sphere (0 : F) 1 :=
  have : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).1 hE
  have := ChartedSpace.discreteTopology E M
  have := TauCeti.discreteTopology_sphere_of_finrank_eq_one hF 0 1
  e.toHomeomorphOfTotallyDisconnectedSpace

@[simp]
theorem coe_toHomeomorphOfSphereZero (e : M ≃ₕ sphere (0 : F) 1) (hE : finrank ℝ E = 0)
    (hF : finrank ℝ F = 1) :
    ⇑(e.toHomeomorphOfSphereZero hE hF) = ⇑e := by
  simp [toHomeomorphOfSphereZero]

@[simp]
theorem coe_toHomeomorphOfSphereZero_symm (e : M ≃ₕ sphere (0 : F) 1) (hE : finrank ℝ E = 0)
    (hF : finrank ℝ F = 1) :
    ⇑(e.toHomeomorphOfSphereZero hE hF).symm = ⇑e.symm := by
  simp [toHomeomorphOfSphereZero]

@[simp]
theorem toHomeomorphOfSphereZero_toHomotopyEquiv (e : M ≃ₕ sphere (0 : F) 1)
    (hE : finrank ℝ E = 0) (hF : finrank ℝ F = 1) :
    (e.toHomeomorphOfSphereZero hE hF).toHomotopyEquiv = e := by
  simp [toHomeomorphOfSphereZero]

@[simp]
theorem _root_.Homeomorph.toHomotopyEquiv_toHomeomorphOfSphereZero
    (h : M ≃ₜ sphere (0 : F) 1) (hE : finrank ℝ E = 0) (hF : finrank ℝ F = 1) :
    h.toHomotopyEquiv.toHomeomorphOfSphereZero hE hF = h := by
  simp [toHomeomorphOfSphereZero]

end DimensionZero

section Compactness

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- *A Hausdorff {lean}`n`-manifold homotopy equivalent to {lean}`TopCat.sphere n` is compact.* If
{lean}`M` is a Hausdorff space modelled on an {lean}`n`-dimensional real normed space, any homotopy
equivalence {lean}`M ≃ₕ TopCat.sphere n` forces {lean}`CompactSpace M`. -/
theorem compactSpace_of_topCatSphere {n : ℕ} (e : M ≃ₕ TopCat.sphere.{u} n)
    (hE : finrank ℝ E = n) : CompactSpace M := by
  cases n with
  | zero =>
    let e' := e.trans (TauCeti.diskBoundaryHomeomorph 1).toHomotopyEquiv
    have hF1 : finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin 1))) = 1 :=
      TauCeti.finrank_euclideanSpace_ulift_fin 1
    have := TauCeti.finite_sphere_of_finrank_eq_one hF1 0 1
    exact (e'.toHomeomorphOfSphereZero hE hF1).symm.compactSpace
  | succ d =>
    have := e.symm.pathConnectedSpace
    let Z : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
    let iso : ((singularHomologyFunctor (ModuleCat.{u} ℤ) (d + 1)).obj Z).obj
        (TopCat.of M) ≅ Z :=
      e.singularHomologyIso Z (d + 1) ≪≫
        ((TauCeti.reducedSingularHomologySuccIso Z d).app (TopCat.sphere.{u} (d + 1))).symm ≪≫
        TauCeti.reducedSingularHomologyTopCatSphereIso Z (d + 1)
    have : Nontrivial Z := inferInstanceAs (Nontrivial (ULift.{u} ℤ))
    have := iso.toLinearEquiv.toEquiv.nontrivial
    exact TauCeti.compactSpace_of_nontrivial_singularHomology Z hE le_rfl

/-- *A Hausdorff {lean}`n`-manifold homotopy equivalent to an {lean}`n`-sphere is compact.* If
{lean}`M` is a Hausdorff space modelled on an {lean}`n`-dimensional real normed space and {lean}`F`
has dimension $`n + 1`, any homotopy equivalence {lean}`M ≃ₕ sphere (0 : F) 1` forces
{lean}`CompactSpace M`. -/
theorem compactSpace_of_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (e : M ≃ₕ sphere (0 : F) 1) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n + 1) :
    CompactSpace M :=
  (e.topCatSphere hF).compactSpace_of_topCatSphere hE

/-- A Hausdorff {lean}`n`-manifold homotopy equivalent to the Euclidean {lean}`n`-sphere is compact.
-/
theorem compactSpace_of_sphere_euclideanSpace {n : ℕ}
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hE : finrank ℝ E = n) :
    CompactSpace M :=
  e.compactSpace_of_sphere hE finrank_euclideanSpace_fin

/-- *A Hausdorff {lean}`n`-manifold homotopy equivalent to an {lean}`n`-sphere is second countable.*
-/
theorem secondCountableTopology_of_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (e : M ≃ₕ sphere (0 : F) 1) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n + 1) :
    SecondCountableTopology M := by
  have := e.compactSpace_of_sphere hE hF
  exact ChartedSpace.secondCountable_of_sigmaCompact E M

end Compactness

section Reduction

/-- *Reduction of the smooth Poincaré statement to closed simply connected manifolds ($`2 \le n`).*
For $`2 \le n`, {lean}`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n` holds once the
diffeomorphism exists under the additional assumptions {lean}`[CompactSpace M]`,
{lean}`[SecondCountableTopology M]`, and {lean}`[SimplyConnectedSpace M]`. -/
theorem nonemptyDiffeomorphSphere_of_compactSpace_simplyConnectedSpace_imp
    {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [CompactSpace M] [SecondCountableTopology M] [SimplyConnectedSpace M],
      (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
        Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    NonemptyDiffeomorphSphere M n := by
  intro _ _ e
  have := e.compactSpace_of_sphere_euclideanSpace finrank_euclideanSpace_fin
  have := e.secondCountableTopology_of_sphere finrank_euclideanSpace_fin finrank_euclideanSpace_fin
  have := e.simplyConnectedSpace_of_sphere_euclideanSpace hn
  exact h e

/-- *Reduction of the topological Poincaré statement to closed simply connected manifolds
($`2 \le n`).* If a Hausdorff {lean}`n`-manifold {lean}`M` with $`2 \le n` is homotopy equivalent to
the unit sphere $`S` of an $`(n + 1)`-dimensional real normed space,
$`\operatorname{Nonempty}(M \simeq_{t} S)` holds once it holds under {lean}`[CompactSpace M]`,
{lean}`[SecondCountableTopology M]`, and {lean}`[SimplyConnectedSpace M]`. -/
theorem nonempty_homeomorph_sphere_of_compactSpace_simplyConnectedSpace_imp
    {M : Type*} [TopologicalSpace M] [T2Space M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : 2 ≤ n)
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n + 1) (e : M ≃ₕ sphere (0 : F) 1)
    (h : [CompactSpace M] → [SecondCountableTopology M] → [SimplyConnectedSpace M] →
      Nonempty (M ≃ₜ sphere (0 : F) 1)) :
    Nonempty (M ≃ₜ sphere (0 : F) 1) := by
  have := e.compactSpace_of_sphere hE hF
  have := e.secondCountableTopology_of_sphere hE hF
  have := e.simplyConnectedSpace_of_sphere
    (by exact_mod_cast (lt_rank_of_lt_finrank (n := 2) (by lia))) zero_le_one
  exact h

/-- For $`1 \le n`, Mathlib's smooth Poincaré statement
{lean}`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n` is equivalent to the same
statement restricted to compact path-connected second-countable smooth {lean}`n`-manifolds. -/
theorem nonemptyDiffeomorphSphere_iff_of_one_le (M : Type*) [TopologicalSpace M] [T2Space M]
    {n : ℕ} (hn : 1 ≤ n) :
    NonemptyDiffeomorphSphere M n ↔
      ∀ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
        [CompactSpace M] [PathConnectedSpace M] [SecondCountableTopology M],
        (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
          Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  constructor
  · intro h c hm _ _ _ e
    exact h c hm e
  · intro h c hm e
    have := e.compactSpace_of_sphere_euclideanSpace finrank_euclideanSpace_fin
    have := e.pathConnectedSpace_of_sphere (one_lt_rank_of_one_lt_finrank (by simp; lia))
      zero_le_one
    have := e.secondCountableTopology_of_sphere finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin
    exact h c hm e

/-- For $`2 \le n`, Mathlib's smooth Poincaré statement
{lean}`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n` is equivalent to the same
statement restricted to compact simply connected second-countable smooth {lean}`n`-manifolds. -/
theorem nonemptyDiffeomorphSphere_iff_of_two_le (M : Type*) [TopologicalSpace M] [T2Space M]
    {n : ℕ} (hn : 2 ≤ n) :
    NonemptyDiffeomorphSphere M n ↔
      ∀ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
        [CompactSpace M] [SecondCountableTopology M] [SimplyConnectedSpace M],
        (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
          Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨fun h c hm _ _ _ e ↦ h c hm e, fun h ↦
    nonemptyDiffeomorphSphere_of_compactSpace_simplyConnectedSpace_imp hn fun e ↦
      h inferInstance inferInstance e⟩

/-- For $`1 \le n`, the topological generalized Poincaré statement on a Hausdorff {lean}`n`-manifold
{lean}`M` (homotopy equivalence to $`S^n` implies homeomorphism to $`S^n`) is equivalent to the same
statement assuming {lean}`M` is compact, path-connected, and second countable. -/
theorem nonempty_homeomorph_sphere_of_homotopyEquiv_iff_of_one_le (M : Type*)
    [TopologicalSpace M] [T2Space M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n + 1) (hn : 1 ≤ n) :
    ((M ≃ₕ sphere (0 : F) 1) → Nonempty (M ≃ₜ sphere (0 : F) 1)) ↔
      ∀ [CompactSpace M] [PathConnectedSpace M] [SecondCountableTopology M],
        (M ≃ₕ sphere (0 : F) 1) → Nonempty (M ≃ₜ sphere (0 : F) 1) := by
  constructor
  · intro h _ _ _ e
    exact h e
  · intro h e
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by lia)
    have := e.compactSpace_of_sphere hE hF
    have := e.pathConnectedSpace_of_sphere (one_lt_rank_of_one_lt_finrank (by lia)) zero_le_one
    have := e.secondCountableTopology_of_sphere hE hF
    exact h e

/-- For $`2 \le n`, the topological generalized Poincaré statement on a Hausdorff {lean}`n`-manifold
{lean}`M` (homotopy equivalence to $`S^n` implies homeomorphism to $`S^n`) is equivalent to the same
statement assuming {lean}`M` is compact, second countable, and simply connected. -/
theorem nonempty_homeomorph_sphere_of_homotopyEquiv_iff_of_two_le (M : Type*)
    [TopologicalSpace M] [T2Space M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n + 1) (hn : 2 ≤ n) :
    ((M ≃ₕ sphere (0 : F) 1) → Nonempty (M ≃ₜ sphere (0 : F) 1)) ↔
      ∀ [CompactSpace M] [SecondCountableTopology M] [SimplyConnectedSpace M],
        (M ≃ₕ sphere (0 : F) 1) → Nonempty (M ≃ₜ sphere (0 : F) 1) := by
  refine ⟨fun h _ _ _ e ↦ h e, fun h e ↦ ?_⟩
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by lia)
  exact nonempty_homeomorph_sphere_of_compactSpace_simplyConnectedSpace_imp hn hE hF e (h e)

end Reduction

end ContinuousMap.HomotopyEquiv

namespace TauCeti

/-- *No noncompact Hausdorff {lean}`n`-manifold is homotopy equivalent to $`S^n`.* -/
theorem isEmpty_homotopyEquiv_sphere_of_noncompactSpace {M : Type*} [TopologicalSpace M]
    [T2Space M] [NoncompactSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n + 1) :
    IsEmpty (M ≃ₕ sphere (0 : F) 1) :=
  ⟨fun e ↦ not_compactSpace_iff.2 ‹_› (e.compactSpace_of_sphere hE hF)⟩

/-- *A positive-dimensional real normed space is not homotopy equivalent to the sphere of the same
dimension.* When {lean}`finrank ℝ E = n + 1` and {lean}`finrank ℝ F = n + 2`, no homotopy
equivalence {lean}`E ≃ₕ sphere (0 : F) 1` exists. -/
theorem isEmpty_homotopyEquiv_normedSpace_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (hE : finrank ℝ E = n + 1) (hF : finrank ℝ F = n + 2) :
    IsEmpty (E ≃ₕ sphere (0 : F) 1) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by lia)
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  exact isEmpty_homotopyEquiv_sphere_of_noncompactSpace hE hF

/-- Euclidean space $`\mathbb{R}^{n+1}` is not homotopy equivalent to $`S^{n+1}`. -/
theorem isEmpty_homotopyEquiv_euclideanSpace_sphere (n : ℕ) :
    IsEmpty (EuclideanSpace ℝ (Fin (n + 1)) ≃ₕ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  isEmpty_homotopyEquiv_normedSpace_sphere finrank_euclideanSpace_fin finrank_euclideanSpace_fin

/-- *No proper open subset of a preconnected Hausdorff {lean}`n`-manifold is homotopy equivalent to
$`S^n`.* -/
theorem isEmpty_homotopyEquiv_sphere_of_isOpen_ne_univ {M : Type*} [TopologicalSpace M] [T2Space M]
    [PreconnectedSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n + 1) {U : Set M}
    (hUo : IsOpen U) (hU : U ≠ Set.univ) :
    IsEmpty (U ≃ₕ sphere (0 : F) 1) := by
  refine ⟨fun e ↦ hU ?_⟩
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  have : Nonempty (sphere (0 : F) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨x⟩ := e.symm.nonempty
  let _ : ChartedSpace E U := TopologicalSpace.Opens.instChartedSpace ⟨U, hUo⟩
  have hUc : IsCompact U := isCompact_iff_compactSpace.2 (e.compactSpace_of_sphere hE hF)
  exact IsClopen.eq_univ ⟨hUc.isClosed, hUo⟩ ⟨x.val, x.property⟩

-- Dimension-matching sharpness check: for a nontrivial real normed space `F`, the cylinder
-- `sphere (0 : F) 1 × ℝ` is homotopy equivalent to `sphere (0 : F) 1` yet noncompact.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    Nonempty ((sphere (0 : F) 1 × ℝ) ≃ₕ sphere (0 : F) 1) ∧
      NoncompactSpace (sphere (0 : F) 1 × ℝ) := by
  have : Nonempty (sphere (0 : F) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact ⟨⟨ContinuousMap.HomotopyEquiv.prodContractible _ ℝ⟩, inferInstance⟩

end TauCeti
