/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SliceChart
public import TauCeti.Geometry.Toric.Delzant.Quotient.Symplectic
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectic orbifold charts on the quotients of simple and labeled polytopes

Let $`i : N \to V` (an additive group homomorphism) be an integral lattice and $`(u, c)` a facet
presentation of a polytope
$`\Delta = \{y \in V^* \mid c(j) \le \langle y, u(j) \rangle \text{ for every } j\}` that is
_simple_: at every point of $`\Delta` the real normals $`i(u(j))` of the active facets are linearly
independent, and they span $`V`. Delzant's construction still applies: the zero level
$`Z \subseteq \mathbb{C}^{\iota}` of the moment map of the kernel torus
$`N_{\Delta} \subseteq (\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` is a smooth manifold
({name}`TauCeti.Toric.delzantLevelChartedSpace`), and the quotient $`M_{\Delta} = Z / N_{\Delta}` is
the Delzant quotient {name}`TauCeti.Toric.DelzantQuotient` of $`i`, $`u` and $`c`. Unless the active
normals at each vertex form a lattice basis, $`N_{\Delta}` does not act freely on $`Z`, so
$`M_{\Delta}` does not inherit a manifold structure from $`Z`; in general it is only an orbifold.
This file constructs an orbifold chart around every point of $`M_{\Delta}`, carrying the restriction
of the standard symplectic form of $`\mathbb{C}^{\iota}`. The compatibility of these charts, and
hence the symplectic orbifold structure on $`M_{\Delta}`, is not addressed here.

This is the situation of Lerman and Tolman's classification of compact symplectic toric orbifolds. A
rational simple polytope with positive integer labels $`m(j)` on its facets is realized by Delzant's
construction for the _labeled_ presentation $`(m(j) \cdot u(j), m(j) \cdot c(j))`, which is again
simple and spanning ({name}`TauCeti.Toric.IsRationalSimple.linearIndepOn_real_activeSet_nsmul`,
{name}`TauCeti.Toric.surjective_linearCombination_real_nsmul_iff`), and whose kernel torus has the
finite isotropy groups computed in {module -checked}`TauCeti.Geometry.Toric.Delzant.Isotropy`.

* *The orbit directions.* Every element $`t` of the Lie algebra
  $`\mathfrak{n} = \ker \beta_{\mathbb{R}}` is the velocity of the one-parameter subgroup
  $`s \mapsto [s t]` of the kernel torus, so the differential at the identity of the inclusion of
  the kernel torus into $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` maps its Lie algebra onto
  $`\mathfrak{n}` ({name}`TauCeti.Toric.IsIntegralLattice.exists_mfderiv_toAdd_coe_kernelTorus_eq`).
  Hence the orbit tangent space of the kernel torus at $`x \in Z` consists exactly of the tangent
  vectors carried into $`\mathfrak{n} \cdot x`
  ({name}`TauCeti.Toric.orbitTangent_fundamental_kernelTorus`), and its isotropy algebra is trivial,
  as the infinitesimal action of $`\mathfrak{n}` is free on the level of a simple presentation
  ({name}`TauCeti.Toric.isotropy_fundamental_kernelTorus_eq_bot`). The kernel torus therefore acts
  locally freely on $`Z`, with finite stabilizers, since it is compact.
* *The level form.* The null directions of the restriction $`i^* \omega` of the standard symplectic
  form $`\omega` of $`\mathbb{C}^{\iota}` to $`Z` are those carried into $`\mathfrak{n} \cdot x`
  ({name}`TauCeti.Toric.ker_bilinFormAt_mpullback_coe_delzantLevel`), that is the orbit directions,
  and the kernel torus preserves $`i^* \omega`
  ({name}`TauCeti.Toric.mpullback_smul_mpullback_coe_delzantLevel`).
* *Orbifold charts.* These are the hypotheses of the symplectic slice theorem for a form whose
  kernel is the orbit tangent space
  ({name}`TauCeti.SmoothTwoForm.exists_slice_isSymplectic_mpullback`), which also gives the orbifold
  charts of a reduced space at a locally free regular level
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LocallyFree")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_slice_isSymplectic_mpullback`);
  the charts here are that construction transported to the Delzant level. At every point $`x` of
  $`Z` it gives a slice $`s : U \to Z` through $`x`, on an open neighbourhood $`U` of $`0` in a
  complement of the orbit tangent space, invariant under the linear action of the finite stabilizer
  $`K` of $`x`. Points of $`U` lie in one orbit of $`N_{\Delta}` exactly when they lie in one orbit
  of $`K`, and $`v \mapsto [s v]` is a continuous open map $`U \to M_{\Delta}`, so it identifies
  $`U / K` with an open subset of $`M_{\Delta}`. The pullback of $`\omega` along $`i \circ s` is a
  $`K`-invariant symplectic form on $`U`
  ({forward}`TauCeti.Toric.exists_slice_isSymplectic_mpullback`). For a labeled rational simple
  polytope this gives orbifold charts on Lerman–Tolman's toric orbifold
  ({forward}`TauCeti.Toric.IsRationalSimple.exists_slice_isSymplectic_mpullback_nsmul`), in which
  every element of the isotropy group is retained.

## Main results

* {forward}`TauCeti.Toric.exists_slice_isSymplectic_mpullback`: orbifold charts carrying the
  restricted symplectic form on the Delzant quotient of a simple presentation.
* {forward}`TauCeti.Toric.IsRationalSimple.exists_slice_isSymplectic_mpullback_nsmul`: such charts
  on the toric orbifold of a labeled rational simple polytope.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 2 and 9.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 24.5 and 29.
-/

public section

noncomputable section

open Manifold Module Set Real TauCeti.Lie TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.Toric

local instance instFactTwoPiPosOrbifold : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### Orbifold charts on the quotient of a simple presentation -/

variable [FiniteDimensional ℝ V]

section Simple

variable (hΔ : ∀ y ∈ facetPolyhedron i u c,
    LinearIndepOn ℝ (fun j ↦ i (u j)) (activeSet (facetPairing i u) c y))
  (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j)))
  (hi : IsIntegralLattice i)

/-- *Symplectic orbifold charts on the Delzant quotient of a simple presentation.* Let $`(u, c)` be
a simple presentation in an integral lattice whose real normals span {lean}`V`, and let {lean}`x` be
a point of its level $`Z`. The stabilizer $`K` of {lean}`x` in the kernel torus is finite, and there
are a complement $`W` of the orbit tangent space of the kernel torus in $`T_x Z`, the representation
$`\rho` of $`K` on $`W` by the differentials $`dk_x`, a slice $`s : W \to Z` through $`s(0) = x`
with derivative the inclusion of $`W` at $`0`, and an open neighbourhood $`U` of $`0` in $`W`, such
that

* the slice map $`(g, v) \mapsto g \cdot s v` is a local diffeomorphism on $`N_{\Delta} \times U`;
* each $`k \in K` maps $`U` to itself by $`\rho k`, through maps $`r k : U \to U`, and
  $`s(\rho(k)(v)) = k \cdot s(v)`;
* for $`v, w \in U`, an element $`g` of the kernel torus carries $`s(v)` to $`s(w)` exactly when
  $`g \in K` and $`\rho g v = w`;
* the map $`v \mapsto [s v]` from $`U` to the Delzant quotient is continuous and open;
* the standard symplectic form $`\omega` of $`\mathbb{C}^{\iota}`, pulled back to $`U` along
  $`i \circ s` for the inclusion {lean}`i` of the level, is a symplectic form on $`U`, invariant
  under each $`r(k)`.

So $`v \mapsto [s v]` identifies $`U / K` with an open neighbourhood of $`[x]` in the Delzant
quotient: an orbifold chart, on which the pullback of $`\omega` along $`i \circ s` is a symplectic
form invariant under the arrows $`\rho k`. Every element of $`K` is retained. This is the
Delzant-level analogue of
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LocallyFree")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_slice_isSymplectic_mpullback`;
both are instances of {name}`TauCeti.SmoothTwoForm.exists_slice_isSymplectic_mpullback`. -/
theorem exists_slice_isSymplectic_mpullback (x : delzantLevel i u c) :
    letI := delzantLevelChartedSpace hΔ hβ
    letI := (kernelTorusData i u hi).chartedSpace
    haveI := (kernelTorusData i u hi).lieGroup
    haveI := isManifold_delzantLevel hΔ hβ ∞
    haveI := contMDiffSMul_kernelTorus hΔ hβ hi
    (MulAction.stabilizer (kernelTorus i u) x : Set (kernelTorus i u)).Finite ∧
    ∃ (W : Submodule ℝ (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      (ρ : ContRepresentation ℝ (MulAction.stabilizer (kernelTorus i u) x) W)
      (s : W → delzantLevel i u c) (U : Opens W)
      (r : MulAction.stabilizer (kernelTorus i u) x → U → U)
      (hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞
        (fun v : U ↦ (s v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))
      (hr : ∀ k, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (r k)),
      IsCompl ((InfinitesimalAction.fundamental 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u)
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) (delzantLevel i u c)).orbitTangent x) W ∧
      (∀ k v, (ρ k v : Fin (Fintype.card ι + finrank ℝ V) → ℝ) =
        mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (fun y : delzantLevel i u c ↦ (k : kernelTorus i u) • y) x
          (v : Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∧
      (0 : W) ∈ U ∧ s 0 = x ∧
      (∀ v : W, mfderiv 𝓘(ℝ, W) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s 0 v =
        (v : Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, kernelTorusLieAlgebra i u).prod 𝓘(ℝ, W))
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
        (fun p : kernelTorus i u × W ↦ p.1 • s p.2) (univ ×ˢ (U : Set W)) ∧
      (∀ k (v : U), (r k v : W) = ρ k v ∧ s (ρ k v) = (k : kernelTorus i u) • s v) ∧
      (∀ g : kernelTorus i u, ∀ v ∈ U, ∀ w ∈ U,
        g • s v = s w ↔ ∃ hg : g ∈ MulAction.stabilizer (kernelTorus i u) x, ρ ⟨g, hg⟩ v = w) ∧
      Continuous (fun v : U ↦ DelzantQuotient.mk (s v)) ∧
      IsOpenMap (fun v : U ↦ DelzantQuotient.mk (s v)) ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) ∧
      ∀ k, SmoothForm.mpullback (r k) (hr k)
          (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) =
        SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth := by
  let _ := delzantLevelChartedSpace hΔ hβ
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := (kernelTorusData i u hi).finiteDimensional
  have := isManifold_delzantLevel hΔ hβ ∞
  have := contMDiffSMul_kernelTorus hΔ hβ hi
  have := properSMul_kernelTorus (u := u) (c := c) hi
  obtain ⟨hK, W, ρ, s, U, r, hs, hr, hcomplW, hρ, h0U, hs0, hsL, hloc, hrs, hiff, hcont, hopen,
      hsymp, hinv⟩ :=
    SmoothTwoForm.exists_slice_isSymplectic_mpullback (contMDiff_coe_delzantLevel hΔ hβ) _
      (SymplecticForm.isClosed_constSmooth stdSymplecticForm)
      (fun y ↦ (ker_bilinFormAt_mpullback_coe_delzantLevel hΔ hβ y).trans
        (orbitTangent_fundamental_kernelTorus hΔ hβ hi y).symm)
      (mpullback_smul_mpullback_coe_delzantLevel hΔ hβ hi)
      (isotropy_fundamental_kernelTorus_eq_bot hΔ hβ hi x)
  -- The chart map to the Delzant quotient is the chart map to the orbit space, read through the
  -- homeomorphism of the two quotients.
  have hmk : (fun v : U ↦ DelzantQuotient.mk (s v)) =
      (DelzantQuotient.homeomorphOrbitRelQuotient i u c).symm ∘
        fun v : U ↦ Quotient.mk (MulAction.orbitRel (kernelTorus i u) (delzantLevel i u c))
          (s v) :=
    funext fun v ↦ (DelzantQuotient.homeomorphOrbitRelQuotient_symm_mk (s v)).symm
  refine ⟨hK, W, ρ, s, U, r, hs, hr, hcomplW, hρ, h0U, hs0, hsL, hloc, hrs, hiff, ?_, ?_, hsymp,
    hinv⟩
  · rw [hmk]
    exact (DelzantQuotient.homeomorphOrbitRelQuotient i u c).symm.continuous.comp hcont
  · rw [hmk]
    exact (DelzantQuotient.homeomorphOrbitRelQuotient i u c).symm.isOpenMap.comp hopen

end Simple

/-! ### Labeled rational simple polytopes -/

namespace IsRationalSimple

variable {m : ι → ℕ}

/-- *Symplectic orbifold charts on the toric orbifold of a labeled polytope.* Let $`(u, c)` be a
rational simple presentation in an integral lattice, with positive labels $`m(j)` on its facets, and
let {lean}`x` be a point of the level of the labeled presentation
$`(m(j) \cdot u(j), m(j) \cdot c(j))`, whose quotient by the labeled kernel torus is Lerman–Tolman's
symplectic toric orbifold. The labeled presentation is simple and its real normals span {lean}`V`,
so {name}`TauCeti.Toric.exists_slice_isSymplectic_mpullback` applies: the stabilizer $`K` of
{lean}`x` is finite, and a $`K`-invariant slice $`s : U \to Z` through {lean}`x` identifies $`U / K`
with an open neighbourhood of $`[x]` in the quotient, and carries the restriction of the standard
symplectic form of $`\mathbb{C}^{\iota}` to a $`K`-invariant symplectic form on $`U`. -/
theorem exists_slice_isSymplectic_mpullback_nsmul (hΔ : IsRationalSimple i u c)
    (hi : IsIntegralLattice i) (hm : ∀ j, m j ≠ 0)
    (x : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)) :
    letI := delzantLevelChartedSpace (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real)
    letI := (kernelTorusData i (fun j ↦ m j • u j) hi).chartedSpace
    haveI := (kernelTorusData i (fun j ↦ m j • u j) hi).lieGroup
    haveI := isManifold_delzantLevel (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real) ∞
    haveI := contMDiffSMul_kernelTorus (fun _ ↦ hΔ.linearIndepOn_real_activeSet_nsmul hi hm)
      ((surjective_linearCombination_real_nsmul_iff hm).2 hΔ.surjective_linearCombination_real) hi
    (MulAction.stabilizer (kernelTorus i (fun j ↦ m j • u j)) x :
      Set (kernelTorus i (fun j ↦ m j • u j))).Finite ∧
    ∃ (W : Submodule ℝ (Fin (Fintype.card ι + finrank ℝ V) → ℝ))
      (ρ : ContRepresentation ℝ (MulAction.stabilizer (kernelTorus i (fun j ↦ m j • u j)) x) W)
      (s : W → delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j)) (U : Opens W)
      (r : MulAction.stabilizer (kernelTorus i (fun j ↦ m j • u j)) x → U → U)
      (hs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞
        (fun v : U ↦ (s v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))
      (hr : ∀ k, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (r k)),
      IsCompl ((InfinitesimalAction.fundamental
          𝓘(ℝ, kernelTorusLieAlgebra i (fun j ↦ m j • u j)) (kernelTorus i (fun j ↦ m j • u j))
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j))).orbitTangent x) W ∧
      (∀ k v, (ρ k v : Fin (Fintype.card ι + finrank ℝ V) → ℝ) =
        mfderiv 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ)
          (fun y : delzantLevel i (fun j ↦ m j • u j) (fun j ↦ m j * c j) ↦
            (k : kernelTorus i (fun j ↦ m j • u j)) • y) x
          (v : Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∧
      (0 : W) ∈ U ∧ s 0 = x ∧
      (∀ v : W, mfderiv 𝓘(ℝ, W) 𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) s 0 v =
        (v : Fin (Fintype.card ι + finrank ℝ V) → ℝ)) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, kernelTorusLieAlgebra i (fun j ↦ m j • u j)).prod 𝓘(ℝ, W))
        𝓘(ℝ, Fin (Fintype.card ι + finrank ℝ V) → ℝ) ∞
        (fun p : kernelTorus i (fun j ↦ m j • u j) × W ↦ p.1 • s p.2) (univ ×ˢ (U : Set W)) ∧
      (∀ k (v : U), (r k v : W) = ρ k v ∧
        s (ρ k v) = (k : kernelTorus i (fun j ↦ m j • u j)) • s v) ∧
      (∀ g : kernelTorus i (fun j ↦ m j • u j), ∀ v ∈ U, ∀ w ∈ U,
        g • s v = s w ↔ ∃ hg : g ∈ MulAction.stabilizer (kernelTorus i (fun j ↦ m j • u j)) x,
          ρ ⟨g, hg⟩ v = w) ∧
      Continuous (fun v : U ↦ DelzantQuotient.mk (s v)) ∧
      IsOpenMap (fun v : U ↦ DelzantQuotient.mk (s v)) ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) ∧
      ∀ k, SmoothForm.mpullback (r k) (hr k)
          (SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth) =
        SmoothForm.mpullback _ hs stdSymplecticForm.constSmooth :=
  Toric.exists_slice_isSymplectic_mpullback _ _ hi x

end IsRationalSimple

end TauCeti.Toric
