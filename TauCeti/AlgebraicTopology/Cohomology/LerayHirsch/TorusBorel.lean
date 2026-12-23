/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.EvenCells
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Associated
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.CWComplex.Classical.EvenCells
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray–Hirsch theorem for the finite Borel constructions of a torus space

Let $`T = (S^1)^{\iota}` be the torus of a finite type $`\iota`, let $`M` be a space with a
continuous action of $`T`, and let $`\pi : ET_n \times_T M \to (CP^n)^{\iota}` be its $`n`-th finite
Borel construction ({name}`TauCeti.ComplexProjectiveSpace.TorusBorel`), the bundle with fibre $`M`
associated with the finite torus model $`ET_n = (S^{2n+1})^{\iota} \to (CP^n)^{\iota}`. Let $`k` be
a commutative ring such that the homology $`H_d(M; k)` is projective, and finitely generated for
$`d \le N`. This file proves the *Leray–Hirsch theorem* for $`\pi`: if classes
$`e(d) : \iota'(d) \to H^d(ET_n \times_T M; k)` restrict, along the inclusion $`v \mapsto [x_0, v]`
of one fibre and for every $`d \le N`, to a basis of $`H^d(M; k)`, then

$`\bigoplus_{d + q = m} \bigoplus_{i \in \iota'(d)} H^q((CP^n)^{\iota}; k) \longrightarrow H^m(ET_n \times_T M; k)`,
$`(a_{d,i}) \mapsto \sum \pi^* a_{d,i} \smile e_{d,i}`,

is bijective in every degree $`m \le N`
({forward}`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective`). So in degrees up to
$`N` every class of $`ET_n \times_T M` is uniquely a sum $`\sum \pi^* a_{d,i} \smile e_{d,i}`. This
is the finite-stage form of the statement that the equivariant cohomology $`H_T^*(M; k)` is a free
$`H^*(BT; k)`-module on lifts of a basis of $`H^*(M; k)`, whenever such lifts exist. The base
$`(CP^n)^{\iota}` is compact and the total space $`(S^{2n+1})^{\iota}` of the torus model is path
connected, so this is the Leray–Hirsch theorem for associated bundles,
{name}`TauCeti.AssociatedBundle.lerayHirsch_bijective_of_fiberInclusion`.

Classes for one stage can be taken from the next stage. The stage inclusion
$`ET_n \times_T M \to ET_{n+1} \times_T M` commutes with the fibre inclusions, so if classes on
$`ET_{n+1} \times_T M` satisfy the hypothesis, then the Leray–Hirsch map of $`ET_n \times_T M` with
their restrictions is bijective in the same range
({forward}`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective_of_succ`).

For a trivial action such classes always exist. The Borel construction is then the product
$`(CP^n)^{\iota} \times M`, and the pullbacks of a basis of $`H^*(M; k)` along $`[x, v] \mapsto v`
restrict to that basis on every fibre. So trivial torus spaces, such as the fixed locus of any torus
space, are equivariantly formal at every finite stage
({forward}`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective_of_trivial`).

*Torus spaces without odd cohomology.* Such lifts also exist when $`M` has no cohomology in odd
degrees. The base $`(CP^n)^{\iota}` has a finite CW structure with one zero-cell and no cells of odd
dimension ({name}`TauCeti.HasConnectedEvenFiniteCWStructure.pi`), and every fibre of $`\pi` is
homeomorphic to $`M` ({name}`Bundle.Trivialization.fiberIso`), hence has no odd cohomology
({forward}`TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_fiber_torusBorel_of_odd`), so
the relative cohomology of consecutive stages of the skeletal filtration of $`ET_n \times_T M`
vanishes in odd degrees
({name}`TauCeti.TopCat.isZero_singularCohomology_preimageSkeletonPair_of_odd`). Hence
$`ET_n \times_T M` has no odd cohomology
({forward}`TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_torusBorel_of_odd`), and
restriction along every fibre inclusion $`v \mapsto [x_0, v]` is surjective in every degree
({forward}`TauCeti.ComplexProjectiveSpace.surjective_singularCohomologyMap_torusBorelFiberInclusion`),
with any coefficients. So every basis of $`H^*(M; k)` lifts, and the Leray–Hirsch map with the lifts
is bijective ({forward}`TauCeti.ComplexProjectiveSpace.exists_lerayHirsch_torusBorel_bijective`):
this is *integral equivariant formality* at the finite stages, the equivariant cohomology of $`M`
being free over the cohomology of $`(CP^n)^{\iota}` on lifts of a basis of the cohomology of $`M`.
The vanishing of odd cohomology cannot be dropped: for the circle acting on itself by translation,
$`ET_n \times_T S^1` is $`S^{2n+1}`, and for $`n \ge 1` the fibre class of degree one does not
extend.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective`: the Leray–Hirsch
  theorem for the finite Borel construction $`ET_n \times_T M \to (CP^n)^{\iota}`.
* {forward}`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective_of_succ`: classes
  satisfying the Leray–Hirsch hypothesis on the next stage restrict to classes for which the
  Leray–Hirsch map is bijective.
* {forward}`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective_of_trivial`: for a
  trivial action, the classes pulled back from $`M` satisfy the Leray–Hirsch theorem.
* {forward}`TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_torusBorel_of_odd`: a Borel
  construction of a space without odd cohomology has no odd cohomology.
* {forward}`TauCeti.ComplexProjectiveSpace.surjective_singularCohomologyMap_torusBorelFiberInclusion`:
  for a space without odd cohomology, every class of the fibre extends to the Borel construction.
* {forward}`TauCeti.ComplexProjectiveSpace.exists_lerayHirsch_torusBorel_bijective`: integral
  equivariant formality of a torus space without odd cohomology, at the finite stages.

## References

* A. Borel, _Seminar on Transformation Groups_, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984),
  1–28, §2 (equivariant formality of spaces with cohomology in even degrees only).
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Metric MonoidalCategory TauCeti.AssociatedBundle

universe w u

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable {ι : Type w} [Finite ι] {n : ℕ} {M : Type w} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {k : Type w} [CommRing k] {ι' : ℕ → Type u} [∀ d, DecidableEq (ι' d)]
  [∀ d, Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) d).obj
    (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M))]

/-- *The Leray–Hirsch theorem for a finite Borel construction.* Let {lean}`M` be a space with a
continuous action of the torus $`T = (S^1)^{\iota}` whose homology $`H_d(M; k)` is projective, and
finitely generated for $`d \le N`. If the classes $`e(d) : \iota'(d) \to H^d(ET_n \times_T M; k)`
restrict, along the fibre inclusion $`v \mapsto [x_0, v]` and for every $`d \le N`, to a basis of
$`H^d(M; k)`, then the Leray–Hirsch map
$`\bigoplus_{d + q = m} \bigoplus_{i \in \iota'(d)} H^q((CP^n)^{\iota}; k) \longrightarrow H^m(ET_n \times_T M; k)`,
$`(a_{d,i}) \mapsto \sum \pi^* a_{d,i} \smile e_{d,i}`, is bijective in every degree $`m \le N`. -/
theorem lerayHirsch_torusBorel_bijective (N : ℕ)
    (hM : ∀ d ≤ N, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M)))
    (e : ∀ d, ι' d → (TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    (x₀ : ET ι n)
    (he : ∀ d ≤ N,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d (e d i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d (e d i))) :
    ∀ m ≤ N, Function.Bijective (TopCat.lerayHirsch
      (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m e) := by
  simp only [torusBorelFiberInclusion_eq_fiberInclusion] at he
  exact lerayHirsch_bijective_of_fiberInclusion N hM e _ he

/-- *Leray–Hirsch classes restrict to the previous stage.* Let
$`e(d) : \iota'(d) \to H^d(ET_{n+1} \times_T M; k)` be classes restricting, along the fibre
inclusion $`v \mapsto [x_0, v]` of $`ET_{n+1} \times_T M` at the image of a point {lean}`x₀` of
$`ET_n` and for every $`d \le N`, to a basis of $`H^d(M; k)`. Then the Leray–Hirsch map of
$`ET_n \times_T M \to (CP^n)^{\iota}` with the restrictions of {lean}`e` along the stage inclusion
$`ET_n \times_T M \to ET_{n+1} \times_T M` is bijective in every degree $`m \le N`. -/
theorem lerayHirsch_torusBorel_bijective_of_succ (N : ℕ)
    (hM : ∀ d ≤ N, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M)))
    (e : ∀ d, ι' d → (TopCat.of (TotalSpace M (TorusBorel ι (n + 1) M))).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d)
    (x₀ : ET ι n)
    (he : ∀ d ≤ N,
      LinearIndependent k (fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M (torusModelInclusion ι n x₀))) d (e d i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M (torusModelInclusion ι n x₀))) d (e d i))) :
    ∀ m ≤ N, Function.Bijective (TopCat.lerayHirsch
      (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m
      fun d i ↦ TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩) d (e d i)) := by
  refine lerayHirsch_bijective_of_forall_fiberInclusion N hM _ fun p d hd ↦ ?_
  obtain ⟨b, x, rfl⟩ := p
  rw [← MapFiber.totalSpaceHomeomorph_symm_apply, ← torusBorelFiberInclusion_eq_fiberInclusion]
  -- Restricting along the stage inclusion and then the fibre inclusion of `x` is restricting along
  -- the fibre inclusion of the image of `x`, which is joined to that of the image of `x₀`.
  have hcomp : TopCat.ofHom (torusBorelFiberInclusion M x) ≫
      TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩ =
        TopCat.ofHom (torusBorelFiberInclusion M (torusModelInclusion ι n x)) :=
    TopCat.ext fun v ↦ congrFun (torusBorelInclusion_comp_torusBorelFiberInclusion x) v
  have hres (i : ι' d) :
      TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x)) d
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩) d (e d i)) =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M (torusModelInclusion ι n x₀))) d (e d i) := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hcomp,
      torusBorelFiberInclusion_eq_fiberInclusion, torusBorelFiberInclusion_eq_fiberInclusion,
      singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined _ _)]
  simp only [hres]
  exact he d hd

/-- *Trivial torus spaces are equivariantly formal at the finite stages.* Let the torus act
trivially on a space {lean}`M` whose homology $`H_d(M; k)` is projective, and finitely generated for
$`d \le N`, and let $`b(d) : \iota'(d) \to H^d(M; k)` be a basis for every $`d \le N`. Pull these
classes back along the projection $`ET_n \times_T M \to M`, $`[x, v] \mapsto v`
({name}`TauCeti.ComplexProjectiveSpace.torusBorelSndOfTrivial`). Then the Leray–Hirsch map
$`\bigoplus_{d + q = m} \bigoplus_{i \in \iota'(d)} H^q((CP^n)^{\iota}; k) \longrightarrow H^m(ET_n \times_T M; k)`
of these classes is bijective in every degree $`m \le N`. This applies to the fixed locus of a torus
space. -/
theorem lerayHirsch_torusBorel_bijective_of_trivial
    (hT : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), t • v = v) (N : ℕ)
    (hM : ∀ d ≤ N, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M)))
    (b : ∀ d, ι' d → (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) d)
    (hb : ∀ d ≤ N, LinearIndependent k (b d) ∧ ⊤ ≤ Submodule.span k (Set.range (b d))) :
    ∀ m ≤ N, Function.Bijective (TopCat.lerayHirsch
      (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m
      fun d i ↦ TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelSndOfTrivial n hT)) d
        (b d i)) := by
  obtain ⟨x₀⟩ : Nonempty (ET ι n) :=
    ⟨fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine lerayHirsch_torusBorel_bijective N hM _ x₀ fun d hd ↦ ?_
  simp only [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    ← TopCat.ofHom_comp, torusBorelSndOfTrivial_comp_torusBorelFiberInclusion, TopCat.ofHom_id,
    TopCat.singularCohomologyMap_id, ModuleCat.id_apply]
  exact hb d hd

/-! ### Torus spaces without odd cohomology -/

section EvenCohomology

variable {R : Type w} [Ring R] {k' : Type*} [Ring k'] [Linear k' (ModuleCat.{w} R)]
  {A : ModuleCat.{w} R}

/-- *The fibres of a Borel construction of a torus space without odd cohomology have no odd
cohomology.* If $`H^q(M; A) = 0` for every odd {lean}`q`, then the fibre of
$`ET_n \times_T M \to (CP^n)^{\iota}` over every point {lean}`b` has no cohomology in odd degrees:
it is homeomorphic to {lean}`M` through the chart at {lean}`b`
({name}`Bundle.Trivialization.fiberIso`). -/
theorem isZero_singularCohomology_fiber_torusBorel_of_odd
    (hM : ∀ q, Odd q → IsZero ((TopCat.of M).singularCohomology (ModuleCat.of R R) k' A q))
    (b : ι → ComplexProjectiveSpace n) {q : ℕ} (hq : Odd q) :
    IsZero (((projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M).fiber b
      ).singularCohomology (ModuleCat.of R R) k' A q) :=
  (hM q hq).of_iso (asIso (TopCat.singularCohomologyMap
    ((trivializationAt M (TorusBorel ι n M) b).fiberIso
      (FiberBundle.mem_baseSet_trivializationAt' b)).inv q))

/-- *A Borel construction of a torus space without odd cohomology has no odd cohomology.* If
$`H^q(M; A) = 0` for every odd $`q`, then $`H^m(ET_n \times_T M; A) = 0` for every odd {lean}`m`:
the base $`(CP^n)^{\iota}` has cells in even dimensions only. -/
theorem isZero_singularCohomology_torusBorel_of_odd
    (hM : ∀ q, Odd q → IsZero ((TopCat.of M).singularCohomology (ModuleCat.of R R) k' A q))
    {m : ℕ} (hm : Odd m) :
    IsZero ((TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology (ModuleCat.of R R) k'
      A m) := by
  obtain ⟨_, _, -, hodd⟩ :=
    hasConnectedEvenFiniteCWStructure_iff.1 ((hasConnectedEvenFiniteCWStructure (n := n)).pi ι)
  exact TauCeti.TopCat.isZero_singularCohomology_of_evenCells_of_odd
    (TauCeti.TopCat.mem_serreFibrations_proj M (TorusBorel ι n M)) R k' A hodd
    (fun _ _ _ ↦ isZero_singularCohomology_fiber_torusBorel_of_odd hM _) hm

/-- *Every class of a torus space without odd cohomology extends to its Borel construction.* If
$`H^q(M; A) = 0` for every odd $`q`, then restriction along the fibre inclusion
$`v \mapsto [x_0, v]`, $`H^m(ET_n \times_T M; A) \longrightarrow H^m(M; A)`, is surjective in every
degree {lean}`m`. So every basis of the cohomology of {lean}`M` lifts to classes satisfying the
hypothesis of {name}`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective`. -/
theorem surjective_singularCohomologyMap_torusBorelFiberInclusion
    (hM : ∀ q, Odd q → IsZero ((TopCat.of M).singularCohomology (ModuleCat.of R R) k' A q))
    (x₀ : ET ι n) (m : ℕ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k') (M := A)
      (TopCat.ofHom (torusBorelFiberInclusion M x₀)) m) := by
  obtain ⟨_, _, h₀, hodd⟩ :=
    hasConnectedEvenFiniteCWStructure_iff.1 ((hasConnectedEvenFiniteCWStructure (n := n)).pi ι)
  obtain ⟨_, ⟨j⟩⟩ := Nat.card_eq_one_iff_unique.1 h₀
  set b₀ : ι → ComplexProjectiveSpace n := Topology.RelCWComplex.map 0 j 0
  -- Restriction to the fibre over the zero-cell is surjective.
  have hfib := TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_evenCells
    (TauCeti.TopCat.mem_serreFibrations_proj M (TorusBorel ι n M)) R k' A hodd
    (fun _ _ _ ↦ isZero_singularCohomology_fiber_torusBorel_of_odd hM _) j m
  -- The fibre inclusion of the chart at `b₀` is that fibre followed by the chart.
  have hb₀ : b₀ ∈ (trivializationAt M (TorusBorel ι n M) b₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' b₀
  rw [← ModuleCat.epi_iff_surjective, torusBorelFiberInclusion_eq_fiberInclusion,
    singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined _
      ((trivializationAt (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))
        b₀).toOpenPartialHomeomorph.symm (b₀, 1))),
    ← trivialization_fiberInclusion_trivializationAt hb₀, Bundle.Trivialization.fiberInclusion_eq,
    TopCat.singularCohomologyMap_comp]
  infer_instance

/-- *Integral equivariant formality of torus spaces without odd cohomology.* Let {lean}`M` be a
space with a continuous action of the torus $`T = (S^1)^{\iota}`, whose homology $`H_d(M; k)` is
projective, and finitely generated for $`d \le N`, and whose cohomology $`H^q(M; k)` vanishes in
every odd degree $`q`. Then for every family $`b(d)` of classes that is a basis of $`H^d(M; k)` for
$`d \le N` there exist lifts $`e(d)` of $`b(d)` along the fibre inclusion $`v \mapsto [x_0, v]` to
classes of the finite Borel construction $`ET_n \times_T M` for which the Leray–Hirsch map
$`(a_{d,i}) \mapsto \sum \pi^* a_{d,i} \smile e_{d,i}` from
$`\bigoplus_{d + q = m} \bigoplus_i H^q((CP^n)^{\iota}; k)` to $`H^m(ET_n \times_T M; k)` is
bijective in every degree $`m \le N`. By
{name}`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective`, the map is bijective for
any lifts. So in degrees up to {lean}`N` the equivariant cohomology is free over the cohomology of
$`(CP^n)^{\iota}`, on lifts of a basis of the cohomology of {lean}`M`. -/
theorem exists_lerayHirsch_torusBorel_bijective (N : ℕ)
    (hM : ∀ d ≤ N, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{w} k) d).obj (𝟙_ (ModuleCat.{w} k))).obj (TopCat.of M)))
    (hodd : ∀ q, Odd q → IsZero
      ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q))
    (b : ∀ d, ι' d → (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) d)
    (hb : ∀ d ≤ N, LinearIndependent k (b d) ∧ ⊤ ≤ Submodule.span k (Set.range (b d)))
    (x₀ : ET ι n) :
    ∃ e : ∀ d, ι' d → (TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d,
      (∀ d i, TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d
        (e d i) = b d i) ∧
      ∀ m ≤ N, Function.Bijective (TopCat.lerayHirsch
        (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m e) := by
  -- Restriction to the fibre is surjective; read it with the coefficients of the Leray–Hirsch map.
  have hsurj (d : ℕ) : Function.Surjective (TopCat.singularCohomologyMap
      (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := 𝟙_ (ModuleCat.{w} k))
      (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d) :=
    surjective_singularCohomologyMap_torusBorelFiberInclusion hodd x₀ d
  refine ⟨fun d i ↦ Function.surjInv (hsurj d) (b d i),
    fun d i ↦ Function.surjInv_eq (hsurj d) (b d i),
    lerayHirsch_torusBorel_bijective N hM _ x₀ fun d hd ↦ ?_⟩
  simp only [Function.surjInv_eq (hsurj d)]
  exact hb d hd

end EvenCohomology

end TauCeti.ComplexProjectiveSpace
