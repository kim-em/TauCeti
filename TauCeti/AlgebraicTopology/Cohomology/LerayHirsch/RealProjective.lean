/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
public import TauCeti.Topology.VectorBundle.Projectivization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray–Hirsch theorem for bundles with fibre $`RP^N`

Let $`p : E \longrightarrow B` be a map with fibre the real projective space $`RP^N`, trivial over
the members of a finite open cover of $`B`, and let $`a \in H^1(E; \mathbb{F}_2)` be a class whose
restriction to every fibre $`p^{-1}(x)` spans $`H^1(p^{-1}(x); \mathbb{F}_2)`; for $`N \ge 1` this
group is $`\mathbb{F}_2`, and the condition says that the restriction is the nonzero class. Then
every class of $`E` is uniquely a sum $`\sum_{d \le N} p^* b_d \smile a^d` with
$`b_d \in H^{n - d}(B; \mathbb{F}_2)`: the Leray–Hirsch map of the classes $`1, a, \ldots, a^N` is
bijective in every degree
({forward}`TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations`). So
$`H^*(E; \mathbb{F}_2)` is a free module over $`H^*(B; \mathbb{F}_2)` on $`1, a, \ldots, a^N`
(Hatcher, _Vector Bundles and K-Theory_, §3.1, and _Algebraic Topology_, Theorem 4D.1).

This is the case of the general theorem {name}`TopCat.lerayHirsch_bijective_of_trivializations` in
which the classes are the cup powers of a single class of degree one. Its fibre hypothesis holds by
the computation of the mod $`2` cohomology ring of $`RP^N`,
$`H^*(RP^N; \mathbb{F}_2) = \mathbb{F}_2[a] / (a^{N + 1})`
({name}`TauCeti.RealProjectiveSpace.singularCohomologyAlgEquiv`): on the fibre over a point $`x`,
the powers of the restriction of $`a` are the restrictions of the powers $`a^d`, since pullback is a
ring homomorphism of cohomology rings ({name}`TopCat.singularCohomologyMap_singularCohomologyPow`),
and they are nonzero, hence span the one-dimensional groups $`H^d(RP^N; \mathbb{F}_2)`, for
$`d \le N` ({name}`TauCeti.RealProjectiveSpace.span_singularCohomologyPow_eq_top`), while these
groups vanish for $`d > N`. The homology of $`RP^N` is finite-dimensional in every degree, since
$`RP^N` is a finite CW complex, which is the finiteness hypothesis of the general theorem.

In particular the pullback $`p^* : H^n(B; \mathbb{F}_2) \to H^n(E; \mathbb{F}_2)` is injective, as
the Leray–Hirsch map on the summand of $`a^0 = 1`
({forward}`TopCat.injective_singularCohomologyMap_of_trivializations_realProjectiveSpace`).

For the real projectivization $`P(E)` ({name}`TauCeti.ProjectiveBundle`) of a vector bundle $`E` of
rank $`N + 1` with fibre inner products over a compact base, the fibres are $`RP^N` and finitely
many trivializations cover, so both statements hold for every such class
$`a \in H^1(P(E); \mathbb{F}_2)`
({forward}`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_bijective`,
{forward}`TauCeti.ProjectiveBundle.injective_singularCohomologyMap_projHom`). With $`a` the first
Stiefel–Whitney class of the tautological line bundle, this is the basis $`1, a, \ldots, a^N` of
$`H^*(P(E); \mathbb{F}_2)` over $`H^*(B; \mathbb{F}_2)` from which the Stiefel–Whitney classes of
$`E` are defined (Hatcher, _Vector Bundles and K-Theory_, §3.1); that class is not constructed here,
and the theorems apply to any class restricting to the generator on the fibres.

## Main results

* {forward}`TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations`: the Leray–Hirsch
  theorem for a bundle with fibre $`RP^N` and a finite trivializing cover, with the classes
  $`1, a, \ldots, a^N`.
* {forward}`TopCat.injective_singularCohomologyMap_of_trivializations_realProjectiveSpace`: pullback
  to such a bundle is injective.
* {forward}`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_bijective`,
  {forward}`TauCeti.ProjectiveBundle.injective_singularCohomologyMap_projHom`: the same for the real
  projectivization of a vector bundle over a compact base.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.D, Theorem 4D.1 (the Leray–Hirsch theorem), and Section 3.2, Theorem 3.12 (the
  cohomology ring of $`RP^N`).
* A. Hatcher, [_Vector Bundles and K-Theory_](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (Stiefel–Whitney classes through the projective bundle).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Module

namespace TopCat

open TauCeti

variable {E B : TopCat.{0}} {p : E ⟶ B} {N : ℕ}

/-- *The Leray–Hirsch theorem for a bundle with fibre $`RP^N`.* Let $`p : E \longrightarrow B` have
finitely many trivializations $`t(i)`, $`i \in s`, with model fibre $`RP^N`, whose base sets cover
{lean}`B`, and let $`a \in H^1(E; \mathbb{F}_2)` restrict on every fibre $`p^{-1}(x)` to a class
spanning $`H^1(p^{-1}(x); \mathbb{F}_2)`. Then the Leray–Hirsch map of the classes
$`1, a, \ldots, a^N`, one class $`a^d` in each degree $`d \le N`,
$`\bigoplus_{d \le N} H^{n - d}(B; \mathbb{F}_2) \longrightarrow H^n(E; \mathbb{F}_2)`,
$`(b_d) \mapsto \sum p^* b_d \smile a^d`, is bijective in every degree {lean}`n`. -/
theorem lerayHirsch_singularCohomologyPow_bijective_of_trivializations {κ : Type*}
    (s : Finset κ) (t : κ → Bundle.Trivialization (TopCat.of (RealProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (a : E.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1)
    (ha : ∀ x, Submodule.span (ZMod 2) {TopCat.singularCohomologyMap (p.fiberι x) 1 a} = ⊤)
    (n : ℕ) :
    Function.Bijective (lerayHirsch p n
      fun d (_ : {_u : Unit // d ≤ N}) ↦ singularCohomologyPow a d (mul_one d)) := by
  refine lerayHirsch_bijective_of_trivializations _ s t hcover n
    (fun d _ ↦ finite_singularHomology_of_finiteCWType (RealProjectiveSpace N) _ d)
    (fun i _ x hx d _ ↦ ?_) n le_rfl
  -- On the fibre over `x`, the class `a` restricts to a generator `b` of `H¹(RPᴺ; 𝔽₂)`.
  set b : RealProjectiveSpace.ModTwoCohomology N 1 :=
    TopCat.singularCohomologyMap ((t i).fiberInclusion hx) 1 a with hb_def
  have hb : Submodule.span (ZMod 2) {b} = ⊤ :=
    span_singularCohomologyMap_fiberInclusion_eq_top (t i) hx (ha x)
  simp only [singularCohomologyMap_singularCohomologyPow, ← hb_def]
  by_cases hd : d ≤ N
  · have : Nonempty {_u : Unit // d ≤ N} := ⟨⟨(), hd⟩⟩
    refine ⟨(linearIndependent_subsingleton_index_iff _).2 fun _ ↦
      RealProjectiveSpace.singularCohomologyPow_ne_zero hb hd, ?_⟩
    rw [Set.range_const, RealProjectiveSpace.span_singularCohomologyPow_eq_top hb hd]
  · have : IsEmpty {_u : Unit // d ≤ N} := ⟨fun u ↦ hd u.property⟩
    exact ⟨linearIndependent_empty_type, fun y _ ↦ by
      rw [RealProjectiveSpace.ModTwoCohomology.eq_zero_of_lt (Nat.lt_of_not_le hd) y]
      exact Submodule.zero_mem _⟩

/-- *Pullback along a bundle with fibre $`RP^N` is injective.* Under the hypotheses of
{name}`TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations`, the pullback
$`p^* : H^n(B; \mathbb{F}_2) \to H^n(E; \mathbb{F}_2)` is injective in every degree: it is the
Leray–Hirsch map on the summand of the class $`a^0 = 1`
({name}`TopCat.injective_singularCohomologyMap_of_injective_lerayHirsch`). -/
theorem injective_singularCohomologyMap_of_trivializations_realProjectiveSpace {κ : Type*}
    (s : Finset κ) (t : κ → Bundle.Trivialization (TopCat.of (RealProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (a : E.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1)
    (ha : ∀ x, Submodule.span (ZMod 2) {TopCat.singularCohomologyMap (p.fiberι x) 1 a} = ⊤)
    (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) p n) :=
  injective_singularCohomologyMap_of_injective_lerayHirsch p n _ ⟨(), Nat.zero_le N⟩
    (singularCohomologyPow_zero a)
    (lerayHirsch_singularCohomologyPow_bijective_of_trivializations s t hcover a ha n).1

end TopCat

namespace TauCeti.ProjectiveBundle

open Bundle
open scoped LinearAlgebra.Projectivization

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [hV : Fact (finrank ℝ V = finrank ℝ F)]

/-- *The Leray–Hirsch theorem for the real projectivization of a vector bundle.* Let {lean}`E` be a
real vector bundle of rank $`N + 1` with fibre inner products over a compact base {lean}`B`, and
$`P(E)` its projectivization, with projection $`\pi`. If $`a \in H^1(P(E); \mathbb{F}_2)` restricts
on every fibre $`\pi^{-1}(x) \cong RP^N` to a class spanning $`H^1(\pi^{-1}(x); \mathbb{F}_2)`, then
every class of $`P(E)` is uniquely a sum $`\sum_{d \le N} \pi^* b_d \smile a^d` with
$`b_d \in H^{n - d}(B; \mathbb{F}_2)`: the Leray–Hirsch map of the classes $`1, a, \ldots, a^N` is
bijective in every degree {lean}`n`. -/
theorem lerayHirsch_singularCohomologyPow_bijective [CompactSpace B] {N : ℕ}
    (hN : finrank ℝ F = N + 1)
    (a : (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1)
    (ha : ∀ x, Submodule.span (ZMod 2)
      {TopCat.singularCohomologyMap ((projHom ℝ F E V).fiberι x) 1 a} = ⊤)
    (n : ℕ) :
    Function.Bijective (TopCat.lerayHirsch (projHom ℝ F E V) n
      fun d (_ : {_u : Unit // d ≤ N}) ↦ TopCat.singularCohomologyPow a d (mul_one d)) := by
  -- `ℙ ℝ V ≅ RPᴺ`, through a linear isomorphism `V ≃ ℝᴺ⁺¹`.
  obtain ⟨s, t, hcover⟩ := FiberBundle.exists_finset_biUnion_baseSet_eq_univ
    (E := ProjectiveBundle ℝ F E V)
    (RealProjectiveSpace.homeomorphProjectivizationOfFinrankEq (hV.out.trans hN)).symm
  exact TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations s t hcover a ha n

/-- *Pullback to the real projectivization is injective.* Under the hypotheses of
{name}`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_bijective`, the pullback
$`\pi^* : H^n(B; \mathbb{F}_2) \to H^n(P(E); \mathbb{F}_2)` along the projection of $`P(E)` is
injective in every degree. -/
theorem injective_singularCohomologyMap_projHom [CompactSpace B] {N : ℕ}
    (hN : finrank ℝ F = N + 1)
    (a : (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1)
    (ha : ∀ x, Submodule.span (ZMod 2)
      {TopCat.singularCohomologyMap ((projHom ℝ F E V).fiberι x) 1 a} = ⊤)
    (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (projHom ℝ F E V) n) :=
  TopCat.injective_singularCohomologyMap_of_injective_lerayHirsch _ n _ ⟨(), Nat.zero_le N⟩
    (TopCat.singularCohomologyPow_zero a)
    (lerayHirsch_singularCohomologyPow_bijective hN a ha n).1

end TauCeti.ProjectiveBundle
