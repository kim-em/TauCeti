/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Circle
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Flow
public import TauCeti.Dynamics.Flow.ExitTime.Cohomology
import TauCeti.Dynamics.Flow.OmegaLimit
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting rest points in an isolating block by cup length

Let $`\phi` be a flow of $`\mathbb{R}` on a Hausdorff uniform space $`\alpha`, for instance a metric
space, and let $`P \subseteq \alpha` be a nonempty compact set on which the exit time of $`\phi`
({name}`Flow.exitTime`) is continuous, with exit set $`L`, the points of $`P` of exit time zero.
Suppose that cup product with a relative class $`u \in H^K(P, L; \Lambda)` of Alexander–Spanier
cohomology is injective on $`H^n(P; \Lambda)` in every degree $`n`, for nonzero coefficients
$`\Lambda`, and that a function $`W` continuous on the maximal invariant subset
$`S = \operatorname{Inv}(P) = \{x \mid \forall t,\ \phi(t, x) \in P\}` strictly decreases along
every nonconstant orbit in $`S`. Then the flow has at least
$`\operatorname{cl}(H^*(P; \Lambda)) + 1` rest points in $`P`, where $`\operatorname{cl}` is the cup
length ({forward}`Flow.cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq`). This is the
topological count of Conley and Zehnder, by which they find critical points of the action functional
of a Hamiltonian system inside a compact isolating block of its cut-off gradient flow.

It combines two results.

* *The injectivity lemma* ({name}`Flow.injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem`):
  restriction $`H^*(P; \Lambda) \to H^*(S; \Lambda)` is injective. Restriction preserves cup
  products, so the cup length of $`S` is at least that of $`P`
  ({name}`TauCeti.AlexanderSpanier.cupLength_le_cupLength_of_injective`), and in degree zero the
  unit class of $`P` survives on $`S`, so $`S` is nonempty
  ({name}`TauCeti.AlexanderSpanier.cohomologyOne_ne_zero_iff`).
* *The cup-length bound* ({name}`Flow.cupLength_add_one_le_encard`): the flow restricted to the
  nonempty compact invariant set $`S`, with the Lyapunov function $`W`, has at least
  $`\operatorname{cl}(H^*(S; \Lambda)) + 1` rest points.

Neither nonzero coefficients nor a nonempty $`P` can be dropped. For $`P = \emptyset` the cup
hypothesis holds and there is no rest point. The flow $`(x, y) \mapsto (x, y + t)` on the cylinder
$`(\mathbb{R} / \mathbb{Z}) \times \mathbb{R}` leaves the annulus
$`P = (\mathbb{R} / \mathbb{Z}) \times [0, 1]` through its upper circle, with continuous exit time
$`1 - y`, so the maximal invariant subset of $`P` is empty and the flow has no rest point in $`P`;
with coefficients in the zero ring every cohomology group vanishes and the cup hypothesis holds.

A map $`f \colon P \to \mathbb{R} / p\mathbb{Z}` with nonzero angle class
$`[f] \in H^1(P; \mathbb{R})` ({name}`TauCeti.AlexanderSpanier.angleClass`), for instance a map with
a continuous section ({name}`TauCeti.AlexanderSpanier.angleClass_ne_zero_of_comp_eq_id`), gives cup
length at least one, hence *two rest points* in $`P`
({forward}`Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`). In the
generating-function proof of the Poincaré–Birkhoff theorem the block is homotopy equivalent to the
product of a circle with a cube, relative to the product of the circle with the boundary of the
cube, and this count gives two critical points of the action functional.

## Main results

* {forward}`Flow.cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq`: a gradient-like flow
  has at least $`\operatorname{cl}(H^*(P; \Lambda)) + 1` rest points in a block $`P` whose
  cohomology embeds by cup product with a relative class into that of the pair $`(P, L)`.
* {forward}`Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`: when moreover
  some map of $`P` to a circle has nonzero angle class, the flow has two distinct rest points in
  $`P`.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

open CategoryTheory Set TauCeti.AlexanderSpanier

universe w u v

namespace Flow

variable {α : Type u} [UniformSpace α] [T2Space α] {ϕ : Flow ℝ α} {P : Set α}

/-- *The injectivity lemma, on the maximal invariant subset of {lean}`α`.* Restriction from
{lean}`P` to the maximal invariant subset {lean}`{x | ∀ t, ϕ t x ∈ P}`, a subset of {lean}`α`, is
injective on $`H^n(P; \Lambda)` under the hypotheses of
{name}`Flow.injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem`, which states it for the same
set seen as a subset of {lean}`P`. -/
private theorem injective_cohomologyMap_inclusion_setOf_forall_apply_mem {R : Type w}
    [CommRing R] {Λ : Type v} [Ring Λ] [Algebra R Λ] (hP : IsCompact P)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {n K : ℕ} (u : relativeCohomology R Λ L K)
    (hu : Function.Injective fun v : cohomology R P Λ n ↦
      relativeCohomologyCup R Λ L n K (n + K) rfl v u) :
    Function.Injective (cohomologyMap R Λ
      (ContinuousMap.inclusion (setOf_forall_apply_mem_subset (ϕ := ϕ) (P := P))) n).hom := by
  -- The two copies of the maximal invariant subset, in `α` and in `P`, are homeomorphic.
  let S : Set α := {x | ∀ t, ϕ t x ∈ P}
  let S' : Set P := {x | ∀ t, ϕ t x ∈ P}
  let e : C(S, S') :=
    ⟨fun x ↦ ⟨⟨x, setOf_forall_apply_mem_subset x.property⟩, x.property⟩, by fun_prop⟩
  let e' : C(S', S) := ⟨fun x ↦ ⟨x, x.property⟩, by fun_prop⟩
  have hinj : Function.Injective (cohomologyMap R Λ e n).hom :=
    injective_cohomologyMap_of_comp_eq_id (g := e') (ContinuousMap.ext fun _ ↦ rfl) n
  have hfac : ContinuousMap.inclusion (setOf_forall_apply_mem_subset (ϕ := ϕ) (P := P)) =
      (ContinuousMap.subtypeVal S').comp e :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hfac, cohomologyMap_comp, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact hinj.comp (injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem hP hτ hL u hu)

/-- *The Conley–Zehnder count of rest points.* Let {lean}`P` be a nonempty compact subset of a
Hausdorff uniform space, for instance of a metric space, on which the exit time of a flow is
continuous, and let {lean}`L` be the set of points of {lean}`P` of exit time zero. Suppose that cup
product with a class $`u \in H^K(P, L; \Lambda)` is injective on $`H^n(P; \Lambda)` for every $`n`,
for nonzero coefficients {lean}`Λ`, and that a function {lean}`W` continuous on the maximal
invariant subset of {lean}`P` strictly decreases along every nonconstant orbit in it. Then the flow
has at least $`\operatorname{cl}(H^*(P; \Lambda)) + 1` rest points in {lean}`P`, for the cup length
$`\operatorname{cl}` of Alexander–Spanier cohomology. -/
theorem cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq {R : Type w} [CommRing R]
    {Λ : Type v} [Ring Λ] [Algebra R Λ] [Nontrivial Λ] (hP : IsCompact P) (hPne : P.Nonempty)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {K : ℕ} (u : relativeCohomology R Λ L K)
    (hu : ∀ n, Function.Injective fun v : cohomology R P Λ n ↦
      relativeCohomologyCup R Λ L n K (n + K) rfl v u)
    {W : α → ℝ} (hWc : ContinuousOn W {x | ∀ t, ϕ t x ∈ P})
    (hW : ∀ x, (∀ t, ϕ t x ∈ P) → ∀ t, 0 < t → ϕ t x ≠ x → W (ϕ t x) < W x) :
    cupLength R P Λ + 1 ≤ {x ∈ P | ∀ t, ϕ t x = x}.encard := by
  set S : Set α := {x | ∀ t, ϕ t x ∈ P}
  have hSP : S ⊆ P := setOf_forall_apply_mem_subset
  have hS : IsInvariant ϕ S := isInvariant_setOf_forall_apply_mem
  have : CompactSpace S := isCompact_iff_compactSpace.1
    (hP.of_isClosed_subset (isClosed_setOf_forall_apply_mem hP.isClosed) hSP)
  let ι : C(S, P) := ContinuousMap.inclusion hSP
  have hinj (n : ℕ) : Function.Injective (cohomologyMap R Λ ι n).hom :=
    injective_cohomologyMap_inclusion_setOf_forall_apply_mem hP hτ hL u (hu n)
  -- The unit class of the nonempty set `P` survives on `S`, so `S` is nonempty.
  have : Nonempty S := by
    have : Nonempty P := hPne.to_subtype
    rw [← cohomologyOne_ne_zero_iff (R := R) (Λ := Λ), ← cohomologyMap_cohomologyOne ι]
    exact (map_ne_zero_iff _ (hinj 0)).2 (cohomologyOne_ne_zero_iff.2 ‹_›)
  -- The cup-length bound for the flow on `S`, with rest points sent injectively into `P`.
  calc cupLength R P Λ + 1 ≤ cupLength R S Λ + 1 := by
        gcongr
        exact cupLength_le_cupLength_of_injective ι fun d _ ↦ hinj d
    _ ≤ {x | ∀ t, ϕ.restrict hS t x = x}.encard :=
        cupLength_add_one_le_encard (R := R) (Λ := Λ) hWc.domRestrict fun (x : S) t ht hne ↦
          hW x x.property t ht fun h ↦ hne (Subtype.ext h)
    _ = (Subtype.val '' {x | ∀ t, ϕ.restrict hS t x = x}).encard :=
        (Subtype.val_injective.injOn.encard_image).symm
    _ ≤ {x ∈ P | ∀ t, ϕ t x = x}.encard := by
        refine encard_le_encard ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hSP x.property, fun t ↦ congrArg Subtype.val (hx t)⟩

/-- *Two rest points in an isolating block over a circle.* Under the hypotheses of
{name}`Flow.cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq` with real coefficients, if
some continuous map $`f \colon P \to \mathbb{R} / p\mathbb{Z}` has nonzero angle class
$`[f] \in H^1(P; \mathbb{R})`, then the flow has at least two rest points in {lean}`P`. -/
theorem two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero {R : Type w}
    [CommRing R] [Algebra R ℝ] (hP : IsCompact P) (hPne : P.Nonempty)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {K : ℕ} (u : relativeCohomology R ℝ L K)
    (hu : ∀ n, Function.Injective fun v : cohomology R P ℝ n ↦
      relativeCohomologyCup R ℝ L n K (n + K) rfl v u)
    {W : α → ℝ} (hWc : ContinuousOn W {x | ∀ t, ϕ t x ∈ P})
    (hW : ∀ x, (∀ t, ϕ t x ∈ P) → ∀ t, 0 < t → ϕ t x ≠ x → W (ϕ t x) < W x)
    {p : ℝ} [Fact (0 < p)] {f : C(P, AddCircle p)} (hf : angleClass R f ≠ 0) :
    2 ≤ {x ∈ P | ∀ t, ϕ t x = x}.encard :=
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ cupLength R P ℝ + 1 := by
        gcongr
        exact one_le_cupLength_of_ne_zero one_ne_zero hf
    _ ≤ _ := cupLength_add_one_le_encard_setOf_mem_and_forall_apply_eq hP hPne hτ hL u hu hWc hW

end Flow
