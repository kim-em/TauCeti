/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiveLemma
public import TauCeti.Algebra.Module.ZMod.Extend
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate's duality maps along a short exact sequence

Let $`G` be a topological group, let $`N` be a discrete $`G`-module, and for a finite discrete
$`G`-module $`M` write $`M' = \operatorname{InternalHom}(G, M, N)` for its dual and
$`\alpha_i : H^i(G, M) \to \operatorname{Hom}(H^{2-i}(G, M'), H^2(G, N))`, $`i = 0, 1, 2`, for
Tate's duality maps ({name}`TauCeti.ContCohomology.dualityMap0`,
{forward_lean (ns := TauCeti.ContCohomology.DiscreteShortExact)}`dualityMap1`,
{forward_lean (ns := TauCeti.ContCohomology.DiscreteShortExact)}`dualityMap2`). This file compares
the duality maps of the three terms of a short exact sequence $`0 \to A \to B \to C \to 0` of finite
discrete $`G`-modules. The compatibilities with the connecting maps
({forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_explicitDelta0)}`dualityMap1_explicitDelta0`,
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap2_explicitDelta1)}`dualityMap2_explicitDelta1`)
need only the dual sequence
{name (full := TauCeti.ContCohomology.DiscreteShortExact.dual)}`DiscreteShortExact.dual`, hence only
the extension hypothesis that precomposition with the inclusion is surjective; the four lemmas
assume in addition that the sequence is killed by a natural number $`n` and that $`H^2(G, N)`
satisfies Baer's criterion over $`\mathbb{Z}/n\mathbb{Z}`, which makes the
$`\operatorname{Hom}(-, H^2(G, N))`-dual bottom row exact ({name}`Function.Exact.compHom'_of_baer`).
For the coefficient system $`N = I(\chi)/p^i` of a Demushkin group and $`n = p^i`, the group
$`H^2(G, N)` is $`\mathbb{Z}/p^i`, which is self-injective; for $`n = p` prime and
$`N = \mathbb{F}_p`, it is an $`\mathbb{F}_p`-vector space.

The long exact cohomology sequence of $`S` and the $`\operatorname{Hom}(-, H^2(G, N))`-dual of the
long exact sequence of the dual sequence $`0 \to C' \to B' \to A' \to 0` form a ladder

```
H⁰(A) → H⁰(B) → H⁰(C) → H¹(A) → H¹(B) → H¹(C) → H²(A) → H²(B) → H²(C)
  ↓α₀     ↓α₀     ↓α₀     ↓α₁     ↓α₁     ↓α₁     ↓α₂     ↓α₂     ↓α₂
H²(A')ᵛ → H²(B')ᵛ → H²(C')ᵛ → H¹(A')ᵛ → H¹(B')ᵛ → H¹(C')ᵛ → H⁰(A')ᵛ → H⁰(B')ᵛ → H⁰(C')ᵛ
```

whose squares commute, up to the Leibniz sign in the square at $`\delta^0`, by the naturality of the
duality maps in the module
({name (full := TauCeti.ContCohomology.dualityMap0_explicitCoeff0)}`dualityMap0_explicitCoeff0`,
{name (full := TauCeti.ContCohomology.dualityMap1_explicitCoeff1)}`dualityMap1_explicitCoeff1`,
{name (full := TauCeti.ContCohomology.dualityMap2_explicitCoeff2)}`dualityMap2_explicitCoeff2` in
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic`) and their
compatibility with the connecting maps
({forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_explicitDelta0)}`DiscreteShortExact.dualityMap1_explicitDelta0`,
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap2_explicitDelta1)}`DiscreteShortExact.dualityMap2_explicitDelta1`).
The bottom row is exact because $`\operatorname{Hom}(-, H^2(G, N))` is exact on groups killed by
$`n` when $`H^2(G, N)` is a Baer $`\mathbb{Z}/n\mathbb{Z}`-module
({name}`Function.Exact.compHom'_of_baer`). The four lemmas then give the dévissage steps of Tate's
duality argument (Serre's exposé, §9.1): from $`\alpha_0` surjective, $`\alpha_1` bijective and
$`\alpha_2` injective on $`A` and on $`C`, the same follows on $`B`
({forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap0_surjective)}`DiscreteShortExact.dualityMap0_surjective`,
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_injective)}`DiscreteShortExact.dualityMap1_injective`,
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_surjective)}`DiscreteShortExact.dualityMap1_surjective`,
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap2_injective)}`DiscreteShortExact.dualityMap2_injective`).
Read the other way, they are the steps of dimension shifting: for $`i = 0, 1`, if $`\alpha_i` is
surjective on $`B` and $`\alpha_{i+1}` is injective on $`B`, injectivity of $`\alpha_i` on $`C`
gives injectivity of $`\alpha_{i+1}` on $`A`
({forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_injective_left)}`DiscreteShortExact.dualityMap1_injective_left`,
{forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap2_injective_left)}`DiscreteShortExact.dualityMap2_injective_left`).
Finally, the injectivity of $`\alpha_0` on $`C` follows from that of $`\alpha_1` on $`A` when
$`H^0(G, B) \to H^0(G, C)` vanishes
({forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap0_injective_of_explicitCoeff0_eq_zero)}`DiscreteShortExact.dualityMap0_injective_of_explicitCoeff0_eq_zero`),
with no hypothesis on $`H^2(G, N)` beyond the extension hypothesis of the dual sequence.

## Main results

* {forward}`TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_explicitDelta0`,
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap2_explicitDelta1)}`DiscreteShortExact.dualityMap2_explicitDelta1`:
  the duality maps against the connecting maps of a short exact sequence and of its dual.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.dualityMap0_surjective`,
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_injective)}`DiscreteShortExact.dualityMap1_injective`,
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_surjective)}`DiscreteShortExact.dualityMap1_surjective`,
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap2_injective)}`DiscreteShortExact.dualityMap2_injective`:
  the four lemmas along a short exact sequence killed by $`n`, for $`H^2(G, N)` a Baer
  $`\mathbb{Z}/n\mathbb{Z}`-module.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_injective_left`,
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap2_injective_left)}`DiscreteShortExact.dualityMap2_injective_left`:
  the four lemmas concluding injectivity on the submodule $`A`, the steps of dimension shifting.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.dualityMap0_injective_of_explicitCoeff0_eq_zero`:
  injectivity of $`\alpha_0` from a sequence whose map on invariants vanishes.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.1.
-/

public section

namespace TauCeti.ContCohomology

universe uG uN uA uB uC

section ConnectingMaps

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
  {B : Type uB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] [Finite B]
  {C : Type uC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C] [Finite C]
  (S : DiscreteShortExact G A B C)
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  (hsurj : Function.Surjective (InternalHom.precomp G S.inclDistribMulActionHom (N := N)))

/-- $`\alpha_1(\delta^0(x))(b) = -\alpha_0(x)(\delta^1(b))` for the connecting maps of {lean}`S` and
of its dual sequence. -/
theorem DiscreteShortExact.dualityMap1_explicitDelta0 (x : H0 G C)
    (b : H1 G (InternalHom G A N)) :
    dualityMap1 G A N (S.explicitDelta0 x) b =
      -dualityMap0 G C N x ((S.dual N hsurj).explicitDelta1 b) := by
  rw [dualityMap1_eq_neg_explicitDualityPairing11, dualityMap0_eq_explicitDualityPairing20,
    explicitDualityPairing20_explicitDelta1_dual_eq_explicitDualityPairing11_explicitDelta0]

omit [Finite A] in
/-- $`\alpha_2(\delta^1(x))(b) = \alpha_1(x)(\delta^0(b))` for the connecting maps of {lean}`S` and
of its dual sequence. -/
theorem DiscreteShortExact.dualityMap2_explicitDelta1 (x : H1 G C)
    (b : H0 G (InternalHom G A N)) :
    dualityMap2 G A N (S.explicitDelta1 x) b =
      dualityMap1 G C N x ((S.dual N hsurj).explicitDelta0 b) := by
  rw [dualityMap2_eq_explicitDualityPairing02, dualityMap1_eq_neg_explicitDualityPairing11,
    explicitDualityPairing11_explicitDelta0_dual_eq_neg_explicitDualityPairing02_explicitDelta1,
    neg_neg]

end ConnectingMaps

section FourLemma

/-! ### The four lemmas

The sign in the square at $`\delta^0` is absorbed by negating the vertical map at the end of the
four-term ladder that contains it, which changes neither injectivity nor surjectivity. -/

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
  {B : Type uB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] [Finite B]
  {C : Type uC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C] [Finite C]
  (S : DiscreteShortExact G A B C)
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  (hsurj : Function.Surjective (InternalHom.precomp G S.inclDistribMulActionHom (N := N)))
  {n : ℕ} (hB : ∀ b : B, n • b = 0) [Module (ZMod n) (H2 G N)]
  (hH2 : Module.Baer (ZMod n) (H2 G N))

include S hsurj hB hH2

/-- *The first four lemma for $`\alpha_1`.* If $`\alpha_0(C)` is surjective and $`\alpha_1(A)`,
$`\alpha_1(C)` are injective, then $`\alpha_1(B)` is injective. -/
theorem DiscreteShortExact.dualityMap1_injective (h₀C : Function.Surjective (dualityMap0 G C N))
    (h₁A : Function.Injective (dualityMap1 G A N)) (h₁C : Function.Injective (dualityMap1 G C N)) :
    Function.Injective (dualityMap1 G B N) := by
  refine AddMonoidHom.injective_of_surjective_of_injective_of_injective S.explicitDelta0
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology)
    (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology)
    (S.dual N hsurj).explicitDelta1.compHom'
    (explicitCoeff1 G (InternalHom G B N) (S.dual N hsurj).projDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (explicitCoeff1 G (InternalHom G C N) (S.dual N hsurj).inclDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (-dualityMap0 G C N) (dualityMap1 G A N) (dualityMap1 G B N) (dualityMap1 G C N) ?_ ?_ ?_
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H1A.symm)
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H1B.symm)
    ((AddMonoidHom.exact_iff.2 (S.dual N hsurj).explicitLongExact_H1C.symm).compHom'_of_baer hH2
      (nsmul_H2_eq_zero (InternalHom.nsmul_eq_zero_of_domain (S.nsmul_eq_zero_right hB))))
    (fun y => by
      obtain ⟨x, hx⟩ := h₀C (-y)
      exact ⟨x, by rw [AddMonoidHom.neg_apply, hx]; exact neg_neg y⟩) h₁A h₁C
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.compHom'_apply_apply]
    rw [S.dualityMap1_explicitDelta0 hsurj]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap1_explicitCoeff1, DiscreteShortExact.dual_projDistribMulActionHom]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap1_explicitCoeff1, DiscreteShortExact.dual_inclDistribMulActionHom]

/-- *The second four lemma for $`\alpha_1`.* If $`\alpha_1(A)`, $`\alpha_1(C)` are surjective and
$`\alpha_2(A)` is injective, then $`\alpha_1(B)` is surjective. -/
theorem DiscreteShortExact.dualityMap1_surjective (h₁A : Function.Surjective (dualityMap1 G A N))
    (h₁C : Function.Surjective (dualityMap1 G C N)) (h₂A : Function.Injective (dualityMap2 G A N)) :
    Function.Surjective (dualityMap1 G B N) := by
  refine AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology)
    (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology) S.explicitDelta1
    (explicitCoeff1 G (InternalHom G B N) (S.dual N hsurj).projDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (explicitCoeff1 G (InternalHom G C N) (S.dual N hsurj).inclDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (S.dual N hsurj).explicitDelta0.compHom'
    (dualityMap1 G A N) (dualityMap1 G B N) (dualityMap1 G C N) (dualityMap2 G A N) ?_ ?_ ?_
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H1C.symm)
    ((AddMonoidHom.exact_iff.2 (S.dual N hsurj).explicitLongExact_H1B.symm).compHom'_of_baer hH2
      (nsmul_H1_eq_zero (InternalHom.nsmul_eq_zero_of_domain (S.nsmul_eq_zero_left hB))))
    ((AddMonoidHom.exact_iff.2 (S.dual N hsurj).explicitLongExact_H1A.symm).compHom'_of_baer hH2
      (nsmul_H1_eq_zero (InternalHom.nsmul_eq_zero_of_domain hB))) h₁A h₁C h₂A
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap1_explicitCoeff1, DiscreteShortExact.dual_projDistribMulActionHom]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap1_explicitCoeff1, DiscreteShortExact.dual_inclDistribMulActionHom]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [S.dualityMap2_explicitDelta1 hsurj]

/-- *The four lemma for $`\alpha_0`.* If $`\alpha_0(A)`, $`\alpha_0(C)` are surjective and
$`\alpha_1(A)` is injective, then $`\alpha_0(B)` is surjective. -/
theorem DiscreteShortExact.dualityMap0_surjective (h₀A : Function.Surjective (dualityMap0 G A N))
    (h₀C : Function.Surjective (dualityMap0 G C N)) (h₁A : Function.Injective (dualityMap1 G A N)) :
    Function.Surjective (dualityMap0 G B N) := by
  refine AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
    (explicitCoeff0 G A S.inclDistribMulActionHom) (explicitCoeff0 G B S.projDistribMulActionHom)
    S.explicitDelta0
    (explicitCoeff2 G (InternalHom G B N) (S.dual N hsurj).projDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (explicitCoeff2 G (InternalHom G C N) (S.dual N hsurj).inclDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (S.dual N hsurj).explicitDelta1.compHom'
    (dualityMap0 G A N) (dualityMap0 G B N) (dualityMap0 G C N) (-dualityMap1 G A N) ?_ ?_ ?_
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H0C.symm)
    ((AddMonoidHom.exact_iff.2 (S.dual N hsurj).explicitLongExact_H2B.symm).compHom'_of_baer hH2
      (nsmul_H2_eq_zero (InternalHom.nsmul_eq_zero_of_domain (S.nsmul_eq_zero_left hB))))
    ((AddMonoidHom.exact_iff.2 (S.dual N hsurj).explicitLongExact_H2A.symm).compHom'_of_baer hH2
      (nsmul_H2_eq_zero (InternalHom.nsmul_eq_zero_of_domain hB))) h₀A h₀C
    (fun a a' h => h₁A (neg_inj.1 h))
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap0_explicitCoeff0, DiscreteShortExact.dual_projDistribMulActionHom]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap0_explicitCoeff0, DiscreteShortExact.dual_inclDistribMulActionHom]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.compHom'_apply_apply]
    rw [S.dualityMap1_explicitDelta0 hsurj, neg_neg]

omit [Finite A] in
/-- *The four lemma for $`\alpha_2`.* If $`\alpha_1(C)` is surjective and $`\alpha_2(A)`,
$`\alpha_2(C)` are injective, then $`\alpha_2(B)` is injective. -/
theorem DiscreteShortExact.dualityMap2_injective (h₁C : Function.Surjective (dualityMap1 G C N))
    (h₂A : Function.Injective (dualityMap2 G A N)) (h₂C : Function.Injective (dualityMap2 G C N)) :
    Function.Injective (dualityMap2 G B N) := by
  refine AddMonoidHom.injective_of_surjective_of_injective_of_injective S.explicitDelta1
    (explicitCoeff2 G A S.inclDistribMulActionHom continuous_of_discreteTopology)
    (explicitCoeff2 G B S.projDistribMulActionHom continuous_of_discreteTopology)
    (S.dual N hsurj).explicitDelta0.compHom'
    (explicitCoeff0 G (InternalHom G B N) (S.dual N hsurj).projDistribMulActionHom).compHom'
    (explicitCoeff0 G (InternalHom G C N) (S.dual N hsurj).inclDistribMulActionHom).compHom'
    (dualityMap1 G C N) (dualityMap2 G A N) (dualityMap2 G B N) (dualityMap2 G C N) ?_ ?_ ?_
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H2A.symm)
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H2B.symm)
    ((AddMonoidHom.exact_iff.2 (S.dual N hsurj).explicitLongExact_H0C.symm).compHom'_of_baer hH2
      (nsmul_H1_eq_zero (InternalHom.nsmul_eq_zero_of_domain (S.nsmul_eq_zero_right hB))))
    h₁C h₂A h₂C
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [S.dualityMap2_explicitDelta1 hsurj]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap2_explicitCoeff2, DiscreteShortExact.dual_projDistribMulActionHom]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap2_explicitCoeff2, DiscreteShortExact.dual_inclDistribMulActionHom]

/-- *The four lemma for $`\alpha_1` on the submodule.* If $`\alpha_0(B)` is surjective and
$`\alpha_0(C)`, $`\alpha_1(B)` are injective, then $`\alpha_1(A)` is injective. This is the step of
dimension shifting that reads the duality of {lean}`A` off that of a module {lean}`B` containing it.
-/
theorem DiscreteShortExact.dualityMap1_injective_left
    (h₀B : Function.Surjective (dualityMap0 G B N)) (h₀C : Function.Injective (dualityMap0 G C N))
    (h₁B : Function.Injective (dualityMap1 G B N)) : Function.Injective (dualityMap1 G A N) := by
  refine AddMonoidHom.injective_of_surjective_of_injective_of_injective
    (explicitCoeff0 G B S.projDistribMulActionHom) S.explicitDelta0
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology)
    (explicitCoeff2 G (InternalHom G C N) (S.dual N hsurj).inclDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (S.dual N hsurj).explicitDelta1.compHom'
    (explicitCoeff1 G (InternalHom G B N) (S.dual N hsurj).projDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (-dualityMap0 G B N) (-dualityMap0 G C N) (dualityMap1 G A N) (dualityMap1 G B N) ?_ ?_ ?_
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H0C.symm)
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H1A.symm)
    ((AddMonoidHom.exact_iff.2 (S.dual N hsurj).explicitLongExact_H2A.symm).compHom'_of_baer hH2
      (nsmul_H2_eq_zero (InternalHom.nsmul_eq_zero_of_domain hB)))
    (fun y => by
      obtain ⟨x, hx⟩ := h₀B (-y)
      exact ⟨x, by rw [AddMonoidHom.neg_apply, hx]; exact neg_neg y⟩)
    (fun a a' h => h₀C (neg_inj.1 h)) h₁B
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap0_explicitCoeff0, DiscreteShortExact.dual_inclDistribMulActionHom]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.compHom'_apply_apply]
    rw [S.dualityMap1_explicitDelta0 hsurj]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap1_explicitCoeff1, DiscreteShortExact.dual_projDistribMulActionHom]

omit [Finite A] in
/-- *The four lemma for $`\alpha_2` on the submodule.* If $`\alpha_1(B)` is surjective and
$`\alpha_1(C)`, $`\alpha_2(B)` are injective, then $`\alpha_2(A)` is injective. This is the step of
dimension shifting that reads the duality of {lean}`A` off that of a module {lean}`B` containing it.
-/
theorem DiscreteShortExact.dualityMap2_injective_left
    (h₁B : Function.Surjective (dualityMap1 G B N)) (h₁C : Function.Injective (dualityMap1 G C N))
    (h₂B : Function.Injective (dualityMap2 G B N)) : Function.Injective (dualityMap2 G A N) := by
  refine AddMonoidHom.injective_of_surjective_of_injective_of_injective
    (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology)
    S.explicitDelta1
    (explicitCoeff2 G A S.inclDistribMulActionHom continuous_of_discreteTopology)
    (explicitCoeff1 G (InternalHom G C N) (S.dual N hsurj).inclDistribMulActionHom
      continuous_of_discreteTopology).compHom'
    (S.dual N hsurj).explicitDelta0.compHom'
    (explicitCoeff0 G (InternalHom G B N) (S.dual N hsurj).projDistribMulActionHom).compHom'
    (dualityMap1 G B N) (dualityMap1 G C N) (dualityMap2 G A N) (dualityMap2 G B N) ?_ ?_ ?_
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H1C.symm)
    (AddMonoidHom.exact_iff.2 S.explicitLongExact_H2A.symm)
    ((AddMonoidHom.exact_iff.2 (S.dual N hsurj).explicitLongExact_H1A.symm).compHom'_of_baer hH2
      (nsmul_H1_eq_zero (InternalHom.nsmul_eq_zero_of_domain hB))) h₁B h₁C h₂B
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap1_explicitCoeff1, DiscreteShortExact.dual_inclDistribMulActionHom]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [S.dualityMap2_explicitDelta1 hsurj]
  · refine AddMonoidHom.ext fun x => AddMonoidHom.ext fun b => ?_
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom'_apply_apply]
    rw [dualityMap2_explicitCoeff2, DiscreteShortExact.dual_projDistribMulActionHom]

omit hB hH2 in
/-- *Injectivity of $`\alpha_0` from a co-effacing sequence.* If $`H^0(G, B) \to H^0(G, C)` is zero
and $`\alpha_1(A)` is injective, then $`\alpha_0(C)` is injective: a class of $`H^0(G, C)` killed by
$`\alpha_0` has a connecting image killed by $`\alpha_1`, hence zero, and $`\delta^0` is injective
on $`H^0(G, C)`. -/
theorem DiscreteShortExact.dualityMap0_injective_of_explicitCoeff0_eq_zero
    (h : explicitCoeff0 G B S.projDistribMulActionHom = 0)
    (h₁A : Function.Injective (dualityMap1 G A N)) : Function.Injective (dualityMap0 G C N) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hδ : S.explicitDelta0 x = 0 := by
    refine h₁A (AddMonoidHom.ext fun b => ?_)
    rw [S.dualityMap1_explicitDelta0 hsurj, hx]
    simp
  have hmem : x ∈ S.explicitDelta0.ker := hδ
  rw [← S.explicitLongExact_H0C] at hmem
  obtain ⟨y, rfl⟩ := hmem
  rw [h, AddMonoidHom.zero_apply]

end FourLemma

end TauCeti.ContCohomology
