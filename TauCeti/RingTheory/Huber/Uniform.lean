/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.RingOfDefinition
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Category.TopCommRingCat
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform Huber rings

A topological ring $`A` is _uniform_ when its set $`A^\circ` of power-bounded elements is bounded
(Hansen–Kedlaya, Definition 2.3). Uniformity is the hypothesis of the Buzzard–Verberkmoes
sheafiness criterion: if every rational localisation of a complete Tate ring is uniform, then the
structure presheaf of its adic spectrum is a sheaf, with no noetherian hypothesis.

For a Huber ring, $`A^\circ` is always an open subring, so by Wedhorn's Lemma 6.2 uniformity says
exactly that $`A^\circ` is itself a ring of definition. In a uniform Tate ring every nilpotent
element lies in the closure of zero, so a Hausdorff uniform Tate ring is reduced: a Hausdorff Tate
ring with a nonzero nilpotent element is not uniform.

## Main definitions

* {forward}`TauCeti.Huber.IsUniform`: the power-bounded elements form a bounded set.

## Main results

* {forward}`TauCeti.Huber.isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq`: a Huber ring
  is uniform exactly when $`A^\circ` is a ring of definition.
* {forward}`TauCeti.Huber.isUniform_iff_of_ringEquiv`: uniformity transports along topological ring
  isomorphisms; {forward}`CategoryTheory.Iso.isUniform_iff` is the same statement for isomorphisms
  in {name}`TopCommRingCat`.
* {forward}`TauCeti.Huber.IsUniform.nilradical_le_closure_bot`: in a uniform Tate ring every
  nilpotent element lies in the closure of zero.
* {forward}`TauCeti.Huber.IsUniform.isReduced`: a Hausdorff uniform Tate ring is reduced.
* {forward}`TauCeti.Huber.isUniform_of_isReduced_quotient`: if $`B` is an open bounded subring and
  $`\varpi \in B` is topologically nilpotent and regular in $`A` with $`B / \varpi B` reduced, then
  $`A` is uniform, since $`A^\circ = B` by
  {name}`TauCeti.Huber.isPowerBounded_iff_mem_of_isReduced_quotient`.
* {forward}`TauCeti.Huber.mem_of_pow_mem_of_pow_dvd_pow`,
  {forward}`TauCeti.Huber.mul_mem_of_isPowerBounded_of_pow_dvd_pow`,
  {forward}`TauCeti.Huber.isUniform_of_pow_dvd_pow`: if $`B` is an open subring and $`\varpi \in B`
  a pseudouniformiser of $`A` such that $`\varpi^n \mid y^n` forces $`\varpi \mid y` in $`B`
  (injectivity of Frobenius $`B / \varpi \to B / \varpi^n`), then $`B` is closed under $`n`-th roots
  in $`A`, and for $`n > 1` $`\varpi A^\circ \subseteq B`; so $`A` is uniform when $`B` is moreover
  bounded (Bhatt–Morrow–Scholze, *Integral $`p`-adic Hodge theory*, Lemma 3.21).
* {forward}`TauCeti.Huber.IsUniform.isAdicComplete_span_singleton`: in a complete Hausdorff uniform
  Huber ring, $`A^\circ` is $`a`-adically complete for every pseudouniformiser $`a \in A^\circ`.

Discrete rings are uniform ({forward}`TauCeti.Huber.IsUniform.of_discreteTopology`), and so are
normed division rings, by
{name (scope := "TauCeti.RingTheory.Huber.Normed")}`TauCeti.Huber.IsUniform.of_normedDivisionRing`
in {module -checked}`TauCeti.RingTheory.Huber.Normed`.

## References

* D. Hansen, K. S. Kedlaya, _Sheafiness criteria for Huber rings_, Definition 2.3.
* K. Buzzard, A. Verberkmoes, _Stably uniform affinoids are sheafy_, J. reine angew. Math. 740
  (2018).
* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Lemma 6.2 and Corollary 6.4.
* K. Fujiwara, F. Kato, _Foundations of Rigid Geometry I_, Appendix B, Proposition B.1.3(1).
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemma 3.21 and its proof.
-/

public section

open Filter Topology

namespace TauCeti.Huber

section Defs

variable (A : Type*) [MonoidWithZero A] [TopologicalSpace A]

/-- A topological ring is _uniform_ when its power-bounded elements form a bounded set
(Hansen–Kedlaya, Definition 2.3). -/
class IsUniform : Prop where
  /-- The set $`A^\circ` of power-bounded elements is bounded. -/
  isBounded_setOf_isPowerBounded : IsBounded {a : A | IsPowerBounded a}

variable {A}

/-- Unfolding lemma for {name}`TauCeti.Huber.IsUniform`. -/
theorem isUniform_iff : IsUniform A ↔ IsBounded {a : A | IsPowerBounded a} :=
  ⟨fun h ↦ h.isBounded_setOf_isPowerBounded, fun h ↦ ⟨h⟩⟩

/-- *Discrete rings are uniform*: in the discrete topology every set is bounded. -/
instance (priority := 100) IsUniform.of_discreteTopology [DiscreteTopology A] : IsUniform A :=
  ⟨isBounded_of_discreteTopology _⟩

end Defs

section Transport

variable {A B : Type*} [Semiring A] [Semiring B] [TopologicalSpace A] [TopologicalSpace B]

/-- *Uniformity transports along a topological ring isomorphism.* -/
theorem isUniform_iff_of_ringEquiv (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    IsUniform A ↔ IsUniform B := by
  rw [isUniform_iff, isUniform_iff,
    ← image_ringEquiv_setOf_isPowerBounded e he he', isBounded_image_ringEquiv_iff e he he']

/-- A topological ring isomorphic to a uniform one is uniform. -/
theorem IsUniform.of_ringEquiv [IsUniform A] (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) : IsUniform B :=
  (isUniform_iff_of_ringEquiv e he he').mp ‹_›

end Transport

section Nonarchimedean

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- A nonarchimedean ring is uniform exactly when its power-bounded subring $`A^\circ` is bounded.
-/
theorem isUniform_iff_isBounded_powerBoundedSubring :
    IsUniform A ↔ IsBounded (powerBoundedSubring A : Set A) := by
  rw [isUniform_iff, coe_powerBoundedSubring]

/-- In a uniform nonarchimedean ring the power-bounded subring $`A^\circ` is bounded. -/
theorem IsUniform.isBounded_powerBoundedSubring [IsUniform A] :
    IsBounded (powerBoundedSubring A : Set A) :=
  isUniform_iff_isBounded_powerBoundedSubring.mp ‹_›

end Nonarchimedean

section ReducedQuotient

variable {A : Type*} [CommRing A] [TopologicalSpace A] {B : Subring A} {ϖ : B}

/-- *A topological ring with a bounded open subring with reduced quotient is uniform*, under the
hypotheses of {name}`isPowerBounded_iff_mem_of_isReduced_quotient`: its power-bounded elements form
the bounded set {lean}`B`. -/
theorem isUniform_of_isReduced_quotient (hBo : IsOpen (B : Set A)) (hBb : IsBounded (B : Set A))
    (hϖ : IsTopologicallyNilpotent (ϖ : A)) (hϖr : IsLeftRegular (ϖ : A))
    (hred : IsReduced (B ⧸ Ideal.span {ϖ})) : IsUniform A :=
  isUniform_iff.mpr <| hBb.subset fun _ hx ↦
    (isPowerBounded_iff_mem_of_isReduced_quotient hBo hBb hϖ hϖr hred).mp hx

end ReducedQuotient

section RootClosed

variable {A : Type*} [CommRing A] [TopologicalSpace A] [SeparatelyContinuousMul A] {B : Subring A}
  {ϖ : B} {n : ℕ}

/-- *An open subring with injective Frobenius modulo a pseudouniformiser is root closed.* Let
{lean}`B` be an open subring of {lean}`A` and $`\varpi \in B` a pseudouniformiser of {lean}`A` such
that $`\varpi^n \mid y^n` forces $`\varpi \mid y` in {lean}`B`. Then $`x^n \in B` implies $`x \in B`
for every $`x \in A`. -/
theorem mem_of_pow_mem_of_pow_dvd_pow (hBo : IsOpen (B : Set A))
    (hϖ : IsPseudoUniformizer (ϖ : A)) (hinj : ∀ y : B, ϖ ^ n ∣ y ^ n → ϖ ∣ y) {x : A}
    (hx : x ^ n ∈ B) : x ∈ B := by
  obtain ⟨N, hN⟩ :=
    exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
      (hBo.mem_nhds B.zero_mem) x
  -- if `x ϖ ^ (N + 1) ∈ B`, then `ϖ ^ n` divides its `n`-th power, so `x ϖ ^ N ∈ B`
  induction N with
  | zero => simpa using hN
  | succ N ih =>
    refine ih ?_
    have hmem : x ^ n * (ϖ : A) ^ (n * N) ∈ B := B.mul_mem hx (B.pow_mem ϖ.property _)
    have hpow : (⟨_, hN⟩ : B) ^ n = ϖ ^ n * ⟨_, hmem⟩ := Subtype.ext <| by
      simp only [Subring.coe_pow, Subring.coe_mul]
      ring
    obtain ⟨w, hw⟩ := hinj ⟨_, hN⟩ ⟨_, hpow⟩
    have hw' : (ϖ : A) * (x * (ϖ : A) ^ N) = ϖ * w := by
      rw [← Subring.coe_mul, ← hw]
      ring
    exact hϖ.isUnit.mul_left_cancel hw' ▸ w.property

/-- Under the hypotheses of {name}`TauCeti.Huber.mem_of_pow_mem_of_pow_dvd_pow`, $`x^{n^k} \in B`
implies $`x \in B`. -/
theorem mem_of_pow_pow_mem_of_pow_dvd_pow (hBo : IsOpen (B : Set A))
    (hϖ : IsPseudoUniformizer (ϖ : A)) (hinj : ∀ y : B, ϖ ^ n ∣ y ^ n → ϖ ∣ y) {x : A} {k : ℕ}
    (hx : x ^ n ^ k ∈ B) : x ∈ B := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    exact ih (mem_of_pow_mem_of_pow_dvd_pow hBo hϖ hinj (by rwa [← pow_mul, ← pow_succ]))

/-- *$`\varpi A^\circ \subseteq B`* for an open subring {lean}`B` of {lean}`A` and a
pseudouniformiser $`\varpi \in B` of {lean}`A` such that $`\varpi^n \mid y^n` forces
$`\varpi \mid y` in {lean}`B`, for some $`n > 1`.
-/
theorem mul_mem_of_isPowerBounded_of_pow_dvd_pow (hBo : IsOpen (B : Set A))
    (hϖ : IsPseudoUniformizer (ϖ : A)) (hn : 1 < n) (hinj : ∀ y : B, ϖ ^ n ∣ y ^ n → ϖ ∣ y)
    {x : A} (hx : IsPowerBounded x) : (ϖ : A) * x ∈ B := by
  have ht : ∀ᶠ m in atTop, ((ϖ : A) * x) ^ m ∈ B := by
    rw [mul_comm]
    exact (hx.isTopologicallyNilpotent_mul hϖ.isTopologicallyNilpotent)
      (hBo.mem_nhds B.zero_mem)
  obtain ⟨k, hk⟩ := eventually_atTop.mp ht
  exact mem_of_pow_pow_mem_of_pow_dvd_pow hBo hϖ hinj (hk _ (Nat.lt_pow_self hn).le)

/-- *A topological ring with a bounded open subring with injective Frobenius modulo a
pseudouniformiser is uniform.* If {lean}`B` is an open bounded subring of {lean}`A` and
$`\varpi \in B` a pseudouniformiser of {lean}`A` such that $`\varpi^n \mid y^n` forces
$`\varpi \mid y` in {lean}`B` for some $`n > 1`, then $`A^\circ \subseteq \varpi^{-1} B` is bounded.
-/
theorem isUniform_of_pow_dvd_pow (hBo : IsOpen (B : Set A)) (hBb : IsBounded (B : Set A))
    (hϖ : IsPseudoUniformizer (ϖ : A)) (hn : 1 < n) (hinj : ∀ y : B, ϖ ^ n ∣ y ^ n → ϖ ∣ y) :
    IsUniform A :=
  isUniform_iff.mpr <| ((isBounded_singleton (↑hϖ.isUnit.unit⁻¹ : A)).mul hBb).subset
    fun x hx ↦ ⟨_, rfl, _, mul_mem_of_isPowerBounded_of_pow_dvd_pow hBo hϖ hn hinj hx,
      hϖ.isUnit.unit.inv_mul_cancel_left x⟩

end RootClosed

section Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- *A Huber ring is uniform exactly when $`A^\circ` is a ring of definition*, that is, when some
pair of definition has $`A^\circ` as its ring. -/
theorem isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq [IsHuberRing A] :
    IsUniform A ↔ ∃ Q : PairOfDefinition A, Q.ringOfDefinition = powerBoundedSubring A := by
  rw [exists_pairOfDefinition_ringOfDefinition_eq_iff, isUniform_iff_isBounded_powerBoundedSubring]
  exact ⟨fun h ↦ ⟨isOpen_powerBoundedSubring A, h⟩, And.right⟩

/-- In a uniform topological ring with a pseudo-uniformizer, every nilpotent element lies in the
closure of zero. -/
theorem IsUniform.nilradical_le_closure_bot_of_isPseudoUniformizer [IsUniform A] {ϖ : A}
    (hϖ : IsPseudoUniformizer ϖ) : nilradical A ≤ (⊥ : Ideal A).closure := by
  intro a ha
  obtain ⟨u, rfl⟩ := hϖ.isUnit
  -- `a` lies in every neighbourhood `U` of zero, that is, `a ⤳ 0`: choose `n` with `ϖⁿ · A° ⊆ U`;
  -- then `a = ϖⁿ · (ϖ⁻ⁿ a)` with `ϖ⁻ⁿ a` nilpotent, hence power-bounded.
  have hspec : a ⤳ 0 := by
    rw [specializes_iff_pure, pure_le_iff]
    intro U hU
    obtain ⟨n, hn⟩ :=
      (IsUniform.isBounded_setOf_isPowerBounded (A := A)).exists_pow_mul_subset
        hϖ.isTopologicallyNilpotent hU
    have hpb : IsPowerBounded ((↑u⁻¹ : A) ^ n * a) :=
      .of_isTopologicallyNilpotent
        ((Commute.all _ a).isNilpotent_mul_left ha).isTopologicallyNilpotent
    have heq : (u : A) ^ n * ((↑u⁻¹ : A) ^ n * a) = a := by
      rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    exact heq ▸ hn (Set.mul_mem_mul (Set.mem_singleton _) hpb)
  rw [← SetLike.mem_coe, Ideal.coe_closure, Submodule.bot_coe, ← specializes_iff_mem_closure]
  exact hspec.symm

/-- A Hausdorff uniform topological ring with a pseudo-uniformizer is reduced. -/
theorem IsUniform.isReduced_of_isPseudoUniformizer [IsUniform A] [T0Space A] {ϖ : A}
    (hϖ : IsPseudoUniformizer ϖ) : IsReduced A := by
  refine nilradical_eq_bot_iff.mp (le_bot_iff.mp ?_)
  simpa [Ideal.closure_eq_of_isClosed] using
    IsUniform.nilradical_le_closure_bot_of_isPseudoUniformizer hϖ

/-- *In a uniform Tate ring every nilpotent element lies in the closure of zero.* -/
theorem IsUniform.nilradical_le_closure_bot [IsTateRing A] [IsUniform A] :
    nilradical A ≤ (⊥ : Ideal A).closure := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  exact IsUniform.nilradical_le_closure_bot_of_isPseudoUniformizer hϖ

/-- *A Hausdorff uniform Tate ring is reduced.* -/
theorem IsUniform.isReduced [IsTateRing A] [IsUniform A] [T0Space A] : IsReduced A := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  exact IsUniform.isReduced_of_isPseudoUniformizer hϖ

end Huber

section Complete

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsHuberRing A] [IsUniform A]

/-- In a complete Hausdorff uniform Huber ring, $`A^\circ` is open and bounded, hence
{lean}`a`-adically complete for every pseudouniformiser $`a \in A^\circ`. -/
theorem IsUniform.isAdicComplete_span_singleton (a : powerBoundedSubring A)
    (ha : IsPseudoUniformizer (a : A)) :
    IsAdicComplete (Ideal.span {a}) (powerBoundedSubring A) := by
  obtain ⟨P, hP⟩ := isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq.mp ‹IsUniform A›
  -- `P.ringOfDefinition` is a projection, so transport along `hP` through a free variable
  obtain ⟨S, hS, hc⟩ : ∃ S : Subring A, S = powerBoundedSubring A ∧
      ∀ ϖ : S, IsPseudoUniformizer (ϖ : A) → IsAdicComplete (Ideal.span {ϖ}) S :=
    ⟨_, hP, P.isAdicComplete_span_singleton⟩
  subst hS
  exact hc a ha

end Complete

end TauCeti.Huber

namespace CategoryTheory.Iso

open TauCeti.Huber

/-- *Uniformity is invariant under isomorphism in {name}`TopCommRingCat`.* For an isomorphism
{lean}`e` in the full subcategory of an object property $`P`, apply this to the image of $`e` under
the inclusion functor $`\iota` of $`P`, its image under the inclusion. The unbundled form, for a
ring isomorphism continuous in both directions, is {name}`TauCeti.Huber.isUniform_iff_of_ringEquiv`.
-/
theorem isUniform_iff {R S : TopCommRingCat} (e : R ≅ S) : IsUniform R ↔ IsUniform S :=
  -- a morphism `⟨f, hf⟩` of `TopCommRingCat` is a ring homomorphism `f` with `hf : Continuous f`,
  -- and applying it applies `f`, so `Iso.inv_hom_id_apply` is the inverse law for `e.hom.1`
  isUniform_iff_of_ringEquiv (RingEquiv.ofRingHom e.hom.val e.inv.val
      (RingHom.ext e.inv_hom_id_apply)
    (RingHom.ext e.hom_inv_id_apply)) e.hom.property e.inv.property

end CategoryTheory.Iso
