/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass
import TauCeti.LinearAlgebra.TensorProduct.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# Classes living over the fundamental class of a base with boundary

Let $`p : E \to B` be a map to a manifold $`B` with boundary $`\partial B`, for instance the
projection of a fibration $`F \hookrightarrow E \to B`, and write
$`\partial E = p^{-1}(\partial B)`. Barraud, Damian, Humilière and Oancea say that a class
$`\alpha \in H_k(E, \partial E)` *lives over the fundamental class* of $`B` if its image under the
shriek map $`H_k(E, \partial E) \to H_{k-n}(F_b)` of the inclusion of an interior point $`b` is
nonzero (their Definition 2.3 and Example 2.4, for a base with boundary). As for a closed base
({name}`TauCeti.LivesOverFundamentalClass`), the shriek map is the restriction to the homology of
$`E` relative to the complement of the fibre over $`b`, followed by an identification of that group
with $`H_{k-n}(F_b)`, and being nonzero does not depend on the identification.

Here the interior of the base is any subset $`U` of $`M`, and $`H_k(E, \partial E)` is the relative
homology $`H_k(E, E \setminus p^{-1}(U))`, written $`\operatorname{localHomology}(R, p^{-1}(U), k)`
as for local homology. For a compact manifold $`X` with collared boundary and interior
$`\iota : M \to X`, {forward_lean (ns := Set)}`U = range ι` and $`E \setminus p^{-1}(U)` is
$`p^{-1}(\partial X)`. A class $`\alpha` *lives over the fundamental class at $`b \in U`, relative
to $`U`* ({forward}`TauCeti.LivesOverFundamentalClassRel`) if its restriction
$`H_k(E, E \setminus p^{-1}(U)) \to H_k(E, E \setminus p^{-1}(b))` is nonzero.

* *The closed case.* The image in $`H_k(E, E \setminus p^{-1}(U))` of a class $`\alpha \in H_k(E)`
  lives over the fundamental class relative to $`U` exactly when $`\alpha` lives over the
  fundamental class ({forward}`TauCeti.livesOverFundamentalClassRel_singularHomologyπ_iff`).
  Shrinking the interior does not change the notion
  ({forward}`TauCeti.livesOverFundamentalClassRel_localHomologyRestriction_iff`).
* *Naturality.* A map $`\sigma : E \to E'` over $`M` is a map of pairs
  $`(E, E \setminus p^{-1}(U)) \to (E', E' \setminus p'^{-1}(U))`, so if $`\sigma_* \alpha` lives
  over the fundamental class, so does $`\alpha`
  ({forward}`TauCeti.LivesOverFundamentalClassRel.of_localHomologyMap`), and the converse holds when
  $`\sigma` has a left inverse over $`M`
  ({forward}`TauCeti.livesOverFundamentalClassRel_localHomologyMap_iff_of_comp_eq_id`) or is a fibre
  homotopy equivalence
  ({forward}`TauCeti.FiberHomotopyEquiv.livesOverFundamentalClassRel_localHomologyMap_iff`). Taking
  $`\sigma = p`, a class lives over the fundamental class as soon as its image in
  $`H_k(X, X \setminus U)` restricts to a nonzero local class at $`b`
  ({forward}`TauCeti.LivesOverFundamentalClassRel.of_localHomologyRestriction_localHomologyMap_ne_zero`).
* *Relative fundamental classes.* For a compact manifold $`X` whose interior is oriented, a class of
  $`H_n(E, E \setminus p^{-1}(U); \mathbb{Z})` whose image in $`H_n(X, \partial X; \mathbb{Z})` is
  $`d \cdot [X, \partial X]` with $`d \ne 0` lives over the fundamental class at every interior
  point
  ({forward}`TauCeti.HomologicalOrientation.livesOverFundamentalClassRel_of_localHomologyMap_eq_zsmul`).
  For the identity, $`d \cdot [X, \partial X]` lives over the fundamental class exactly when
  $`d \ne 0`
  ({forward}`TauCeti.HomologicalOrientation.livesOverFundamentalClassRel_id_zsmul_fundamentalClassRel_iff`).
  No orientation is needed over a ring such as {lean}`ZMod 2`: a class whose image in
  $`H_n(X, \partial X; K)` generates the local homology at an interior point lives over the
  fundamental class there
  ({forward}`TauCeti.livesOverFundamentalClassRel_of_span_localHomologyRestriction_eq_top`). So the
  mod $`2` fundamental class relative to the boundary
  ({name}`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`) lives over the
  fundamental class at every interior point
  ({forward}`TauCeti.livesOverFundamentalClassRel_id_of_span_localHomologyRestriction_eq_top`).
* *The trivial fibration.* Restricting the relative cross product $`\alpha \times \beta` of
  $`\alpha \in H_i(E, E \setminus p^{-1}(U))` with $`\beta \in H_j(Y)` to the fibre of
  $`p \circ \operatorname{fst} : E \times Y \to M` over $`b` is the relative cross product of the
  restriction of $`\alpha` with $`\beta`
  ({forward}`TauCeti.localHomologyRestriction_singularHomologyCrossRel_tmul`). So if
  $`\alpha \times \beta` lives over the fundamental class, so does $`\alpha`, and $`\beta \ne 0`;
  over a field the converse holds
  ({forward}`TauCeti.livesOverFundamentalClassRel_singularHomologyCrossRel_iff_of_field`). Over the
  integers, $`[X, \partial X] \times \beta` lives over the fundamental class of $`X` at an interior
  point exactly when $`\beta \ne 0`
  ({forward (full := TauCeti.HomologicalOrientation.livesOverFundamentalClassRel_singularHomologyCrossRel_fundamentalClassRel_iff)}`livesOverFundamentalClassRel_singularHomologyCrossRel_fundamentalClassRel_iff`
  in namespace {name}`TauCeti.HomologicalOrientation`). This is the check of the trivial fibration
  $`X \times Y \to X` for a base with boundary.

The hypotheses of Theorem M of Barraud–Damian–Humilière–Oancea, a class of $`H_*(W, \partial W)` of
a Liouville domain $`W` with nonzero image under the shriek map of a point, are of this form once
the DG Morse homology of $`(W, \partial W)` with coefficients in the chains on the fibre of a
fibration is identified with the homology of $`(E, \partial E)`.

## Main definitions

* {forward}`TauCeti.LivesOverFundamentalClassRel`: a class of $`H_k(E, E \setminus p^{-1}(U))` lives
  over the fundamental class at $`b \in U`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Example 2.4) and
  §6 (Theorem 6.4).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.3, the
  fundamental class of a compact manifold with boundary.
-/

public section

noncomputable section

open CategoryTheory Limits Set MonoidalCategory Topology

universe w

namespace TauCeti

section LivesOverRel

variable {Λ : Type*} [Ring Λ] (R : ModuleCat.{w} Λ)
  {E E' : Type w} {M : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- A class $`\alpha \in H_k(E, E \setminus p^{-1}(U))` *lives over the fundamental class* of
{lean}`M` at a point {lean}`b` of {lean}`U`, relative to {lean}`U`, for a map $`p : E \to M`, if its
restriction $`H_k(E, E \setminus p^{-1}(U)) \to H_k(E, E \setminus p^{-1}(b))` to the fibre over
{lean}`b` is nonzero.

For a manifold {lean}`M` with boundary $`\partial M` and interior $`U = M \setminus \partial M`, the
source is $`H_k(E, \partial E)` with $`\partial E = p^{-1}(\partial M)`, and for a fibration over an
$`n`-manifold the target is identified with $`H_{k-n}(p^{-1}(b))`, so this is Definition 2.3 of
Barraud–Damian–Humilière–Oancea for a base with boundary and the local system of chains on the
fibre. For {lean}`α` coming from $`H_k(E)` it is {name}`TauCeti.LivesOverFundamentalClass`
({forward}`TauCeti.livesOverFundamentalClassRel_singularHomologyπ_iff`).
-/
def LivesOverFundamentalClassRel (p : E → M) {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)) : Prop :=
  localHomologyRestriction R (preimage_mono (singleton_subset_iff.2 hb)) k α ≠ 0

theorem livesOverFundamentalClassRel_iff (p : E → M) {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)) :
    LivesOverFundamentalClassRel R p hb α ↔
      localHomologyRestriction R (preimage_mono (singleton_subset_iff.2 hb)) k α ≠ 0 :=
  Iff.rfl

/-- The zero class does not live over the fundamental class. -/
@[simp]
theorem not_livesOverFundamentalClassRel_zero (p : E → M) {U : Set M} {b : M} (hb : b ∈ U)
    (k : ℕ) :
    ¬LivesOverFundamentalClassRel R p hb (0 : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)) :=
  fun h ↦ h (map_zero _)

/-- A class lives over the fundamental class at {lean}`b` if one of its scalar multiples does. -/
theorem LivesOverFundamentalClassRel.of_smul {p : E → M} {U : Set M} {b : M} {hb : b ∈ U} {k : ℕ}
    {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)} (c : Λ)
    (h : LivesOverFundamentalClassRel R p hb (c • α)) : LivesOverFundamentalClassRel R p hb α :=
  fun h' ↦ h (by rw [map_smul, h', smul_zero])

/-- *The closed case.* The image of a class $`\alpha \in H_k(E)` in $`H_k(E, E \setminus p^{-1}(U))`
lives over the fundamental class at $`b \in U` relative to {lean}`U` exactly when {lean}`α` lives
over the fundamental class at {lean}`b`: restricting the image of {lean}`α` to the fibre over
{lean}`b` is localizing {lean}`α` at that fibre. -/
@[simp]
theorem livesOverFundamentalClassRel_singularHomologyπ_iff (p : E → M) {U : Set M} {b : M}
    (hb : b ∈ U) {k : ℕ} (α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)) :
    -- The source of `singularHomologyπ` is named as the homology of `E` itself, its `simp` normal
    -- form (`TopPair.toSSetPair_obj_right`), so that this lemma is in `simp` normal form.
    LivesOverFundamentalClassRel R p hb
        (ConcreteCategory.hom (X := (TopCat.toSSet.obj (TopCat.of E)).homology R k)
          ((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set (TopCat.of E))).singularHomologyπ R k) α) ↔
      LivesOverFundamentalClass R p b α := by
  -- Restricting after the quotient map to `Hₖ(E, E ∖ p⁻¹(U))` is the quotient map to
  -- `Hₖ(E, E ∖ p⁻¹(b))`, which is the localization at the fibre.
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClass_iff]
  exact Iff.of_eq (congrArg (· ≠ 0) (congrArg (fun φ ↦ ModuleCat.Hom.hom φ α)
    (singularHomologyπ_localHomologyRestriction R
      (preimage_mono (f := p) (singleton_subset_iff.2 hb)) k)))

/-- *Living over the fundamental class does not depend on the interior.* For $`V \subseteq U` and
$`b \in V`, the restriction of $`\alpha \in H_k(E, E \setminus p^{-1}(U))` to
$`H_k(E, E \setminus p^{-1}(V))` lives over the fundamental class at {lean}`b` relative to {lean}`V`
exactly when {lean}`α` does relative to {lean}`U`. -/
@[simp]
theorem livesOverFundamentalClassRel_localHomologyRestriction_iff (p : E → M) {U V : Set M}
    (hVU : V ⊆ U) {b : M} (hb : b ∈ V) {k : ℕ}
    (α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)) :
    LivesOverFundamentalClassRel R p hb (localHomologyRestriction R (preimage_mono hVU) k α) ↔
      LivesOverFundamentalClassRel R p (hVU hb) α := by
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClassRel_iff,
    localHomologyRestriction_comp_apply]

/-- *Classes living over the fundamental class pull back along maps over the base.* If
$`\sigma : E \to E'` satisfies $`p' \circ \sigma = p` and the image
$`\sigma_* \alpha \in H_k(E', E' \setminus p'^{-1}(U))` lives over the fundamental class at
{lean}`b` for {lean}`p'`, then {lean}`α` lives over the fundamental class at {lean}`b` for
{lean}`p`. -/
theorem LivesOverFundamentalClassRel.of_localHomologyMap (σ : C(E, E')) {p : E → M}
    {p' : E' → M} (h : p' ∘ σ = p) {U : Set M} {b : M} {hb : b ∈ U} {k : ℕ}
    {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)}
    (hα : LivesOverFundamentalClassRel R p' hb
      (localHomologyMap R σ (by rw [← preimage_comp, h]) k α)) :
    LivesOverFundamentalClassRel R p hb α := by
  intro h'
  apply hα
  have hb' : σ ⁻¹' (p' ⁻¹' {b}) ⊆ p ⁻¹' {b} := by rw [← preimage_comp, h]
  rw [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
    ← localHomologyRestriction_comp_localHomologyMap R σ
      (preimage_mono (singleton_subset_iff.2 hb)) hb', ConcreteCategory.comp_apply, h', map_zero]

/-- *Detection on the base.* For $`p : E \to X`, a class $`\alpha \in H_k(E, E \setminus p^{-1}(U))`
lives over the fundamental class at $`b \in U` as soon as its image in $`H_k(X, X \setminus U)`
restricts to a nonzero class of the local homology $`H_k(X, X \setminus \{b\})`. -/
theorem LivesOverFundamentalClassRel.of_localHomologyRestriction_localHomologyMap_ne_zero
    {X : Type w} [TopologicalSpace X] (p : C(E, X)) {U : Set X} {b : X} (hb : b ∈ U) {k : ℕ}
    {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)}
    (hα : localHomologyRestriction R (singleton_subset_iff.2 hb) k
      (localHomologyMap R p subset_rfl k α) ≠ 0) :
    LivesOverFundamentalClassRel R p hb α :=
  -- This is the case `p' = id` of `of_localHomologyMap`: `hα` is the relative notion for the
  -- identity of `X`, since `id ⁻¹' s` is `s` by definition (`Set.preimage_id`).
  LivesOverFundamentalClassRel.of_localHomologyMap R p (p' := id) rfl hα

/-- *Classes living over the fundamental class push forward along maps over the base with a left
inverse over the base.* If $`\sigma : E \to E'` and $`\tau : E' \to E` satisfy
$`\tau \circ \sigma = id`, $`p' \circ \sigma = p` and $`p \circ \tau = p'`, for instance a
homeomorphism over {lean}`M` and its inverse, then $`\sigma_* \alpha` lives over the fundamental
class at {lean}`b` for {lean}`p'` exactly when {lean}`α` does for {lean}`p`. -/
theorem livesOverFundamentalClassRel_localHomologyMap_iff_of_comp_eq_id (σ : C(E, E'))
    (τ : C(E', E)) (hτ : τ.comp σ = ContinuousMap.id E) {p : E → M} {p' : E' → M}
    (h : p' ∘ σ = p) (h' : p ∘ τ = p') {U : Set M} {b : M} {hb : b ∈ U} {k : ℕ}
    {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)} :
    LivesOverFundamentalClassRel R p' hb
        (localHomologyMap R σ (by rw [← preimage_comp, h]) k α) ↔
      LivesOverFundamentalClassRel R p hb α := by
  refine ⟨fun hα ↦ hα.of_localHomologyMap R σ h, fun hα ↦ ?_⟩
  -- `τ_* σ_* α = α`, so `α` is the image of `σ_* α` under a map over `M`.
  have key : localHomologyMap R τ (by rw [← preimage_comp, h']) k
      (localHomologyMap R σ (by rw [← preimage_comp, h]) k α) = α := by
    rw [← ConcreteCategory.comp_apply, localHomologyMap_comp, localHomologyMap_eq_id R hτ,
      ModuleCat.id_apply]
  exact LivesOverFundamentalClassRel.of_localHomologyMap R τ h' (by rwa [key])

/-- *A fibre homotopy equivalence preserves and reflects living over the fundamental class.* For a
fibre homotopy equivalence {lean}`Φ` from $`p : E \to M` to $`q : E' \to M`, the image under
{lean}`Φ` of a class $`\alpha \in H_k(E, E \setminus p^{-1}(U))` lives over the fundamental class at
{lean}`b` for {lean}`q` exactly when {lean}`α` does for {lean}`p`. The homotopies are through maps
over {lean}`M`, hence through maps of pairs. -/
theorem FiberHomotopyEquiv.livesOverFundamentalClassRel_localHomologyMap_iff [TopologicalSpace M]
    {p : C(E, M)} {q : C(E', M)} (Φ : FiberHomotopyEquiv p q) {U : Set M} {b : M} {hb : b ∈ U}
    {k : ℕ} {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)} :
    LivesOverFundamentalClassRel R q hb
        (localHomologyMap R Φ.toFun
          (by rw [← preimage_comp, ← ContinuousMap.coe_comp, Φ.comp_toFun]) k α) ↔
      LivesOverFundamentalClassRel R p hb α := by
  refine ⟨fun hα ↦ hα.of_localHomologyMap R Φ.toFun (congrArg DFunLike.coe Φ.comp_toFun),
    fun hα ↦ ?_⟩
  -- The composite `Φ⁻¹ ∘ Φ` is homotopic to the identity through maps over `M`, which keep every
  -- point outside `p⁻¹(U)` outside it, so it acts trivially on `Hₖ(E, E ∖ p⁻¹(U))`.
  have hinv : Φ.invFun ⁻¹' (p ⁻¹' U) ⊆ q ⁻¹' U := by
    rw [← preimage_comp, ← ContinuousMap.coe_comp, Φ.comp_invFun]
  have key : localHomologyMap R Φ.invFun hinv k
      (localHomologyMap R Φ.toFun
        (by rw [← preimage_comp, ← ContinuousMap.coe_comp, Φ.comp_toFun]) k α) = α := by
    obtain ⟨H⟩ := Φ.left_inv
    rw [← ConcreteCategory.comp_apply, localHomologyMap_comp,
      localHomologyMap_eq_of_homotopy R H.toHomotopy (S := p ⁻¹' U) (T := p ⁻¹' U)
        (fun τ y hy hH ↦ hy (by rwa [mem_preimage, ← apply_homotopyWith H τ y]))
        _ fun _ hy ↦ hy]
    exact ConcreteCategory.congr_hom (localHomologyMap_eq_id R rfl _ k) α
  exact LivesOverFundamentalClassRel.of_localHomologyMap R Φ.invFun
    (congrArg DFunLike.coe Φ.comp_invFun) (key.symm ▸ hα)

end LivesOverRel

section FundamentalClass

variable {X M : Type w} [TopologicalSpace X] [TopologicalSpace M] {ι : M → X} [T1Space X]
  [T1Space M] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M] {n : ℕ} (hn : Module.finrank ℝ V = n) (hι : IsOpenEmbedding ι)
  {E : Type w} [TopologicalSpace E] (K : Type w) [Ring K] [Nontrivial K]

include hn hι in
/-- *A generator of the local homology lives over the fundamental class.* Let $`\iota : M \to X` be
an open embedding of an {lean}`n`-manifold, the interior of {lean}`X`. With coefficients in a
nontrivial ring {lean}`K`, a class $`\gamma \in H_n(X, X \setminus \iota(M); K)` whose restriction
to {lean}`ι x` generates the local homology lives over the fundamental class at {lean}`ι x`, for the
identity of {lean}`X`. No orientation is involved: with coefficients in {lean}`ZMod 2`, this applies
at every interior point to the mod $`2` fundamental class of {lean}`X` relative to its boundary
({name}`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`). -/
theorem livesOverFundamentalClassRel_id_of_span_localHomologyRestriction_eq_top (x : M)
    {γ : (localHomology (ModuleCat.of K K) (range ι) n : ModuleCat.{w} K)}
    (hγ : (K ∙ localHomologyRestriction (ModuleCat.of K K)
      (singleton_subset_iff.2 (mem_range_self x)) n γ) = ⊤) :
    LivesOverFundamentalClassRel (ModuleCat.of K K) (id : X → X) (mem_range_self x) γ := by
  intro h₀
  -- The local homology at `ι x` is a copy of `K`, so it has a nonzero element, which a generator
  -- equal to zero would kill.
  let e := ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of K K) hι x n).toLinearEquiv).symm.trans
    (localHomologySingletonLinearEquiv (ModuleCat.of K K) hn (LinearEquiv.refl K K) x)
  have h₁ :
      e.symm 1 ∈ (K ∙ (0 : (localHomology (ModuleCat.of K K) {ι x} n : ModuleCat.{w} K))) := by
    rw [← h₀, hγ]
    exact Submodule.mem_top
  rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at h₁
  exact one_ne_zero (e.symm.map_eq_zero_iff.1 h₁)

include hn hι in
/-- *Classes over a generator of the local homology live over the fundamental class.* Let
$`\iota : M \to X` be an open embedding of an {lean}`n`-manifold, the interior of {lean}`X`, and let
$`p : E \to X`. With coefficients in a nontrivial ring {lean}`K`, a class
$`\alpha \in H_n(E, E \setminus p^{-1}(\iota(M)); K)` whose image in
$`H_n(X, X \setminus \iota(M); K)` restricts at {lean}`ι x` to a generator of the local homology
lives over the fundamental class at {lean}`ι x`. With coefficients in {lean}`ZMod 2`, this applies
to every class whose image is the mod $`2` fundamental class of {lean}`X` relative to its boundary.
-/
theorem livesOverFundamentalClassRel_of_span_localHomologyRestriction_eq_top (p : C(E, X))
    (x : M) {α : (localHomology (ModuleCat.of K K) (p ⁻¹' range ι) n : ModuleCat.{w} K)}
    (hα : (K ∙ localHomologyRestriction (ModuleCat.of K K)
      (singleton_subset_iff.2 (mem_range_self x)) n
        (localHomologyMap (ModuleCat.of K K) p subset_rfl n α)) = ⊤) :
    LivesOverFundamentalClassRel (ModuleCat.of K K) p (mem_range_self x) α :=
  LivesOverFundamentalClassRel.of_localHomologyRestriction_localHomologyMap_ne_zero _ p
    (mem_range_self x)
    (livesOverFundamentalClassRel_id_of_span_localHomologyRestriction_eq_top hn hι K x hα)

end FundamentalClass

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ChartedSpace V M] {n : ℕ}
  (o : HomologicalOrientation M V n) (hn : Module.finrank ℝ V = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {E : Type} [TopologicalSpace E]

/-- *Classes over a nonzero multiple of the relative fundamental class.* Let {lean}`X` be a compact
manifold with collared boundary whose interior $`\iota : M \to X` is oriented, and let
$`p : E \to X`. If the image of $`\alpha \in H_n(E, E \setminus p^{-1}(\iota(M)); \mathbb{Z})` in
$`H_n(X, \partial X; \mathbb{Z})` is $`d \cdot [X, \partial X]` with $`d \ne 0`, then {lean}`α`
lives over the fundamental class at every interior point. -/
theorem livesOverFundamentalClassRel_of_localHomologyMap_eq_zsmul (p : C(E, X))
    {α : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (p ⁻¹' range ι) n}
    {d : ℤ} (hα : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p subset_rfl n α =
      d • o.fundamentalClassRel hn hι hιf hf) (hd : d ≠ 0) (x : M) :
    LivesOverFundamentalClassRel (ModuleCat.of ℤ (ULift.{0} ℤ)) p (mem_range_self x) α :=
  LivesOverFundamentalClassRel.of_localHomologyRestriction_localHomologyMap_ne_zero _ p
    (mem_range_self x) <| by
      rw [hα]
      exact
        (o.localHomologyRestriction_zsmul_fundamentalClassRel_eq_zero_iff hn hι hιf hf d x).not.2 hd

/-- *Multiples of the relative fundamental class.* For the identity of a compact manifold {lean}`X`
with collared boundary and oriented interior $`\iota : M \to X`, the multiple
$`d \cdot [X, \partial X]` lives over the fundamental class at an interior point exactly when
$`d \ne 0`. -/
@[simp]
theorem livesOverFundamentalClassRel_id_zsmul_fundamentalClassRel_iff (d : ℤ) (x : M) :
    LivesOverFundamentalClassRel (ModuleCat.of ℤ (ULift.{0} ℤ)) (id : X → X) (mem_range_self x)
      (d • o.fundamentalClassRel hn hι hιf hf) ↔ d ≠ 0 :=
  (o.localHomologyRestriction_zsmul_fundamentalClassRel_eq_zero_iff hn hι hιf hf d x).not

/-- The relative fundamental class $`[X, \partial X]` lives over itself at every interior point. -/
@[simp]
theorem livesOverFundamentalClassRel_id_fundamentalClassRel (x : M) :
    LivesOverFundamentalClassRel (ModuleCat.of ℤ (ULift.{0} ℤ)) (id : X → X) (mem_range_self x)
      (o.fundamentalClassRel hn hι hιf hf) := by
  simpa using (o.livesOverFundamentalClassRel_id_zsmul_fundamentalClassRel_iff hn hι hιf hf 1 x).2
    one_ne_zero

end HomologicalOrientation

section Cross

variable {k : Type w} [CommRing k] (R S : ModuleCat.{w} k) {E Y M : Type w} [TopologicalSpace E]
  [TopologicalSpace Y]

/-- *Restricting a relative cross product to the fibre.* For $`p : E \to M` and a space {lean}`Y`,
the fibre of $`p \circ \operatorname{fst} : E \times Y \to M` over {lean}`b` is
$`p^{-1}(b) \times Y`. Restricting the relative cross product of
$`\alpha \in H_i(E, E \setminus p^{-1}(U); R)` and $`\beta \in H_j(Y; S)` to this fibre gives the
relative cross product of the restriction of {lean}`α` to $`p^{-1}(b)` with {lean}`β`. -/
theorem localHomologyRestriction_singularHomologyCrossRel_tmul (p : E → M) {U : Set M} {b : M}
    (hb : b ∈ U) {i j n : ℕ} (h : i + j = n)
    (α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} k))
    (β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)) :
    localHomologyRestriction (R ⊗ S) (preimage_mono (singleton_subset_iff.2 hb)) n
        ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
          (α ⊗ₜ β)) =
      (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h).hom
        (localHomologyRestriction R (preimage_mono (singleton_subset_iff.2 hb)) i α ⊗ₜ β) := by
  have hsub : p ⁻¹' {b} ⊆ p ⁻¹' U := preimage_mono (singleton_subset_iff.2 hb)
  have hnat := singularHomologyCrossRel_localHomologyMap_tmul R S (ContinuousMap.id E)
    (S' := p ⁻¹' U) (T := p ⁻¹' {b}) (fun _ hz ↦ hsub hz) h α β
  -- On the left, the map induced by the identity of `E` is the restriction; on the right,
  -- `id × id` is the identity of `E × Y`, so its map is the restriction along `p⁻¹(b) × Y`.
  have hA := ConcreteCategory.congr_hom ((localHomologyMap_congr (R ⊗ S)
    (show (ContinuousMap.id E).prodMap (ContinuousMap.id Y) = ContinuousMap.id (E × Y) from
      ContinuousMap.ext fun _ ↦ rfl) (S := Prod.fst ⁻¹' (p ⁻¹' U))
      (T := Prod.fst ⁻¹' (p ⁻¹' {b})) (fun _ hz ↦ hsub hz) n).trans
    (localHomologyMap_id (R ⊗ S) _ n))
    ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
      (α ⊗ₜ β))
  have hB := ConcreteCategory.congr_hom
    (localHomologyMap_id R (S := p ⁻¹' U) (T := p ⁻¹' {b}) (fun _ hz ↦ hsub hz) i) α
  exact hA.symm.trans (hnat.symm.trans (congrArg (fun a ↦
    (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h).hom
      (a ⊗ₜ β)) hB))

/-- If the relative cross product $`\alpha \times \beta` lives over the fundamental class at
{lean}`b` for $`p \circ \operatorname{fst} : E \times Y \to M`, then {lean}`α` lives over the
fundamental class at {lean}`b` for {lean}`p`. -/
theorem LivesOverFundamentalClassRel.of_singularHomologyCrossRel {p : E → M} {U : Set M} {b : M}
    {hb : b ∈ U} {i j n : ℕ} (h : i + j = n)
    {α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)}
    (hαβ : LivesOverFundamentalClassRel (R ⊗ S) (p ∘ Prod.fst) hb
      ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
        (α ⊗ₜ β))) :
    LivesOverFundamentalClassRel R p hb α := by
  intro hα
  -- `hαβ` restricts along `(p ∘ fst)⁻¹' {b}`, which is `fst⁻¹' (p⁻¹' {b})` by definition
  -- (`Set.preimage_comp`), the subset in `localHomologyRestriction_singularHomologyCrossRel_tmul`.
  refine hαβ ((localHomologyRestriction_singularHomologyCrossRel_tmul R S p hb h α β).trans ?_)
  rw [hα]
  -- The tensor product of `ModuleCat` is not syntactically `TensorProduct`, so `simp` does not
  -- apply `TensorProduct.zero_tmul` here.
  exact (congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)

/-- If the relative cross product $`\alpha \times \beta` lives over the fundamental class at
{lean}`b` for $`p \circ \operatorname{fst} : E \times Y \to M`, then $`\beta \ne 0`. -/
theorem LivesOverFundamentalClassRel.right_ne_zero_of_singularHomologyCrossRel {p : E → M}
    {U : Set M} {b : M} {hb : b ∈ U} {i j n : ℕ} (h : i + j = n)
    {α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)}
    (hαβ : LivesOverFundamentalClassRel (R ⊗ S) (p ∘ Prod.fst) hb
      ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
        (α ⊗ₜ β))) :
    β ≠ 0 := by
  rintro rfl
  -- As in `of_singularHomologyCrossRel`, `(p ∘ fst)⁻¹' {b}` is `fst⁻¹' (p⁻¹' {b})` by definition.
  exact hαβ ((localHomologyRestriction_singularHomologyCrossRel_tmul R S p hb h α 0).trans <|
    (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _))

/-- *Relative cross products living over the fundamental class.* The relative cross product
$`\alpha \times \beta \in H_n(E \times Y, (E \setminus p^{-1}(U)) \times Y; R \otimes S)` lives over
the fundamental class at {lean}`b` for $`p \circ \operatorname{fst} : E \times Y \to M` if and only
if {lean}`α` lives over the fundamental class at {lean}`b` for {lean}`p` and $`\beta \ne 0`,
provided the relative cross product along the fibre is injective and the two homology modules are
projective over a ring without zero divisors. This holds for all coefficient modules over a field,
by the relative Künneth theorem ({name}`TopCat.mono_singularHomologyCrossRel`).

This is not a {tactic}`simp` lemma: the target of the relative cross product contains the preimage
of a complement, which {tactic}`simp` rewrites with {name}`Set.preimage_compl`, so no statement of
it is in {tactic}`simp` normal form. -/
theorem livesOverFundamentalClassRel_singularHomologyCrossRel_iff [NoZeroDivisors k] {p : E → M}
    {U : Set M} {b : M} {hb : b ∈ U} {i j n : ℕ} (h : i + j = n)
    [Module.Projective k (localHomology R (p ⁻¹' {b}) i : ModuleCat.{w} k)]
    [Module.Projective k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) j).obj S).obj (TopCat.of Y) :
        ModuleCat.{w} k)]
    [Mono (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h)]
    {α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)} :
    LivesOverFundamentalClassRel (R ⊗ S) (p ∘ Prod.fst) hb
        ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
          (α ⊗ₜ β)) ↔
      LivesOverFundamentalClassRel R p hb α ∧ β ≠ 0 := by
  refine ⟨fun hαβ ↦ ⟨hαβ.of_singularHomologyCrossRel R S h,
    hαβ.right_ne_zero_of_singularHomologyCrossRel R S h⟩, fun ⟨hα, hβ⟩ ↦ ?_⟩
  have hinj := (ModuleCat.mono_iff_injective
    (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h)).1
      inferInstance
  -- As in `of_singularHomologyCrossRel`, `(p ∘ fst)⁻¹' {b}` is `fst⁻¹' (p⁻¹' {b})` by definition.
  exact fun h₀ ↦ (map_ne_zero_iff _ hinj).2 (tmul_ne_zero hα hβ)
    ((localHomologyRestriction_singularHomologyCrossRel_tmul R S p hb h α β).symm.trans h₀)

/-- Over a field, the relative cross product
$`\alpha \times \beta \in H_n(E \times Y, (E \setminus p^{-1}(U)) \times Y; R \otimes S)` lives over
the fundamental class at {lean}`b` for $`p \circ \operatorname{fst} : E \times Y \to M` if and only
if {lean}`α` lives over the fundamental class at {lean}`b` for {lean}`p` and $`\beta \ne 0`. -/
theorem livesOverFundamentalClassRel_singularHomologyCrossRel_iff_of_field {K : Type w} [Field K]
    (R S : ModuleCat.{w} K) {p : E → M} {U : Set M} {b : M} {hb : b ∈ U} {i j n : ℕ}
    (h : i + j = n) {α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} K)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} K)} :
    LivesOverFundamentalClassRel (R ⊗ S) (p ∘ Prod.fst) hb
        ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
          (α ⊗ₜ β)) ↔
      LivesOverFundamentalClassRel R p hb α ∧ β ≠ 0 :=
  -- Over a field all chain modules are semisimple, so their cycles split off; the instance is
  -- passed explicitly since synthesizing it through the singular chain complexes times out.
  have := @TopCat.mono_singularHomologyCrossRel K _ (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S
    (fun _ ↦ HomologicalComplex.isSplitMono_iCycles_of_isSemisimpleModule _ _)
    (fun _ ↦ HomologicalComplex.isSplitMono_iCycles_of_isSemisimpleModule _ _) i j n h
  livesOverFundamentalClassRel_singularHomologyCrossRel_iff R S h

end Cross

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ChartedSpace V M] {n : ℕ}
  (o : HomologicalOrientation M V n) (hn : Module.finrank ℝ V = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {Y : Type} [TopologicalSpace Y]

/-- *The trivial fibration over a base with boundary.* Let {lean}`X` be a compact manifold with
collared boundary whose interior $`\iota : M \to X` is oriented, and let
$`\beta \in H_k(Y; \mathbb{Z})`. The relative cross product
$`[X, \partial X] \times \beta \in H_{n+k}(X \times Y, \partial X \times Y; \mathbb{Z})` lives over
the fundamental class of {lean}`X` at an interior point, for the projection $`X \times Y \to X`,
exactly when $`\beta \ne 0`.
-/
theorem livesOverFundamentalClassRel_singularHomologyCrossRel_fundamentalClassRel_iff (x : M)
    {k m : ℕ} (h : n + k = m)
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k :
      ModuleCat.{0} ℤ)} :
    LivesOverFundamentalClassRel (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))
        ((id : X → X) ∘ Prod.fst) (mem_range_self x)
        ((TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) (range ι)ᶜ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) n k m h).hom
            (o.fundamentalClassRel hn hι hιf hf ⊗ₜ β)) ↔
      β ≠ 0 := by
  refine ⟨fun hβ ↦ hβ.right_ne_zero_of_singularHomologyCrossRel _ _ h, fun hβ h₀ ↦ ?_⟩
  -- Restricting to the fibre over `ι x` gives the relative cross product of the image of the local
  -- orientation at `x` with `β`.
  have e := localHomologyRestriction_singularHomologyCrossRel_tmul (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (id : X → X) (mem_range_self x) h
    (o.fundamentalClassRel hn hι hιf hf) β
  -- For `p = id`, the sets `id ⁻¹' s` in `e` and `e'` are `s` by definition (`Set.preimage_id`),
  -- and `(id ∘ fst)⁻¹' {ι x}` in `h₀` is `fst⁻¹' (id ⁻¹' {ι x})` (`Set.preimage_comp`), so `e`
  -- and `h₀` compose and `e'` is the restriction of `[X, ∂X]` to the local homology at `ι x`.
  have e' : localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (preimage_mono (f := (id : X → X)) (singleton_subset_iff.2 (mem_range_self x))) n
        (o.fundamentalClassRel hn hι hιf hf) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom (o x).val :=
    o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x
  refine o.singularHomologyCrossRel_localHomologyIsoOfIsOpenEmbedding_hom_ne_zero hn hι x h hβ ?_
  rw [← e']
  exact e.symm.trans h₀

end HomologicalOrientation

end TauCeti
