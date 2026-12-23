/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Infinite
import scripts.DocRoles

set_option doc.verso true

/-!
# The mod $`2` cohomology ring of infinite real projective space

The infinite real projective space $`\mathrm{RP}^\infty` is the rank-one infinite Grassmannian
{lean}`TauCeti.infiniteGrassmannian ℝ 1`, the colimit in {name}`TopCat` of the finite projective
spaces along the inclusions $`\mathrm{RP}^n \subseteq \mathrm{RP}^{n+1}`, with its final topology.
This file computes its mod $`2` cohomology ring (Hatcher, Theorem 3.19):

$`H^*(\mathrm{RP}^\infty; \mathbb{F}_2) \cong \mathbb{F}_2[a]`, $`|a| = 1`

({forward}`TauCeti.RealProjectiveSpace.Infinite.singularCohomologyAlgEquiv`), where $`a` is the
nonzero class of $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)`. This is the class whose pullbacks along
classifying maps are the first Stiefel–Whitney classes of real line bundles.

## The argument

The stage $`\mathrm{RP}^N \to \mathrm{RP}^\infty`
({name}`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`) is $`N`-connected
({name}`TauCeti.RealProjectiveSpace.isNConnected_toInfiniteGrassmannian`). Indeed the inclusion
$`\mathrm{RP}^m \to \mathrm{RP}^{m+1}` is the inclusion of the $`m`-skeleton, hence $`m`-connected
({name}`TauCeti.RealProjectiveSpace.isNConnected_inclusion`), and in a sequential colimit of $`T_1`
spaces along closed embeddings every compact set lies in a finite stage, so the stage $`N` is as
connected as the maps after it ({name}`TauCeti.TopCat.isNConnected_ι_app_of_isColimit`). So
restriction from $`\mathrm{RP}^\infty` to $`\mathrm{RP}^N` is an isomorphism on $`H^d` for $`d < N`
and injective for $`d = N`, with any coefficients
({forward}`TauCeti.RealProjectiveSpace.isIso_singularCohomologyMap_toInfiniteGrassmannian`,
{forward}`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_toInfiniteGrassmannian`).

With the truncated polynomial ring
$`H^*(\mathrm{RP}^N; \mathbb{F}_2) \cong \mathbb{F}_2[a] / (a^{N + 1})`
({name}`TauCeti.RealProjectiveSpace.singularCohomologyAlgEquiv`), this gives:

* every group $`H^d(\mathrm{RP}^\infty; \mathbb{F}_2)` is one-dimensional, like
  $`H^d(\mathrm{RP}^{d+1}; \mathbb{F}_2)`
  ({forward}`TauCeti.RealProjectiveSpace.Infinite.finrank_modTwoCohomology`);
* for a nonzero class $`a \in H^1(\mathrm{RP}^\infty; \mathbb{F}_2)` every power $`a^d` is nonzero,
  since it restricts to the nonzero power $`a^d` of the restriction of $`a` to $`\mathrm{RP}^d`
  ({forward}`TauCeti.RealProjectiveSpace.Infinite.of_one_pow_ne_zero`), so $`a^d` spans
  $`H^d(\mathrm{RP}^\infty; \mathbb{F}_2)` and evaluation of polynomials at $`a` is bijective.

## Main results

* {forward}`TauCeti.RealProjectiveSpace.isIso_singularCohomologyMap_toInfiniteGrassmannian`,
  {forward}`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_toInfiniteGrassmannian`:
  restriction from $`\mathrm{RP}^\infty` to $`\mathrm{RP}^N` is an isomorphism below degree $`N` and
  injective in degree $`N`.
* {forward}`TauCeti.RealProjectiveSpace.Infinite.finrank_modTwoCohomology`:
  $`H^d(\mathrm{RP}^\infty; \mathbb{F}_2) \cong \mathbb{F}_2`.
* {forward}`TauCeti.RealProjectiveSpace.Infinite.span_singleton_eq_top_iff`: a class spans
  $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)` exactly when it is nonzero.
* {forward}`TauCeti.RealProjectiveSpace.Infinite.generator`,
  {forward}`TauCeti.RealProjectiveSpace.Infinite.eq_generator_iff`: the generator $`a`, the unique
  nonzero class of $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)`.
* {forward}`TauCeti.RealProjectiveSpace.Infinite.singularCohomologyMap_generator_ne_zero`: it
  restricts to a nonzero class on $`\mathrm{RP}^N` for $`N \ge 1`.
* {forward}`TauCeti.RealProjectiveSpace.Infinite.of_one_pow_ne_zero`: its powers are all nonzero.
* {forward}`TauCeti.RealProjectiveSpace.Infinite.singularCohomologyAlgEquiv`:
  $`\mathbb{F}_2[X] \simeq H^*(\mathrm{RP}^\infty; \mathbb{F}_2)`, an isomorphism of
  $`\mathbb{F}_2`-algebras, sending $`X` to $`a`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.19, and Section 4.1, Corollary 4.12.
* J. Milnor and J. Stasheff, _Characteristic Classes_, §5 and Lemma 4.3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Polynomial Module

namespace TauCeti.RealProjectiveSpace

/-- *Restriction from $`\mathrm{RP}^\infty` to $`\mathrm{RP}^N` is an isomorphism on cohomology
below degree {lean}`N`*: for every coefficient ring {lean}`R`, every {lean}`R`-module {lean}`M` and
every $`m < N`, the stage $`\mathrm{RP}^N \to \mathrm{RP}^\infty` induces an isomorphism
$`H^m(\mathrm{RP}^\infty; M) \to H^m(\mathrm{RP}^N; M)`. -/
theorem isIso_singularCohomologyMap_toInfiniteGrassmannian {N : ℕ} (R : Type) [Ring R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ} (hm : m < N) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (toInfiniteGrassmannian N)) m) :=
  (isNConnected_toInfiniteGrassmannian N).isIso_singularCohomologyMap R k M hm

/-- *Restriction from $`\mathrm{RP}^\infty` to $`\mathrm{RP}^N` is injective on cohomology up to
degree {lean}`N`*: for every coefficient ring {lean}`R`, every {lean}`R`-module {lean}`M` and every
$`m \le N`, the stage $`\mathrm{RP}^N \to \mathrm{RP}^\infty` induces a monomorphism
$`H^m(\mathrm{RP}^\infty; M) \to H^m(\mathrm{RP}^N; M)`. -/
theorem mono_singularCohomologyMap_toInfiniteGrassmannian {N : ℕ} (R : Type) [Ring R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ} (hm : m ≤ N) :
    Mono (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (toInfiniteGrassmannian N)) m) :=
  (isNConnected_toInfiniteGrassmannian N).mono_singularCohomologyMap R k M hm

namespace Infinite

/-! ### The mod $`2` cohomology of $`\mathrm{RP}^\infty` -/

/-- The cohomology $`H^d(\mathrm{RP}^\infty; \mathbb{F}_2)` of infinite real projective space
$`\mathrm{RP}^\infty`, the rank-one infinite Grassmannian of $`\mathbb{R}`, with coefficients in
$`\mathbb{F}_2`, as a type: the graded piece of degree {lean}`d` of the mod $`2` cohomology ring
$`\bigoplus_d H^d(\mathrm{RP}^\infty; \mathbb{F}_2)` ({name}`TopCat.singularCohomologyGRing`). -/
abbrev ModTwoCohomology (d : ℕ) : Type :=
  (TopCat.of (infiniteGrassmannian ℝ 1)).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) d

/-- The pullback $`H^d(\mathrm{RP}^\infty; \mathbb{F}_2) \to H^d(\mathrm{RP}^N; \mathbb{F}_2)` along
the stage $`\mathrm{RP}^N \to \mathrm{RP}^\infty`. -/
private abbrev restrict (N d : ℕ) :
    ModTwoCohomology d → RealProjectiveSpace.ModTwoCohomology N d :=
  TopCat.singularCohomologyMap (TopCat.ofHom (toInfiniteGrassmannian N)) d

/-- Restriction to $`\mathrm{RP}^N` is injective on $`H^d(-; \mathbb{F}_2)` for $`d \le N`. The unit
{lean}`𝟙_ (ModuleCat.{0} (ZMod 2))` of {lean}`ModuleCat (ZMod 2)` is by definition
{lean}`ModuleCat.of (ZMod 2) (ZMod 2)`. -/
private theorem injective_restrict {N d : ℕ} (hd : d ≤ N) : Function.Injective (restrict N d) :=
  (ModuleCat.mono_iff_injective _).1
    (mono_singularCohomologyMap_toInfiniteGrassmannian (ZMod 2) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) hd)

/-- Restriction to $`\mathrm{RP}^N` is an isomorphism
$`H^d(\mathrm{RP}^\infty; \mathbb{F}_2) \simeq H^d(\mathrm{RP}^N; \mathbb{F}_2)` for $`d < N`. -/
private def restrictLinearEquiv {N d : ℕ} (hd : d < N) :
    ModTwoCohomology d ≃ₗ[ZMod 2] RealProjectiveSpace.ModTwoCohomology N d :=
  haveI := isIso_singularCohomologyMap_toInfiniteGrassmannian (N := N) (ZMod 2) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) hd
  (asIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.ofHom (toInfiniteGrassmannian N)) d)).toLinearEquiv

/-- *Every cohomology group of $`\mathrm{RP}^\infty` with coefficients in $`\mathbb{F}_2` is
one-dimensional*: restriction identifies $`H^d(\mathrm{RP}^\infty; \mathbb{F}_2)` with
$`H^d(\mathrm{RP}^{d+1}; \mathbb{F}_2) \cong \mathbb{F}_2`. -/
theorem finrank_modTwoCohomology (d : ℕ) : finrank (ZMod 2) (ModTwoCohomology d) = 1 :=
  (restrictLinearEquiv d.lt_succ_self).finrank_eq.trans
    (RealProjectiveSpace.finrank_modTwoCohomology d.le_succ)

/-- A class $`a \in H^1(\mathrm{RP}^\infty; \mathbb{F}_2)` spans this one-dimensional group exactly
when it is nonzero. -/
theorem span_singleton_eq_top_iff {a : ModTwoCohomology 1} :
    Submodule.span (ZMod 2) {a} = ⊤ ↔ a ≠ 0 :=
  span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_modTwoCohomology 1) a

/-- The group $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)` has a nonzero class. -/
theorem exists_ne_zero : ∃ a : ModTwoCohomology 1, a ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := ZMod 2)
    ((finrank_modTwoCohomology 1).symm ▸ Nat.one_pos)
  exact exists_ne 0

/-- *The generator $`a \in H^1(\mathrm{RP}^\infty; \mathbb{F}_2)`*: the nonzero class of this
one-dimensional group, which is unique
({forward}`TauCeti.RealProjectiveSpace.Infinite.eq_generator_iff`). Its pullbacks along classifying
maps are the first Stiefel–Whitney classes of real line bundles. -/
def generator : ModTwoCohomology 1 :=
  exists_ne_zero.choose

theorem generator_ne_zero : generator ≠ 0 :=
  exists_ne_zero.choose_spec

theorem span_generator : Submodule.span (ZMod 2) {generator} = ⊤ :=
  span_singleton_eq_top_iff.2 generator_ne_zero

/-- *$`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)` has a single nonzero class*: a class is the generator
exactly when it is nonzero. -/
theorem eq_generator_iff {a : ModTwoCohomology 1} : a = generator ↔ a ≠ 0 := by
  refine ⟨fun h ↦ h ▸ generator_ne_zero, fun ha ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' generator generator_ne_zero).1
    (finrank_modTwoCohomology 1) a
  have hc : c ≠ 0 := by rintro rfl; exact ha (zero_smul _ _)
  fin_cases c
  · exact absurd rfl hc
  · exact one_smul _ _

/-- *The generator of $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)` restricts to a nonzero class on
$`\mathrm{RP}^N`* for $`N \ge 1`, since restriction along the stage
$`\mathrm{RP}^N \to \mathrm{RP}^\infty` is injective on $`H^1`. -/
theorem singularCohomologyMap_generator_ne_zero {N : ℕ} (hN : N ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (toInfiniteGrassmannian N)) 1 generator ≠ 0 :=
  fun h ↦ generator_ne_zero (injective_restrict (Nat.one_le_iff_ne_zero.2 hN)
    (h.trans (map_zero _).symm))

/-- *The powers of the generator of $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)` are all nonzero.* For a
class {lean}`a` spanning $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)`, that is, the nonzero class, every
power $`a^d` in the mod $`2` cohomology ring of $`\mathrm{RP}^\infty` is nonzero: it restricts to
the nonzero power $`a^d` of the restriction of {lean}`a` to $`\mathrm{RP}^{d+1}`. -/
theorem of_one_pow_ne_zero {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤)
    (d : ℕ) : DirectSum.of ModTwoCohomology 1 a ^ d ≠ 0 := by
  have ha' : restrict (d + 1) 1 a ≠ 0 := fun h ↦ span_singleton_eq_top_iff.1 ha
    (injective_restrict (by omega) (h.trans (map_zero _).symm))
  have hpow := RealProjectiveSpace.of_one_pow_ne_zero
    ((RealProjectiveSpace.span_singleton_eq_top_iff (by omega)).2 ha') d.le_succ
  refine fun h ↦ hpow ?_
  rw [← TopCat.singularCohomologyAlgHom_of, ← map_pow, h, map_zero]

/-! ### The cohomology ring -/

/-- The polynomials in a class {lean}`a` spanning $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)` exhaust
the cohomology ring: every class of degree $`d` is a multiple of $`a^d`. -/
theorem surjective_aeval_of_one {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    Function.Surjective (aeval (R := ZMod 2) (DirectSum.of ModTwoCohomology 1 a)) :=
  DirectSum.surjective_aeval_of_one fun d ↦
    (span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_modTwoCohomology d) _).2
      (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha d))

/-- There are no relations among the powers of a class {lean}`a` spanning
$`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)`: evaluation of polynomials at {lean}`a` is injective. -/
theorem injective_aeval_of_one {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    Function.Injective (aeval (R := ZMod 2) (DirectSum.of ModTwoCohomology 1 a)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext d
  rw [coeff_zero]
  exact DirectSum.coeff_eq_zero_of_aeval_of_one_eq_zero hp (of_one_pow_ne_zero ha d)

/-- *The mod $`2` cohomology ring of $`\mathrm{RP}^\infty` is a polynomial ring* (Hatcher, Theorem
3.19): for a class {lean}`a` spanning $`H^1(\mathrm{RP}^\infty; \mathbb{F}_2)`, that is, its nonzero
class, evaluating polynomials at {lean}`a` is an isomorphism of $`\mathbb{F}_2`-algebras
$`\mathbb{F}_2[X] \simeq H^*(\mathrm{RP}^\infty; \mathbb{F}_2)`. -/
def singularCohomologyAlgEquiv {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    (ZMod 2)[X] ≃ₐ[ZMod 2] ⨁ d, ModTwoCohomology d :=
  AlgEquiv.ofBijective _ ⟨injective_aeval_of_one ha, surjective_aeval_of_one ha⟩

/-- The isomorphism $`\mathbb{F}_2[X] \simeq H^*(\mathrm{RP}^\infty; \mathbb{F}_2)` evaluates a
polynomial at {lean}`a`. -/
@[simp]
theorem singularCohomologyAlgEquiv_apply {a : ModTwoCohomology 1}
    (ha : Submodule.span (ZMod 2) {a} = ⊤) (p : (ZMod 2)[X]) :
    singularCohomologyAlgEquiv ha p = aeval (DirectSum.of ModTwoCohomology 1 a) p :=
  (rfl)

end Infinite

end TauCeti.RealProjectiveSpace
