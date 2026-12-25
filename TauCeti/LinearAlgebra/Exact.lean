/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Dimension.RankNullity

import Mathlib.LinearAlgebra.Dual.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Exact sequences of linear maps

An injective exact pair identifies the source with the kernel of the second map via
{forward}`Function.Exact.linearEquivOfInjective`, with simp formulas for both directions. A scalar
killing the target of an exact pair kills the cokernel of its first map
({forward}`Function.Exact.smul_mem_range`).

This file records elementary constructions and consequences for exact pairs of linear maps,
including the exactness of $`U' \to V \to B \times A` built from two exact stages $`U' \to U \to B`
and $`U \to V \to A` ({forward}`Function.Exact.comp_prod`, with
{forward}`LinearMap.surjective_prod_of_comp_eq_zero`), the exactness of products with an identity
factor ({forward}`Function.Exact.prodMap_id_comp_fst`,
{forward}`Function.Exact.id_prodMap_comp_snd`), the left exactness of $`\operatorname{Hom}` over a
noncommutative ring ({forward}`Function.Exact.lcomp_of_surjective`), its covariant counterpart
({forward}`Function.Exact.compRight_of_injective`), the exactness of transposition over a field
({forward}`Function.Exact.dualMap`), the generators and relations of an extension
({forward}`Function.Exact.surjective_coprod`, {forward}`TauCeti.ker_coprod_eq_map_prod_top`), the
horseshoe step {forward}`TauCeti.exists_surjective_ker_exact`, the short exact sequence of kernels
{forward}`TauCeti.exact_ker_comp` attached to a surjection and a further map, the exact sequence
$`G \sqcap P \to G \to G / (G \sqcap P)` for submodules $`G` and $`P`
({forward}`Submodule.exists_exact_codRestrict_mkQ`), the short exact sequence
$`0 \to \ker f \to M \to \operatorname{range} f \to 0` of a linear map
({forward}`LinearMap.exact_subtype_rangeRestrict`), which splits when $`\operatorname{range} f` is
projective ({forward}`LinearMap.exists_leftInverse_subtype_ker_of_projective_range`,
{forward}`LinearMap.projective_iff_projective_ker_of_projective_range`), the isomorphisms on kernels
and cokernels induced by a map of two-term complexes whose cone $`K_0 \to C_0 \times K_1 \to C_1` is
short exact ({forward}`Function.Exact.bijective_restrict_ker_of_prod_coprod`,
{forward}`Function.Exact.bijective_mapQ_range_of_prod_coprod`), the exact sequence
$`0 \to \ker f \to \ker(g \circ f) \to \ker g \to \operatorname{coker}(f) \to \operatorname{coker}(g \circ f) \to \operatorname{coker}(g) \to 0`
of a composition, with middle maps {forward}`LinearMap.kerCompToKer`,
{forward}`LinearMap.kerToCoker` and {forward}`LinearMap.cokerToCokerComp`
({forward}`LinearMap.exact_kerCompToKer_kerToCoker` and its neighbours), with
{forward}`LinearMap.surjective_kerCompToKer` when $`f` is onto, the dimension counts along it
({forward}`LinearMap.finrank_ker_comp_eq_finrank_ker_add` and its neighbours) and the
compatibilities between the sequences of the composites of three maps
({forward}`LinearMap.kerToCoker_comp_kerCompToKer` and its neighbours), the exact sequence
$`0 \to \ker (f, g) \to \ker g \to N \to 0` of a map $`(f, g) : M \to N \times P` onto its target
({forward}`LinearMap.exact_inclusion_ker_prod`, {forward}`LinearMap.surjective_comp_subtype_ker`),
with the resulting dimension counts {forward}`LinearMap.finrank_ker_comp_of_surjective` and
{forward}`LinearMap.finrank_ker_eq_of_surjective_prod`, the dimension $`\dim X + \dim Y - \dim T` of
the transverse fibre product $`\{(\xi, \eta) \mid \alpha(\xi) = \beta(\eta)\}` of
$`\alpha : X \to T` and $`\beta : Y \to T` ({forward}`LinearMap.finrank_ker_coprod_neg_add`, and
{forward}`LinearMap.finrank_ker_coprod_neg` in terms of given dimensions), the dimension of the
homology of a complex of finite-dimensional vector spaces in terms of the two cokernels
({forward}`LinearMap.finrank_map_mkQ_ker_add_finrank`), and the vanishing of the alternating sum of
ranks along a long exact sequence of finitely generated modules of the shape produced by a homology
theory,

```
⋯ ⟶ Aₙ ⟶ Bₙ ⟶ Cₙ ⟶ Aₙ₋₁ ⟶ ⋯ ⟶ A₀ ⟶ B₀ ⟶ C₀ ⟶ 0,
```

({forward}`TauCeti.finsum_neg_one_pow_finrank_eq_zero_of_exact`). Mathlib's
{name (scope := "Mathlib.Algebra.Exact.Sequence")}`Module.sum_neg_one_pow_finrank_eq_zero_of_exact`
treats a finite exact sequence indexed by {forward_lean}`Fin (n + 2)` with a single family of
spaces; the long exact sequences of homology theories are instead indexed by $`\mathbb{N}` with
three families of spaces, which is the form taken here. The ring needs {name}`StrongRankCondition`
and the rank–nullity property ({name}`HasRankNullity`), so this holds over a division ring and over
a commutative domain such as $`\mathbb{Z}`, where the rank of a finitely generated abelian group is
the rank of its free part. Its degreewise step is
{forward}`Function.Exact.finrank_eq_finrank_range_add_finrank_range`: in an exact pair
$`A \to B \to C` with $`A` and $`C` finitely generated, the rank of $`B` is the sum of the ranks of
the two images.

For four consecutive maps, {forward}`LinearMap.finrank_sub_finrank_sub_finrank_of_exact` gives the
alternating dimension difference with endpoint kernel corrections.

A short exact sequence $`0 \to K \to X \to Y \to 0` with $`Y` projective splits as
$`X \simeq K \times Y` ({forward}`Function.Exact.exists_linearEquiv_prod_of_projective`).

For an exact augmented sequence with one family of modules over such a ring,
{forward}`TauCeti.sum_range_neg_one_pow_finrank_eq_add_of_exact` records the finite alternating sum
with its final image correction. It applies even when the full resolution is unbounded.
-/

public section

namespace Function.Exact

/-- The product of exact pairs of linear maps is exact. -/
theorem prodMap {R M₁ N₁ P₁ M₂ N₂ P₂ : Type*} [Semiring R]
    [AddCommMonoid M₁] [AddCommMonoid N₁] [AddCommMonoid P₁]
    [AddCommMonoid M₂] [AddCommMonoid N₂] [AddCommMonoid P₂]
    [Module R M₁] [Module R N₁] [Module R P₁] [Module R M₂] [Module R N₂] [Module R P₂]
    {f₁ : M₁ →ₗ[R] N₁} {g₁ : N₁ →ₗ[R] P₁} {f₂ : M₂ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] P₂}
    (h₁ : Exact f₁ g₁) (h₂ : Exact f₂ g₂) :
    Exact (f₁.prodMap f₂) (g₁.prodMap g₂) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y₁, hy₁⟩ := (h₁ x.1).1 (congrArg Prod.fst hx)
    obtain ⟨y₂, hy₂⟩ := (h₂ x.2).1 (congrArg Prod.snd hx)
    exact ⟨(y₁, y₂), by ext <;> assumption⟩
  · rintro ⟨y, rfl⟩
    exact Prod.ext ((h₁ _).2 ⟨y.1, rfl⟩) ((h₂ _).2 ⟨y.2, rfl⟩)

/-- *Composing two exact stages.* If $`U' \to U \to B` and $`U \to V \to A` are exact, and
$`h : V \to B` extends $`g' : U \to B` along {lean}`f`, then $`U' \to V \to B \times A`, with the
map $`v \mapsto (h v, g v)`, is exact. -/
theorem comp_prod {R U' U V B A : Type*} [Semiring R] [AddCommMonoid U']
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid B] [AddCommMonoid A] [Module R U']
    [Module R U] [Module R V] [Module R B] [Module R A] {f' : U' →ₗ[R] U} {g' : U →ₗ[R] B}
    {f : U →ₗ[R] V} {g : V →ₗ[R] A} {h : V →ₗ[R] B} (hfg' : Exact f' g')
    (hfg : Exact f g) (hhf : h ∘ₗ f = g') :
    Exact (f ∘ₗ f') (h.prod g) := by
  have hhf' (u : U) : h (f u) = g' u := LinearMap.congr_fun hhf u
  intro v
  rw [LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hv₁, hv₂⟩
    obtain ⟨u, rfl⟩ := (hfg v).1 hv₂
    obtain ⟨u', rfl⟩ := (hfg' u).1 (by rw [← hhf']; exact hv₁)
    exact ⟨u', rfl⟩
  · rintro ⟨u', rfl⟩
    exact ⟨by simp [hhf', hfg'.apply_apply_eq_zero], hfg.apply_apply_eq_zero _⟩

section ProdMapId

variable {R U V W Z : Type*} [Semiring R] [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
  [AddCommMonoid Z] [Module R U] [Module R V] [Module R W] [Module R Z]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W}

/-- If $`U \to V \to W` is exact, then so is $`U \times Z \to V \times Z \to W`, with maps
$`f \times id` and {lean}`g ∘ Prod.fst`. -/
theorem prodMap_id_comp_fst (hfg : Exact f g) :
    Exact (f.prodMap (LinearMap.id : Z →ₗ[R] Z)) (g ∘ₗ LinearMap.fst R V Z) := by
  rintro ⟨v, w⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, Set.mem_range,
    LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk.injEq, Prod.exists]
  rw [hfg v]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, w, hu, rfl⟩, fun ⟨u, _, hu, _⟩ ↦ ⟨u, hu⟩⟩

/-- If $`U \to V \to W` is exact, then so is $`Z \times U \to Z \times V \to W`, with maps
$`id \times f` and {lean}`g ∘ Prod.snd`. -/
theorem id_prodMap_comp_snd (hfg : Exact f g) :
    Exact ((LinearMap.id : Z →ₗ[R] Z).prodMap f) (g ∘ₗ LinearMap.snd R Z V) := by
  rintro ⟨w, v⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, Set.mem_range,
    LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk.injEq, Prod.exists]
  rw [hfg v]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨w, u, rfl, hu⟩, fun ⟨_, u, _, hu⟩ ↦ ⟨u, hu⟩⟩

end ProdMapId

section Semiring

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- If $`M --f-\to N --g-\to P` is exact at {lean}`N`, then so is {lean}`M --f--> N --g--> range g`,
with {lean}`g` corestricted to its range. When {lean}`f` is injective,
$`0 \to M \to N \to \operatorname{range} g \to 0` is then a short exact sequence. -/
theorem rangeRestrict (h : Exact f g) : Exact f g.rangeRestrict := fun x ↦ by
  rw [← h x, ← Subtype.coe_inj]
  simp

/-- If $`M --f-\to N --g-\to P` is exact at {lean}`N`, then so is
$`\operatorname{range} f \to N \xrightarrow{g} P`, with the inclusion of the range of {lean}`f`. -/
theorem range_subtype (h : Exact f g) : Exact (LinearMap.range f).subtype g :=
  LinearMap.exact_iff.2 (by rw [Submodule.range_subtype, h.linearMap_ker_eq])

/-- If $`M --f-\to N --g-\to P` is exact at {lean}`N` and the scalar {lean}`r` kills {lean}`P`, then
{lean}`r` multiplies {lean}`N` into the range of {lean}`f`: it kills the cokernel of {lean}`f`. -/
theorem smul_mem_range (h : Exact f g) {r : R} (hr : ∀ p : P, r • p = 0) (y : N) :
    r • y ∈ LinearMap.range f :=
  (h _).1 (by rw [map_smul, hr])

/-- An injective first map in an exact pair identifies its source with the kernel of the
second map. -/
noncomputable def linearEquivOfInjective (h : Exact f g) (hf : Function.Injective f) :
    M ≃ₗ[R] g.ker :=
  (LinearEquiv.ofInjective _ hf).trans (LinearEquiv.ofEq _ _ h.linearMap_ker_eq.symm)

/-- The kernel equivalence followed by inclusion is the first map of the exact pair. -/
@[simp]
theorem coe_linearEquivOfInjective_apply (h : Exact f g) (hf : Function.Injective f) (x : M) :
    (h.linearEquivOfInjective hf x : N) = f x :=
  (rfl)

/-- The inverse kernel equivalence lifts an element through the first map. -/
@[simp]
theorem apply_linearEquivOfInjective_symm (h : Exact f g) (hf : Function.Injective f)
    (x : g.ker) : f ((h.linearEquivOfInjective hf).symm x) = x := by
  rw [← coe_linearEquivOfInjective_apply h hf, LinearEquiv.apply_symm_apply]

/-- The inverse kernel equivalence sends the image of an element back to that element. -/
@[simp]
theorem linearEquivOfInjective_symm_mk (h : Exact f g) (hf : Function.Injective f)
    (x : M) (hx : f x ∈ g.ker) : (h.linearEquivOfInjective hf).symm ⟨f x, hx⟩ = x :=
  hf (by simp)

end Semiring

/-- *Left exactness of $`\operatorname{Hom}`* over a possibly noncommutative ring. If
$`M_1 --f-\to M_2 --g-\to M_3 \to 0` is exact, then precomposition gives a sequence
{lean}`(M₃ →ₗ[R] Q) → (M₂ →ₗ[R] Q) → (M₁ →ₗ[R] Q)` that is exact in the middle, for any ring
{lean}`T` of scalars acting on the $`\operatorname{Hom}` modules through {lean}`Q`. Together with
{name}`LinearMap.lcomp_injective_of_surjective`, this says that
$`0 \to \operatorname{Hom}(M_3, Q) \to \operatorname{Hom}(M_2, Q) \to \operatorname{Hom}(M_1, Q)` is
exact.

This is Mathlib's
{name (scope := "Mathlib.LinearAlgebra.LeftExact")}`LinearMap.exact_lcomp_of_exact_of_surjective`,
whose statement and proof are followed here, without its commutativity assumption on {lean}`R`. -/
theorem lcomp_of_surjective {R T M₁ M₂ M₃ : Type*} (Q : Type*) [Ring R] [Semiring T]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup Q]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R Q] [Module T Q] [SMulCommClass R T Q]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (exac : Exact f g) (surj : Function.Surjective g) :
    Exact (LinearMap.lcomp T Q g) (LinearMap.lcomp T Q f) := by
  intro h
  simp only [LinearMap.lcomp_apply', Set.mem_range]
  refine ⟨fun hh ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · use ((LinearMap.range f).liftQ h (LinearMap.range_le_ker_iff.mpr hh)).comp
      (exac.linearEquivOfSurjective surj).symm.toLinearMap
    ext x
    simp
  · rw [← hy, LinearMap.comp_assoc, exac.linearMap_comp_eq_zero, LinearMap.comp_zero y]

/-- *$`\operatorname{Hom}(P, -)` is left exact.* If $`0 \to M_1 \to M_2 \to M_3` is exact, so is
$`\operatorname{Hom}(P, M_1) \to \operatorname{Hom}(P, M_2) \to \operatorname{Hom}(P, M_3)`, for any
ring {lean}`T` of scalars acting on the $`\operatorname{Hom}` modules through the codomains.
Together with the injectivity of postcomposition with {lean}`f`, this says that
$`0 \to \operatorname{Hom}(P, M_1) \to \operatorname{Hom}(P, M_2) \to \operatorname{Hom}(P, M_3)` is
exact. -/
theorem _root_.Function.Exact.compRight_of_injective {R T M₁ M₂ M₃ : Type*} (P : Type*) [Ring R]
    [Semiring T] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup P]
    [Module R M₁] [Module R M₂] [Module R M₃] [Module R P] [Module T M₁] [Module T M₂]
    [Module T M₃] [SMulCommClass R T M₁] [SMulCommClass R T M₂] [SMulCommClass R T M₃]
    [LinearMap.CompatibleSMul M₁ M₂ T R] [LinearMap.CompatibleSMul M₂ M₃ T R]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (exac : Function.Exact f g)
    (inj : Function.Injective f) :
    Function.Exact (f.compRight T : (P →ₗ[R] M₁) →ₗ[T] (P →ₗ[R] M₂))
      (g.compRight T : (P →ₗ[R] M₂) →ₗ[T] (P →ₗ[R] M₃)) := by
  intro h
  refine ⟨fun hh ↦ ?_, ?_⟩
  · have hmem : ∀ x, h x ∈ LinearMap.range f := fun x ↦
      (exac (h x)).mp (by simpa using LinearMap.congr_fun hh x)
    refine ⟨(LinearEquiv.ofInjective f inj).symm.toLinearMap.comp
      (h.codRestrict (LinearMap.range f) hmem), ?_⟩
    ext x
    simp
  · rintro ⟨u, rfl⟩
    ext x
    simp [exac.apply_apply_eq_zero]

/-- *Transposition is exact over a field.* If $`V_1 --f-\to V_2 --g-\to V_3` is exact, so is
$`V_3^* --g\cdot-\to V_2^* --f\cdot-\to V_1^*`: a functional on {lean}`V₂` vanishing on the range of
{lean}`f`, which is the kernel of {lean}`g`, factors through {lean}`g`. -/
theorem dualMap {K V₁ V₂ V₃ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [AddCommGroup V₃] [Module K V₃] {f : V₁ →ₗ[K] V₂} {g : V₂ →ₗ[K] V₃}
    (h : Exact f g) : Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, h.linearMap_ker_eq]

/-- Given an exact sequence $`M_1 \to M \to M_2`, a surjection $`\pi_1 : P_1 \to M_1` and a lift
$`\sigma : P_2 \to M` of a surjection $`\pi_2 : P_2 \to M_2`, the combined generator map
{lean}`fun ((x, y) : P₁ × P₂) ↦ f (π₁ x) + σ y` of {lean}`M` is surjective. -/
theorem surjective_coprod {R : Type*} [Ring R] {M₁ M M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂] {P₁ P₂ : Type*}
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂] {f : M₁ →ₗ[R] M}
    {g : M →ₗ[R] M₂} (hfg : Exact f g) {π₁ : P₁ →ₗ[R] M₁} (hπ₁ : Function.Surjective π₁)
    {π₂ : P₂ →ₗ[R] M₂} (hπ₂ : Function.Surjective π₂) {σ : P₂ →ₗ[R] M} (hσ : g ∘ₗ σ = π₂) :
    Function.Surjective ((f ∘ₗ π₁).coprod σ) := by
  intro m
  obtain ⟨y, hy⟩ := hπ₂ (g m)
  obtain ⟨m₁, hm₁⟩ :=
    (hfg (m - σ y)).mp (by rw [map_sub, ← hy, ← hσ, LinearMap.comp_apply, sub_self])
  obtain ⟨x, rfl⟩ := hπ₁ m₁
  exact ⟨(x, y), by simp [hm₁]⟩

section TwoTermComplex

open LinearMap

variable {R : Type*} [Ring R] {K₀ K₁ C₀ C₁ : Type*} [AddCommGroup K₀] [Module R K₀]
  [AddCommGroup K₁] [Module R K₁] [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
  {α₀ : K₀ →ₗ[R] C₀} {δ : K₀ →ₗ[R] K₁} {d : C₀ →ₗ[R] C₁} {α₁ : K₁ →ₗ[R] C₁}

/-- If the sequence $`K_0 \to C_0 \times K_1 \to C_1`, given by $`(\alpha_0, \delta)` and by
$`d - \alpha_1`, is exact, then the square formed by {lean}`δ`, {lean}`d`, {lean}`α₀` and {lean}`α₁`
commutes: $`d \circ \alpha_0 = \alpha_1 \circ \delta`. -/
theorem comp_eq_comp_of_prod_coprod (h : Exact (α₀.prod δ) (d.coprod (-α₁))) :
    d ∘ₗ α₀ = α₁ ∘ₗ δ := by
  ext x
  simpa [add_neg_eq_zero] using h.apply_apply_eq_zero x

/-- *A two-term complex map with exact cone is an isomorphism on kernels.* If
$`0 \to K_0 \to C_0 \times K_1 \to C_1`, given by $`(\alpha_0, \delta)` and by $`d - \alpha_1`, is
exact, then {lean}`α₀` restricts to a bijection {lean}`ker δ → ker d`. -/
theorem bijective_restrict_ker_of_prod_coprod
    (hinj : Function.Injective (α₀.prod δ)) (h : Exact (α₀.prod δ) (d.coprod (-α₁))) :
    Function.Bijective (α₀.restrict (p := ker δ) (q := ker d) fun x hx ↦ by
      rw [mem_ker, ← LinearMap.comp_apply, h.comp_eq_comp_of_prod_coprod, LinearMap.comp_apply,
        mem_ker.1 hx, map_zero]) := by
  refine ⟨fun x y hxy ↦ Subtype.ext (hinj (Prod.ext (congrArg Subtype.val hxy) ?_)), ?_⟩
  · simp [mem_ker.1 x.property, mem_ker.1 y.property]
  · rintro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := (h (c, 0)).1 (by simpa using hc)
    exact ⟨⟨x, mem_ker.2 (congrArg Prod.snd hx)⟩, Subtype.ext (congrArg Prod.fst hx)⟩

/-- *A two-term complex map with exact cone is an isomorphism on cokernels.* If
$`K_0 \to C_0 \times K_1 \to C_1 \to 0`, given by $`(\alpha_0, \delta)` and by $`d - \alpha_1`, is
exact, then {lean}`α₁` induces a bijection {lean}`K₁ ⧸ range δ → C₁ ⧸ range d`. -/
theorem bijective_mapQ_range_of_prod_coprod
    (h : Exact (α₀.prod δ) (d.coprod (-α₁))) (hsurj : Function.Surjective (d.coprod (-α₁))) :
    Function.Bijective ((range δ).mapQ (range d) α₁ (by
      rintro _ ⟨x, rfl⟩
      exact ⟨α₀ x,
        by rw [← LinearMap.comp_apply, h.comp_eq_comp_of_prod_coprod, LinearMap.comp_apply]⟩)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun y ↦ ?_⟩
  · induction y using Submodule.Quotient.induction_on with | H k => ?_
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
    obtain ⟨x, hx⟩ := (h (c, k)).1 (by simp [hc])
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, congrArg Prod.snd hx⟩
  · induction y using Submodule.Quotient.induction_on with | H c => ?_
    obtain ⟨⟨c₀, k⟩, hck⟩ := hsurj c
    refine ⟨Submodule.Quotient.mk (-k), (Submodule.Quotient.eq _).2 ⟨-c₀, ?_⟩⟩
    simp only [coprod_apply] at hck
    simp [← hck]

end TwoTermComplex

/-- In a short exact sequence
$`0 \longrightarrow M \longrightarrow N \longrightarrow P \longrightarrow 0` of vector spaces with
{lean}`N` finite-dimensional, $`\dim N = \dim M + \dim P`. -/
theorem finrank_eq_add {k M N P : Type*} [DivisionRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] [FiniteDimensional k N]
    {f : M →ₗ[k] N} {g : N →ₗ[k] P} (h : Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g) :
    Module.finrank k N = Module.finrank k M + Module.finrank k P := by
  rw [← g.finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 hg, finrank_top,
    h.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf, add_comm]

universe v in
/-- In an exact pair $`A \to B \to C` of modules over a ring with {name}`StrongRankCondition` and
{name}`HasRankNullity`, with {lean}`A` and {lean}`C` finitely generated, the rank of {lean}`B` is
the sum of the ranks of the two images. Compare
{forward}`LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact`, which assumes instead that
{lean}`B` is finite-dimensional over a division ring. -/
theorem finrank_eq_finrank_range_add_finrank_range {k A C : Type*} {B : Type v} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{v} k] [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] [Module.Finite k A] [Module.Finite k C]
    {f : A →ₗ[k] B} {g : B →ₗ[k] C} (h : Exact f g) :
    Module.finrank k B =
      Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.range g) := by
  have : Module.Finite k (LinearMap.ker g) := h.linearMap_ker_eq ▸ inferInstance
  rw [← g.finrank_range_add_finrank_ker_of_finite_ker, h.linearMap_ker_eq, add_comm]

section Projective

variable {R K X Y : Type*} [Semiring R] [AddCommGroup K] [Module R K] [AddCommGroup X]
  [Module R X] [AddCommGroup Y] [Module R Y] [Module.Projective R Y] {f : K →ₗ[R] X}
  {g : X →ₗ[R] Y}

/-- *A short exact sequence onto a projective module splits.* If $`0 \to K \to X \to Y \to 0` is
exact and {lean}`Y` is projective, then $`X \simeq K \times Y` compatibly with the inclusion of
{lean}`K` and the projection onto {lean}`Y`. -/
theorem exists_linearEquiv_prod_of_projective (hfg : Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g) :
    ∃ e : X ≃ₗ[R] K × Y, f = e.symm.toLinearMap ∘ₗ LinearMap.inl R K Y ∧
      g = LinearMap.snd R K Y ∘ₗ e.toLinearMap := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨e, he⟩ := (hfg.splitSurjectiveEquiv hf) ⟨s, hs⟩
  exact ⟨e, he⟩

end Projective

end Function.Exact

namespace Submodule

open LinearMap

/-- For submodules {lean}`G` and {lean}`P` of {lean}`M`, the map $`G \to G / (G \sqcap P)`, realised
as {lean}`G → P.mkQ '' G`, is surjective, and exact after any map {lean}`f` whose range in {lean}`G`
is $`G \sqcap P`. -/
theorem exists_exact_codRestrict_mkQ {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {X : Type*} [AddCommGroup X] [Module R X] (G P : Submodule R M) {f : X →ₗ[R] G}
    (hf : ∀ g : G, g ∈ range f ↔ (g : M) ∈ P) :
    ∃ q : G →ₗ[R] G.map P.mkQ, Function.Surjective q ∧ Function.Exact f q ∧
      (G.map P.mkQ).subtype ∘ₗ q = P.mkQ ∘ₗ G.subtype := by
  refine ⟨(P.mkQ ∘ₗ G.subtype).codRestrict _ fun g ↦ mem_map_of_mem g.property, ?_,
    exact_iff.mpr <| ext fun g ↦ ?_, subtype_comp_codRestrict _ _ _⟩
  · rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, by ext; simp⟩
  · rw [hf, mem_ker, ← Subtype.coe_inj]
    simp [Quotient.mk_eq_zero]

end Submodule

namespace TauCeti

/-- If $`M --f-\to N --g-\to P` is exact at {lean}`N` and both {lean}`M` and {lean}`P` are trivial,
then so is {lean}`N`. -/
theorem subsingleton_of_exact {M N P : Type*} [Zero P] {f : M → N} {g : N → P}
    (h : Function.Exact f g) [Subsingleton M] [Subsingleton P] : Subsingleton N :=
  ⟨fun x y ↦ by
    -- `P` is trivial, so both `x` and `y` are hit by `f`; `M` is trivial, so by the same element.
    obtain ⟨a, rfl⟩ := (h x).1 (Subsingleton.elim _ _)
    obtain ⟨b, rfl⟩ := (h y).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim a b]⟩

section ShortExact

open LinearMap

variable {R : Type*} [Ring R] {M₁ M M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
  {P₁ P₂ Q₂ : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  [AddCommGroup Q₂] [Module R Q₂]

/-- *The relations of an extension.* Let $`f : M_1 \to M` be injective and $`g : M \to M_2` kill its
image. Let $`\pi_1 : P_1 \to M_1` be a map, $`\pi_2 : P_2 \to M_2` a map whose kernel is the image
of the relations $`\varphi : Q_2 \to P_2`, and $`\sigma : P_2 \to M` a lift of {lean}`π₂` through
{lean}`g`. Let $`X : Q_2 \to P_1` express the lifted relations through {lean}`π₁`:
$`(f \circ \pi_1) \circ X = \sigma \circ \varphi`. Then the kernel of the combined generator map
{lean}`fun ((x, y) : P₁ × P₂) ↦ f (π₁ x) + σ y` is the image of {lean}`ker π₁ × Q₂` under
$`(x, z) \mapsto (x - X z, \varphi z)`. In matrix terms, relation matrices $`\psi` of {lean}`M₁` and
{lean}`φ` of {lean}`M₂` give the block upper triangular relation matrix
$`[[\psi, -X], [0, \varphi]]` of {lean}`M`. -/
theorem ker_coprod_eq_map_prod_top {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂}
    (hf : Function.Injective f) (hgf : g ∘ₗ f = 0) (π₁ : P₁ →ₗ[R] M₁) {π₂ : P₂ →ₗ[R] M₂}
    {φ : Q₂ →ₗ[R] P₂} (hφ : range φ = ker π₂) {σ : P₂ →ₗ[R] M} (hσ : g ∘ₗ σ = π₂)
    {X : Q₂ →ₗ[R] P₁} (hX : (f ∘ₗ π₁) ∘ₗ X = σ ∘ₗ φ) :
    ker ((f ∘ₗ π₁).coprod σ) =
      ((ker π₁).prod ⊤).map ((fst R P₁ Q₂ - X ∘ₗ snd R P₁ Q₂).prod (φ ∘ₗ snd R P₁ Q₂)) := by
  have hX' (z : Q₂) : f (π₁ (X z)) = σ (φ z) := LinearMap.congr_fun hX z
  set T := (fst R P₁ Q₂ - X ∘ₗ snd R P₁ Q₂).prod (φ ∘ₗ snd R P₁ Q₂)
  have hT (x : P₁) (z : Q₂) : T (x, z) = (x - X z, φ z) := rfl
  ext ⟨x, y⟩
  rw [mem_ker, coprod_apply, comp_apply]
  constructor
  · intro h
    -- The second coordinate is a relation of `M₂`, hence of the form `φ z`.
    have hy : y ∈ range φ := by
      rw [hφ, mem_ker, ← hσ, comp_apply]
      simpa [← comp_apply g f, hgf] using congrArg g h
    obtain ⟨z, rfl⟩ := hy
    refine ⟨(x + X z, z), ⟨mem_ker.2 (hf ?_), trivial⟩, by rw [hT, add_sub_cancel_right]⟩
    rw [map_add, map_add, hX', h, map_zero]
  · rintro ⟨⟨x', z⟩, ⟨hx', -⟩, hxy⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hT x' z ▸ hxy)
    rw [map_sub, map_sub, mem_ker.1 hx', hX', map_zero, zero_sub, neg_add_cancel]

/-- *The horseshoe step.* Given a short exact sequence $`0 \to M_1 --f-\to M --g-\to M_2 \to 0`, a
surjection $`\pi_1 : P_1 \to M_1` and a surjection $`\pi_2 : P_2 \to M_2` from a projective module,
there is a surjection $`\pi : P_1 \times P_2 \to M` with
$`\pi \circ \operatorname{inl} = f \circ \pi_1` and $`g \circ \pi = \pi_2 \circ \operatorname{snd}`,
so that {lean}`π₁`, $`\pi` and {lean}`π₂` form a map to the given sequence from the split sequence
$`0 \to P_1 \xrightarrow{\operatorname{inl}} P_1 \times P_2 \xrightarrow{\operatorname{snd}} P_2 \to 0`.
Restricting {name}`inl` and {name}`snd` to the kernels makes $`\ker \pi` an extension of
{lean}`ker π₂` by {lean}`ker π₁`. -/
theorem exists_surjective_ker_exact [Module.Projective R P₂] {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {π₁ : P₁ →ₗ[R] M₁} (hπ₁ : Function.Surjective π₁)
    {π₂ : P₂ →ₗ[R] M₂} (hπ₂ : Function.Surjective π₂) :
    ∃ π : (P₁ × P₂) →ₗ[R] M, Function.Surjective π ∧
      π ∘ₗ inl R P₁ P₂ = f ∘ₗ π₁ ∧ g ∘ₗ π = π₂ ∘ₗ snd R P₁ P₂ ∧
      ∃ (i : ker π₁ →ₗ[R] ker π) (p : ker π →ₗ[R] ker π₂),
        (∀ x, (i x : P₁ × P₂) = ((x : P₁), 0)) ∧ (∀ z, (p z : P₂) = (z : P₁ × P₂).2) ∧
        Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  -- Lift `π₂` along `g` to `σ : P₂ → M`, and send `(x, y)` to `f (π₁ x) + σ y`.
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g π₂ hg
  have hgσ (y : P₂) : g (σ y) = π₂ y := LinearMap.congr_fun hσ y
  -- Every element of `ker g` is `f (π₁ x)` for some `x`.
  have hlift {m : M} (hm : g m = 0) : ∃ x, f (π₁ x) = m := by
    obtain ⟨m₁, rfl⟩ := (hfg m).mp hm
    obtain ⟨x, rfl⟩ := hπ₁ m₁
    exact ⟨x, rfl⟩
  let π := (f ∘ₗ π₁).coprod σ
  have hπ (z : P₁ × P₂) : π z = f (π₁ z.1) + σ z.2 := rfl
  refine ⟨π, hfg.surjective_coprod hπ₁ hπ₂ hσ, coprod_inl _ _, LinearMap.ext fun z ↦ ?_,
    (inl R _ _).restrict fun x hx ↦ ?_, (snd R _ _).restrict fun z hz ↦ ?_, fun _ ↦ rfl,
    fun _ ↦ rfl, fun x y hxy ↦ ?_, fun z ↦ ?_, fun y ↦ ?_⟩
  · simp [hπ, hgσ, hfg.apply_apply_eq_zero]
  · simp_all
  · rw [mem_ker] at hz ⊢
    simpa [hπ, hgσ, hfg.apply_apply_eq_zero] using congrArg g hz
  · exact Subtype.ext (Prod.ext_iff.mp (congrArg Subtype.val hxy)).1
  · obtain ⟨⟨x, y⟩, hz⟩ := z
    have hz' : f (π₁ x) + σ y = 0 := (hπ _).symm.trans hz
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hy : y = 0 := congrArg Subtype.val h
      subst hy
      exact ⟨⟨x, mem_ker.mpr (hf (by simpa using hz'))⟩, rfl⟩
    · rintro ⟨x', hx'⟩
      exact Subtype.ext (congrArg (fun z ↦ (Subtype.val z).2) hx').symm
  · obtain ⟨y, hy⟩ := y
    obtain ⟨x, hx⟩ := hlift (m := σ y) (by rwa [hgσ, ← mem_ker])
    exact ⟨⟨(-x, y), by simp [hπ, hx]⟩, rfl⟩

/-- For a surjection $`\pi : P \to M` and a linear map $`g : M \to M_2`, the sequence
$`0 \to \ker \pi \to \ker (g \circ \pi) \to \ker g \to 0`, given by inclusion and by {lean}`π`, is
exact. -/
theorem exact_ker_comp {P : Type*} [AddCommGroup P] [Module R P] {π : P →ₗ[R] M}
    (hπ : Function.Surjective π) (g : M →ₗ[R] M₂) :
    Function.Injective (Submodule.inclusion (ker_le_ker_comp π g)) ∧
      Function.Exact (Submodule.inclusion (ker_le_ker_comp π g))
        (π.restrict (p := ker (g ∘ₗ π)) (q := ker g) fun _ hx ↦ by simpa using hx) ∧
      Function.Surjective (π.restrict (p := ker (g ∘ₗ π)) (q := ker g)
        fun _ hx ↦ by simpa using hx) := by
  refine ⟨Submodule.inclusion_injective _, fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := x
    refine ⟨fun h ↦ ⟨⟨x, mem_ker.mpr (congrArg Subtype.val h)⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, hxy⟩
    obtain rfl : y = x := congrArg Subtype.val hxy
    exact Subtype.ext (mem_ker.mp hy)
  · obtain ⟨y, hy⟩ := y
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨⟨x, by simpa using hy⟩, rfl⟩

end ShortExact

/-- If $`M --f-\to N --g-\to P` is exact at {lean}`N`, {lean}`M` is finite and {lean}`P` is a
Noetherian module, then {lean}`N` is finite. For a division ring this is the finite-dimensional
statement.

This is deduced from {name}`Module.Finite.of_exact`, which asks the second map to be surjective, by
corestricting {lean}`g` to its range, a submodule of the Noetherian module {lean}`P`. -/
theorem _root_.Function.Exact.moduleFinite {R M N P : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (h : Function.Exact f g) [Module.Finite R M] [IsNoetherian R P] :
    Module.Finite R N :=
  Module.Finite.of_exact h.rangeRestrict g.surjective_rangeRestrict

/-- Let $`A \to B \to C` and $`A \to B' \to C'` be exact with $`A \to B` and $`A \to B'` injective,
let $`B \to B' \to W` be exact where $`B' \to W` is the composite of $`B' \to C'` with a map
$`C' \to W`, and let this composite be surjective. If {lean}`B` and {lean}`W` are
finite-dimensional, then the image of $`B' \to C'` has the dimension of the image of $`B \to C` plus
that of {lean}`W`. -/
theorem finrank_range_eq_finrank_range_add_of_exact_comp {k : Type*} [DivisionRing k]
    {A B C B' C' W : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup B'] [Module k B'] [AddCommGroup C']
    [Module k C'] [AddCommGroup W] [Module k W] [FiniteDimensional k B]
    [FiniteDimensional k W] {f : A →ₗ[k] B} {g : B →ₗ[k] C} {f' : A →ₗ[k] B'}
    {g' : B' →ₗ[k] C'} {j : B →ₗ[k] B'} {π : C' →ₗ[k] W}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hf' : Function.Injective f')
    (hfg' : Function.Exact f' g') (hj : Function.Injective j)
    (hjπ : Function.Exact j (π ∘ₗ g')) (hπg : Function.Surjective (π ∘ₗ g')) :
    Module.finrank k (LinearMap.range g') =
      Module.finrank k (LinearMap.range g) + Module.finrank k W := by
  have : FiniteDimensional k B' := hjπ.moduleFinite
  have e₁ := hfg.rangeRestrict.finrank_eq_add hf g.surjective_rangeRestrict
  have e₂ := hfg'.rangeRestrict.finrank_eq_add hf' g'.surjective_rangeRestrict
  have e₃ := hjπ.finrank_eq_add hj hπg
  omega

section AugmentedExact

open Module

universe u

variable {k : Type*} [Ring k] [StrongRankCondition k] [HasRankNullity.{u} k] {X : ℕ → Type u}
  {M : Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] [AddCommGroup M] [Module k M]

/-- The alternating rank sum of an exact augmented sequence through degree {lean}`n` equals
$`\operatorname{rank} M` plus the signed rank of the image of the next differential. Only the terms
through {lean}`n` need be finitely generated; neither the whole sequence nor its augmentation need
be bounded. The ring {lean}`k` needs {name}`StrongRankCondition` and {name}`HasRankNullity`, as
division rings and commutative domains such as $`\mathbb{Z}` have. -/
theorem sum_range_neg_one_pow_finrank_eq_add_of_exact
    (d : ∀ i, X (i + 1) →ₗ[k] X i) (π : X 0 →ₗ[k] M)
    (hπ : Function.Surjective π) (h₀ : Function.Exact (d 0) π)
    (hd : ∀ i, Function.Exact (d (i + 1)) (d i)) (n : ℕ)
    (hfinite : ∀ i ≤ n, Module.Finite k (X i)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (X i) =
      finrank k M + (-1 : ℤ) ^ n * finrank k (LinearMap.range (d n)) := by
  induction n with
  | zero =>
    let _ := hfinite 0 le_rfl
    have hdim : finrank k (X 0) = finrank k M + finrank k (LinearMap.range (d 0)) := by
      rw [← π.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hπ, finrank_top,
        h₀.linearMap_ker_eq]
    simpa only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_add] using
      congrArg (Nat.cast : ℕ → ℤ) hdim
  | succ n ih =>
    let _ := hfinite (n + 1) le_rfl
    have hdim : finrank k (X (n + 1)) =
        finrank k (LinearMap.range (d n)) + finrank k (LinearMap.range (d (n + 1))) := by
      rw [← (d n).finrank_range_add_finrank_ker, (hd n).linearMap_ker_eq]
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hfinite i (hi.trans n.le_succ)),
      hdim, Nat.cast_add, pow_succ]
    ring

end AugmentedExact

section LongExact

open Module

variable {k : Type*} [Ring k] [StrongRankCondition k] [HasRankNullity.{u} k] {A B C : ℕ → Type u}
  [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
  [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
  {f : ∀ n, A n →ₗ[k] B n} {g : ∀ n, B n →ₗ[k] C n} {δ : ∀ n, C (n + 1) →ₗ[k] A n}

/-- The terms of a long exact sequence
$`\cdots \longrightarrow A_n \longrightarrow B_n \longrightarrow C_n \longrightarrow A_{n-1} \longrightarrow \cdots \longrightarrow C_0 \longrightarrow 0`
of modules satisfy the truncated Euler relation: the alternating sum through degree {lean}`n` of
$`\operatorname{rank} A_i - \operatorname{rank} B_i + \operatorname{rank} C_i` is, up to the sign
$`(-1)^n`, the rank of the image of the connecting map $`C_{n+1} \longrightarrow A_n` that the
truncation cuts off. Only the terms $`A_i` and $`C_i` through degree {lean}`n` need be finitely
generated, and {lean}`k` needs {name}`StrongRankCondition` and {name}`HasRankNullity`. -/
theorem sum_range_neg_one_pow_finrank_eq_of_exact (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgδ : ∀ n, Function.Exact (g (n + 1)) (δ n)) (hδf : ∀ n, Function.Exact (δ n) (f n))
    (hg : Function.Surjective (g 0)) (n : ℕ) (hA : ∀ i ≤ n, Module.Finite k (A i))
    (hC : ∀ i ≤ n, Module.Finite k (C i)) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * (finrank k (A i) - finrank k (B i) + finrank k (C i)) =
      (-1) ^ n * finrank k (LinearMap.range (δ n)) := by
  -- Rank--nullity at each map, with kernels replaced by images through exactness.
  have hA' (i : ℕ) (hi : i ≤ n) : finrank k (A i) =
      finrank k (LinearMap.range (δ i)) + finrank k (LinearMap.range (f i)) := by
    have := hA i hi
    rw [← (f i).finrank_range_add_finrank_ker, (hδf i).linearMap_ker_eq, add_comm]
  have hB (i : ℕ) (hi : i ≤ n) : finrank k (B i) =
      finrank k (LinearMap.range (f i)) + finrank k (LinearMap.range (g i)) := by
    have := hA i hi
    have := hC i hi
    exact (hfg i).finrank_eq_finrank_range_add_finrank_range
  have hC' (i : ℕ) (hi : i + 1 ≤ n) : finrank k (C (i + 1)) =
      finrank k (LinearMap.range (g (i + 1))) + finrank k (LinearMap.range (δ i)) := by
    have := hC (i + 1) hi
    rw [← (δ i).finrank_range_add_finrank_ker, (hgδ i).linearMap_ker_eq, add_comm]
  have hC₀ : finrank k (C 0) = finrank k (LinearMap.range (g 0)) := by
    rw [LinearMap.range_eq_top.2 hg, finrank_top]
  clear hA hC
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, hA' 0 le_rfl, hB 0 le_rfl, hC₀]
    push_cast
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hA' i (hi.trans n.le_succ))
        (fun i hi ↦ hB i (hi.trans n.le_succ)) (fun i hi ↦ hC' i (hi.trans n.le_succ)),
      hA' (n + 1) le_rfl, hB (n + 1) le_rfl, hC' n le_rfl]
    push_cast
    ring

/-- *The Euler characteristic of a long exact sequence vanishes.* For a long exact sequence
$`\cdots \longrightarrow A_n \longrightarrow B_n \longrightarrow C_n \longrightarrow A_{n-1} \longrightarrow \cdots \longrightarrow C_0 \longrightarrow 0`
of finitely generated modules over a ring with the rank–nullity property, in which only finitely
many $`A_n` have nonzero rank, the alternating sum of
$`\operatorname{rank} A_n - \operatorname{rank} B_n + \operatorname{rank} C_n` vanishes; its
summands vanish in all large degrees. -/
theorem finsum_neg_one_pow_finrank_eq_zero_of_exact [∀ n, Module.Finite k (A n)]
    [∀ n, Module.Finite k (C n)] (hfg : ∀ n, Function.Exact (f n) (g n))
    (hgδ : ∀ n, Function.Exact (g (n + 1)) (δ n)) (hδf : ∀ n, Function.Exact (δ n) (f n))
    (hg : Function.Surjective (g 0)) (hA : (Function.support fun n ↦ finrank k (A n)).Finite) :
    ∑ᶠ n, (-1 : ℤ) ^ n * (finrank k (A n) - finrank k (B n) + finrank k (C n)) = 0 := by
  obtain ⟨N, hN⟩ := hA.bddAbove
  have hδ {n : ℕ} (hn : N < n) : finrank k (LinearMap.range (δ n)) = 0 :=
    Nat.eq_zero_of_le_zero <| (Submodule.finrank_le _).trans_eq <|
      by_contra fun h ↦ hn.not_ge (hN h)
  have hsum (n : ℕ) := sum_range_neg_one_pow_finrank_eq_of_exact hfg hgδ hδf hg n
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 2)), hsum, hδ (by lia),
    Nat.cast_zero, mul_zero]
  -- In a degree `m + 1 ≥ N + 2` the summand is the difference of the truncated sums through
  -- degrees `m + 1` and `m`, both of which vanish.
  intro n hn
  by_contra h
  rw [Finset.coe_range, Set.mem_Iio, not_lt] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : n ≠ 0)
  have := hsum (m + 1)
  rw [Finset.sum_range_succ, hsum, hδ (by lia), hδ (by lia)] at this
  exact hn (by simpa using this)

end LongExact

end TauCeti

namespace LinearMap

/-- If $`g \circ f = 0` for $`f : U \to V` and $`g : V \to A` with {lean}`g` onto, and
$`h : V \to B` restricts along {lean}`f` to a surjection $`h \circ f : U \to B`, then
$`v \mapsto (h v, g v)` maps {lean}`V` onto $`B \times A`. -/
theorem surjective_prod_of_comp_eq_zero {R U V B A : Type*} [Semiring R]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommGroup B] [AddCommMonoid A] [Module R U]
    [Module R V] [Module R B] [Module R A] {f : U →ₗ[R] V} {g : V →ₗ[R] A} {h : V →ₗ[R] B}
    (hgf : g ∘ₗ f = 0) (hhf : Function.Surjective (h ∘ₗ f)) (hg : Function.Surjective g) :
    Function.Surjective (h.prod g) := by
  rintro ⟨x, y⟩
  obtain ⟨v, rfl⟩ := hg y
  obtain ⟨u, hu⟩ := hhf (x - h v)
  refine ⟨v + f u, ?_⟩
  rw [prod_apply, Function.prod, map_add, map_add, ← comp_apply g,
    hgf, LinearMap.zero_apply, add_zero, ← comp_apply h, hu, add_sub_cancel]

section Ring

variable {R : Type*} [Ring R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear map $`f : M \to N` gives the short exact sequence
$`0 \to \ker f \to M \to \operatorname{range} f \to 0`, by the inclusion of the kernel and the
corestriction {lean}`f.rangeRestrict`. -/
theorem exact_subtype_rangeRestrict (f : M →ₗ[R] N) :
    Function.Exact (ker f).subtype f.rangeRestrict := by
  rw [exact_iff, ker_rangeRestrict, Submodule.range_subtype]

/-- If the range of a linear map $`f : M \to N` is projective, then the inclusion of {lean}`ker f`
into {lean}`M` has a left inverse: the short exact sequence
$`0 \to \ker f \to M \to \operatorname{range} f \to 0` splits. -/
theorem exists_leftInverse_subtype_ker_of_projective_range (f : M →ₗ[R] N)
    [Module.Projective R (range f)] : ∃ r : M →ₗ[R] ker f, r ∘ₗ (ker f).subtype = .id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict .id
    f.surjective_rangeRestrict
  exact (((exact_subtype_rangeRestrict f).split_tfae (ker f).injective_subtype
    f.surjective_rangeRestrict).out 1 2 rfl rfl).mp ⟨s, hs⟩

/-- If the range of a linear map $`f : M \to N` is projective, then {lean}`M` is projective exactly
when {lean}`ker f` is: the short exact sequence
$`0 \to \ker f \to M \to \operatorname{range} f \to 0` splits, so {lean}`M ≃ ker f × range f`. -/
theorem projective_iff_projective_ker_of_projective_range (f : M →ₗ[R] N)
    [Module.Projective R (range f)] : Module.Projective R M ↔ Module.Projective R (ker f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_subtype_ker_of_projective_range f
  exact ⟨fun _ ↦ .of_split _ r hr, fun _ ↦ .of_equiv ((exact_subtype_rangeRestrict f)
    |>.splitInjectiveEquiv f.surjective_rangeRestrict ⟨r, hr⟩).val.symm⟩

/-- For linear maps $`f : M \to N` and $`g : M \to P`, the kernel of {lean}`g` contains that of
$`(f, g)` with quotient the range of {lean}`f` on it: the inclusion $`\ker (f, g) \to \ker g`
followed by the restriction of {lean}`f` is exact. -/
theorem exact_inclusion_ker_prod (f : M →ₗ[R] N) (g : M →ₗ[R] P) :
    Function.Exact (Submodule.inclusion ((ker_prod f g).trans_le inf_le_right))
      (f ∘ₗ (ker g).subtype) := by
  rintro ⟨x, hx⟩
  constructor
  · intro h
    exact ⟨⟨x, by simp_all⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, h⟩
    rw [← h]
    exact (Prod.mk_eq_zero.1 (mem_ker.1 hy)).1

/-- If $`(f, g) : M \to N \times P` is onto, then so is the restriction of {lean}`f` to the kernel
of {lean}`g`. -/
theorem surjective_comp_subtype_ker {f : M →ₗ[R] N} {g : M →ₗ[R] P}
    (h : Function.Surjective (f.prod g)) : Function.Surjective (f ∘ₗ (ker g).subtype) := by
  intro y
  obtain ⟨x, hx⟩ := h (y, 0)
  exact ⟨⟨x, mem_ker.2 (congrArg Prod.snd hx)⟩, congrArg Prod.fst hx⟩

section KerCokerComp

variable (f : M →ₗ[R] N) (g : N →ₗ[R] P)

/-- The map $`\ker (g \circ f) \to \ker g` given by {lean}`f`. It is the second map of the exact
sequence
$`0 \to \ker f \to \ker(g \circ f) \to \ker g \to \operatorname{coker}(f) \to \operatorname{coker}(g \circ f) \to \operatorname{coker}(g) \to 0`
of a composition, whose first map is the inclusion
{lean}`Submodule.inclusion (ker_le_ker_comp f g)`. -/
def kerCompToKer : ker (g ∘ₗ f) →ₗ[R] ker g :=
  f.restrict fun _ hx ↦ by simpa using hx

@[simp]
theorem coe_kerCompToKer_apply (x : ker (g ∘ₗ f)) : (f.kerCompToKer g x : N) = f x := (rfl)

/-- The map {lean}`ker g → N ⧸ range f` sending $`y` to its class modulo the range of {lean}`f`. It
is the connecting map of the exact sequence
$`0 \to \ker f \to \ker(g \circ f) \to \ker g \to \operatorname{coker}(f) \to \operatorname{coker}(g \circ f) \to \operatorname{coker}(g) \to 0`
of a composition. -/
def kerToCoker : ker g →ₗ[R] N ⧸ range f :=
  (range f).mkQ ∘ₗ (ker g).subtype

@[simp]
theorem kerToCoker_apply (y : ker g) : f.kerToCoker g y = Submodule.Quotient.mk (y : N) := (rfl)

/-- The map {lean}`N ⧸ range f → P ⧸ range (g ∘ₗ f)` induced by {lean}`g`. It is the fourth map of
the exact sequence
$`0 \to \ker f \to \ker(g \circ f) \to \ker g \to \operatorname{coker}(f) \to \operatorname{coker}(g \circ f) \to \operatorname{coker}(g) \to 0`
of a composition, whose last map is {lean}`Submodule.factor (range_comp_le_range f g)`. -/
def cokerToCokerComp : N ⧸ range f →ₗ[R] P ⧸ range (g ∘ₗ f) :=
  (range f).mapQ _ g (by rw [← Submodule.map_le_iff_le_comap, ← range_comp])

@[simp]
theorem cokerToCokerComp_mk (y : N) :
    f.cokerToCokerComp g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (g y) := (rfl)

/-- The kernel–cokernel sequence of a composition is exact at $`\ker (g \circ f)`. -/
theorem exact_inclusion_kerCompToKer :
    Function.Exact (Submodule.inclusion (ker_le_ker_comp f g)) (f.kerCompToKer g) := by
  rw [exact_iff]
  simp [kerCompToKer, ker_restrict, Submodule.range_inclusion]

/-- If {lean}`f` is onto, the map $`\ker (g \circ f) \to \ker g` given by {lean}`f` is onto: the
kernel–cokernel sequence of the composition stops at {lean}`ker g`. -/
theorem surjective_kerCompToKer (hf : Function.Surjective f) :
    Function.Surjective (f.kerCompToKer g) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨x, hy⟩, Subtype.ext (coe_kerCompToKer_apply f g _)⟩

/-- The kernel–cokernel sequence of a composition is exact at {lean}`ker g`. -/
theorem exact_kerCompToKer_kerToCoker :
    Function.Exact (f.kerCompToKer g) (f.kerToCoker g) := by
  rintro ⟨y, hy⟩
  simp only [kerToCoker_apply, Submodule.Quotient.mk_eq_zero, mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, by simpa using hy⟩, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- The kernel–cokernel sequence of a composition is exact at {lean}`N ⧸ range f`. -/
theorem exact_kerToCoker_cokerToCokerComp :
    Function.Exact (f.kerToCoker g) (f.cokerToCokerComp g) := by
  rw [exact_iff]
  simp [kerToCoker, cokerToCokerComp, range_comp, Submodule.ker_mapQ, Submodule.comap_map_eq]

/-- An injection {lean}`g` induces an injection
$`\operatorname{coker}(f) \to \operatorname{coker}(g \circ f)`. -/
theorem cokerToCokerComp_injective (hg : Function.Injective g) :
    Function.Injective (f.cokerToCokerComp g) := by
  rw [← ker_eq_bot, (f.exact_kerToCoker_cokerToCokerComp g).linearMap_ker_eq]
  apply range_eq_bot.mpr
  ext x
  have hx : (x : N) = 0 := hg (by simp)
  simp [hx]

/-- The kernel–cokernel sequence of a composition is exact at {lean}`P ⧸ range (g ∘ₗ f)`: the
cokernels form an exact sequence
$`N / \operatorname{range} f \to P / \operatorname{range}(g \circ f) \to P / \operatorname{range} g`.
-/
theorem exact_cokerToCokerComp_factor :
    Function.Exact (f.cokerToCokerComp g) (Submodule.factor (range_comp_le_range f g)) := by
  rw [exact_iff]
  simp [cokerToCokerComp, Submodule.factor, Submodule.ker_mapQ, Submodule.range_mapQ]

/-! The kernel–cokernel sequences of the composites $`g \circ f`, $`h \circ (g \circ f)`,
$`(h \circ g) \circ f` and $`h \circ g` of three maps are related by the following compatibilities.
-/

variable {Q : Type*} [AddCommGroup Q] [Module R Q] (h : P →ₗ[R] Q)

/-- The map $`\ker (g \circ f) \to \ker g \to \ker (h \circ g)` factors through
$`\ker (h \circ g \circ f)`. -/
theorem kerCompToKer_comp_inclusion :
    f.kerCompToKer (h ∘ₗ g) ∘ₗ Submodule.inclusion (ker_le_ker_comp (g ∘ₗ f) h) =
      Submodule.inclusion (ker_le_ker_comp g h) ∘ₗ f.kerCompToKer g :=
  LinearMap.ext fun _ ↦ Subtype.ext (by simp)

/-- The connecting map $`\ker(h \circ g) \to \operatorname{coker}(f)` restricts to the connecting
map $`\ker g \to \operatorname{coker}(f)`. -/
theorem kerToCoker_comp_inclusion :
    f.kerToCoker (h ∘ₗ g) ∘ₗ Submodule.inclusion (ker_le_ker_comp g h) = f.kerToCoker g :=
  LinearMap.ext fun _ ↦ by simp

/-- The maps
$`\operatorname{coker}(f) \to \operatorname{coker}(g \circ f) \to \operatorname{coker}(h \circ g \circ f)`
compose to the map $`\operatorname{coker}(f) \to \operatorname{coker}(h \circ g \circ f)`. -/
theorem cokerToCokerComp_comp_cokerToCokerComp :
    (g ∘ₗ f).cokerToCokerComp h ∘ₗ f.cokerToCokerComp g = f.cokerToCokerComp (h ∘ₗ g) :=
  (Submodule.mapQ_comp _ _ _ _ _ _ _).symm

/-- The maps $`\ker (h \circ g \circ f) \to \ker (h \circ g) \to \ker h` compose to the map
$`\ker (h \circ g \circ f) \to \ker h`. -/
theorem kerCompToKer_comp_kerCompToKer :
    g.kerCompToKer h ∘ₗ f.kerCompToKer (h ∘ₗ g) = (g ∘ₗ f).kerCompToKer h :=
  LinearMap.ext fun _ ↦ Subtype.ext (by simp)

/-- The connecting map $`\ker h \to \operatorname{coker}(g \circ f)` on the image of
$`\ker (h \circ g)` is the connecting map $`\ker(h \circ g) \to \operatorname{coker}(f)` followed by
$`\operatorname{coker}(f) \to \operatorname{coker}(g \circ f)`. -/
theorem kerToCoker_comp_kerCompToKer :
    (g ∘ₗ f).kerToCoker h ∘ₗ g.kerCompToKer h = f.cokerToCokerComp g ∘ₗ f.kerToCoker (h ∘ₗ g) :=
  LinearMap.ext fun _ ↦ by simp

/-- The connecting map $`\ker h \to \operatorname{coker}(g \circ f)` followed by
$`\operatorname{coker}(g \circ f) \to \operatorname{coker}(g)` is the connecting map
$`\ker h \to \operatorname{coker}(g)`. -/
theorem factor_comp_kerToCoker :
    Submodule.factor (range_comp_le_range f g) ∘ₗ (g ∘ₗ f).kerToCoker h = g.kerToCoker h :=
  LinearMap.ext fun _ ↦ by simp

/-- The maps
$`\operatorname{coker}(g \circ f) \to \operatorname{coker}(h \circ g \circ f) \to \operatorname{coker}(h \circ g)`
agree with
$`\operatorname{coker}(g \circ f) \to \operatorname{coker}(g) \to \operatorname{coker}(h \circ g)`.
-/
theorem factor_comp_cokerToCokerComp :
    Submodule.factor (range_comp_le_range f (h ∘ₗ g)) ∘ₗ (g ∘ₗ f).cokerToCokerComp h =
      g.cokerToCokerComp h ∘ₗ Submodule.factor (range_comp_le_range f g) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ by simp)

end KerCokerComp

end Ring

section DivisionRing

open Module

/-- For transverse $`\alpha : X \to T` and $`\beta : Y \to T`, that is, when
$`(\xi, \eta) \mapsto \alpha \xi - \beta \eta` is surjective, the fibre product
{lean}`{(ξ, η) | α ξ = β η}` has dimension $`\dim X + \dim Y - \dim T`. -/
theorem finrank_ker_coprod_neg_add {k X Y T : Type*} [DivisionRing k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
    [FiniteDimensional k X] [FiniteDimensional k Y] {α : X →ₗ[k] T} {β : Y →ₗ[k] T}
    (h : Function.Surjective (α.coprod (-β))) :
    finrank k (ker (α.coprod (-β))) + finrank k T = finrank k X + finrank k Y := by
  have h' := (exact_subtype_ker_map _).finrank_eq_add (Submodule.injective_subtype _) h
  rw [finrank_prod] at h'
  exact h'.symm

/-- {name}`LinearMap.finrank_ker_coprod_neg_add` in terms of given dimensions: for transverse
$`\alpha : X \to T` and $`\beta : Y \to T` with $`\dim X = x`, $`\dim Y = y`, $`\dim T = t` and
$`q + t = x + y`, the fibre product {lean}`{(ξ, η) | α ξ = β η}` has dimension {lean}`q`. -/
theorem finrank_ker_coprod_neg {k X Y T : Type*} [DivisionRing k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
    [FiniteDimensional k X] [FiniteDimensional k Y] {α : X →ₗ[k] T} {β : Y →ₗ[k] T}
    {x y t q : ℕ} (h : Function.Surjective (α.coprod (-β))) (hx : finrank k X = x)
    (hy : finrank k Y = y) (ht : finrank k T = t) (hq : q + t = x + y) :
    finrank k (ker (α.coprod (-β))) = q := by
  have := finrank_ker_coprod_neg_add h
  omega

/-- If $`f : M \to N` is onto, the kernel of $`g \circ f` has dimension
$`\dim \ker f + \dim \ker g`, by the short exact sequence
$`0 \to \ker f \to \ker (g \circ f) \to \ker g \to 0`. -/
theorem finrank_ker_comp_of_surjective {k M N P : Type*} [DivisionRing k] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
    [FiniteDimensional k M] {f : M →ₗ[k] N} (g : N →ₗ[k] P) (hf : Function.Surjective f) :
    finrank k (ker (g ∘ₗ f)) = finrank k (ker f) + finrank k (ker g) :=
  (exact_inclusion_kerCompToKer f g).finrank_eq_add (Submodule.inclusion_injective _)
    (surjective_kerCompToKer f g hf)

/-- If $`(f, g) : M \to N \times P` is onto, the kernel of {lean}`g` has dimension
$`\dim \ker (f, g) + \dim N`, by the short exact sequence
$`0 \to \ker (f, g) \to \ker g \to N \to 0`. -/
theorem finrank_ker_eq_of_surjective_prod {k M N P : Type*} [DivisionRing k] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
    [FiniteDimensional k M] {f : M →ₗ[k] N} {g : M →ₗ[k] P}
    (h : Function.Surjective (f.prod g)) :
    finrank k (ker g) = finrank k (ker (f.prod g)) + finrank k N :=
  (exact_inclusion_ker_prod f g).finrank_eq_add (Submodule.inclusion_injective _)
    (surjective_comp_subtype_ker h)

section ExactChain

variable {k : Type*} [DivisionRing k] {A B C D E : Type*}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D] [AddCommGroup E] [Module k E]

/-- In an exact pair, the dimension of the middle space is the sum of the two image ranks.
Only the middle space needs to be finite-dimensional. -/
theorem finrank_eq_finrank_range_add_finrank_range_of_exact [FiniteDimensional k B]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : Function.Exact f g) :
    finrank k B = finrank k f.range + finrank k g.range := by
  have hr := g.finrank_range_add_finrank_ker
  rw [h.linearMap_ker_eq] at hr
  omega

/-- For four consecutive maps in an exact chain, the alternating dimension difference of
its first three spaces is minus the sum of the two endpoint kernel dimensions.
Only the outer two of the first three spaces need to be finite-dimensional, since the middle
one is then finite-dimensional by exactness. -/
theorem finrank_sub_finrank_sub_finrank_of_exact
    [FiniteDimensional k A] [FiniteDimensional k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (δ : C →ₗ[k] D) (f' : D →ₗ[k] E)
    (hfg : Function.Exact f g) (hgδ : Function.Exact g δ) (hδf : Function.Exact δ f') :
    (finrank k B : ℤ) - finrank k A - finrank k C =
      -(finrank k f.ker : ℤ) - finrank k f'.ker := by
  have := hfg.moduleFinite
  have hB := f.finrank_eq_finrank_range_add_finrank_range_of_exact g hfg
  have hC := g.finrank_eq_finrank_range_add_finrank_range_of_exact δ hgδ
  have hA := f.finrank_range_add_finrank_ker
  have hker : finrank k f'.ker = finrank k δ.range :=
    congrArg (fun S : Submodule k D ↦ finrank k S) hδf.linearMap_ker_eq
  omega

end ExactChain

/-- For a complex $`V_1 --f-\to V_2 --g-\to V_3` of finite-dimensional vector spaces, the dimension
of its homology at {lean}`V₂`, plus $`\dim V_3`, is
$`\dim \operatorname{coker} f + \dim \operatorname{coker} g`. The homology is written as the image
of the cycles {lean}`ker g` in the cokernel {lean}`V₂ ⧸ range f`. -/
theorem finrank_map_mkQ_ker_add_finrank {k V₁ V₂ V₃ : Type*} [DivisionRing k]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃) (hfg : g ∘ₗ f = 0) :
    finrank k ((ker g).map (range f).mkQ) + finrank k V₃ =
      finrank k (V₂ ⧸ range f) + finrank k (V₃ ⧸ range g) := by
  have hH := Submodule.finrank_quotient_add_finrank ((ker g).map (range f).mkQ)
  rw [(Submodule.quotientQuotientEquivQuotient _ _ (range_le_ker_iff.2 hfg)).finrank_eq] at hH
  have := Submodule.finrank_quotient_add_finrank (ker g)
  have := Submodule.finrank_quotient_add_finrank (range f)
  have := Submodule.finrank_quotient_add_finrank (range g)
  have := g.finrank_range_add_finrank_ker
  omega

section KerCokerComp

/-! Dimension counts along the exact sequence
$`0 \to \ker f \to \ker(g \circ f) \to \ker g \to \operatorname{coker}(f) \to \operatorname{coker}(g \circ f) \to \operatorname{coker}(g) \to 0`
of a composition. Each needs only the space it computes to be finite-dimensional. -/

variable {k M N P : Type*} [DivisionRing k] [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P] (f : M →ₗ[k] N) (g : N →ₗ[k] P)

/-- The kernel of $`g \circ f` has dimension $`\dim \ker f` plus the rank of
$`\ker (g \circ f) \to \ker g`. -/
theorem finrank_ker_comp_eq_finrank_ker_add [FiniteDimensional k (ker (g ∘ₗ f))] :
    finrank k (ker (g ∘ₗ f)) = finrank k (ker f) + finrank k (range (f.kerCompToKer g)) := by
  rw [finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (f.exact_inclusion_kerCompToKer g),
    finrank_range_of_inj (Submodule.inclusion_injective (ker_le_ker_comp f g))]

/-- The kernel of {lean}`g` has dimension the rank of $`\ker (g \circ f) \to \ker g` plus that of
the connecting map $`\ker g \to \operatorname{coker}(f)`. -/
theorem finrank_ker_eq_finrank_range_kerCompToKer_add [FiniteDimensional k (ker g)] :
    finrank k (ker g) = finrank k (range (f.kerCompToKer g)) + finrank k (range (f.kerToCoker g)) :=
  finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (f.exact_kerCompToKer_kerToCoker g)

/-- The cokernel of {lean}`f` has dimension the rank of the connecting map
$`\ker g \to \operatorname{coker}(f)` plus that of
$`\operatorname{coker}(f) \to \operatorname{coker}(g \circ f)`. -/
theorem finrank_quotient_range_eq_finrank_range_kerToCoker_add
    [FiniteDimensional k (N ⧸ range f)] :
    finrank k (N ⧸ range f) =
      finrank k (range (f.kerToCoker g)) + finrank k (range (f.cokerToCokerComp g)) :=
  finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (f.exact_kerToCoker_cokerToCokerComp g)

/-- The cokernel of $`g \circ f` has dimension the rank of
$`\operatorname{coker}(f) \to \operatorname{coker}(g \circ f)` plus $`\dim \operatorname{coker} g`.
-/
theorem finrank_quotient_range_comp_eq_finrank_range_cokerToCokerComp_add
    [FiniteDimensional k (P ⧸ range (g ∘ₗ f))] :
    finrank k (P ⧸ range (g ∘ₗ f)) =
      finrank k (range (f.cokerToCokerComp g)) + finrank k (P ⧸ range g) := by
  rw [finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (f.exact_cokerToCokerComp_factor g),
    range_eq_top.2 (Submodule.factor_surjective _), finrank_top]

/-- For a further map {lean}`h`, the connecting map $`\ker(h \circ g) \to \operatorname{coker}(f)`
has rank that of $`\ker g \to \operatorname{coker}(f)` plus that of its composite with
$`\operatorname{coker}(f) \to \operatorname{coker}(g \circ f)`. -/
theorem finrank_range_kerToCoker_comp_eq_add {Q : Type*} [AddCommGroup Q] [Module k Q]
    (h : P →ₗ[k] Q) [FiniteDimensional k (N ⧸ range f)] :
    finrank k (range (f.kerToCoker (h ∘ₗ g))) = finrank k (range (f.kerToCoker g)) +
      finrank k (range (f.cokerToCokerComp g ∘ₗ f.kerToCoker (h ∘ₗ g))) := by
  have hle : range (f.kerToCoker g) ≤ range (f.kerToCoker (h ∘ₗ g)) := by
    rw [← kerToCoker_comp_inclusion f g h, range_comp]
    exact LinearMap.map_le_range
  have hr := finrank_range_add_finrank_ker
    ((f.cokerToCokerComp g).domRestrict (range (f.kerToCoker (h ∘ₗ g))))
  rw [range_domRestrict, ← range_comp, ker_domRestrict,
    (f.exact_kerToCoker_cokerToCokerComp g).linearMap_ker_eq,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hr
  omega

end KerCokerComp

end DivisionRing

end LinearMap
