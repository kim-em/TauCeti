/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import TauCeti.Algebra.Category.ModuleCat.Topology.Iso
public import TauCeti.Algebra.Category.ModuleCat.Topology.Zero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopHomologySequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The long exact sequence of continuous cohomology in every degree

A short exact sequence $`0 \to A \to B \to C \to 0` of discrete $`G`-modules over a compact
topological group $`G` induces a long exact sequence

```
⋯ → Hⁿ(G, A) → Hⁿ(G, B) → Hⁿ(G, C) --δ--> Hⁿ⁺¹(G, A) → Hⁿ⁺¹(G, B) → ⋯
```

of Mathlib's canonical continuous cohomology $`\operatorname{continuousCohomology}(n)`, in every
degree $`n`. This file constructs the connecting map $`\delta` and proves exactness at the three
repeating nodes and naturality of $`\delta` in compatible pairs: along a continuous homomorphism
$`\varphi : H \to G` of compact groups, maps of short exact sequences that are equivariant along
$`\varphi` carry $`\delta` over $`G` to $`\delta` over $`H`. Morphisms of short exact sequences over
$`G` and restriction to a compact subgroup are the two instances stated here; inflation is stated in
{module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.ConnectingMap`.

The construction starts from the short complex of homogeneous-cochain complexes
{name}`TauCeti.ContCohomology.DiscreteShortExact.continuousCochainsShortExact`, which becomes a
short exact sequence of cochain complexes of $`\mathbb{Z}`-modules after forgetting topologies.
{lean}`TopModuleCat ℤ` is not abelian, so the snake lemma
({name}`CategoryTheory.ShortComplex.ShortExact.δ`) is applied in {lean}`ModuleCat ℤ`. The forgetful
functor $`\operatorname{TopModuleCat}(\mathbb{Z}) \to \operatorname{ModuleCat}(\mathbb{Z})` is both
a left and a right adjoint, so it preserves homology, and
{name}`CategoryTheory.ShortComplex.mapHomologyIso` identifies the homology of the forgotten
complexes with the underlying modules of continuous cohomology. This produces $`\delta` as a linear
map. It is continuous because continuous cohomology of a discrete representation of a compact group
is discrete ({name}`TauCeti.discreteTopology_continuousCohomology`), so $`\delta` is a morphism in
{lean}`TopModuleCat ℤ`. After forgetting topologies it is the connecting map
{name}`CategoryTheory.ShortComplex.TopShortExact.delta` of the long exact sequence for topological
coefficients
({forward (full := TauCeti.ContCohomology.DiscreteShortExact.forget₂_map_delta_eq_topShortExact_delta)}`forget₂_map_delta_eq_topShortExact_delta`),
from which the computation on representatives and the exactness statements are transported. The
naturality squares are transported from {lean}`ModuleCat ℤ` in the same way.

The coefficient maps are the named {name}`TauCeti.ContinuousCohomology.coeffMap` of the canonical
coefficient maps {name}`TauCeti.ofDiscreteModuleMap`, the form in which a consumer meets them.

## Main definitions

* {forward}`TauCeti.ContCohomology.DiscreteShortExact.delta`: the connecting map
  $`H^n(G, C) \longrightarrow H^{n+1}(G, A)` in {lean}`TopModuleCat ℤ`.

## Main results

* {forward}`TauCeti.ContCohomology.DiscreteShortExact.forget₂_map_delta_eq_topShortExact_delta`:
  $`\delta` is the connecting map of the long exact sequence for topological coefficients.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.delta_apply`: $`\delta` on representatives:
  lift a cocycle on $`C` to a cochain on $`B`, differentiate, and read the result as a cocycle on
  $`A`.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.isIso_delta`: $`\delta` is an isomorphism when
  $`H^n(G, B)` and $`H^{n+1}(G, B)` vanish.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.longExact_exact₁`,
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.longExact_exact₂)}`longExact_exact₂`
  and
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.longExact_exact₃)}`longExact_exact₃`:
  exactness at $`H^{n+1}(G, A)`, $`H^n(G, B)` and $`H^n(G, C)`.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.coeffMap_proj_injective` and
  {forward (full := TauCeti.ContCohomology.DiscreteShortExact.coeffMap_incl_injective)}`coeffMap_incl_injective`:
  $`H^n(G, B) \to H^n(G, C)` is injective when $`H^n(G, A)` vanishes, and
  $`H^{n+1}(G, A) \to H^{n+1}(G, B)` is injective when $`H^n(G, C)` vanishes.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.coeffMap_proj_surjective`:
  $`H^n(G, B) \to H^n(G, C)` is surjective when $`H^{n+1}(G, A)` vanishes.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.delta_map`: the maps induced by compatible
  pairs commute with $`\delta`.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.delta_naturality`: a morphism of short exact
  sequences commutes with $`\delta`.
* {forward}`TauCeti.ContCohomology.DiscreteShortExact.delta_res`: restriction to a compact subgroup
  commutes with $`\delta`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  (1.3.2) (the long exact cohomology sequence of a short exact sequence of discrete modules) and
  Ch. I, §5 (compatibility of the connecting maps with change of groups).
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContCohomology.DiscreteShortExact

open _root_.ContinuousCohomology _root_.TauCeti _root_.TauCeti.ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- *The connecting map of continuous cohomology*
$`\delta : H^n(G, C) \longrightarrow H^{n+1}(G, A)` attached to a short exact sequence
$`0 \to A \to B \to C \to 0` of discrete {lean}`G`-modules over a compact group, in every degree
{lean}`n`. It is the connecting map {name}`CategoryTheory.ShortComplex.TopShortExact.delta` of the
topologically short exact sequence {lean}`S.toShortComplex`
({forward}`forget₂_map_delta_eq_topShortExact_delta`); it is continuous because its source is
discrete. -/
noncomputable def delta (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ G C) ⟶
      continuousCohomology (n + 1) (ofDiscreteModule ℤ G A) :=
  TopModuleCat.ofHom
    ⟨(S.topShortExact.delta n).hom,
      -- The expected type presents the source through Mathlib's homology data rather than as
      -- `continuousCohomology n _`, so the discreteness instance is supplied by name.
      @continuous_of_discreteTopology _ _ (discreteTopology_continuousCohomology _ n) _ _ _⟩

/-- *$`\delta` is the connecting map for topological coefficients.* After forgetting topologies, the
connecting map of a short exact sequence of discrete modules is the connecting map
{name}`CategoryTheory.ShortComplex.TopShortExact.delta` of the topologically short exact sequence
{lean}`S.toShortComplex`. -/
theorem forget₂_map_delta_eq_topShortExact_delta (n : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (S.delta n) = S.topShortExact.delta n := by
  -- `delta` is defined from `S.topShortExact.delta`. The `rfl` tactic checks this inside the
  -- proof; the term `rfl` is rejected because the body of `delta` is not exposed.
  rfl

/-- *The connecting map on representatives.* Let {lean}`z₃` be a homogeneous {lean}`n`-cocycle with
values in {lean}`C`, {lean}`x₂` a homogeneous {lean}`n`-cochain with values in {lean}`B` lifting it,
and {lean}`z₁` a homogeneous $`(n + 1)`-cocycle with values in {lean}`A` whose image in {lean}`B` is
the differential of {lean}`x₂`. Then $`\delta` sends the class of {lean}`z₃` to the class of
{lean}`z₁`. This is the continuous counterpart of Mathlib's
{name}`CategoryTheory.ShortComplex.ShortExact.δ_apply`, and the form in which $`\delta` is compared
with explicit connecting maps. -/
theorem delta_apply (n : ℕ) (z₃ : cocycles (ofDiscreteModule ℤ G C) n)
    (x₂ : S.continuousCochainsShortExact.X₂.X n)
    (hx₂ : (S.continuousCochainsShortExact.g.f n).hom x₂ =
      (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C)).iCycles n z₃)
    (z₁ : cocycles (ofDiscreteModule ℤ G A) (n + 1))
    (hx₁ : (S.continuousCochainsShortExact.f.f (n + 1)).hom
        ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A)).iCycles (n + 1) z₁) =
      (S.continuousCochainsShortExact.X₂.d n (n + 1)).hom x₂) :
    (S.delta n).hom (π (ofDiscreteModule ℤ G C) n z₃) =
      π (ofDiscreteModule ℤ G A) (n + 1) z₁ :=
  (ConcreteCategory.congr_hom (S.forget₂_map_delta_eq_topShortExact_delta n) _).trans
    (S.topShortExact.delta_apply n z₃ x₂ hx₂ z₁ hx₁)

omit [CompactSpace G] in
/-- The data {name}`TauCeti.ContCohomology.DiscreteShortExact.delta_apply` computes the connecting
map from: a lift $`x_2` of the cocycle {lean}`z` to {lean}`B`, and a cocycle $`z_1` on {lean}`A`
whose image is $`d x_2`. -/
theorem exists_delta_witness [LocallyCompactSpace G] (m : ℕ)
    (z : cocycles (ofDiscreteModule ℤ G C) m) :
    ∃ (x₂ : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G B)).X m)
      (z₁ : cocycles (ofDiscreteModule ℤ G A) (m + 1)),
      (S.continuousCochainsShortExact.g.f m).hom x₂ =
          (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C)).iCycles m z ∧
        (S.continuousCochainsShortExact.f.f (m + 1)).hom
            ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A)).iCycles (m + 1) z₁) =
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G B)).d m (m + 1)).hom x₂ :=
  S.topShortExact.exists_delta_witness m z

/-- *The connecting map is an isomorphism when the middle term is acyclic in the two adjacent
degrees*: if $`H^n(G, B)` and $`H^{n+1}(G, B)` vanish, then
$`\delta : H^n(G, C) \longrightarrow H^{n+1}(G, A)` is an isomorphism of topological modules. This
is the snake-lemma statement {name}`CategoryTheory.ShortComplex.ShortExact.isIso_δ` on the forgotten
cochain complexes, transported to the discrete cohomology modules. -/
theorem isIso_delta (n : ℕ) [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G B))]
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G B))] :
    IsIso (S.delta n) := by
  -- the middle term of the forgotten cochain sequence has zero homology in the two degrees
  have hzero (m : ℕ) [Subsingleton (continuousCohomology m (ofDiscreteModule ℤ G B))] :
      Limits.IsZero ((S.continuousCochainsShortExact.map
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _)).X₂.homology m) :=
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map_isZero (TopModuleCat.isZero_of_subsingleton
      (continuousCohomology m (ofDiscreteModule ℤ G B)))).of_iso
      ((S.continuousCochainsShortExact.X₂.sc m).mapHomologyIso
        (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)))
  have : IsIso ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (S.delta n)) := by
    rw [S.forget₂_map_delta_eq_topShortExact_delta, ShortComplex.TopShortExact.delta_def]
    -- the objects of the composite match the ends of the two `mapHomologyIso`s only after
    -- unfolding, which instance resolution does not do, so the instances are given by hand
    exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso'
      (S.continuousCochainsShortExact_shortExact_moduleCat.isIso_δ n (n + 1) rfl
        (hzero n) (hzero (n + 1)))
      (Iso.isIso_hom _))
  exact TopModuleCat.isIso_of_isIso_forget₂_map _

/-- *Exactness at $`H^{n+1}(G, A)`*: the image of the connecting map
$`H^n(G, C) \longrightarrow H^{n+1}(G, A)` is the kernel of the coefficient map induced by
$`A \to B`. -/
theorem longExact_exact₁ (n : ℕ) :
    Function.Exact (S.delta n)
      (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) (n + 1)) := by
  -- The underlying maps are those of the general sequence for topological coefficients.
  have h := S.topShortExact.longExact_exact₁ n
  rwa [← S.forget₂_map_delta_eq_topShortExact_delta] at h

omit [CompactSpace G] in
/-- *Exactness at $`H^n(G, B)`*: the image of the coefficient map induced by $`A \to B` is the
kernel of the coefficient map induced by $`B \to C`. No connecting map is involved, so local
compactness of {lean}`G` suffices. -/
theorem longExact_exact₂ [LocallyCompactSpace G] (n : ℕ) :
    Function.Exact (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) n)
      (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n) :=
  S.topShortExact.longExact_exact₂ n

/-- *Exactness at $`H^n(G, C)`*: the image of the coefficient map induced by $`B \to C` is the
kernel of the connecting map $`H^n(G, C) \longrightarrow H^{n+1}(G, A)`. -/
theorem longExact_exact₃ (n : ℕ) :
    Function.Exact (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n)
      (S.delta n) := by
  -- The underlying maps are those of the general sequence for topological coefficients.
  have h := S.topShortExact.longExact_exact₃ n
  rwa [← S.forget₂_map_delta_eq_topShortExact_delta] at h

/-- The connecting map kills the image of $`H^n(G, B) \to H^n(G, C)`. -/
@[reassoc (attr := simp)]
theorem coeffMap_proj_comp_delta (n : ℕ) :
    coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n ≫ S.delta n = 0 :=
  ConcreteCategory.hom_ext _ _ fun x ↦ (S.longExact_exact₃ n).apply_apply_eq_zero x

/-- The coefficient map $`H^{n+1}(G, A) \to H^{n+1}(G, B)` kills the image of the connecting map. -/
@[reassoc (attr := simp)]
theorem delta_comp_coeffMap_incl (n : ℕ) :
    S.delta n ≫ coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) (n + 1) =
      0 :=
  ConcreteCategory.hom_ext _ _ fun x ↦ (S.longExact_exact₁ n).apply_apply_eq_zero x

omit [CompactSpace G] in
/-- If $`H^n(G, A)` vanishes, the coefficient map $`H^n(G, B) \to H^n(G, C)` is injective, by
exactness at $`H^n(G, B)`. -/
theorem coeffMap_proj_injective [LocallyCompactSpace G] {n : ℕ}
    [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G A))] :
    Function.Injective
      (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    obtain ⟨a, rfl⟩ := (S.longExact_exact₂ n x).1 hx
    rw [Subsingleton.elim a 0, _root_.map_zero]

/-- If $`H^n(G, C)` vanishes, the coefficient map $`H^{n+1}(G, A) \to H^{n+1}(G, B)` is injective,
by exactness at $`H^{n+1}(G, A)`. -/
theorem coeffMap_incl_injective {n : ℕ}
    [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G C))] :
    Function.Injective
      (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) (n + 1)) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    obtain ⟨c, rfl⟩ := (S.longExact_exact₁ n x).1 hx
    rw [Subsingleton.elim c 0, _root_.map_zero]

/-- If $`H^{n+1}(G, A)` vanishes, the coefficient map $`H^n(G, B) \to H^n(G, C)` is surjective, by
exactness at $`H^n(G, C)`: the connecting map $`\delta : H^n(G, C) \longrightarrow H^{n+1}(G, A)` is
zero, so every class of $`H^n(G, C)` lies in its kernel, which is the image of $`H^n(G, B)`. -/
theorem coeffMap_proj_surjective {n : ℕ}
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G A))] :
    Function.Surjective
      (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n) :=
  fun y ↦ (S.longExact_exact₃ n y).1 (Subsingleton.elim _ 0)

section Map

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
    [DistribMulAction H A']
  {B' : Type u} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction H B'] [ContinuousSMul H B']
  {C' : Type u} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
    [DistribMulAction H C']

omit [CompactSpace G] [CompactSpace H] in
/-- Compatible pairs $`(\varphi, f)` and $`(\varphi, f')` and equivariant coefficient maps {lean}`i`
and {lean}`j` induce a commuting square of homogeneous-cochain complexes when
{lean}`∀ m : M, f' (i m) = j (f m)` for every $`m : M`. -/
private theorem cochainsMap_comp_cochainsMap_id
    {M M' : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction G M']
    {N N' : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
    [DistribMulAction H N'] (φ : H →ₜ* G)
    (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (f' : M' →+ N') (hf' : ∀ (h : H) (m : M'), f' (φ h • m) = h • f' m)
    (i : M →+ M') (hi : ∀ (g : G) (m : M), i (g • m) = g • i m)
    (j : N →+ N') (hj : ∀ (h : H) (n : N), j (h • n) = h • j n)
    (hcomm : ∀ m : M, f' (i m) = j (f m)) :
    cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) ≫
        (continuousCochainsFunctor ℤ H).map (ofDiscreteModuleMap j.toIntLinearMap hj) =
      (continuousCochainsFunctor ℤ G).map (ofDiscreteModuleMap i.toIntLinearMap hi) ≫
        cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) f'.toIntLinearMap hf') :=
  -- Both compositions act along `φ`; equality reduces to the coefficient maps on elements.
  (cochainsResMap_comp φ (ContinuousMonoidHom.id H) _ _).symm.trans <|
    (congrArg (cochainsResMap φ) <| by
      ext (m : M)
      exact (congrArg j
        (ofDiscreteModulePair_hom_apply (φ : H →* G) f.toIntLinearMap hf m)).trans <|
          (hcomm m).symm.trans
            (ofDiscreteModulePair_hom_apply (φ : H →* G) f'.toIntLinearMap hf' (i m)).symm).trans <|
    cochainsResMap_comp (ContinuousMonoidHom.id G) φ _ _

/-- *Naturality of the connecting map in compatible pairs.* Let {lean}`φ : H →ₜ* G` be a continuous
homomorphism of compact groups, {lean}`S` a short exact sequence of discrete {lean}`G`-modules and
{lean}`T` one of discrete {lean}`H`-modules, and let {lean}`fA`, {lean}`fB`, {lean}`fC` be additive
maps from the terms of {lean}`S` to those of {lean}`T` that are equivariant along {lean}`φ`
($`f(\varphi(h) \cdot x) = h \cdot f(x)`) and commute with the inclusions and the projections. Then
the maps these compatible pairs induce on continuous cohomology carry the connecting map of
{lean}`S` to that of {lean}`T`:

```
Hⁿ(G, C) ---δ---> Hⁿ⁺¹(G, A)
   |                  |
 (φ, fC)            (φ, fA)
   v                  v
Hⁿ(H, C') --δ--> Hⁿ⁺¹(H, A')
```

Coefficient maps ({forward}`delta_naturality`, at $`\varphi = id`), restriction
({forward}`delta_res`) and inflation
({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.ConnectingMap")}`TauCeti.ContCohomology.DiscreteShortExact.delta_infl`)
are instances of this square. -/
@[reassoc]
theorem delta_map (T : DiscreteShortExact H A' B' C') (φ : H →ₜ* G)
    (fA : A →+ A') (fB : B →+ B') (fC : C →+ C')
    (hA : ∀ (h : H) (a : A), fA (φ h • a) = h • fA a)
    (hB : ∀ (h : H) (b : B), fB (φ h • b) = h • fB b)
    (hC : ∀ (h : H) (c : C), fC (φ h • c) = h • fC c)
    (hincl : ∀ a : A, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = T.proj (fB b)) (n : ℕ) :
    S.delta n ≫ resMap φ (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA) (n + 1) =
      resMap φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC) n ≫ T.delta n := by
  -- The morphism of short exact sequences of homogeneous-cochain complexes given by the three
  -- compatible pairs, and its image on the forgotten complexes.
  let ψ : S.toShortComplex.map (continuousCochainsFunctor ℤ G) ⟶
      T.toShortComplex.map (continuousCochainsFunctor ℤ H) :=
    ShortComplex.homMk
      (cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA))
      (cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) fB.toIntLinearMap hB))
      (cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC))
      (cochainsMap_comp_cochainsMap_id φ fA hA fB hB S.incl S.incl_equivariant T.incl
        T.incl_equivariant hincl)
      (cochainsMap_comp_cochainsMap_id φ fB hB fC hC S.proj S.proj_equivariant T.proj
        T.proj_equivariant hproj)
  let Φ := ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _).mapShortComplex.map ψ
  -- Three commuting squares in `ModuleCat ℤ`: the snake-lemma naturality in the middle, and the
  -- compatible-pair maps read through `mapHomologyIso` on either side (`forget₂_map_map`).
  have h := HomologicalComplex.HomologySequence.δ_naturality Φ
    S.continuousCochainsShortExact_shortExact_moduleCat
    T.continuousCochainsShortExact_shortExact_moduleCat n (n + 1) rfl
  have h₁ := (Iso.eq_inv_comp _).1 (forget₂_map_map φ
    (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA) (n + 1))
  have h₃ := (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    (forget₂_map_map φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC) n).symm)
  apply (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map_injective
  rw [Functor.map_comp, Functor.map_comp, forget₂_map_delta_eq_topShortExact_delta,
    forget₂_map_delta_eq_topShortExact_delta, ShortComplex.TopShortExact.delta_def,
    ShortComplex.TopShortExact.delta_def]
  -- Paste the three squares. `Category.assoc` cannot be rewritten here because the objects of the
  -- two sides agree only after unfolding `continuousCohomology`.
  exact ((CommSq.mk h₃).horiz_comp ((CommSq.mk h).horiz_comp (CommSq.mk h₁))).w

end Map

section Naturality

variable {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
    [DistribMulAction G A']
  {B' : Type u} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction G B'] [ContinuousSMul G B']
  {C' : Type u} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
    [DistribMulAction G C']

/-- *Naturality of the connecting map.* Equivariant maps {lean}`fA`, {lean}`fB`, {lean}`fC` from one
short exact sequence of discrete {lean}`G`-modules to another, commuting with the inclusions and the
projections, carry the connecting map of the first sequence to that of the second:

```
Hⁿ(G, C) ---δ---> Hⁿ⁺¹(G, A)
   |                  |
   fC                 fA
   v                  v
Hⁿ(G, C') --δ--> Hⁿ⁺¹(G, A')
```
-/
@[reassoc]
theorem delta_naturality (T : DiscreteShortExact G A' B' C')
    (fA : A →+[G] A') (fB : B →+[G] B') (fC : C →+[G] C')
    (hincl : ∀ a : A, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = T.proj (fB b)) (n : ℕ) :
    S.delta n ≫
        coeffMap (ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap fun g a ↦ map_smul fA g a)
          (n + 1) =
      coeffMap (ofDiscreteModuleMap fC.toAddMonoidHom.toIntLinearMap fun g c ↦ map_smul fC g c)
          n ≫
        T.delta n := by
  -- A coefficient map is the compatible pair at `φ = id`.
  -- `_root_.map_smul` is named in full: the bare name also resolves to
  -- `ContinuousCohomology.map_smul`, and elaborating that failed alternative costs 0.05 s each.
  have hA : ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G)
      fA.toAddMonoidHom.toIntLinearMap (fun g a ↦ _root_.map_smul fA g a) =
      ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap fun g a ↦ _root_.map_smul fA g a :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  have hC : ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G)
      fC.toAddMonoidHom.toIntLinearMap (fun g c ↦ _root_.map_smul fC g c) =
      ofDiscreteModuleMap fC.toAddMonoidHom.toIntLinearMap fun g c ↦ _root_.map_smul fC g c :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  rw [coeffMap_def, coeffMap_def, ← hA, ← hC]
  exact S.delta_map T (ContinuousMonoidHom.id G) fA.toAddMonoidHom fB.toAddMonoidHom
    fC.toAddMonoidHom (fun g a ↦ _root_.map_smul fA g a) (fun g b ↦ _root_.map_smul fB g b)
    (fun g c ↦ _root_.map_smul fC g c) hincl hproj n

end Naturality

/-- *Restriction commutes with the connecting map.* For a compact subgroup {lean}`T` of {lean}`G`,
restricting the connecting map of {lean}`S` to {lean}`T` gives the connecting map of the restricted
sequence {lean}`S.restrict T`:

```
Hⁿ(G, C) ---δ---> Hⁿ⁺¹(G, A)
   |                  |
  res                res
   v                  v
Hⁿ(T, C) ---δ---> Hⁿ⁺¹(T, A)
```

The restriction of $`\operatorname{ofDiscreteModule}(\mathbb{Z}, G, M)` to {lean}`T` is
$`\operatorname{ofDiscreteModule}(\mathbb{Z}, T, M)` by definition
({name}`TauCeti.res_ofDiscreteModule`), which is how the two sides compose. -/
@[reassoc]
theorem delta_res (T : Subgroup G) [CompactSpace T] (n : ℕ) :
    S.delta n ≫ res T (ofDiscreteModule ℤ G A) (n + 1) =
      res T (ofDiscreteModule ℤ G C) n ≫ (S.restrict T).delta n := by
  -- Restriction is the compatible pair of the inclusion `T ↪ G` and the identity.
  have hA : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype T : T →* G)
      (AddMonoidHom.id A).toIntLinearMap (fun _ _ ↦ rfl) =
      𝟙 (TopRep.res (T.subtype : T →* G) (ofDiscreteModule ℤ G A)) :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  have hC : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype T : T →* G)
      (AddMonoidHom.id C).toIntLinearMap (fun _ _ ↦ rfl) =
      𝟙 (TopRep.res (T.subtype : T →* G) (ofDiscreteModule ℤ G C)) :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  rw [res_def, res_def, ← hA, ← hC]
  exact S.delta_map (S.restrict T) (ContinuousMonoidHom.subgroupSubtype T) (AddMonoidHom.id A)
    (AddMonoidHom.id B) (AddMonoidHom.id C) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by simp) (fun _ ↦ by simp) n

end ContCohomology.DiscreteShortExact

end TauCeti
