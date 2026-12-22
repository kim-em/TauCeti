/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Lie.Cohomology.Map
public import TauCeti.LinearAlgebra.Alternating.Exact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import scripts.DocRoles

set_option doc.verso true

/-!
# The long exact sequence in Lie algebra cohomology

Let $`L` be a Lie algebra over a commutative ring $`R` and
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` a short exact
sequence of $`L`-modules, given by morphisms $`f`, a morphism of Lie modules ({name}`LieModuleHom`)
from $`M_1` to $`M_2` and $`g`, a morphism of Lie modules ({name}`LieModuleHom`) from $`M_2` to
$`M_3`. Composing cochains with $`f` and $`g` gives a short complex of Chevalley–Eilenberg complexes
({forward}`TauCeti.LieModule.Cohomology.shortComplex`). The functor
$`M \mapsto \operatorname{Hom}_R(\bigwedge_R^n L, M)` of $`n`-cochains (alternating $`R`-linear
maps) is left exact, and exact when $`L` is projective over $`R` (for instance when $`R` is
a field), because $`n`-cochains are linear maps out of the projective module $`\bigwedge_R^n L`. So
for projective $`L` this short complex is short exact
({forward (full := TauCeti.LieModule.Cohomology.shortExact_shortComplex)}`shortExact_shortComplex`),
and Mathlib's homology sequence gives the long exact sequence

$`\cdots \longrightarrow H^i(L, M_1) \longrightarrow H^i(L, M_2) \longrightarrow H^i(L, M_3) \longrightarrow H^{i+1}(L, M_1) \longrightarrow \cdots`

with connecting maps {forward (full := TauCeti.LieModule.Cohomology.δ)}`δ`. The connecting map is
natural in morphisms of short exact sequences
({forward (full := TauCeti.LieModule.Cohomology.δ_naturality)}`δ_naturality`), and is computed on
cocycles in the usual way ({forward (full := TauCeti.LieModule.Cohomology.δ_apply)}`δ_apply`): lift
a cocycle of $`M_3` to a cochain $`y` of $`M_2`; then $`d(y)` comes from a cocycle $`x` of $`M_1`,
whose class is the image. In degree zero this describes the obstruction to lifting an invariant
vector of $`M_3` to an invariant vector of $`M_2`
({forward (full := TauCeti.LieModule.Cohomology.δ_zero_apply)}`δ_zero_apply`,
{forward (full := TauCeti.LieModule.Cohomology.δ_zero_eq_zero_iff)}`δ_zero_eq_zero_iff`).

The statements follow the layout of the long exact sequence in Hochschild cohomology of comodules,
{module -checked}`TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence`, and of Mathlib's
{module -checked}`Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence`.

## Main definitions

* {forward}`TauCeti.LieModule.Cohomology.shortComplex`: the short complex of Chevalley–Eilenberg
  complexes induced by $`M_1 \longrightarrow M_2 \longrightarrow M_3`.
* {forward}`TauCeti.LieModule.Cohomology.δ`: the connecting map
  $`H^i(L, M_3) \longrightarrow H^j(L, M_1)`, for $`i + 1 = j`.

## Main results

* {forward}`TauCeti.LieModule.Cohomology.shortExact_shortComplex`: a short exact sequence of
  $`L`-modules gives a short exact sequence of Chevalley–Eilenberg complexes when $`L` is
  projective.
* {forward}`TauCeti.LieModule.Cohomology.cohomology_exact₁`,
  {forward}`TauCeti.LieModule.Cohomology.cohomology_exact₂`,
  {forward}`TauCeti.LieModule.Cohomology.cohomology_exact₃`: exactness of the long exact sequence at
  each of its three kinds of terms.
* {forward}`TauCeti.LieModule.Cohomology.δ_naturality`: naturality of the connecting map.
* {forward}`TauCeti.LieModule.Cohomology.δ_apply`,
  {forward}`TauCeti.LieModule.Cohomology.δ_zero_apply`: the connecting map on cocycles, and in
  degree zero on invariant vectors.
* {forward}`TauCeti.LieModule.Cohomology.δ_zero_eq_zero_iff`: an invariant vector of $`M_3` lifts to
  an invariant vector of $`M_2` exactly when its image under the connecting map vanishes.

## References

* C. Chevalley and S. Eilenberg, _Cohomology theory of Lie groups and Lie algebras_,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  §§1.3, 7.7.
-/

public section

open CategoryTheory

namespace TauCeti.LieModule.Cohomology

universe u v w

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M₁ M₂ M₃ : Type w}
  [AddCommGroup M₁] [Module R M₁] [LieRingModule L M₁] [LieModule R L M₁]
  [AddCommGroup M₂] [Module R M₂] [LieRingModule L M₂] [LieModule R L M₂]
  [AddCommGroup M₃] [Module R M₃] [LieRingModule L M₃] [LieModule R L M₃]

/-! ### The short complex of Chevalley–Eilenberg complexes -/

variable (f : M₁ →ₗ⁅R,L⁆ M₂) (g : M₂ →ₗ⁅R,L⁆ M₃)

/-- The short complex $`C(L, M_1) \longrightarrow C(L, M_2) \longrightarrow C(L, M_3)` of
Chevalley–Eilenberg complexes induced by morphisms of {lean}`L`-modules $`f : M_1 \to M_2` and
$`g : M_2 \to M_3` with $`g \circ f = 0`: cochains are composed with {lean}`f` and {lean}`g`. -/
-- Exposed so that the terms of the short complex are, by definition, the Chevalley–Eilenberg
-- complexes, in the types of the connecting maps.
@[expose, simps X₁ X₂ X₃]
noncomputable def shortComplex (hfg : ∀ m, g (f m) = 0) :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) where
  X₁ := cochainComplex R L M₁
  X₂ := cochainComplex R L M₂
  X₃ := cochainComplex R L M₃
  f := cochainComplexMap (f : M₁ →ₗ[R] M₂) LieHom.id f.map_lie_lieHomId
  g := cochainComplexMap (g : M₂ →ₗ[R] M₃) LieHom.id g.map_lie_lieHomId
  zero := by
    rw [cochainComplexMap_comp]
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    rw [cochainComplexMap_f, HomologicalComplex.zero_f]
    refine ModuleCat.hom_ext (LinearMap.ext fun ω ↦ AlternatingMap.ext fun v ↦ ?_)
    rw [ModuleCat.hom_ofHom, cochainMap_apply]
    -- The right side is the value of the zero morphism of `ModuleCat`, which is `0` by definition.
    exact hfg _

/-- In degree {lean}`n`, the first map of {lean}`shortComplex f g hfg` composes cochains with
{lean}`f`. -/
@[simp]
theorem coe_shortComplex_f_f (hfg : ∀ m, g (f m) = 0) (n : ℕ) :
    ⇑(ConcreteCategory.hom ((shortComplex f g hfg).f.f n)) =
      (f : M₁ →ₗ[R] M₂).compAlternatingMap :=
  (congrArg DFunLike.coe (hom_cochainComplexMap_f _ _ _ n)).trans (coe_cochainMap_lieHomId _ n)

/-- In degree {lean}`n`, the second map of {lean}`shortComplex f g hfg` composes cochains with
{lean}`g`. -/
@[simp]
theorem coe_shortComplex_g_f (hfg : ∀ m, g (f m) = 0) (n : ℕ) :
    ⇑(ConcreteCategory.hom ((shortComplex f g hfg).g.f n)) =
      (g : M₂ →ₗ[R] M₃).compAlternatingMap :=
  (congrArg DFunLike.coe (hom_cochainComplexMap_f _ _ _ n)).trans (coe_cochainMap_lieHomId _ n)

/-- A short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of
{lean}`L`-modules gives a short exact sequence of Chevalley–Eilenberg complexes when {lean}`L` is
projective as an {lean}`R`-module, for instance when {lean}`R` is a field. -/
theorem shortExact_shortComplex [Module.Projective R L] (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (shortComplex f g hfg.apply_apply_eq_zero).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    have hexact := LinearMap.exact_compAlternatingMap (M := L) (ι := Fin n) hf hfg
    have hinj := LinearMap.compAlternatingMap_injective (M := L) (ι := Fin n) hf
    have hsurj := LinearMap.compAlternatingMap_surjective (M := L) hg n
    rw [← coe_shortComplex_f_f f g hfg.apply_apply_eq_zero,
      ← coe_shortComplex_g_f f g hfg.apply_apply_eq_zero] at hexact
    rw [← coe_shortComplex_f_f f g hfg.apply_apply_eq_zero] at hinj
    rw [← coe_shortComplex_g_f f g hfg.apply_apply_eq_zero] at hsurj
    exact ModuleCat.shortComplex_shortExact _ hexact hinj hsurj

variable {f g}

/-- If the short complex of Chevalley–Eilenberg complexes is short exact, the morphism
$`f : M_1 \to M_2` of {lean}`L`-modules is injective: it is the map on $`0`-cochains. -/
theorem injective_of_shortExact {hfg : ∀ m, g (f m) = 0} (hX : (shortComplex f g hfg).ShortExact) :
    Function.Injective f := by
  have := hX.mono_f
  have hinj := (ModuleCat.mono_iff_injective ((shortComplex f g hfg).f.f 0)).1 inferInstance
  rw [coe_shortComplex_f_f] at hinj
  intro m₁ m₂ h
  have hc := @hinj (AlternatingMap.constOfIsEmpty R L (Fin 0) m₁)
    (AlternatingMap.constOfIsEmpty R L (Fin 0) m₂) (AlternatingMap.ext fun v ↦ by simpa using h)
  simpa using AlternatingMap.congr_fun hc ![]

/-- For an injective morphism $`f : M_1 \to M_2` of {lean}`L`-modules, an $`(i + 1)`-cochain
{lean}`x` of {lean}`M₁` whose image in {lean}`M₂` is the differential of an {lean}`i`-cochain is a
cocycle. -/
theorem d_eq_zero_of_compAlternatingMap_eq_d (hf : Function.Injective f) {i : ℕ}
    {y : L [⋀^Fin i]→ₗ[R] M₂} {x : L [⋀^Fin (i + 1)]→ₗ[R] M₁}
    (hx : (f : M₁ →ₗ[R] M₂).compAlternatingMap x = d R L M₂ i y) :
    d R L M₁ (i + 1) x = 0 := by
  apply LinearMap.compAlternatingMap_injective (f := (f : M₁ →ₗ[R] M₂)) hf
  have h := cochainMap_d (f : M₁ →ₗ[R] M₂) LieHom.id f.map_lie_lieHomId (i + 1) x
  rw [coe_cochainMap_lieHomId, coe_cochainMap_lieHomId] at h
  rw [h, hx, d_d, LinearMap.compAlternatingMap_zero]

/-! ### The long exact sequence -/

section LongExactSequence

variable {hfg : ∀ m, g (f m) = 0} (hX : (shortComplex f g hfg).ShortExact)

/-- The connecting map $`H^i(L, M_3) \longrightarrow H^j(L, M_1)` attached to a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of
{lean}`L`-modules, for $`i + 1 = j`. -/
noncomputable abbrev δ (i j : ℕ) (hij : i + 1 = j) : cohomology R L M₃ i ⟶ cohomology R L M₁ j :=
  hX.δ i j hij

include hX

/-- Exactness of $`H^i(L, M_3) \longrightarrow H^j(L, M_1) \longrightarrow H^j(L, M_2)`, for
$`i + 1 = j`. -/
theorem cohomology_exact₁ {i j : ℕ} (hij : i + 1 = j) :
    Function.Exact (δ hX i j hij).hom
      (cohomologyMap (f : M₁ →ₗ[R] M₂) LieHom.id f.map_lie_lieHomId j).hom := by
  rw [cohomologyMap_def]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hX.homology_exact₁ i j hij)

/-- Exactness of $`H^i(L, M_1) \longrightarrow H^i(L, M_2) \longrightarrow H^i(L, M_3)`. -/
theorem cohomology_exact₂ (i : ℕ) :
    Function.Exact (cohomologyMap (f : M₁ →ₗ[R] M₂) LieHom.id f.map_lie_lieHomId i).hom
      (cohomologyMap (g : M₂ →ₗ[R] M₃) LieHom.id g.map_lie_lieHomId i).hom := by
  rw [cohomologyMap_def, cohomologyMap_def]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hX.homology_exact₂ i)

/-- Exactness of $`H^i(L, M_2) \longrightarrow H^i(L, M_3) \longrightarrow H^j(L, M_1)`, for
$`i + 1 = j`. -/
theorem cohomology_exact₃ {i j : ℕ} (hij : i + 1 = j) :
    Function.Exact (cohomologyMap (g : M₂ →ₗ[R] M₃) LieHom.id g.map_lie_lieHomId i).hom
      (δ hX i j hij).hom := by
  rw [cohomologyMap_def]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hX.homology_exact₃ i j hij)

open Limits in
/-- The connecting map $`H^n(L, M_3) \longrightarrow H^{n+1}(L, M_1)` is surjective when
$`H^{n+1}(L, M_2)` vanishes. -/
theorem epi_δ_of_isZero (n : ℕ) (h : IsZero (cohomology R L M₂ (n + 1))) :
    Epi (δ hX n (n + 1) rfl) :=
  ShortComplex.SnakeInput.epi_δ _ h

open Limits in
/-- The connecting map $`H^n(L, M_3) \longrightarrow H^{n+1}(L, M_1)` is injective when
$`H^n(L, M_2)` vanishes. -/
theorem mono_δ_of_isZero (n : ℕ) (h : IsZero (cohomology R L M₂ n)) :
    Mono (δ hX n (n + 1) rfl) :=
  ShortComplex.SnakeInput.mono_δ _ h

open Limits in
/-- The connecting map $`H^n(L, M_3) \longrightarrow H^{n+1}(L, M_1)` is an isomorphism when
$`H^n(L, M_2)` and $`H^{n+1}(L, M_2)` vanish. -/
theorem isIso_δ_of_isZero (n : ℕ) (h : IsZero (cohomology R L M₂ n))
    (hs : IsZero (cohomology R L M₂ (n + 1))) :
    IsIso (δ hX n (n + 1) rfl) :=
  ShortComplex.SnakeInput.isIso_δ _ h hs

omit hX in
/-- The connecting map is natural in morphisms of short exact sequences of {lean}`L`-modules: given
morphisms {lean}`a`, {lean}`b`, {lean}`c` from
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` to
$`0 \longrightarrow N_1 \longrightarrow N_2 \longrightarrow N_3 \longrightarrow 0` commuting with
the maps of the sequences, {name}`δ` commutes with the maps induced by {lean}`a` and {lean}`c`. -/
theorem δ_naturality {N₁ N₂ N₃ : Type w}
    [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁] [LieModule R L N₁]
    [AddCommGroup N₂] [Module R N₂] [LieRingModule L N₂] [LieModule R L N₂]
    [AddCommGroup N₃] [Module R N₃] [LieRingModule L N₃] [LieModule R L N₃]
    {f' : N₁ →ₗ⁅R,L⁆ N₂} {g' : N₂ →ₗ⁅R,L⁆ N₃} {hfg' : ∀ m, g' (f' m) = 0}
    (hX : (shortComplex f g hfg).ShortExact) (hX' : (shortComplex f' g' hfg').ShortExact)
    (a : M₁ →ₗ⁅R,L⁆ N₁) (b : M₂ →ₗ⁅R,L⁆ N₂) (c : M₃ →ₗ⁅R,L⁆ N₃)
    (hab : ∀ m, f' (a m) = b (f m)) (hbc : ∀ m, g' (b m) = c (g m)) (i j : ℕ) (hij : i + 1 = j) :
    δ hX i j hij ≫ cohomologyMap (a : M₁ →ₗ[R] N₁) LieHom.id a.map_lie_lieHomId j =
      cohomologyMap (c : M₃ →ₗ[R] N₃) LieHom.id c.map_lie_lieHomId i ≫ δ hX' i j hij := by
  let φ : shortComplex f g hfg ⟶ shortComplex f' g' hfg' :=
    { τ₁ := cochainComplexMap (a : M₁ →ₗ[R] N₁) LieHom.id a.map_lie_lieHomId
      τ₂ := cochainComplexMap (b : M₂ →ₗ[R] N₂) LieHom.id b.map_lie_lieHomId
      τ₃ := cochainComplexMap (c : M₃ →ₗ[R] N₃) LieHom.id c.map_lie_lieHomId
      comm₁₂ := cochainComplexMap_comp_eq_comp _ _ _ _ _ _ _ _ _ _ (LinearMap.ext hab)
      comm₂₃ := cochainComplexMap_comp_eq_comp _ _ _ _ _ _ _ _ _ _ (LinearMap.ext hbc) }
  rw [cohomologyMap_def, cohomologyMap_def]
  exact HomologicalComplex.HomologySequence.δ_naturality φ hX hX' i j hij

end LongExactSequence

/-! ### The connecting map on cocycles -/

section Cocycles

variable {hfg : ∀ m, g (f m) = 0} (hX : (shortComplex f g hfg).ShortExact)

include hX

/-- The connecting map on cocycles. Let
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` be a short exact
sequence of {lean}`L`-modules, {lean}`z` an {lean}`i`-cocycle of {lean}`M₃`, {lean}`y` an
{lean}`i`-cochain of {lean}`M₂` lifting {lean}`z`, and {lean}`x` an $`(i + 1)`-cochain of {lean}`M₁`
whose image in {lean}`M₂` is the differential of {lean}`y`. Then {lean}`x` is a cocycle, and the
connecting map sends the class of {lean}`z` to the class of {lean}`x`. -/
theorem δ_apply {i : ℕ} (z : L [⋀^Fin i]→ₗ[R] M₃) (hz : d R L M₃ i z = 0)
    (y : L [⋀^Fin i]→ₗ[R] M₂) (hy : (g : M₂ →ₗ[R] M₃).compAlternatingMap y = z)
    (x : L [⋀^Fin (i + 1)]→ₗ[R] M₁) (hx : (f : M₁ →ₗ[R] M₂).compAlternatingMap x = d R L M₂ i y) :
    (δ hX i (i + 1) rfl).hom (((cochainComplex R L M₃).homologyπ i).hom (cocyclesMk z hz)) =
      ((cochainComplex R L M₁).homologyπ (i + 1)).hom
        (cocyclesMk x (d_eq_zero_of_compAlternatingMap_eq_d (injective_of_shortExact hX) hx)) := by
  have hy' : ConcreteCategory.hom ((shortComplex f g hfg).g.f i) y = z := by
    rw [coe_shortComplex_g_f]
    exact hy
  have hx' : ConcreteCategory.hom ((shortComplex f g hfg).f.f (i + 1)) x =
      ConcreteCategory.hom ((shortComplex f g hfg).X₂.d i (i + 1)) y := by
    rw [coe_shortComplex_f_f, hx]
    -- `(shortComplex f g hfg).X₂` is `cochainComplex R L M₂` by definition.
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cochainComplex_d_succ R L M₂ i)) y).symm
  rw [cocyclesMk_eq_cyclesMk, cocyclesMk_eq_cyclesMk]
  -- Mathlib's `ShortExact.δ_apply` is stated through `forget₂ (ModuleCat R) Ab`. On `ModuleCat`,
  -- `(forget₂ _ Ab).map φ` is `AddCommGrpCat.ofHom φ.hom` by definition (`ModuleCat.forget₂_map`),
  -- so its conclusion and side conditions agree with the forms here up to that unfolding.
  exact hX.δ_apply i (i + 1) rfl z _ y hy' x hx' (i + 2) (by simp)

/-- The connecting map in degree zero. Let
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` be a short exact
sequence of {lean}`L`-modules, {lean}`z` an invariant vector of {lean}`M₃`, $`y \in M_2` a preimage
of {lean}`z`, and {lean}`x : L →ₗ[R] M₁` the one-cochain with {lean}`∀ a, f (x a) = ⁅a, y⁆` for all
$`a : L`. Then {lean}`x` is a cocycle, and the connecting map
$`H^0(L, M_3) \longrightarrow H^1(L, M_1)` sends {lean}`z` to its class. -/
theorem δ_zero_apply (z : LieModule.maxTrivSubmodule R L M₃) (y : M₂) (hy : g y = z)
    (x : L →ₗ[R] M₁) (hx : ∀ a, f (x a) = ⁅a, y⁆) :
    (δ hX 0 1 rfl).hom ((cohomologyZeroEquiv R L M₃).symm z) =
      ((cochainComplex R L M₁).homologyπ 1).hom
        (cocyclesMk ((oneCochainEquiv R L M₁).symm x)
          (d_eq_zero_of_compAlternatingMap_eq_d (i := 0) (injective_of_shortExact hX)
            (y := AlternatingMap.constOfIsEmpty R L (Fin 0) y) (by ext v; simp [hx]))) := by
  have hz : d R L M₃ 0 (AlternatingMap.constOfIsEmpty R L (Fin 0) (z : M₃)) = 0 :=
    (d_zero_eq_zero_iff _).2 z.property
  rw [cohomologyZeroEquiv_symm_apply R L M₃ z (cocyclesMk _ hz) (by simp)]
  exact δ_apply hX _ hz (AlternatingMap.constOfIsEmpty R L (Fin 0) y) (by ext v; simp [hy]) _
    (by ext v; simp [hx])

/-- An invariant vector of {lean}`M₃` lifts to an invariant vector of {lean}`M₂` exactly when its
image under the connecting map $`H^0(L, M_3) \longrightarrow H^1(L, M_1)` vanishes. -/
theorem δ_zero_eq_zero_iff (z : LieModule.maxTrivSubmodule R L M₃) :
    (δ hX 0 1 rfl).hom ((cohomologyZeroEquiv R L M₃).symm z) = 0 ↔
      ∃ y : LieModule.maxTrivSubmodule R L M₂, g y = z := by
  refine (cohomology_exact₃ hX rfl ((cohomologyZeroEquiv R L M₃).symm z)).trans ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine ⟨cohomologyZeroEquiv R L M₂ b, ?_⟩
    have h := coe_cohomologyZeroEquiv_cohomologyMap (g : M₂ →ₗ[R] M₃) LieHom.id
      g.map_lie_lieHomId b
    rw [hb, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  · rintro ⟨y, hy⟩
    refine ⟨(cohomologyZeroEquiv R L M₂).symm y, (LinearEquiv.eq_symm_apply _).2 (Subtype.ext ?_)⟩
    rw [coe_cohomologyZeroEquiv_cohomologyMap, LinearEquiv.apply_symm_apply]
    exact hy

end Cocycles

end TauCeti.LieModule.Cohomology
