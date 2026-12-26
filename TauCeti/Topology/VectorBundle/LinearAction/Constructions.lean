/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Topology.VectorBundle.FiberCast
public import TauCeti.Topology.VectorBundle.LinearAction
public import TauCeti.Topology.VectorBundle.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Trivial bundles, Whitney sums and pullbacks of $`G`-vector bundles

This file constructs the basic $`G`-vector bundles of equivariant K-theory, as actions
{name}`TauCeti.LinearBundleAction` of a group $`G` on vector bundles by fibrewise linear
isomorphisms covering an action on the base:

* the trivial bundle $`M \times V` with $`g \cdot (x, v) = (g \cdot x, \rho g v)`, for a continuous
  representation $`\rho` of $`G` on $`V` whose action map $`G \times V \to V` is jointly continuous;
* the Whitney sum $`E_1 \times^{\mathrm{b}} E_2` of two $`G`-vector bundles, on which $`g` acts
  componentwise;
* the pullback {forward_lean}`f *ᵖ E` of a $`G`-vector bundle along an equivariant map
  $`f : N \to M`, on which $`g` maps the fibre $`E (f (g^{-1} \cdot x))` to $`E(f(x))` through the
  fibre $`E(g^{-1} \cdot f(x))`.

Each construction comes with the formula for its fibre maps. The continuity of the action on total
spaces, required by {name}`TauCeti.LinearBundleAction`, is proved for each: for the trivial bundle
from the joint continuity of $`\rho`, for the Whitney sum from the continuity of both summands, and
for the pullback from the continuity of the action on $`E` and of the action of $`G` on $`N` (the
map $`f` itself need not be continuous for this).

## Main definitions

* {forward}`TauCeti.LinearBundleAction.trivial`: the action on a trivial bundle through a continuous
  representation on the fibre.
* {forward}`TauCeti.LinearBundleAction.prod`: the componentwise action on a Whitney sum.
* {forward}`TauCeti.LinearBundleAction.pullback`: the action on the pullback along an equivariant
  map.

## Main results

* {forward}`TauCeti.LinearBundleAction.trivial_apply`,
  {forward}`TauCeti.LinearBundleAction.prod_apply`,
  {forward}`TauCeti.LinearBundleAction.pullback_apply`: the fibre maps of the three constructions.

## References

* G. Segal, _Equivariant K-theory_, Publ. Math. IHÉS 34 (1968), §1 ($`G`-vector bundles, their
  sums and induced bundles).
-/

public section

noncomputable section

open Bundle

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  [MulAction G M]

section Trivial

variable [TopologicalSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (M) in
/-- *The trivial {lean}`G`-vector bundle of a representation.* A continuous representation {lean}`ρ`
of {lean}`G` on {lean}`F` whose action map $`(g, v) \mapsto \rho g v` is jointly continuous,
together with a continuous action of {lean}`G` on {lean}`M`, gives the action
$`g \cdot (x, v) = (g \cdot x, \rho g v)` on the trivial bundle $`M \times F`. -/
def trivial [ContinuousInv G] [ContinuousSMul G M] (ρ : ContRepresentation 𝕜 G F)
    (hρ : Continuous fun p : G × F ↦ ρ p.1 p.2) : LinearBundleAction 𝕜 F (Trivial M F) G where
  -- `ρ g` and `ρ g⁻¹` are inverse to each other, by `ContRepresentation.apply_inv_apply` at `g`
  -- and at `g⁻¹`.
  toFun g _ := .ofContinuousLinearMap (ρ g) (ρ g⁻¹) (by ext v; simp)
    (by ext v; simpa using ρ.apply_inv_apply 𝕜 F g⁻¹ v)
  map_one' s y := by
    -- The fibres of the trivial bundle are all `F`, so `s` can be evaluated at equal points.
    have hs : (s ((1 : G)⁻¹ • y) : F) = s y := by rw [inv_one, one_smul]
    simp [hs]
  map_mul' g h s y := by
    have hs : (s ((g * h)⁻¹ • y) : F) = s (h⁻¹ • g⁻¹ • y) := by rw [mul_inv_rev, mul_smul]
    simp [hs]
  continuous_symm' := by
    refine (Trivial.isInducing_toProd M F).continuous_iff.2 ?_
    have hsnd : Continuous fun q : G × TotalSpace F (Trivial M F) ↦ q.2.snd :=
      (Trivial.isInducing_toProd M F).continuous.snd.comp continuous_snd
    exact (continuous_fst.inv.smul ((Trivial.isInducing_toProd M F).continuous.fst.comp
      continuous_snd)).prodMk (hρ.comp (continuous_fst.inv.prodMk hsnd))

variable [ContinuousInv G] [ContinuousSMul G M] (ρ : ContRepresentation 𝕜 G F)
  (hρ : Continuous fun p : G × F ↦ ρ p.1 p.2)

/-- The fibre maps of the trivial {lean}`G`-vector bundle are those of the representation. -/
@[simp]
theorem trivial_apply (g : G) (y : M) (v : F) : trivial M ρ hρ g y v = ρ g v :=
  (rfl)

/-- The inverse fibre maps of the trivial {lean}`G`-vector bundle are those of the representation at
the inverse element. -/
@[simp]
theorem trivial_symm_apply (g : G) (y : M) (v : F) : (trivial M ρ hρ g y).symm v = ρ g⁻¹ v :=
  (rfl)

end Trivial

section Prod

variable {F₁ F₂ : Type*} {E₁ E₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)]
  (Φ₁ : LinearBundleAction 𝕜 F₁ E₁ G) (Φ₂ : LinearBundleAction 𝕜 F₂ E₂ G)

/-- *The Whitney sum of {lean}`G`-vector bundles.* Actions of {lean}`G` on {lean}`E₁` and {lean}`E₂`
covering the same action on the base give the componentwise action
$`g \cdot (v, w) = (g \cdot v, g \cdot w)` on the Whitney sum {lean}`E₁ ×ᵇ E₂`. -/
def prod : LinearBundleAction 𝕜 (F₁ × F₂) (E₁ ×ᵇ E₂) G where
  toFun g y := (Φ₁ g y).prodCongr (Φ₂ g y)
  map_one' s y := Prod.ext (Φ₁.map_one (fun x ↦ (s x).1) y) (Φ₂.map_one (fun x ↦ (s x).2) y)
  map_mul' g h s y :=
    Prod.ext (Φ₁.map_mul g h (fun x ↦ (s x).1) y) (Φ₂.map_mul g h (fun x ↦ (s x).2) y)
  continuous_symm' := by
    have hdiag := (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous
    refine (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous_iff.2 ?_
    -- Each component is the action on a summand of the corresponding component of the vector.
    exact (Φ₁.continuous_symm.comp (continuous_fst.prodMk (hdiag.fst.comp continuous_snd))).prodMk
      (Φ₂.continuous_symm.comp (continuous_fst.prodMk (hdiag.snd.comp continuous_snd)))

/-- The Whitney sum acts componentwise. -/
@[simp]
theorem prod_apply (g : G) (y : M) (v : E₁ (g⁻¹ • y) × E₂ (g⁻¹ • y)) :
    Φ₁.prod Φ₂ g y v = (Φ₁ g y v.1, Φ₂ g y v.2) :=
  (rfl)

/-- The inverse fibre maps of the Whitney sum act componentwise. -/
@[simp]
theorem prod_symm_apply (g : G) (y : M) (v : E₁ y × E₂ y) :
    (Φ₁.prod Φ₂ g y).symm v = ((Φ₁ g y).symm v.1, (Φ₂ g y).symm v.2) :=
  (rfl)

end Prod

section Pullback

variable {N F : Type*} [MulAction G N] {E : M → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)] (Φ : LinearBundleAction 𝕜 F E G)
  {f : N → M} (hf : ∀ (g : G) (x : N), f (g • x) = g • f x)

/-! The laws of the pullback action, stated in the fibres of $`E` rather than of
{forward_lean}`f *ᵖ E`, where the fibre maps of $`\Phi` can be rewritten. -/

private theorem pullback_map_one (s : ∀ x, E (f x)) (y : N) :
    Φ 1 (f y) (fiberCast (R := 𝕜) (hf 1⁻¹ y) (s (1⁻¹ • y))) = s y := by
  rw [← ContinuousLinearEquiv.eq_symm_apply]
  -- Compare both sides as points of the total space of `E` over `1⁻¹ • f y`.
  refine (TotalSpace.mk_inj (F := F)).1 ?_
  rw [Φ.totalSpaceMk_symm_one, mk_fiberCast]
  exact congrArg (fun z ↦ TotalSpace.mk' F (f z) (s z)) (by rw [inv_one, one_smul])

private theorem pullback_map_mul (g h : G) (s : ∀ x, E (f x)) (y : N) :
    Φ (g * h) (f y) (fiberCast (R := 𝕜) (hf (g * h)⁻¹ y) (s ((g * h)⁻¹ • y))) =
      Φ g (f y) (fiberCast (R := 𝕜) (hf g⁻¹ y)
        (Φ h (f (g⁻¹ • y)) (fiberCast (R := 𝕜) (hf h⁻¹ (g⁻¹ • y)) (s (h⁻¹ • g⁻¹ • y))))) := by
  -- Read the innermost vector in the fibre of `E` over `h⁻¹ • g⁻¹ • f y`, where the fibre map of
  -- `h` over `f (g⁻¹ • y)` becomes the fibre map of `h` over the equal point `g⁻¹ • f y`.
  have hz : f (h⁻¹ • g⁻¹ • y) = h⁻¹ • g⁻¹ • f y := by rw [hf, hf]
  have hh : fiberCast (R := 𝕜) (hf g⁻¹ y) (Φ h (f (g⁻¹ • y))
      (fiberCast (R := 𝕜) (hf h⁻¹ (g⁻¹ • y)) (s (h⁻¹ • g⁻¹ • y)))) =
        Φ h (g⁻¹ • f y) (fiberCast (R := 𝕜) hz (s (h⁻¹ • g⁻¹ • y))) := by
    refine (TotalSpace.mk_inj (F := F)).1 ?_
    rw [mk_fiberCast]
    refine Φ.totalSpaceMk_apply_congr h (hf g⁻¹ y) ?_
    rw [mk_fiberCast, mk_fiberCast]
  rw [hh, ← ContinuousLinearEquiv.eq_symm_apply]
  -- Compare both sides as points of the total space of `E` over `(g * h)⁻¹ • f y`, using the
  -- cocycle law for the inverse fibre maps.
  refine (TotalSpace.mk_inj (F := F)).1 ?_
  rw [Φ.totalSpaceMk_symm_mul, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, mk_fiberCast, mk_fiberCast]
  exact congrArg (fun z ↦ TotalSpace.mk' F (f z) (s z)) (by rw [mul_inv_rev, mul_smul])

/-- *The pullback of a {lean}`G`-vector bundle along an equivariant map.* An action of {lean}`G` on
$`E \to M` and a map $`f : N \to M` intertwining the action of {lean}`G` on {lean}`N`, which is
continuous, with the action on {lean}`M` give an action on the pullback {lean}`f *ᵖ E`: the element
$`g` maps the fibre $`E (f (g^{-1} \cdot x))` to $`E(f(x))` by identifying it with the fibre
$`E(g^{-1} \cdot f(x))` and applying the fibre map of $`g` on {lean}`E`. -/
def pullback [TopologicalSpace N] [ContinuousInv G] [ContinuousSMul G N] :
    LinearBundleAction 𝕜 F (f *ᵖ E) G where
  toFun g x := (fiberCast (E := E) (hf g⁻¹ x)).trans (Φ g (f x))
  map_one' s y := Φ.pullback_map_one hf s y
  map_mul' g h s y := Φ.pullback_map_mul hf g h s y
  continuous_symm' := by
    refine (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.2 ?_
    refine (continuous_fst.inv.smul ((Pullback.continuous_proj F E f).comp continuous_snd)).prodMk
      ?_
    -- Read in `E`, the action is the action of `G` on `E` on the image of the vector, since the
    -- inverse identification of fibres does not move points of the total space.
    have key (q : G × TotalSpace F (f *ᵖ E)) :
        TotalSpace.mk' F (q.1⁻¹ • (Pullback.lift f q.2).proj)
            ((Φ q.1 (Pullback.lift f q.2).proj).symm (Pullback.lift f q.2).snd) =
          TotalSpace.mk' F (f (q.1⁻¹ • q.2.proj))
            ((fiberCast (R := 𝕜) (E := E) (hf q.1⁻¹ q.2.proj)).symm
              ((Φ q.1 (f q.2.proj)).symm q.2.snd)) := by
      rw [fiberCast_symm, mk_fiberCast, Pullback.lift_mk f q.2.proj q.2.snd]
    exact (Φ.continuous_symm.comp (continuous_fst.prodMk
      ((Pullback.continuous_lift F E f).comp continuous_snd))).congr key

variable [TopologicalSpace N] [ContinuousInv G] [ContinuousSMul G N]

/-- The pullback action is the action on {lean}`E` after identifying the fibres over
{lean}`f (g⁻¹ • x)` and {lean}`g⁻¹ • f x`. -/
@[simp]
theorem pullback_apply (g : G) (x : N) (v : E (f (g⁻¹ • x))) :
    Φ.pullback hf g x v = Φ g (f x) (fiberCast (R := 𝕜) (hf g⁻¹ x) v) :=
  (rfl)

/-- The inverse fibre maps of the pullback action are those of the action on {lean}`E`, followed by
the identification of the fibres over {lean}`g⁻¹ • f x` and {lean}`f (g⁻¹ • x)`. -/
@[simp]
theorem pullback_symm_apply (g : G) (x : N) (v : E (f x)) :
    (Φ.pullback hf g x).symm v =
      fiberCast (R := 𝕜) (E := E) (hf g⁻¹ x).symm ((Φ g (f x)).symm v) := by
  rw [← fiberCast_symm]
  -- By definition the fibre map is the composite `(fiberCast _).trans (Φ g (f x))`, read in the
  -- pullback fibre over `x`, which is the fibre of `E` over `f x`; the inverse of the composite is
  -- the composite of the inverses.
  exact ContinuousLinearEquiv.symm_trans_apply (Φ g (f x)) (fiberCast (hf g⁻¹ x)) v

end Pullback

end LinearBundleAction

end TauCeti
