/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.LinearAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of a linear bundle action on the total space

Let a group $`G` act on a space $`M`, and on a vector bundle $`E \to M` by the fibre maps
$`\Phi(g, y)`, a continuous $`\Bbbk`-linear equivalence from $`E(g^{-1} \cdot y)` to $`E(y)`, of a
linear action ({name}`TauCeti.LinearBundleAction`). Then $`G` acts on the total space
{forward_lean}`Bundle.TotalSpace F E`: $`g` sends a vector $`v` over $`y` to its image under the
fibre map of $`g`, a vector over $`g \cdot y`. This file records that action as a {name}`MulAction`
({forward}`TauCeti.LinearBundleAction.totalSpaceMulAction`), to be used with {tactic}`letI` where a
{name}`MulAction` on the total space is needed, for instance to apply theorems about smooth actions
on manifolds to the total space of a vector bundle.

The fibre over $`g \cdot y` is the domain of $`\Phi g` only up to the equality
$`g^{-1} \cdot g \cdot y = y`, so the image of $`v` is written as $`(\Phi g^{-1} y)^{-1} v`, a
vector over $`g^{-1-1} \cdot y` ({forward}`TauCeti.LinearBundleAction.totalSpaceMulAction_smul`).
Equivalently, $`g^{-1}` acts by $`a_g : v \mapsto (\Phi(g, \pi(v)))^{-1} v`
({forward}`TauCeti.LinearBundleAction.totalSpaceMk_symm_eq_inv_smul`), the form in which the
continuity of a linear action is required, and in which its smoothness and the invariance of
connections and forms are stated. Hence the action is continuous as soon as inversion on $`G` is
({forward}`TauCeti.LinearBundleAction.continuousSMul_totalSpaceMulAction`).

## Main definitions

* {forward}`TauCeti.LinearBundleAction.totalSpaceMulAction`: the action of $`G` on the total space.

## Main results

* {forward}`TauCeti.LinearBundleAction.totalSpaceMulAction_smul`:
  $`g \cdot v = (\Phi g^{-1} y)^{-1} v` over $`g^{-1-1} \cdot y`.
* {forward}`TauCeti.LinearBundleAction.totalSpaceMk_symm_eq_inv_smul`: $`g^{-1}` acts by
  $`v \mapsto (\Phi(g, \pi(v)))^{-1} v`.
* {forward}`TauCeti.LinearBundleAction.smul_totalSpaceMk`: $`g` sends a vector $`u` over
  $`g^{-1} \cdot y` to $`\Phi g y u` over $`y`.
* {forward}`TauCeti.LinearBundleAction.proj_smul_totalSpaceMulAction`: the action covers the action
  on the base.
* {forward}`TauCeti.LinearBundleAction.smul_zeroSection`: the action maps the zero section to
  itself.
* {forward}`TauCeti.LinearBundleAction.continuousSMul_totalSpaceMulAction`: the action is
  continuous.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.LinearBundleAction

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M] (Φ : LinearBundleAction 𝕜 F E G)

/-- The *action of {lean}`G` on the total space* of a vector bundle with a linear action {lean}`Φ`:
$`g` sends a vector $`v` over $`y` to its image under the fibre maps of $`g`, the vector
$`(\Phi g^{-1} y)^{-1} v` over $`g^{-1-1} \cdot y`. It is not an instance, since a bundle may carry
several linear actions. -/
abbrev totalSpaceMulAction : MulAction G (TotalSpace F E) where
  smul g v := TotalSpace.mk' F (g⁻¹⁻¹ • v.proj) ((Φ g⁻¹ v.proj).symm v.snd)
  one_smul v := by
    -- The action of `1` unfolds to the inverse fibre map of `1⁻¹`.
    change TotalSpace.mk' F ((1 : G)⁻¹⁻¹ • v.proj) ((Φ (1 : G)⁻¹ v.proj).symm v.snd) = v
    rw [inv_one]
    exact Φ.totalSpaceMk_symm_one v.proj v.snd
  mul_smul g h v := by
    -- Both sides unfold to inverse fibre maps; the cocycle law relates them.
    change TotalSpace.mk' F ((g * h)⁻¹⁻¹ • v.proj) ((Φ (g * h)⁻¹ v.proj).symm v.snd) =
      TotalSpace.mk' F (g⁻¹⁻¹ • h⁻¹⁻¹ • v.proj)
        ((Φ g⁻¹ (h⁻¹⁻¹ • v.proj)).symm ((Φ h⁻¹ v.proj).symm v.snd))
    rw [mul_inv_rev]
    exact Φ.totalSpaceMk_symm_mul h⁻¹ g⁻¹ v.proj v.snd

/-- The action of {lean}`g` on a vector {lean}`v` over $`y` is $`(\Phi g^{-1} y)^{-1} v`, over
$`g^{-1-1} \cdot y`. -/
theorem totalSpaceMulAction_smul (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    g • v = TotalSpace.mk' F (g⁻¹⁻¹ • v.proj) ((Φ g⁻¹ v.proj).symm v.snd) :=
  (rfl)

/-- *The inverse of {lean}`g` acts by the inverse fibre maps of {lean}`g`:* $`g^{-1}` sends a vector
{lean}`v` over $`y` to $`(\Phi g y)^{-1} v` over $`g^{-1} \cdot y`. -/
theorem totalSpaceMk_symm_eq_inv_smul (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd) = g⁻¹ • v := by
  rw [totalSpaceMulAction_smul, inv_inv g]

/-- The action on the total space sends a vector {lean}`u` over $`g^{-1} \cdot y` to {lean}`Φ g y u`
over {lean}`y`. -/
@[simp]
theorem smul_totalSpaceMk (g : G) (y : M) (u : E (g⁻¹ • y)) :
    letI := Φ.totalSpaceMulAction
    g • TotalSpace.mk' F (g⁻¹ • y) u = TotalSpace.mk' F y (Φ g y u) :=
  (Φ.totalSpaceMk_apply g y u).symm

/-- The action on the total space covers the action on the base. -/
@[simp]
theorem proj_smul_totalSpaceMulAction (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    (g • v).proj = g • v.proj := by
  simp only [totalSpaceMulAction_smul, inv_inv]

/-- The action on the total space sends the zero vector over {lean}`y` to the zero vector over
$`g \cdot y`, since the fibre maps are linear. -/
@[simp]
theorem smul_zeroSection (g : G) (y : M) :
    letI := Φ.totalSpaceMulAction
    g • zeroSection F E y = zeroSection F E (g • y) := by
  rw [totalSpaceMulAction_smul, zeroSection_snd, map_zero, zeroSection_proj, inv_inv]
  rfl

/-- *The action on the total space is continuous* when inversion on {lean}`G` is, since $`g^{-1}`
acts by the inverse fibre maps of $`g`, which are jointly continuous. -/
theorem continuousSMul_totalSpaceMulAction [ContinuousInv G] :
    letI := Φ.totalSpaceMulAction
    ContinuousSMul G (TotalSpace F E) :=
  letI := Φ.totalSpaceMulAction
  ⟨Φ.continuous_symm.comp (continuous_fst.inv.prodMk continuous_snd)⟩

end TauCeti.LinearBundleAction
