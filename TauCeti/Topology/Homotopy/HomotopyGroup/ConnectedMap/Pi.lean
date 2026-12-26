/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of $`n`-connected maps

The homotopy groups of an indexed product are the products of the homotopy groups of the factors
({name}`HomotopyGroup.piEquiv`), and this identification is natural: the map induced by a product of
maps $`\prod_i f_i : \prod_i X_i \to \prod_i Y_i` is the product of the maps induced by the $`f_i`
({name}`HomotopyGroup.map_piMap`). Path components of a product are also computed coordinatewise.
Hence a product of $`n`-connected maps is $`n`-connected
({forward}`ContinuousMap.IsNConnected.piMap`), for an index type of any cardinality.

For instance, the coordinatewise inclusion $`(\mathbb{CP}^n)^\iota \to (\mathbb{CP}^{n+1})^\iota` is
$`(2n + 1)`-connected, since each factor $`\mathbb{CP}^n \to \mathbb{CP}^{n+1}` is.

## Main results

* {forward}`ContinuousMap.IsNConnected.piMap`: a product of $`n`-connected maps is $`n`-connected.
-/

public section

namespace ContinuousMap.IsNConnected

variable {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] {f : ∀ i, C(X i, Y i)} {n : ℕ}

/-- *A product of {lean}`n`-connected maps is {lean}`n`-connected.* If every $`f_i : X_i \to Y_i` is
{lean}`n`-connected, then so is $`\prod_i f_i : \prod_i X_i \to \prod_i Y_i`, for an index type of
any cardinality: homotopy groups and path components of products are computed coordinatewise. -/
theorem piMap (hf : ∀ i, (f i).IsNConnected n) : (ContinuousMap.piMap f).IsNConnected n where
  exists_joined y := by
    choose x hx using fun i ↦ (hf i).exists_joined (y i)
    exact ⟨x, Joined.pi hx⟩
  injective k hk x := by
    rw [HomotopyGroup.map_piMap, Equiv.comp_injective, Equiv.injective_comp]
    exact Function.Injective.piMap fun i ↦ (hf i).injective k hk (x i)
  surjective k hk x := by
    rw [HomotopyGroup.map_piMap, Equiv.comp_surjective, Equiv.surjective_comp]
    exact Function.Surjective.piMap fun i ↦ (hf i).surjective k hk (x i)

end ContinuousMap.IsNConnected
