/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.BalancedProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of induction of group actions

Let $`K` be a subgroup of a group $`G` and $`Z` a $`K`-set. With $`K` acting on $`G` by left
multiplication, the balanced product {name}`TauCeti.BalancedProduct` $`K`, $`G`, $`Z` is the
quotient of $`G \times Z` by $`h \cdot (g, z) = (h g, h \cdot z)`. It is a $`G`-set under
$`a \cdot [g, z] = [g a^{-1}, z]`, and through $`[g, z] \mapsto [g^{-1}, z]` it is the induced
$`G`-set $`G \times_K Z`, with $`G` acting on the left factor.

This file proves its universal property: for a $`G`-set $`Y`, restricting a $`G`-map
$`f \colon \operatorname{BalancedProduct}(K, G, Z) \to Y` along $`z \mapsto [1, z]` is a bijection
onto the $`K`-maps $`Z \to Y`, with inverse $`\iota \mapsto ([g, z] \mapsto g^{-1} \cdot \iota(z))`
({forward}`TauCeti.bijOn_balancedProduct_lift`). So $`z \mapsto [1, z]` is a universal arrow from
$`Z` to restriction of the action from $`G` to $`K`.

The $`G`-maps are stated as functions satisfying $`f([g a^{-1}, z]) = a \cdot f([g, z])`, so that no
$`G`-action on the balanced product has to be chosen as an instance.

## Main definitions

* {forward}`TauCeti.BalancedProduct.inducedLift`: the map $`[g, z] \mapsto g^{-1} \cdot \iota(z)`
  induced by a $`K`-map $`\iota`, $`G`-equivariant
  ({forward (full := TauCeti.BalancedProduct.inducedLift_mul_inv)}`inducedLift_mul_inv`),
  restricting to $`\iota`
  ({forward (full := TauCeti.BalancedProduct.inducedLift_mk_one)}`inducedLift_mk_one`) and the only
  $`G`-map doing so ({forward (full := TauCeti.BalancedProduct.eq_inducedLift)}`eq_inducedLift`).

## Main results

* {forward}`TauCeti.BalancedProduct.apply_mk_eq_inv_smul_apply_mk_one`: a $`G`-map sends $`[g, z]`
  to $`g^{-1} \cdot f([1, z])`.
* {forward}`TauCeti.bijOn_balancedProduct_lift`: *the universal property of induction.*

## References

Induced $`G`-sets are standard; compare G. E. Bredon, *Introduction to Compact Transformation
Groups*, Academic Press, 1972, Section II.2, for the twisted products $`G \times_K A`.
-/

public section

namespace TauCeti

open BalancedProduct

variable {G : Type*} [Group G] (K : Subgroup G) (Z : Type*) [MulAction K Z] (Y : Type*)
  [MulAction G Y]

/-- The map $`[g, z] \mapsto g^{-1} \cdot \iota(z)` out of the balanced product, for a {lean}`K`-map
$`\iota : Z \to Y`: the inverse of restriction in the universal property of induction
({forward}`TauCeti.bijOn_balancedProduct_lift`). -/
def BalancedProduct.inducedLift {ι : Z → Y} (hι : ∀ (h : K) (z : Z), ι (h • z) = (h : G) • ι z) :
    BalancedProduct K G Z → Y :=
  Quotient.lift (fun p : G × Z ↦ p.1⁻¹ • ι p.2) fun _ _ ⟨h, hh⟩ ↦ by
    rw [← hh]
    simp only [Prod.smul_fst, Prod.smul_snd, hι, Subgroup.smul_def, smul_eq_mul, mul_inv_rev,
      mul_smul, inv_smul_smul]

/-- The induced map sends the class of $`(g, z)` to {lean}`g⁻¹ • ι z`. -/
@[simp]
theorem BalancedProduct.inducedLift_mk {ι : Z → Y}
    (hι : ∀ (h : K) (z : Z), ι (h • z) = (h : G) • ι z) (g : G) (z : Z) :
    inducedLift K Z Y hι (mk K g z) = g⁻¹ • ι z :=
  (rfl)

/-- The induced map is {lean}`G`-equivariant: {lean}`a` acts on the balanced product by
$`[g, z] \mapsto [g a^{-1}, z]`. -/
theorem BalancedProduct.inducedLift_mul_inv {ι : Z → Y}
    (hι : ∀ (h : K) (z : Z), ι (h • z) = (h : G) • ι z) (a g : G) (z : Z) :
    inducedLift K Z Y hι (mk K (g * a⁻¹) z) = a • inducedLift K Z Y hι (mk K g z) := by
  simp [mul_smul]

/-- Restricting the induced map along $`z \mapsto [1, z]` gives back {lean}`ι`. Not {attr}`@[simp]`:
{tactic}`simp` proves it from {name}`inducedLift_mk`. -/
theorem BalancedProduct.inducedLift_mk_one {ι : Z → Y}
    (hι : ∀ (h : K) (z : Z), ι (h • z) = (h : G) • ι z) (z : Z) :
    inducedLift K Z Y hι (mk K 1 z) = ι z := by
  simp

variable {K Z Y}

/-- A {lean}`G`-map out of the balanced product is determined by its values on the classes
$`[1, z]`: it sends $`[g, z]` to $`g^{-1} \cdot f([1, z])`. -/
theorem BalancedProduct.apply_mk_eq_inv_smul_apply_mk_one {f : BalancedProduct K G Z → Y}
    (hf : ∀ (a g : G) (z : Z), f (mk K (g * a⁻¹) z) = a • f (mk K g z)) (g : G) (z : Z) :
    f (mk K g z) = g⁻¹ • f (mk K 1 z) := by
  simpa using hf g⁻¹ 1 z

/-- The restriction of a {lean}`G`-map out of the balanced product along $`z \mapsto [1, z]` is a
{lean}`K`-map. -/
theorem BalancedProduct.apply_mk_one_smul {f : BalancedProduct K G Z → Y}
    (hf : ∀ (a g : G) (z : Z), f (mk K (g * a⁻¹) z) = a • f (mk K g z)) (h : K) (z : Z) :
    f (mk K 1 (h • z)) = (h : G) • f (mk K 1 z) := by
  rw [mk_smul_right, apply_mk_eq_inv_smul_apply_mk_one hf]
  simp [Subgroup.smul_def]

/-- *Uniqueness of the induced map*: a {lean}`G`-map out of the balanced product which restricts to
{lean}`ι` along $`z \mapsto [1, z]` is the induced map. -/
theorem BalancedProduct.eq_inducedLift {f : BalancedProduct K G Z → Y}
    (hf : ∀ (a g : G) (z : Z), f (mk K (g * a⁻¹) z) = a • f (mk K g z)) {ι : Z → Y}
    (hι : ∀ (h : K) (z : Z), ι (h • z) = (h : G) • ι z) (hfι : ∀ z, f (mk K 1 z) = ι z) :
    f = inducedLift K Z Y hι := by
  funext x
  induction x using BalancedProduct.ind with
  | h g z => rw [apply_mk_eq_inv_smul_apply_mk_one hf, hfι, inducedLift_mk]

/-- The induced map of the restriction of a {lean}`G`-map is that {lean}`G`-map. -/
theorem BalancedProduct.inducedLift_apply_mk_one {f : BalancedProduct K G Z → Y}
    (hf : ∀ (a g : G) (z : Z), f (mk K (g * a⁻¹) z) = a • f (mk K g z)) :
    inducedLift K Z Y (ι := fun z ↦ f (mk K 1 z)) (apply_mk_one_smul hf) = f :=
  (eq_inducedLift hf _ fun _ ↦ rfl).symm

variable (K Z Y)

/-- *The universal property of induction.* For a subgroup {lean}`K` of {lean}`G`, a {lean}`K`-set
{lean}`Z` and a {lean}`G`-set {lean}`Y`, restricting along $`z \mapsto [1, z]` is a bijection from
the {lean}`G`-maps out of the balanced product {lean}`TauCeti.BalancedProduct K G Z` to {lean}`Y`
onto the {lean}`K`-maps $`Z \to Y`, with inverse {name}`TauCeti.BalancedProduct.inducedLift`,
$`\iota \mapsto ([g, z] \mapsto g^{-1} \cdot \iota(z))`. -/
theorem bijOn_balancedProduct_lift :
    Set.BijOn (fun (f : BalancedProduct K G Z → Y) (z : Z) ↦ f (mk K (1 : G) z))
      {f | ∀ (a g : G) (z : Z), f (mk K (g * a⁻¹) z) = a • f (mk K g z)}
      {ι | ∀ (h : K) (z : Z), ι (h • z) = (h : G) • ι z} := by
  refine ⟨fun f hf ↦ BalancedProduct.apply_mk_one_smul hf, fun f hf f' hf' hff' ↦ ?_,
    fun ι hι ↦ ⟨BalancedProduct.inducedLift K Z Y hι, BalancedProduct.inducedLift_mul_inv K Z Y hι,
      funext (BalancedProduct.inducedLift_mk_one K Z Y hι)⟩⟩
  funext x
  induction x using BalancedProduct.ind with
  | h g z =>
    rw [BalancedProduct.apply_mk_eq_inv_smul_apply_mk_one hf,
      BalancedProduct.apply_mk_eq_inv_smul_apply_mk_one hf']
    exact congrArg _ (congrFun hff' z)

end TauCeti
