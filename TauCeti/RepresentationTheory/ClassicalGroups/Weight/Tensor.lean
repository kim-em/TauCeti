/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weights add on a tensor product

A diagonal matrix acts on a pure tensor of weight vectors by the product of the two scalars, so a
tensor product of weight vectors is again a weight vector and its weight is the *sum* of the two
weights ({forward}`TauCeti.tmul_mem_weightSpace_tprod`). This file promotes that one-line
computation to a decomposition: once each factor is spanned by its weight spaces, so is the tensor
product, and — once distinct weights give distinct characters of the torus — its weight-$`l` space
is exactly the sum of the products of the weight spaces of the factors over the pairs of weights
adding up to $`l`.

The two directions are of quite different natures. The inclusion of the sum of products into the
weight space is the computation above and needs only a commutative ring, and so does the fact that
the weight spaces of the tensor product span it — that one is the distributivity of
{name}`Submodule.map₂` over suprema, applied to {name}`TensorProduct.map₂_mk_top_top_eq_top`. The
reverse inclusion is not a computation at all: it says that a weight vector of the tensor product
has no component outside the pieces just constructed, and that is read off the *independence* of the
weight spaces ({name}`TauCeti.iSupIndep_weightSpace`) through
{name}`iSupIndep.le_iff_eq_of_iSup_eq_top`. So it inherits the standing hypothesis of the weight
theory, that distinct weights give distinct characters of the torus, and with it the coefficients:
over $`\mathbb{F}_2` the torus is trivial and nothing is independent.

The determinant powers are the worked case, and they need neither ingredient above. Because
$`\det^m` is the one-dimensional representation on which the torus acts by the character of the
constant weight {forward_lean}`fun _ ↦ m`, the identification the $`k`-linear equivalence
$`W \otimes_{k} k \simeq_{k} W` carries the action of $`\rho \otimes \det^m` to the action of
$`\rho` rescaled by that one character, which cancels off the eigen-relation. So tensoring with
$`\det^m` *translates* the weights of an _arbitrary_ representation by the constant sequence $`m`
({forward}`TauCeti.weightSpace_tprod_detPowerRep`), over a commutative ring, with no separation of
weights and no assumption that $`\rho` is weight-decomposed. The same holds on the left, through the
$`k`-linear equivalence $`k \otimes_{k} W \simeq_{k} W`
({forward}`TauCeti.weightSpace_detPowerRep_tprod`), and that is the orientation in which the
rational representations of $`\operatorname{GL} n` are written — and so it does for the twist
$`\operatorname{charTwist}(\det^m, \rho)`, which is that tensor product with the line already
absorbed, where the translation becomes an equality of submodules of the one carrier
({forward}`TauCeti.weightSpace_charTwist_detPow`). What is proved here is exactly that translation
of weight spaces; it is the step that the classification of the irreducible rational representations
of $`\operatorname{GL} n` as $`\det`-twists of the polynomial ones runs on, but that classification
needs the highest-weight theory and is not proved here.

## Main results

* {forward}`TauCeti.tmul_mem_weightSpace_tprod`: a pure tensor of weight vectors has the sum of the
  two weights.
* {forward}`TauCeti.iSup_weightSpace_tprod_eq_top`: *the weight spaces of a tensor product span it*,
  as soon as the weight spaces of each factor span.
* {forward}`TauCeti.weightSpace_tprod`: *weights add.* The weight-$`l` space of a tensor product is
  the sum, over the weights $`a` of the first factor, of the products of the weight space of $`a`
  with the weight space of $`l - a` in the second, once the weight spaces of each factor span and
  distinct weights give distinct characters.
* {forward}`TauCeti.isInternal_weightSpace_tprod`: *a tensor product of weight-decomposed
  representations is weight-decomposed*, once distinct weights give distinct characters.
* {forward}`TauCeti.weightSpace_tprod_detPowerRep` and
  {forward}`TauCeti.weightSpace_detPowerRep_tprod`: *tensoring with $`\det^m` translates weights by
  the constant sequence $`m`*, for an arbitrary representation, on either side, the translation
  being read through the $`k`-linear equivalence $`W \otimes_{k} k \simeq_{k} W` and
  $`k \otimes_{k} W \simeq_{k} W`.
* {forward}`TauCeti.weightSpace_charTwist_detPow`: the same translation for the twist
  $`\operatorname{charTwist}(\det^m, \rho)`, where it is an equality of submodules of the one
  carrier, no identification intervening.

## Implementation notes

The sum defining the weight-$`l` space is indexed by a single weight $`a`, the weight of the first
factor, with $`l - a` the weight of the second; indexing instead by the pairs $`(a, b)` with
$`a + b = l` would carry a subtype through every rewrite for no gain.

The products of weight spaces are written with {name}`Submodule.map₂` of {name}`TensorProduct.mk`
for $`k`, $`W`, $`W'` rather than with a tensor product of submodules: {name}`Submodule.map₂` is the
image of the pure tensors, which is what the statements need, and it comes with the distributivity
over suprema that the spanning proof runs on.

The two tensor orientations of the determinant twist are instead stated as a {name}`Submodule.comap`
along the $`k`-linear equivalence $`W \otimes_{k} k \simeq_{k} W` and the $`k`-linear equivalence
$`k \otimes_{k} W \simeq_{k} W`, in that one form only: {name}`Submodule.mem_comap` then reads
membership in the twisted weight space off membership in the untwisted one, and the image form is
{name}`Submodule.map_comap_eq_of_surjective` away. The twist
$`\operatorname{charTwist}(\det^m, \rho)` carries no identification at all, its carrier being that
of $`\rho`, so there the translation is a bare equality of submodules of the one carrier. All three
run on the same private lemma, which asks only that some equivalence carry the action of the twisted
representation to the action of $`\rho` rescaled by $`\det^m` — {name}`TensorProduct.rid`,
{name}`TensorProduct.lid` and {name}`LinearEquiv.refl` respectively; the three cases differ merely
in that computation.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
-/

public section

open Matrix TensorProduct

universe u v w

namespace TauCeti

section CommRing

variable {k : Type u} [CommRing k] {n : ℕ}
variable {W : Type v} [AddCommGroup W] [Module k W]
variable {W' : Type w} [AddCommGroup W'] [Module k W']
variable {ρ : Representation k (GL (Fin n) k) W} {σ : Representation k (GL (Fin n) k) W'}

/-! ## Pure tensors of weight vectors -/

/-- *A pure tensor of weight vectors is a weight vector of the sum of the two weights*: a
diagonal matrix scales the two factors by the two characters, hence the tensor by their product,
and characters multiply when weights are added. -/
theorem tmul_mem_weightSpace_tprod {a b : Fin n → ℤ} {w : W} {w' : W'}
    (hw : w ∈ weightSpace ρ a) (hw' : w' ∈ weightSpace σ b) :
    w ⊗ₜ[k] w' ∈ weightSpace (ρ.tprod σ) (a + b) := by
  rw [mem_weightSpace_iff]
  intro t
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, apply_of_mem_weightSpace hw t,
    apply_of_mem_weightSpace hw' t, TensorProduct.smul_tmul_smul, weightChar_add,
    MonoidHom.mul_apply, Units.val_mul]

/-- The product of the weight-{lean}`a` space of one representation with the weight-{lean}`b` space
of another lies in the weight-$`(a + b)` space of their tensor product. -/
theorem map₂_weightSpace_le_weightSpace_tprod (ρ : Representation k (GL (Fin n) k) W)
    (σ : Representation k (GL (Fin n) k) W') (a b : Fin n → ℤ) :
    Submodule.map₂ (TensorProduct.mk k W W') (weightSpace ρ a) (weightSpace σ b)
      ≤ weightSpace (ρ.tprod σ) (a + b) :=
  Submodule.map₂_le.mpr fun _ hw _ hw' ↦ tmul_mem_weightSpace_tprod hw hw'

/-- The sum, over the weights $`a` of the first factor, of the products of the weight-$`a` space
with the weight-$`(l - a)` space of the second factor lies in the weight-{lean}`l` space of the
tensor product. This is the easy half of {forward}`TauCeti.weightSpace_tprod`. -/
theorem iSup_map₂_weightSpace_le_weightSpace_tprod (ρ : Representation k (GL (Fin n) k) W)
    (σ : Representation k (GL (Fin n) k) W') (l : Fin n → ℤ) :
    ⨆ a : Fin n → ℤ,
        Submodule.map₂ (TensorProduct.mk k W W') (weightSpace ρ a) (weightSpace σ (l - a))
      ≤ weightSpace (ρ.tprod σ) l := by
  refine iSup_le fun a ↦ ?_
  exact le_of_le_of_eq (map₂_weightSpace_le_weightSpace_tprod ρ σ a (l - a))
    (by rw [add_sub_cancel])

/-! ## Spanning -/

/-- The products of weight spaces of the two factors already exhaust the tensor product, once the
weight spaces of each factor span it. This is the shared engine of
{forward}`TauCeti.iSup_weightSpace_tprod_eq_top` and {forward}`TauCeti.weightSpace_tprod`, and is
not part of the API. -/
private theorem iSup_iSup_map₂_weightSpace_eq_top (hρ : ⨆ a : Fin n → ℤ, weightSpace ρ a = ⊤)
    (hσ : ⨆ b : Fin n → ℤ, weightSpace σ b = ⊤) :
    ⨆ l : Fin n → ℤ, ⨆ a : Fin n → ℤ,
        Submodule.map₂ (TensorProduct.mk k W W') (weightSpace ρ a) (weightSpace σ (l - a)) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← TensorProduct.map₂_mk_top_top_eq_top k W W', ← hρ, ← hσ, Submodule.map₂_iSup_left]
  refine iSup_le fun a ↦ ?_
  rw [Submodule.map₂_iSup_right]
  refine iSup_le fun b ↦ le_trans ?_ (le_iSup _ (a + b))
  refine le_trans (le_of_eq ?_) (le_iSup _ a)
  rw [add_sub_cancel_left]

/-- *The weight spaces of a tensor product span it*, as soon as the weight spaces of each factor
span. No separation of weights is needed: this is the computation
{name}`TauCeti.tmul_mem_weightSpace_tprod` on pure tensors, spread over the whole tensor product. -/
theorem iSup_weightSpace_tprod_eq_top (hρ : ⨆ a : Fin n → ℤ, weightSpace ρ a = ⊤)
    (hσ : ⨆ b : Fin n → ℤ, weightSpace σ b = ⊤) :
    ⨆ l : Fin n → ℤ, weightSpace (ρ.tprod σ) l = ⊤ :=
  top_le_iff.mp <| (iSup_iSup_map₂_weightSpace_eq_top hρ hσ).ge.trans <|
    iSup_mono fun l ↦ iSup_map₂_weightSpace_le_weightSpace_tprod ρ σ l

/-! ## The determinant twist -/

/-- The normalization the determinant twist is read through: the character of a weight {lean}`l` is
the character of the constant weight {lean}`m` times the character of $`l - m`. -/
private theorem weightChar_eq_prod_zpow_mul (m : ℤ) (l : Fin n → ℤ) (t : Fin n → kˣ) :
    weightChar k l t = (∏ i, t i) ^ m * weightChar k (l - fun _ ↦ m) t := by
  rw [← weightChar_const k m t, ← MonoidHom.mul_apply, ← weightChar_add, add_sub_cancel]

/-- *An equivalence that rescales the action by $`\det^m` translates weights by the constant
sequence {lean}`m`.* A torus element acts on $`\det^m` by the character of the constant weight
{lean}`m`, so each of the two determinant twists below multiplies every character by that one; the
factor is a unit and cancels off the eigen-relation, which is why no separation of weights and no
decomposition of {lean}`ρ` is involved. -/
private theorem mem_weightSpace_iff_of_detPow_smul {V : Type*} [AddCommGroup V] [Module k V]
    {τ : Representation k (GL (Fin n) k) V} {ρ : Representation k (GL (Fin n) k) W}
    (e : V ≃ₗ[k] W) {m : ℤ}
    (he : ∀ (g : GL (Fin n) k) (x : V),
      e (τ g x) = (↑(GeneralLinearGroup.det g ^ m) : k) • ρ g (e x))
    (l : Fin n → ℤ) (x : V) :
    x ∈ weightSpace τ l ↔ e x ∈ weightSpace ρ (l - fun _ ↦ m) := by
  rw [mem_weightSpace_iff, mem_weightSpace_iff]
  refine forall_congr' fun t ↦ ?_
  rw [← e.injective.eq_iff]
  simp only [he, map_smul, det_diagGL, weightChar_eq_prod_zpow_mul m l t, Units.val_mul, mul_smul]
  exact (Units.isUnit _).smul_left_cancel

/-- The identification {lean}`W ⊗[k] k ≃ₗ[k] W` carries the action of $`\rho \otimes \det^m` to the
action of {lean}`ρ` rescaled by $`\det^m`. This is
{name}`Representation.rid_tprod_ofLinearCharacter_apply` at the linear character $`\det^m`, read
through {name}`TauCeti.detPowerRep_def`. -/
private theorem rid_tprod_detPowerRep_apply (ρ : Representation k (GL (Fin n) k) W) (m : ℤ)
    (g : GL (Fin n) k) (x : W ⊗[k] k) :
    TensorProduct.rid k W ((ρ.tprod (detPowerRep k n m)) g x)
      = (↑(GeneralLinearGroup.det g ^ m) : k) • ρ g (TensorProduct.rid k W x) := by
  rw [detPowerRep_def]
  exact Representation.rid_tprod_ofLinearCharacter_apply _ ρ g x

/-- The identification {lean}`k ⊗[k] W ≃ₗ[k] W` carries the action of $`\det^m \otimes \rho` to the
action of {lean}`ρ` rescaled by $`\det^m`. This is
{name}`Representation.lid_ofLinearCharacter_tprod_apply` at the linear character $`\det^m`, read
through {name}`TauCeti.detPowerRep_def`. -/
private theorem lid_detPowerRep_tprod_apply (ρ : Representation k (GL (Fin n) k) W) (m : ℤ)
    (g : GL (Fin n) k) (x : k ⊗[k] W) :
    TensorProduct.lid k W (((detPowerRep k n m).tprod ρ) g x)
      = (↑(GeneralLinearGroup.det g ^ m) : k) • ρ g (TensorProduct.lid k W x) := by
  rw [detPowerRep_def]
  exact Representation.lid_ofLinearCharacter_tprod_apply _ ρ g x

/-- *Tensoring with $`\det^m` on the right translates weights by the constant sequence {lean}`m`*:
read through {lean}`W ⊗[k] k ≃ₗ[k] W`, the weight-{lean}`l` space of $`\rho \otimes \det^m` is the
weight-$`(l - m)` space of {lean}`ρ`. This holds for every representation {lean}`ρ` over every
commutative ring, since $`\det^m` is the one-dimensional representation on which the torus acts by
the character of the constant weight {lean}`m`. Nothing beyond this translation of weight spaces is
claimed: it is the computation underlying the classification of the irreducible rational
representations of $`\operatorname{GL} n` as {name}`det`-twists of the polynomial ones, which is not
proved here. -/
@[simp]
theorem weightSpace_tprod_detPowerRep (ρ : Representation k (GL (Fin n) k) W) (m : ℤ)
    (l : Fin n → ℤ) :
    weightSpace (ρ.tprod (detPowerRep k n m)) l
      = Submodule.comap (TensorProduct.rid k W).toLinearMap (weightSpace ρ (l - fun _ ↦ m)) :=
  Submodule.ext fun x ↦ by
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    exact mem_weightSpace_iff_of_detPow_smul _ (rid_tprod_detPowerRep_apply ρ m) l x

/-- *Tensoring with $`\det^m` on the left translates weights by the constant sequence {lean}`m`*:
read through {lean}`k ⊗[k] W ≃ₗ[k] W`, the weight-{lean}`l` space of $`\det^m \otimes \rho` is the
weight-$`(l - m)` space of {lean}`ρ`. This is the orientation in which the rational representations
of $`\operatorname{GL} n` are written as {name}`det`-twists of the polynomial ones; like its
right-handed companion {name}`TauCeti.weightSpace_tprod_detPowerRep` it holds for every {lean}`ρ`
over every commutative ring. -/
@[simp]
theorem weightSpace_detPowerRep_tprod (ρ : Representation k (GL (Fin n) k) W) (m : ℤ)
    (l : Fin n → ℤ) :
    weightSpace ((detPowerRep k n m).tprod ρ) l
      = Submodule.comap (TensorProduct.lid k W).toLinearMap (weightSpace ρ (l - fun _ ↦ m)) :=
  Submodule.ext fun x ↦ by
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    exact mem_weightSpace_iff_of_detPow_smul _ (lid_detPowerRep_tprod_apply ρ m) l x

/-- *Twisting by the linear character $`\det^m` translates weights by the constant sequence
{lean}`m`*: the twist $`\operatorname{charTwist}(\det^m, \rho)` has the same carrier as {lean}`ρ`,
so no identification intervenes and the weight-{lean}`l` space of the twist is the weight-$`(l - m)`
space of {lean}`ρ` on the nose. This is the orientation in which a rational representation of
$`\operatorname{GL} n` is realized on a polynomial one,
{name}`TauCeti.weightSpace_detPowerRep_tprod` being the same translation read through
{lean}`k ⊗[k] W ≃ₗ[k] W`. -/
@[simp]
theorem weightSpace_charTwist_detPow (ρ : Representation k (GL (Fin n) k) W) (m : ℤ)
    (l : Fin n → ℤ) :
    weightSpace (Representation.charTwist
        ((GeneralLinearGroup.det : GL (Fin n) k →* kˣ) ^ m) ρ) l
      = weightSpace ρ (l - fun _ ↦ m) :=
  Submodule.ext fun x ↦
    mem_weightSpace_iff_of_detPow_smul (LinearEquiv.refl k W)
      (fun g y ↦ Representation.charTwist_apply_apply _ ρ g y) l x

end CommRing

/-! ## Weights add

Here the coefficients must separate weights, in the sense that {name}`TauCeti.weightChar`, as
$`l \mapsto \operatorname{weightChar}(k, l)` is injective; {name}`TauCeti.weightChar_injective`
supplies that over an infinite field. -/

section Field

variable {k : Type u} [Field k] {n : ℕ}
variable {W : Type v} [AddCommGroup W] [Module k W]
variable {W' : Type w} [AddCommGroup W'] [Module k W']
variable {ρ : Representation k (GL (Fin n) k) W} {σ : Representation k (GL (Fin n) k) W'}

/-- *Weights add.* The weight-{lean}`l` space of a tensor product is the sum, over the weights $`a`
of the first factor, of the products of the weight-$`a` space with the weight-$`(l - a)` space of
the second factor.

Only the inclusion $`\ge` is a computation; the inclusion $`\le` says that a weight vector of the
tensor product has no component outside those products, and comes from the independence of the
weight spaces, whence the separation hypothesis. -/
theorem weightSpace_tprod (hchar : Function.Injective (weightChar k (κ := Fin n)))
    (hρ : ⨆ a : Fin n → ℤ, weightSpace ρ a = ⊤) (hσ : ⨆ b : Fin n → ℤ, weightSpace σ b = ⊤)
    (l : Fin n → ℤ) :
    weightSpace (ρ.tprod σ) l
      = ⨆ a : Fin n → ℤ,
          Submodule.map₂ (TensorProduct.mk k W W') (weightSpace ρ a) (weightSpace σ (l - a)) :=
  (congrFun
    (((iSupIndep_weightSpace hchar (ρ.tprod σ)).le_iff_eq_of_iSup_eq_top
        (iSup_iSup_map₂_weightSpace_eq_top hρ hσ)).mp
      (iSup_map₂_weightSpace_le_weightSpace_tprod ρ σ)) l).symm

/-- *A tensor product of weight-decomposed representations is weight-decomposed.* Only the
spanning half of the hypothesis on each factor is needed: once weights are separated, the
independence of the weight spaces of the tensor product is automatic
({name}`TauCeti.isInternal_weightSpace_of_iSup_eq_top`). -/
theorem isInternal_weightSpace_tprod (hchar : Function.Injective (weightChar k (κ := Fin n)))
    (hρ : ⨆ a : Fin n → ℤ, weightSpace ρ a = ⊤) (hσ : ⨆ b : Fin n → ℤ, weightSpace σ b = ⊤) :
    DirectSum.IsInternal fun l : Fin n → ℤ ↦ weightSpace (ρ.tprod σ) l :=
  isInternal_weightSpace_of_iSup_eq_top hchar (iSup_weightSpace_tprod_eq_top hρ hσ)

end Field

end TauCeti
