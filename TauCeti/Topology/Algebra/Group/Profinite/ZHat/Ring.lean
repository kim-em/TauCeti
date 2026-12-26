/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The ring of profinite integers

The profinite integers $`\hat{\mathbb{Z}}` = {name (full := TauCeti.zHat)}`zHat` are a profinite
group written multiplicatively; this file puts the ring structure on their additive presentation
{forward_lean (ns := TauCeti.zHat)}`Additive zHat`. Multiplication by $`a` is the unique continuous
endomorphism of $`\hat{\mathbb{Z}}` sending the generator
{name (full := TauCeti.zHat.gen)}`zHat.gen` to $`a`, exactly as multiplication by an integer is on
$`\mathbb{Z}`: so $`a \cdot b` is {name (full := TauCeti.zHat.lift)}`zHat.lift` applied to $`a` and
$`b`, read additively. The unit is the generator, and the casts of natural numbers and integers are
its powers.

The ring is commutative, and the multiplication is jointly continuous, so
{forward_lean (ns := TauCeti.zHat)}`Additive zHat` is a compact, totally disconnected topological
commutative ring in which the integers are dense
({forward (full := TauCeti.zHat.denseRange_intCast)}`zHat.denseRange_intCast`). The defining
equations for the product and the unit are recorded as {tactic}`simp` lemmas on both sides of the
equivalence between {forward_lean (ns := TauCeti.zHat)}`zHat` and
{forward_lean (ns := TauCeti.zHat)}`Additive zHat`, and the casts are read in
{forward_lean (ns := TauCeti.zHat)}`zHat` by the {tactic}`simp` lemmas
{forward (full := TauCeti.zHat.toMul_natCast)}`zHat.toMul_natCast` and
{forward (full := TauCeti.zHat.toMul_intCast)}`zHat.toMul_intCast`; in the other direction
{tactic}`simp` reads a power of the generator as a cast through Mathlib's
{name (scope := "Mathlib.Algebra.Group.TypeTags.Basic")}`Additive.ofMul_pow` and
{name (scope := "Mathlib.Algebra.Group.TypeTags.Basic")}`Additive.ofMul_zpow` together with
{forward (full := TauCeti.zHat.ofMul_gen)}`zHat.ofMul_gen`. Thus a statement about the ring can be
rewritten into the language of {name (full := TauCeti.zHat.lift)}`zHat.lift` and back.

This is the ring by which a profinite group is powered: the profinite power of an element $`x` of a
profinite group by $`a : \hat{\mathbb{Z}}` is $`\operatorname{lift}(x)(a)`, the value at $`a` of
{name (full := TauCeti.zHat.lift)}`zHat.lift` applied to $`x`, and by naturality of the lift
({name (full := TauCeti.zHat.map_lift)}`zHat.map_lift`) powering first by $`a` and then by $`b` is
powering by the product $`a \cdot b` defined here. That power,
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic")}`TauCeti.zpowHat`, is
developed in {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.ZHat.Pow.Basic`.

## Main definitions

* The {forward_lean (ns := TauCeti.zHat)}`CommRing (Additive zHat)` and
  {forward_lean (ns := TauCeti.zHat)}`IsTopologicalRing (Additive zHat)` instances.

## Main results

* {forward}`TauCeti.zHat.toMul_mul`, {forward}`TauCeti.zHat.ofMul_lift`: the product is the lift.
* {forward}`TauCeti.zHat.toMul_one`, {forward}`TauCeti.zHat.toMul_natCast`,
  {forward}`TauCeti.zHat.toMul_intCast`, {forward}`TauCeti.zHat.ofMul_ofInt`: the unit and the casts
  of integers are the powers of the generator.
* {forward}`TauCeti.zHat.denseRange_intCast`: the integers are dense in the ring.

## Implementation notes

The multiplicative notation of {forward_lean (ns := TauCeti.zHat)}`zHat` is the _addition_ of the
ring: the group product of two elements of {forward_lean (ns := TauCeti.zHat)}`zHat` is their sum in
{forward_lean (ns := TauCeti.zHat)}`Additive zHat`, and the ring product exists only on
{forward_lean (ns := TauCeti.zHat)}`Additive zHat`. There is no second carrier of the profinite
integers.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Sections 2.3 and 4.1.
-/

public section

namespace TauCeti

namespace zHat

universe u

open Additive

/-- *The ring of profinite integers.* On {lean}`Additive zHat` the product of $`a` and $`b` is
{name (full := TauCeti.zHat.lift)}`zHat.lift` applied to $`a` and $`b`, the value at $`b` of the
continuous endomorphism of $`\hat{\mathbb{Z}}` sending the generator to $`a`; the unit is the
generator, and the casts of $`\mathbb{N}` and $`\mathbb{Z}` are its powers. -/
noncomputable instance instCommRing : CommRing (Additive zHat.{u}) :=
  -- Every axiom is an instance of the universal property of `ℤ̂` or of the density of `ℤ` in it:
  -- the lift of the generator is the identity (`one_mul`), each lift is a homomorphism
  -- (`left_distrib`), the pointwise product of lifts is the lift of the product and the lift on
  -- `ℤ̂` is symmetric because both sides are continuous and agree on the integers
  -- (`right_distrib`, `mul_comm`), and the lift is natural in its target (`mul_assoc`).
  { Additive.addGroup with
    add_comm a b := congrArg ofMul (mul_comm' a.toMul b.toMul)
    mul a b := ofMul (lift a.toMul b.toMul)
    one := ofMul gen
    natCast n := ofMul (gen ^ n)
    intCast n := ofMul (gen ^ n)
    natCast_zero := congrArg ofMul (pow_zero gen)
    natCast_succ n := congrArg ofMul (pow_succ gen n)
    intCast_ofNat n := congrArg ofMul (zpow_natCast gen n)
    intCast_negSucc n := congrArg ofMul (zpow_negSucc gen n)
    mul_assoc a b c := congrArg ofMul (map_lift (lift a.toMul) b.toMul c.toMul).symm
    one_mul a := congrArg ofMul (lift_gen_apply a.toMul)
    mul_one a := congrArg ofMul (lift_gen a.toMul)
    left_distrib a b c := congrArg ofMul (map_mul (lift a.toMul) b.toMul c.toMul)
    right_distrib a b c := congrArg ofMul (lift_mul_apply a.toMul b.toMul (mul_comm' _ _) c.toMul)
    zero_mul a := congrArg ofMul (lift_one_apply a.toMul)
    mul_zero a := congrArg ofMul (map_one (lift a.toMul))
    mul_comm a b := congrArg ofMul (lift_comm a.toMul b.toMul) }

/-- The product of the ring, read in {name}`zHat`: {lean}`(a * b).toMul` is the lift of
{lean}`a.toMul` at {lean}`b.toMul`. -/
@[simp]
theorem toMul_mul (a b : Additive zHat.{u}) :
    (a * b).toMul = (lift a.toMul : zHat.{u} →ₜ* zHat.{u}) b.toMul := by
  rfl

/-- The lift of {lean}`a` at {lean}`b`, read in the ring: {lean}`ofMul (lift a b)` is the product
{lean}`ofMul a * ofMul b`. -/
@[simp]
theorem ofMul_lift (a b : zHat.{u}) :
    ofMul ((lift a : zHat.{u} →ₜ* zHat.{u}) b) = ofMul a * ofMul b := by
  rfl

/-- The unit of the ring, read in {name}`zHat`, is the generator. -/
@[simp]
theorem toMul_one : (1 : Additive zHat.{u}).toMul = gen := by
  rfl

/-- The generator, read in the ring, is the unit. -/
@[simp]
theorem ofMul_gen : ofMul (gen : zHat.{u}) = 1 := by
  rfl

/-- The cast of a natural number {lean}`n`, read in {name}`zHat`, is the {lean}`n`-th power of the
generator. -/
@[simp]
theorem toMul_natCast (n : ℕ) : (n : Additive zHat.{u}).toMul = gen ^ n := by
  rfl

/-- The cast of an integer {lean}`n`, read in {name}`zHat`, is the {lean}`n`-th power of the
generator. -/
@[simp]
theorem toMul_intCast (n : ℤ) : (n : Additive zHat.{u}).toMul = gen ^ n := by
  rfl

/-- The canonical homomorphism from $`\mathbb{Z}` to the profinite integers is the integer cast of
the ring. -/
@[simp]
theorem ofMul_ofInt (z : Multiplicative ℤ) :
    ofMul ((ofInt : Multiplicative ℤ →* zHat.{u}) z) = (z.toAdd : Additive zHat.{u}) := by
  rw [← ofAdd_toAdd z, ofInt_ofAdd, ← toMul_intCast, ofMul_toMul, toAdd_ofAdd]

/-- The integers are dense in the ring of profinite integers. -/
theorem denseRange_intCast : DenseRange (Int.cast : ℤ → Additive zHat.{u}) := by
  have h : (Int.cast : ℤ → Additive zHat.{u}) =
      (ofMul ∘ (ofInt : Multiplicative ℤ →* zHat.{u})) ∘ Multiplicative.ofAdd :=
    funext fun k ↦ by simp
  rw [h]
  exact (ofMul.surjective.denseRange.comp denseRange_ofInt continuous_ofMul).comp
    Multiplicative.ofAdd.surjective.denseRange continuous_of_discreteTopology

/-- The ring of profinite integers is a topological ring: its additive group is the topological
group {name}`zHat`, and the product is jointly continuous. -/
instance : IsTopologicalRing (Additive zHat.{u}) where
  continuous_mul :=
    continuous_ofMul.comp (continuous_lift.comp (continuous_toMul.prodMap continuous_toMul))

end zHat

end TauCeti
