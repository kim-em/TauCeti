/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.RingHom.Flat

import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Algebraize
import TauCeti.RingTheory.LocalRing.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Free ring homomorphisms

A ring homomorphism $`f` from $`R` to $`S` is _free_ when $`S` is a free $`R`-module through $`f`,
in the same way that {name}`RingHom.Flat` and {name}`RingHom.Finite` transport {name}`Module.Flat`
and {name}`Module.Finite` to ring homomorphisms. Phrasing freeness for a ring homomorphism rather
than an algebra keeps the module structure given by {name}`RingHom.toAlgebra` of $`f` apart from
the multiplication of $`R` on itself when $`f` is an endomorphism of $`R`, such as the Frobenius of
a ring of characteristic $`p`. Saying that $`R` is free over the image of an injective endomorphism
$`\sigma` is then {name}`RingHom.Free` of $`\sigma`.

## Main definitions

* {name}`RingHom.Free` $`f`: $`S` is a free $`R`-module through $`f` from $`R` to $`S`.

## Main results

* {forward}`RingHom.free_algebraMap_iff`: for an $`R`-algebra $`S`, {name}`RingHom.Free` for
  {name}`algebraMap` from $`R` to $`S` is {name}`Module.Free` for $`S` over $`R`.
* {forward}`RingHom.Free.comp`: free ring homomorphisms compose.
* {forward}`RingHom.Free.pow`: every iterate of a free endomorphism is free.
* {forward}`RingHom.Free.of_bijective`: a ring isomorphism is free.
* {forward}`RingHom.Free.of_bijective_sum_mul`: $`f` from $`R` to $`S` is free if some finite family
  $`v` in $`S` writes every element uniquely as $`\sum_i v(i) \cdot f(a(i))`.
* {forward}`RingHom.Free.flat`: a free ring homomorphism is flat.
* {forward}`RingHom.Free.of_flat_of_finite`: over a local ring, a finite flat ring homomorphism is
  free.
* {forward}`RingHom.Free.exists_addMonoidHom_eq_one`: if $`f` from $`R` to $`S` is free with $`R`
  local, every $`y \notin f(\mathfrak{m}) S` is sent to $`1` by an additive map $`S \to R` that is
  linear along $`f`.
-/

public section

namespace RingHom

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- A ring homomorphism {lean}`f : R →+* S` is free if {lean}`S` is a free {lean}`R`-module through
{lean}`f`. -/
def Free (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  Module.Free R S

/-- Unfolding {name}`RingHom.Free`: {lean}`f` is free when {lean}`S` is a free {lean}`R`-module
through {lean}`f`. -/
theorem free_iff (f : R →+* S) : f.Free ↔ letI := f.toAlgebra; Module.Free R S :=
  Iff.rfl

/-- For an {lean}`R`-algebra {lean}`S`, the structure map is free exactly when {lean}`S` is a free
{lean}`R`-module. -/
@[simp]
theorem free_algebraMap_iff [Algebra R S] : (algebraMap R S).Free ↔ Module.Free R S := by
  rw [RingHom.Free, toAlgebra_algebraMap]

namespace Free

variable (R) in
/-- The identity of a semiring is free. -/
theorem id : (RingHom.id R).Free :=
  Module.Free.self R

/-- Free ring homomorphisms compose: if {lean}`S` is free over {lean}`R` through {lean}`f` and
{lean}`T` is free over {lean}`S` through {lean}`g`, then {lean}`T` is free over {lean}`R` through
{lean}`g.comp f`. -/
theorem comp {f : R →+* S} {g : S →+* T} (hf : f.Free) (hg : g.Free) : (g.comp f).Free := by
  algebraize [f, g, g.comp f]
  have : Module.Free R S := hf
  have : Module.Free S T := hg
  exact Module.Free.trans (S := S)

/-- Every iterate $`f^n` of a free endomorphism {lean}`f` is free. -/
theorem pow {f : R →+* R} (hf : f.Free) (n : ℕ) : (f ^ n).Free := by
  induction n with
  | zero => exact id R
  | succ n ih => rw [pow_succ, RingHom.mul_def]; exact hf.comp ih

/-- A bijective ring homomorphism is free: through it, {lean}`S` is free of rank one on $`1`. -/
theorem of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.Free := by
  algebraize [f]
  exact .of_equiv (LinearEquiv.ofBijective (Algebra.linearMap R S) hf)

/-- A ring homomorphism {lean}`f : R →+* S` is free if, for some finite family {lean}`v` in
{lean}`S`, every element of {lean}`S` is uniquely of the form $`\sum_i v(i) \cdot f(a(i))`: then
{lean}`v` is a basis of {lean}`S` over {lean}`R` through {lean}`f`. Since {lean}`R` and {lean}`S`
are different types here, this also applies to an endomorphism {lean}`f : R →+* R` without confusing
the module structure through {lean}`f` with multiplication. -/
theorem of_bijective_sum_mul {ι : Type*} [Fintype ι] {f : R →+* S} (v : ι → S)
    (hv : Function.Bijective fun a : ι → R ↦ ∑ i, v i * f (a i)) : f.Free := by
  algebraize [f]
  let e : (ι → R) →ₗ[R] S :=
    { toFun a := ∑ i, v i * f (a i)
      map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' c a := by
        simp [Finset.mul_sum, RingHom.smul_toAlgebra, mul_left_comm] }
  exact .of_equiv (LinearEquiv.ofBijective e hv)

end Free

open IsLocalRing in
/-- Let {lean}`f : R →+* S` be free with {lean}`R` local. An element $`y \notin f(\mathfrak{m}) S`
is sent to $`1` by an additive map $`\mu : S \to R` that is linear along {lean}`f`, that is
$`\mu(f(a) \cdot x) = a \cdot \mu(x)`: in a basis of {lean}`S` over {lean}`R`, some coordinate of
{lean}`y` is a unit. For an endomorphism {lean}`f : R →+* R` this is a functional on {lean}`R` over
the image of {lean}`f`. -/
theorem Free.exists_addMonoidHom_eq_one [IsLocalRing R] {f : R →+* S} (hf : f.Free) {y : S}
    (hy : y ∉ (maximalIdeal R).map f) :
    ∃ μ : S →+ R, (∀ a x, μ (f a * x) = a * μ x) ∧ μ y = 1 := by
  let := f.toAlgebra
  have : Module.Free R S := hf
  obtain ⟨μ, hμ⟩ := Module.isUnimodular_iff.1 <|
    (Module.isUnimodular_iff_notMem_maximalIdeal_smul_top (R := R) (m := y)).2
      (by rwa [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, RingHom.algebraMap_toAlgebra])
  exact ⟨μ.toAddMonoidHom, fun a x ↦ by simpa [RingHom.smul_toAlgebra] using μ.map_smul a x, hμ⟩

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A free ring homomorphism is flat. -/
theorem Free.flat {f : R →+* S} (hf : f.Free) : f.Flat := by
  algebraize [f]
  have : Module.Free R S := hf
  exact Module.Flat.of_free

/-- Over a local ring, a finite flat ring homomorphism is free. -/
theorem Free.of_flat_of_finite [IsLocalRing R] {f : R →+* S} (hf : f.Flat) (hf' : f.Finite) :
    f.Free := by
  algebraize [f]
  have : Module.Flat R S := hf
  have : Module.Finite R S := hf'
  exact Module.free_of_flat_of_isLocalRing

end CommRing

end RingHom
