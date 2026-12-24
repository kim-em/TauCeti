/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Unipotent.Semisimple

set_option doc.verso true

/-!
# Example: $`\operatorname{soc}(V) \oplus V/\operatorname{soc}(V)` need not be semisimple

A semisimplification cannot be defined in one step through the socle. Let $`p` be an odd prime and
$`V = \mathbb{F}_p^3`, on which a generator of the cyclic group $`\mathbb{Z}/p` acts by the
three-dimensional unipotent Jordan block $`1 + N`, $`N^3 = 0` (the block has order $`p` since
$`p \ge 3`, so any action of $`\mathbb{Z}_p` through it factors through $`\mathbb{Z}/p`). Its socle,
the sum of its irreducible subrepresentations, is the invariants $`V^G`: every irreducible
subrepresentation of a representation of a $`p`-group in characteristic $`p` lies in $`V^G`
({name}`Subrepresentation.toSubmodule_le_invariants_of_isPGroup`), and every nonzero invariant
vector lies in one ({name}`Representation.exists_isIrreducible_mem_of_mem_invariants`). The sum
$`V^G \oplus V/V^G` is not semisimple: a semisimple representation of a $`p`-group in characteristic
$`p` is trivial ({name}`Representation.IsSemisimpleRepresentation.eq_trivial_of_isPGroup`), while
the generator $`g` moves the class of $`e_3` in $`V/V^G`, since
$`(g - 1)^2 e_3 = N^2 e_3 = e_1 \ne 0`.
-/

public section

open Representation

namespace TauCeti.Examples.SocleJordanBlock

variable (p : ℕ) [Fact p.Prime]

/-- The three-dimensional unipotent Jordan block over $`\mathbb{F}_p`, {lean}`p` odd, as a
representation of $`\mathbb{Z}/p`: $`a` acts by $`(1 + N)^a = 1 + a N + a (a - 1) / 2 N^2`, so a
generator acts by $`1 + N`. -/
noncomputable def jordanBlock (hp : p ≠ 2) :
    Representation (ZMod p) (Multiplicative (ZMod p)) (Fin 3 → ZMod p) where
  toFun a := Matrix.toLin' !![1, a.toAdd, a.toAdd * (a.toAdd - 1) / 2; 0, 1, a.toAdd; 0, 0, 1]
  map_one' := by
    rw [Module.End.one_eq_id, ← Matrix.mulVecLin_one, ← Matrix.toLin'_apply']
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
    have key (x y : ZMod p) :
        (x + y) * (x + y - 1) / 2 = y * (y - 1) / 2 + x * y + x * (x - 1) / 2 := by
      field_simp
      ring
    rw [Module.End.mul_eq_comp, Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.toLin'_apply',
      ← Matrix.mulVecLin_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, key] <;> ring

/-- The action of {lean}`a` on the Jordan block, as a matrix. -/
@[simp]
theorem jordanBlock_apply (hp : p ≠ 2) (a : Multiplicative (ZMod p)) :
    jordanBlock p hp a =
      Matrix.toLin' !![1, a.toAdd, a.toAdd * (a.toAdd - 1) / 2; 0, 1, a.toAdd; 0, 0, 1] :=
  (rfl)

/-- The socle of the Jordan block: its invariants, as a subrepresentation. -/
noncomputable abbrev soc (hp : p ≠ 2) : Subrepresentation (jordanBlock p hp) :=
  (jordanBlock p hp).invariantsSubrepresentation

/-- Every irreducible subrepresentation of the Jordan block lies in the invariants. -/
theorem le_soc (hp : p ≠ 2) (U : Subrepresentation (jordanBlock p hp))
    (hU : U.toRepresentation.IsIrreducible) : U.toSubmodule ≤ (soc p hp).toSubmodule := by
  rw [toSubmodule_invariantsSubrepresentation]
  exact Subrepresentation.toSubmodule_le_invariants_of_isPGroup
    (ZModModule.isPGroup_multiplicative p (ZMod p)) U hU

/-- *$`\operatorname{soc}(V) \oplus V/\operatorname{soc}(V)` is not semisimple* for the
three-dimensional unipotent Jordan block of $`\mathbb{Z}/p` over $`\mathbb{F}_p`, {lean}`p` odd. -/
theorem not_isSemisimpleRepresentation_soc_prod_quotient (hp : p ≠ 2) :
    ¬ ((soc p hp).toRepresentation.prod (soc p hp).quotient).IsSemisimpleRepresentation := by
  intro h
  have htriv := h.eq_trivial_of_isPGroup (ZModModule.isPGroup_multiplicative p (ZMod p))
  set g : Multiplicative (ZMod p) := Multiplicative.ofAdd 1
  have h1 := congrArg (fun σ ↦ (σ g (0, ⟦Pi.single 2 1⟧)).2) htriv
  simp only [prod_apply_apply, trivial_apply, Subrepresentation.quotient_apply_mk] at h1
  rw [Quotient.eq, Submodule.quotientRel_def, toSubmodule_invariantsSubrepresentation] at h1
  have h2 := congrFun ((mem_invariants _ _).1 h1 g) 0
  simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2

end TauCeti.Examples.SocleJordanBlock
