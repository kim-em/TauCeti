/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Alternating.LinearDependent
import scripts.DocRoles

set_option doc.verso true

/-!
# Bilinear maps read off multilinear maps in two variables

A multilinear map on the constant family {forward_lean}`fun _ : Fin 2 => V` and a bilinear map on
$`V` carry the same data. This file records the direction that is used downstream:
{forward}`MultilinearMap.toBilinMap` reads a multilinear map $`m` as the bilinear map
$`(x, y) \mapsto m(x, y)`, and two recognition lemmas say when that map is symmetric or alternating.

The point of the construction is that the maps out of a second symmetric or exterior power are
multilinear in exactly this sense, so a functional on $`\operatorname{Sym}^2V` or on
$`\bigwedge^2 V` becomes a bilinear form on $`V` by composing with the universal multilinear map.
That is what {module -checked}`TauCeti.LinearAlgebra.BilinearForm.Squares` builds on this file. An
alternating bilinear map can likewise be read as an {name}`AlternatingMap` on {lean}`Fin 2`, and
these two readings are inverse.

## Main definitions

* {forward}`MultilinearMap.toBilinMap`: the bilinear map $`(x, y) \mapsto m(x, y)` of a multilinear
  map $`m` in two variables.
* {forward}`LinearMap.IsAlt.toAlternatingMap`: an alternating bilinear map read as an alternating
  map on two arguments.

## Main results

* {forward}`MultilinearMap.map_vecCons_add_left`,
  {forward (full := MultilinearMap.map_vecCons_add_right)}`map_vecCons_add_right`,
  {forward (full := MultilinearMap.map_vecCons_smul_left)}`map_vecCons_smul_left` and
  {forward (full := MultilinearMap.map_vecCons_smul_right)}`map_vecCons_smul_right`: a (semilinear)
  multilinear map in two variables is additive and semilinear in each argument of a pair
  {forward_lean}`![x, y]`;
  {forward (full := MultilinearMap.map_vecCons_sub_left)}`map_vecCons_sub_left`,
  {forward (full := MultilinearMap.map_vecCons_sub_right)}`map_vecCons_sub_right`,
  {forward (full := MultilinearMap.map_vecCons_sum_left)}`map_vecCons_sum_left` and
  {forward (full := MultilinearMap.map_vecCons_sum_right)}`map_vecCons_sum_right` are the
  consequences for differences and finite sums.
* {forward}`AlternatingMap.map_vecCons_add_right`,
  {forward}`AlternatingMap.map_vecCons_smul_right`,
  {forward}`AlternatingMap.map_vecCons_sum_left`,
  {forward}`AlternatingMap.map_vecCons_sum_right`,
  {forward}`AlternatingMap.map_vecCons_sub_left` and
  {forward}`AlternatingMap.map_vecCons_sub_right` restate the multilinear lemmas for the coercion of
  an alternating map, as Mathlib's {name}`AlternatingMap.map_vecCons_add` does for the first
  argument.
* {forward}`MultilinearMap.isSymm_toBilinMap`: the scalar-valued form is symmetric when $`m` is
  unchanged by swapping its two arguments.
* {forward}`MultilinearMap.isAlt_toBilinMap`: the map is alternating when $`m` vanishes on a
  repeated argument; {forward}`AlternatingMap.isAlt_toBilinMap` specializes this to alternating
  maps.
* {forward}`MultilinearMap.toBilinMap_injective`: the other half of "the same data" -- the bilinear
  map determines the multilinear map.
* {forward}`LinearMap.IsAlt.eq_zero_of_not_linearIndependent`: an alternating bilinear map vanishes
  on a linearly dependent pair when unequal scalars act differently on every nonzero value, the case
  of two arguments of {name}`AlternatingMap.map_linearDependent_of_smul_left_injective`.
* {forward}`AlternatingMap.toAlternatingMap_isAlt_toBilinMap` and
  {forward}`LinearMap.IsAlt.toBilinMap_toAlternatingMap`: the two round trips between alternating
  maps on {lean}`Fin 2` and alternating bilinear maps.

## Implementation notes

Bilinearity is Mathlib's {name}`MultilinearMap.cons_add` and
{name (full := MultilinearMap.cons_smul)}`cons_smul` at the first argument and
{name}`MultilinearMap.snoc_add` and {name (full := MultilinearMap.snoc_smul)}`snoc_smul` at the
second, since {forward_lean}`![x, y]` is both {forward_lean}`(Fin.cons x ![y] : Fin 2 → V)` and
{forward_lean}`(Fin.snoc ![x] y : Fin 2 → V)`;
{forward (full := MultilinearMap.map_vecCons_add_left)}`map_vecCons_add_left`,
{forward (full := MultilinearMap.map_vecCons_add_right)}`map_vecCons_add_right`,
{forward (full := MultilinearMap.map_vecCons_smul_left)}`map_vecCons_smul_left` and
{forward (full := MultilinearMap.map_vecCons_smul_right)}`map_vecCons_smul_right` state them for
pairs. Feeding those four facts to {name}`LinearMap.mk₂` keeps the four linearity goals stated
in the {forward_lean}`![x, y]` notation, so none of them has to be massaged into the nested form
a bare {name}`LinearMap` constructor would present.
-/

public section

variable {R V N : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid N] [Module R N]

namespace LinearMap

namespace IsAlt

/-- An alternating bilinear map read as an alternating map in two arguments. -/
def toAlternatingMap {ω : V →ₗ[R] V →ₗ[R] N} (hω : LinearMap.IsAlt ω) :
    V [⋀^Fin 2]→ₗ[R] N where
  toFun v := ω (v 0) (v 1)
  map_update_add' v i x y := by fin_cases i <;> simp
  map_update_smul' v i c x := by fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> simp_all [hω.self_eq_zero]

/-- Evaluating the alternating map recovers the original bilinear map on the two arguments. -/
@[simp]
theorem toAlternatingMap_apply {ω : V →ₗ[R] V →ₗ[R] N} (hω : LinearMap.IsAlt ω)
    (v : Fin 2 → V) : hω.toAlternatingMap v = ω (v 0) (v 1) :=
  (rfl)

/-- An alternating bilinear map vanishes on a linearly dependent pair, provided unequal scalars
act differently on every nonzero value. Over an integral domain acting on torsion-free values in an
additive group, the latter hypothesis is {name}`smul_left_injective` applied at
each value. This is the case of two arguments of
{name}`AlternatingMap.map_linearDependent_of_smul_left_injective`. -/
theorem eq_zero_of_not_linearIndependent {ω : V →ₗ[R] V →ₗ[R] N} (halt : ω.IsAlt)
    (hN : ∀ n : N, n ≠ 0 → Function.Injective fun r : R ↦ r • n) {v w : V}
    (hvw : ¬LinearIndependent R ![v, w]) : ω v w = 0 := by
  simpa using halt.toAlternatingMap.map_linearDependent_of_smul_left_injective hN hvw

end IsAlt

end LinearMap

namespace MultilinearMap

section VecCons

variable {S S' M P : Type*} [Semiring S] [Semiring S'] {σ : S →+* S'} [AddCommMonoid M]
  [Module S M] [AddCommMonoid P] [Module S' P] (m : (Fin 2 → M) →ₘₛₗ[σ] P)

/-- A multilinear map in two variables is additive in its first argument. -/
theorem map_vecCons_add_left (x x' y : M) : m ![x + x', y] = m ![x, y] + m ![x', y] :=
  m.cons_add ![y] x x'

/-- A multilinear map in two variables is additive in its second argument. -/
theorem map_vecCons_add_right (x y y' : M) : m ![x, y + y'] = m ![x, y] + m ![x, y'] := by
  simpa using m.snoc_add ![x] y y'

/-- A multilinear map in two variables is {lean}`σ`-semilinear in its first argument. -/
theorem map_vecCons_smul_left (c : S) (x y : M) : m ![c • x, y] = σ c • m ![x, y] :=
  m.cons_smul ![y] c x

/-- A multilinear map in two variables is {lean}`σ`-semilinear in its second argument. -/
theorem map_vecCons_smul_right (c : S) (x y : M) : m ![x, c • y] = σ c • m ![x, y] := by
  simpa using m.snoc_smul ![x] c y

/-- A multilinear map in two variables commutes with finite sums in its first argument. -/
theorem map_vecCons_sum_left {ι : Type*} (s : Finset ι) (g : ι → M) (y : M) :
    m ![∑ i ∈ s, g i, y] = ∑ i ∈ s, m ![g i, y] := by
  have h := m.map_update_sum s 0 g (Fin.cons 0 ![y])
  simp only [Fin.update_cons_zero] at h
  -- `![a, b]` is `Fin.cons a ![b]` by definition of `Matrix.vecCons`.
  exact h

/-- A multilinear map in two variables commutes with finite sums in its second argument. -/
theorem map_vecCons_sum_right {ι : Type*} (x : M) (s : Finset ι) (g : ι → M) :
    m ![x, ∑ i ∈ s, g i] = ∑ i ∈ s, m ![x, g i] := by
  have h := m.map_update_sum s (Fin.succ 0) g (Fin.cons x (Fin.cons 0 ![]))
  simp only [← Fin.cons_update, Fin.update_cons_zero] at h
  -- `![a, b]` is `Fin.cons a (Fin.cons b ![])` by definition of `Matrix.vecCons`.
  exact h

end VecCons

section VecConsSub

variable {S S' M P : Type*} [Semiring S] [Semiring S'] {σ : S →+* S'} [AddCommGroup M]
  [Module S M] [AddCommGroup P] [Module S' P] (m : (Fin 2 → M) →ₘₛₗ[σ] P)

/-- A multilinear map in two variables sends a difference in its first argument to the
difference of the values. -/
theorem map_vecCons_sub_left (x x' y : M) : m ![x - x', y] = m ![x, y] - m ![x', y] := by
  rw [eq_sub_iff_add_eq, ← m.map_vecCons_add_left, sub_add_cancel]

/-- A multilinear map in two variables sends a difference in its second argument to the
difference of the values. -/
theorem map_vecCons_sub_right (x y y' : M) : m ![x, y - y'] = m ![x, y] - m ![x, y'] := by
  rw [eq_sub_iff_add_eq, ← m.map_vecCons_add_right, sub_add_cancel]

end VecConsSub

/-- The bilinear map $`(x, y) \mapsto m(x, y)` of a multilinear map {lean}`m` in two variables. -/
def toBilinMap (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V)
    N) : LinearMap.BilinMap R V N :=
  LinearMap.mk₂ R (fun x y => m ![x, y]) m.map_vecCons_add_left m.map_vecCons_smul_left
    m.map_vecCons_add_right m.map_vecCons_smul_right

@[simp]
theorem toBilinMap_apply (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) N) (x y : V) :
    m.toBilinMap x y = m ![x, y] :=
  (rfl)

/-- The form of a scalar-valued multilinear map that is unchanged by swapping its two arguments
is symmetric. -/
theorem isSymm_toBilinMap {m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) R}
    (h : ∀ x y : V, m ![y, x] = m ![x, y]) : LinearMap.BilinForm.IsSymm m.toBilinMap :=
  ⟨fun x y => (h x y).symm⟩

/-- The bilinear map of a multilinear map that vanishes on a repeated argument is alternating. -/
theorem isAlt_toBilinMap {m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) N}
    (h : ∀ x : V, m ![x, x] = 0) : m.toBilinMap.IsAlt :=
  fun x => (toBilinMap_apply m x x).trans (h x)

/-- *A multilinear map in two variables is determined by its bilinear map.*  Every argument of
$`m` is a {forward_lean}`![x, y]`, and the bilinear map records the value of $`m` there. -/
theorem toBilinMap_injective :
    Function.Injective (toBilinMap : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) N → _) := by
  intro m n h
  ext f
  rw [← FinVec.etaExpand_eq f]
  exact congr($h (f 0) (f 1))

end MultilinearMap

namespace AlternatingMap

/-- The bilinear map of an alternating map in two arguments is alternating. -/
theorem isAlt_toBilinMap (A : V [⋀^Fin 2]→ₗ[R] N) : A.toMultilinearMap.toBilinMap.IsAlt :=
  MultilinearMap.isAlt_toBilinMap fun x =>
    A.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

/-- Reading an alternating map in two arguments as a bilinear map and back recovers the map. -/
@[simp]
theorem toAlternatingMap_isAlt_toBilinMap (A : V [⋀^Fin 2]→ₗ[R] N) :
    A.isAlt_toBilinMap.toAlternatingMap = A := by
  ext v
  rw [← FinVec.etaExpand_eq v]
  rfl

end AlternatingMap

namespace LinearMap.IsAlt

/-- Reading an alternating bilinear map as an alternating map and back recovers the map. -/
@[simp]
theorem toBilinMap_toAlternatingMap {B : V →ₗ[R] V →ₗ[R] N} (hB : B.IsAlt) :
    hB.toAlternatingMap.toMultilinearMap.toBilinMap = B :=
  (rfl)

end LinearMap.IsAlt

namespace AlternatingMap

section VecCons

variable {S M P : Type*} [Semiring S] [AddCommMonoid M] [Module S M] [AddCommMonoid P]
  [Module S P] (f : M [⋀^Fin 2]→ₗ[S] P)

/-- A version of {name}`MultilinearMap.map_vecCons_add_right` for {name}`AlternatingMap`. -/
theorem map_vecCons_add_right (x y y' : M) : f ![x, y + y'] = f ![x, y] + f ![x, y'] :=
  f.toMultilinearMap.map_vecCons_add_right x y y'

/-- A version of {name}`MultilinearMap.map_vecCons_smul_right` for {name}`AlternatingMap`. -/
theorem map_vecCons_smul_right (c : S) (x y : M) : f ![x, c • y] = c • f ![x, y] :=
  f.toMultilinearMap.map_vecCons_smul_right c x y

/-- A version of {name}`MultilinearMap.map_vecCons_sum_left` for {name}`AlternatingMap`. -/
theorem map_vecCons_sum_left {ι : Type*} (s : Finset ι) (g : ι → M) (y : M) :
    f ![∑ i ∈ s, g i, y] = ∑ i ∈ s, f ![g i, y] :=
  f.toMultilinearMap.map_vecCons_sum_left s g y

/-- A version of {name}`MultilinearMap.map_vecCons_sum_right` for {name}`AlternatingMap`. -/
theorem map_vecCons_sum_right {ι : Type*} (x : M) (s : Finset ι) (g : ι → M) :
    f ![x, ∑ i ∈ s, g i] = ∑ i ∈ s, f ![x, g i] :=
  f.toMultilinearMap.map_vecCons_sum_right x s g

end VecCons

section VecConsSub

variable {S M P : Type*} [Semiring S] [AddCommGroup M] [Module S M] [AddCommGroup P]
  [Module S P] (f : M [⋀^Fin 2]→ₗ[S] P)

/-- A version of {name}`MultilinearMap.map_vecCons_sub_left` for {name}`AlternatingMap`. -/
theorem map_vecCons_sub_left (x x' y : M) : f ![x - x', y] = f ![x, y] - f ![x', y] :=
  f.toMultilinearMap.map_vecCons_sub_left x x' y

/-- A version of {name}`MultilinearMap.map_vecCons_sub_right` for {name}`AlternatingMap`. -/
theorem map_vecCons_sub_right (x y y' : M) : f ![x, y - y'] = f ![x, y] - f ![x, y'] :=
  f.toMultilinearMap.map_vecCons_sub_right x y y'

end VecConsSub

end AlternatingMap
