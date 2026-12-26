/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.RepresentationTheory.OfGL

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace-zero adjoint representation of the special linear group

For a commutative ring $`A`, the special linear group $`\operatorname{SL}(n, A)` acts by conjugation
on the trace-zero $`n \times n` matrices through {name}`Matrix.SpecialLinearGroup.toGL`. This is the
trace-zero adjoint representation $`ad^0` =
{forward_lean (ns := TauCeti)}`TauCeti.adZeroRepresentation Matrix.SpecialLinearGroup.toGL`, the
coefficient module of the cohomology groups $`H^i(\operatorname{SL}(2, k), ad^0)` met in the
deformation theory of two-dimensional residual representations with image
$`\operatorname{SL}(2, k)`.

The centre of $`\operatorname{SL}(n, A)` consists of scalar matrices and therefore acts trivially
({name}`TauCeti.adZeroRepresentation_eq_one_of_mem_center`), so $`ad^0` factors through
$`\operatorname{PSL}(n, A)` by {name}`Representation.ofQuotient`; in even rank $`-g` acts as $`g`.

In rank two, write $`U = [[1, 1], [0, 1]]` and $`e = [[0, 1], [0, 0]]`. For
$`X = [[x, y], [z, -x]]`,

```
U X - X U = [[z, -2x], [0, -z]],     Uᵀ X - X Uᵀ = [[-y, 0], [2x, y]],
```

so when $`2` is a non-zero-divisor of $`A` the trace-zero matrices fixed by $`U` are the multiples
of $`e`, and a trace-zero matrix fixed by both $`U` and its transpose is zero. Hence
$`H^0(\operatorname{SL}(2, A), ad^0) = 0` whenever $`2` is a non-zero-divisor, for instance over
every field of characteristic other than two, finite or not, $`\mathbb{F}_5` included. The
hypothesis cannot be dropped: if $`2a = 0` with $`a \ne 0` then the scalar matrix $`a` has trace
zero and is fixed by every element, so the invariants vanish exactly when $`2` is a
non-zero-divisor.

The statements about $`U` and $`U^T` are made for any monoid homomorphism
$`\rho : G \to \operatorname{GL}(2, A)` whose image contains them, such as
$`\operatorname{SL}(2, \mathbb{F}_5)` acting on trace-zero matrices over an extension of
$`\mathbb{F}_5`.

## Main results

* {forward}`TauCeti.isTrivial_adZeroRepresentation_toGL_comp_center`: the centre of
  $`\operatorname{SL}(n, A)` acts trivially on $`ad^0`, which therefore factors through
  $`\operatorname{PSL}(n, A)`.
* {forward}`TauCeti.adZeroRepresentation_toGL_neg`: in even rank, $`-g` acts on $`ad^0` as $`g`.
* {forward}`TauCeti.adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent`: if $`\rho u = U` and
  $`2` is a non-zero-divisor, the trace-zero matrices fixed by $`u` are the multiples of $`e`.
* {forward}`TauCeti.invariants_adZeroRepresentation_eq_bot`: if $`U` and $`U^T` lie in the image of
  $`\rho` and $`2` is a non-zero-divisor, $`ad^0 \rho` has no nonzero invariants.
* {forward}`TauCeti.invariants_adZeroRepresentation_toGL_eq_bot_iff`: $`ad^0` of
  $`\operatorname{SL}(2, A)` has no nonzero invariants exactly when $`2` is a non-zero-divisor of
  $`A`.
* {forward}`TauCeti.subsingleton_H0_adZeroRepresentation_toGL`:
  $`H^0(\operatorname{SL}(2, A), ad^0) = 0` when $`2` is a non-zero-divisor.

## References

* CaptainSude (pseudonymous), _Every elliptic curve over a CM number field is modular_, GitHub
  release v1.0.0, 2026: Lemma 3.1 and its proof (the action of $`\operatorname{Ad}(U)` on the basis
  $`e, h, f`) and the proof of Lemma 3.3 (the vanishing of
  $`H^0(\operatorname{SL}(2, \mathbb{F}_5), ad^0)`).
-/

public section

open Matrix Representation

open scoped MatrixGroups nonZeroDivisors

namespace TauCeti

section Center

variable {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n]

/-- The centre of $`\operatorname{SL}(n, A)` acts trivially on the trace-zero adjoint
representation, which therefore descends to $`\operatorname{PSL}(n, A)` by
{name}`Representation.ofQuotient`. -/
instance isTrivial_adZeroRepresentation_toGL_comp_center :
    IsTrivial ((adZeroRepresentation (SpecialLinearGroup.toGL (n := n) (R := A))).comp
      (Subgroup.center (SpecialLinearGroup n A)).subtype) where
  out g := adZeroRepresentation_eq_one_of_mem_center _
    ((SpecialLinearGroup.toGL_mem_center_iff _).2 g.property)

/-- In even rank, $`-g \in \operatorname{SL}(n, A)` acts on trace-zero matrices as {lean}`g` does:
the central element $`-1` acts trivially. -/
@[simp]
theorem adZeroRepresentation_toGL_neg [Fact (Even (Fintype.card n))]
    (g : SpecialLinearGroup n A) :
    adZeroRepresentation SpecialLinearGroup.toGL (-g) =
      adZeroRepresentation SpecialLinearGroup.toGL g := by
  have h : (-1 : SpecialLinearGroup n A) ∈ Subgroup.center (SpecialLinearGroup n A) :=
    Subgroup.mem_center_iff.2 fun x ↦ by rw [mul_neg_one, neg_one_mul]
  rw [← neg_one_mul, map_mul, adZeroRepresentation_eq_one_of_mem_center _
    ((SpecialLinearGroup.toGL_mem_center_iff _).2 h), one_mul]

end Center

section RankTwo

variable {A : Type*} [CommRing A]

/-- If $`\rho u = [[1, 1], [0, 1]]` and $`2` is a non-zero-divisor, the trace-zero matrices fixed
by {lean}`u` are the multiples of $`[[0, 1], [0, 0]]`. -/
theorem adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent {G : Type*} [Monoid G]
    (ρ : G →* GL (Fin 2) A) {u : G} (hu : (ρ u : Matrix (Fin 2) (Fin 2) A) = !![1, 1; 0, 1])
    (h2 : (2 : A) ∈ A⁰) (X : LinearMap.ker (traceLinearMap (Fin 2) A A)) :
    adZeroRepresentation ρ u X = X ↔
      ∃ c : A, (X : Matrix (Fin 2) (Fin 2) A) = !![0, c; 0, 0] := by
  have htr : trace (X : Matrix (Fin 2) (Fin 2) A) = 0 := X.property
  rw [adZeroRepresentation_apply_eq_self_iff, hu, Commute, SemiconjBy]
  obtain ⟨a, b, c, d, hX⟩ : ∃ a b c d : A, (X : Matrix (Fin 2) (Fin 2) A) = !![a, b; c, d] :=
    ⟨_, _, _, _, eta_fin_two _⟩
  rw [hX, trace_fin_two_of] at htr
  rw [hX]
  constructor
  · intro h
    have hc : c = 0 := by simpa using congrFun₂ h 0 0
    have h01 : b + d = a + b := by simpa using congrFun₂ h 0 1
    have ha : a = 0 := (mem_nonZeroDivisors_iff_right.1 h2) a (by linear_combination htr - h01)
    subst ha
    refine ⟨b, ?_⟩
    have hd : d = 0 := by linear_combination htr
    rw [hc, hd]
  · rintro ⟨y, hy⟩
    rw [hy]
    simp

/-- If the image of {lean}`ρ` contains $`[[1, 1], [0, 1]]` and its transpose $`[[1, 0], [1, 1]]`,
and $`2` is a non-zero-divisor, the trace-zero adjoint representation $`ad^0 \rho` has no nonzero
invariants. -/
theorem invariants_adZeroRepresentation_eq_bot {G : Type*} [Group G] (ρ : G →* GL (Fin 2) A)
    {u v : G} (hu : (ρ u : Matrix (Fin 2) (Fin 2) A) = !![1, 1; 0, 1])
    (hv : (ρ v : Matrix (Fin 2) (Fin 2) A) = !![1, 0; 1, 1]) (h2 : (2 : A) ∈ A⁰) :
    (adZeroRepresentation ρ).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun X hX ↦ ?_
  rw [mem_invariants] at hX
  -- fixed by `u`, the matrix `X` is `[[0, b], [0, 0]]`; commuting with `ρ v` then forces `b = 0`
  obtain ⟨b, hb⟩ := (adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent ρ hu h2 X).1 (hX u)
  have h := (adZeroRepresentation_apply_eq_self_iff ρ v X).1 (hX v)
  rw [hv, hb, Commute, SemiconjBy] at h
  have h00 : 0 = b := by simpa using congrFun₂ h 0 0
  refine Subtype.ext ?_
  rw [hb, ← h00]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The trace-zero adjoint representation of $`\operatorname{SL}(2, A)` has no nonzero invariants
exactly when $`2` is a non-zero-divisor of {lean}`A`. In particular
$`H^0(\operatorname{SL}(2, k), ad^0) = 0` for every field $`k` of characteristic other than two,
while in characteristic two the identity matrix is a nonzero invariant. -/
theorem invariants_adZeroRepresentation_toGL_eq_bot_iff :
    (adZeroRepresentation (SpecialLinearGroup.toGL (n := Fin 2) (R := A))).invariants = ⊥ ↔
      (2 : A) ∈ A⁰ := by
  refine ⟨fun h ↦ mem_nonZeroDivisors_iff_right.2 fun a ha ↦ ?_, fun h2 ↦
    invariants_adZeroRepresentation_eq_bot _ (u := ⟨!![1, 1; 0, 1], by simp⟩)
      (v := ⟨!![1, 0; 1, 1], by simp⟩) (SpecialLinearGroup.coe_GL_coe_matrix _)
      (SpecialLinearGroup.coe_GL_coe_matrix _) h2⟩
  -- if `a * 2 = 0`, the scalar matrix `a` has trace zero and is fixed by every element
  have hmem :
      a • (1 : Matrix (Fin 2) (Fin 2) A) ∈ LinearMap.ker (traceLinearMap (Fin 2) A A) := by
    simpa [trace_smul] using ha
  have hinv : (⟨_, hmem⟩ : LinearMap.ker (traceLinearMap (Fin 2) A A)) ∈
      (adZeroRepresentation (SpecialLinearGroup.toGL (n := Fin 2) (R := A))).invariants :=
    (mem_invariants _ _).2 fun g ↦ Subtype.ext (by simp)
  rw [h, Submodule.mem_bot] at hinv
  simpa using congrFun₂ (congrArg Subtype.val hinv) 0 0

/-- $`H^0(\operatorname{SL}(2, A), ad^0) = 0` when $`2` is a non-zero-divisor of {lean}`A`. -/
theorem subsingleton_H0_adZeroRepresentation_toGL (h2 : (2 : A) ∈ A⁰) :
    Subsingleton (groupCohomology.H0
      (Rep.of (adZeroRepresentation (SpecialLinearGroup.toGL (n := Fin 2) (R := A))))) := by
  refine (groupCohomology.H0Iso _).toLinearEquiv.toEquiv.subsingleton_congr.2 ?_
  rw [Rep.of_ρ, invariants_adZeroRepresentation_toGL_eq_bot_iff.2 h2]
  infer_instance

end RankTwo

end TauCeti
