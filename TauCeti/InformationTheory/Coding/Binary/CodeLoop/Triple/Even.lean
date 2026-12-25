/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Closure
public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.Triple.Group
import Mathlib.Tactic.IntervalCases
import scripts.DocRoles

set_option doc.verso true

/-!
# Conway's group $`N` of the triple maps of a code loop

Let $`\theta` be a factor set of a binary linear code $`C`, with code loop
$`P = \operatorname{CodeLoop}(\theta)`, and let $`w` be a central element of $`P` with
$`w \cdot w = 1`. For the Parker loop $`w` is an element $`\Omega` above the all-ones word. Conway's
three elements

$`\mathcal{K}_1 = y_w \cdot z_{-w}`, $`\mathcal{K}_2 = z_w \cdot x_{-w}`,
$`\mathcal{K}_3 = x_w \cdot y_{-w}`

of the group of the triple maps of $`P` send a triple $`(a, b, c)` to

$`(-a, -(w \cdot b), w \cdot c)`, $`(w \cdot a, -b, -(w \cdot c))`,
$`(-(w \cdot a), w \cdot b, -c)`.

They are commuting involutions with $`\mathcal{K}_1 \cdot \mathcal{K}_2 = \mathcal{K}_3`, so
together with the identity they form a four-group $`K_0`, and the triality permutes them cyclically.

This file defines the group {forward}`TauCeti.BinaryCode.CodeLoop.tripleEvenGroup` of $`A` and $`w`
as the normalizer of $`K_0` in the group $`\operatorname{tripleGroup}(A)` of the triple maps, for a
subgroup $`A` of automorphisms of the loop. For the Parker loop and its standard automorphisms the
latter is Seysen's group $`\hat{N}`, and Seysen shows that Conway's group $`N`, which is generated
by the maps $`x_d`, $`y_d`, $`z_d` and $`x_{\pi}`, $`y_{\pi}`, $`z_{\pi}`, is the subgroup of index
two of the _even_ elements of $`\hat{N}`, in which $`K_0` is normal, whereas $`K_0` is not normal in
$`\hat{N}`. The quotient $`N_0 = N / K_0` is Conway's subgroup
$`2^{2 + 11 + 22} . (M_{24} \times S_3)` of the Monster.

The file proves that the normalizer of $`K_0` consists of the even elements. Suppose that $`w` is
neither $`1` nor $`-1`, that $`A` contains the diagonal automorphisms, and that every $`f` in $`A`
fixes $`-1` and sends $`w` to $`w` or to $`-w`; call $`f` _even_ in the first case and _odd_ in the
second. Every element of $`\operatorname{tripleGroup}(A)` has a unique expression
$`x_d \cdot y_e \cdot \nu_f \cdot \tau^m \cdot x_{\tau}^n` with $`m < 3` and $`n < 2`, and it
normalizes $`K_0` exactly when $`f(w) = (-1)^n \cdot w`, that is, when the parity of $`f` is $`n`:
the maps $`x_d`, $`y_d`, $`z_d` and the even automorphisms centralize $`K_0`, the triality permutes
$`\mathcal{K}_1`, $`\mathcal{K}_2`, $`\mathcal{K}_3` cyclically, and for an odd automorphism $`f`
the map $`x_{\tau} \cdot \nu_f` fixes $`\mathcal{K}_1` and exchanges $`\mathcal{K}_2` and
$`\mathcal{K}_3`, while $`x_{\tau}` alone carries $`\mathcal{K}_1` outside $`K_0`. Hence
{forward}`TauCeti.BinaryCode.CodeLoop.tripleEvenGroup` of $`A` and $`w` has index two in
$`\operatorname{tripleGroup}(A)` and $`|P|^2 \cdot |A| \cdot 3` elements, and its quotient by $`K_0`
has $`|C|^2 \cdot |A| \cdot 3` elements.

That the maps $`x_d`, $`y_d`, $`z_d`, $`x_{\pi}`, $`y_{\pi}`, $`z_{\pi}` generate the group of the
even elements is not proved here.

## Main definitions

The following are in the namespace {name}`TauCeti.BinaryCode.CodeLoop`.

* {forward}`TauCeti.BinaryCode.CodeLoop.tripleFourX` of $`w`,
  {forward}`TauCeti.BinaryCode.CodeLoop.tripleFourY` of $`w`,
  {forward}`TauCeti.BinaryCode.CodeLoop.tripleFourZ` of $`w`: Conway's elements $`\mathcal{K}_1`,
  $`\mathcal{K}_2`, $`\mathcal{K}_3`.
* {forward}`TauCeti.BinaryCode.CodeLoop.tripleFour` of $`w`: the group $`K_0` that they generate.
* {forward}`TauCeti.BinaryCode.CodeLoop.tripleEvenGroup` of $`A` and $`w`: the normalizer of $`K_0`
  in $`\operatorname{tripleGroup}(A)`.

## Main results

The following are in the namespace {name}`TauCeti.BinaryCode.CodeLoop`.

* {forward (full := TauCeti.BinaryCode.CodeLoop.tripleFourX_apply)}`tripleFourX_apply`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.tripleFourY_apply)}`tripleFourY_apply`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.tripleFourZ_apply)}`tripleFourZ_apply`: the action
  of Conway's elements on the triples.
* {forward (full := TauCeti.BinaryCode.CodeLoop.tripleFourX_mul_self)}`tripleFourX_mul_self`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.tripleFourX_mul_tripleFourY)}`tripleFourX_mul_tripleFourY`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.commute_tripleFourX_tripleFourY)}`commute_tripleFourX_tripleFourY`
  and their companions: Conway's elements are commuting involutions, and the product of two of them
  is the third.
* {forward (full := TauCeti.BinaryCode.CodeLoop.mem_tripleFour_iff)}`mem_tripleFour_iff`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.natCard_tripleFour)}`natCard_tripleFour`: the group
  $`K_0` consists of the identity and Conway's three elements, and has order four.
* {forward (full := TauCeti.BinaryCode.CodeLoop.tripleX_mem_tripleEvenGroup)}`tripleX_mem_tripleEvenGroup`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.tripleY_mem_tripleEvenGroup)}`tripleY_mem_tripleEvenGroup`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.tripleZ_mem_tripleEvenGroup)}`tripleZ_mem_tripleEvenGroup`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.triality_mem_tripleEvenGroup)}`triality_mem_tripleEvenGroup`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.tripleAut_mem_tripleEvenGroup)}`tripleAut_mem_tripleEvenGroup`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.tripleSwap_mul_tripleAut_mem_tripleEvenGroup)}`tripleSwap_mul_tripleAut_mem_tripleEvenGroup`:
  the maps $`x_d`, $`y_d`, $`z_d`, the triality, the even automorphisms and the maps
  $`x_{\tau} \cdot \nu_f` for odd $`f` normalize $`K_0`.
* {forward (full := TauCeti.BinaryCode.CodeLoop.tripleSwap_notMem_tripleEvenGroup)}`tripleSwap_notMem_tripleEvenGroup`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.not_tripleGroup_le_normalizer_tripleFour)}`not_tripleGroup_le_normalizer_tripleFour`:
  the map $`x_{\tau}` does not normalize $`K_0`, so $`K_0` is not normal in
  $`\operatorname{tripleGroup}(A)`.
* {forward (full := TauCeti.BinaryCode.CodeLoop.tripleGroup_normalForm_mem_tripleEvenGroup_iff)}`tripleGroup_normalForm_mem_tripleEvenGroup_iff`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.mem_tripleEvenGroup_iff)}`mem_tripleEvenGroup_iff`:
  the elements of $`\operatorname{tripleEvenGroup}(A, w)` in terms of the normal form.
* {forward (full := TauCeti.BinaryCode.CodeLoop.relIndex_tripleEvenGroup_tripleGroup)}`relIndex_tripleEvenGroup_tripleGroup`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.natCard_tripleEvenGroup)}`natCard_tripleEvenGroup`:
  the index two and the order $`|P|^2 \cdot |A| \cdot 3`.
* {forward (full := TauCeti.BinaryCode.CodeLoop.normal_tripleFour_subgroupOf_tripleEvenGroup)}`normal_tripleFour_subgroupOf_tripleEvenGroup`,
  {forward (full := TauCeti.BinaryCode.CodeLoop.relIndex_tripleFour_tripleEvenGroup)}`relIndex_tripleFour_tripleEvenGroup`:
  the group $`K_0` is normal in {forward}`TauCeti.BinaryCode.CodeLoop.tripleEvenGroup` of $`A` and
  $`w`, with a quotient of order $`|C|^2 \cdot |A| \cdot 3`.

## References

* J. H. Conway, _A simple construction for the Fischer–Griess monster group_, Invent. Math. 79
  (1985), 513–540, for the elements $`\mathcal{K}_1`, $`\mathcal{K}_2`, $`\mathcal{K}_3`, the group
  $`N` and its quotient $`N_0`.
* M. Seysen, _A computer-friendly construction of the monster_, arXiv:2002.10921, Section 3, for the
  parity of the elements of $`\hat{N}`, the description of $`N` as the subgroup of the even
  elements, and the remark that $`K_0` is normal in $`N` and not in $`\hat{N}`.
-/

public section

namespace TauCeti.BinaryCode

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

namespace CodeLoop

variable {θ : LoopFactorSet C} {A : Subgroup (MulAut (CodeLoop θ))} {w : CodeLoop θ}

/-! ### Conway's three elements -/

/-- *Conway's element $`\mathcal{K}_1 = y_w \cdot z_{-w}`* of the group of the triple maps of a code
loop, for an element {lean}`w` of the loop. When {lean}`w` is central with $`w \cdot w = 1` it sends
$`(a, b, c)` to $`(-a, -(w \cdot b), w \cdot c)` ({forward}`tripleFourX_apply`). -/
def tripleFourX (w : CodeLoop θ) : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) :=
  tripleY w * tripleZ (-w)

/-- *Conway's element $`\mathcal{K}_2 = z_w \cdot x_{-w}`* of the group of the triple maps of a code
loop, for an element {lean}`w` of the loop. When {lean}`w` is central with $`w \cdot w = 1` it sends
$`(a, b, c)` to $`(w \cdot a, -b, -(w \cdot c))` ({forward}`tripleFourY_apply`). -/
def tripleFourY (w : CodeLoop θ) : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) :=
  tripleZ w * tripleX (-w)

/-- *Conway's element $`\mathcal{K}_3 = x_w \cdot y_{-w}`* of the group of the triple maps of a code
loop, for an element {lean}`w` of the loop. When {lean}`w` is central with $`w \cdot w = 1` it sends
$`(a, b, c)` to $`(-(w \cdot a), w \cdot b, -c)` ({forward}`tripleFourZ_apply`). -/
def tripleFourZ (w : CodeLoop θ) : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ) :=
  tripleX w * tripleY (-w)

/-- Conway's element $`\mathcal{K}_1` is the product $`y_w \cdot z_{-w}`. -/
theorem tripleFourX_def (w : CodeLoop θ) : tripleFourX w = tripleY w * tripleZ (-w) := (rfl)

/-- Conway's element $`\mathcal{K}_2` is the product $`z_w \cdot x_{-w}`. -/
theorem tripleFourY_def (w : CodeLoop θ) : tripleFourY w = tripleZ w * tripleX (-w) := (rfl)

/-- Conway's element $`\mathcal{K}_3` is the product $`x_w \cdot y_{-w}`. -/
theorem tripleFourZ_def (w : CodeLoop θ) : tripleFourZ w = tripleX w * tripleY (-w) := (rfl)

/-- Conjugation by the inverse of the triality carries $`\mathcal{K}_1` to $`\mathcal{K}_2`. -/
theorem conj_triality_inv_tripleFourX (w : CodeLoop θ) :
    MulAut.conj triality⁻¹ (tripleFourX w) = tripleFourY w := by
  rw [tripleFourX, map_mul, conj_triality_inv_tripleY, conj_triality_inv_tripleZ, tripleFourY]

/-- Conjugation by the inverse of the triality carries $`\mathcal{K}_2` to $`\mathcal{K}_3`. -/
theorem conj_triality_inv_tripleFourY (w : CodeLoop θ) :
    MulAut.conj triality⁻¹ (tripleFourY w) = tripleFourZ w := by
  rw [tripleFourY, map_mul, conj_triality_inv_tripleZ, conj_triality_inv_tripleX, tripleFourZ]

/-- Conjugation by the inverse of the triality carries $`\mathcal{K}_3` to $`\mathcal{K}_1`. -/
theorem conj_triality_inv_tripleFourZ (w : CodeLoop θ) :
    MulAut.conj triality⁻¹ (tripleFourZ w) = tripleFourX w := by
  rw [tripleFourZ, map_mul, conj_triality_inv_tripleX, conj_triality_inv_tripleY, tripleFourX]

/-- *The action of Conway's element $`\mathcal{K}_1`* on the triples of a code loop, for a central
element {lean}`w` of the loop with $`w \cdot w = 1`: it changes the sign of the first two components
and multiplies the last two by {lean}`w`. -/
theorem tripleFourX_apply (hw : IsMulCentral w) (hw₂ : w * w = 1) (a b c : CodeLoop θ) :
    tripleFourX w (a, b, c) = (-a, -(w * b), w * c) := by
  have hc (x : CodeLoop θ) : x * w = w * x := (hw.comm x).eq.symm
  simp [tripleFourX, CodeLoop.mul_eq_one_iff_inv_eq.mp hw₂, hc,
    mul_mul_cancel_left_of_mul_self_eq_one hw₂]

/-- *The action of Conway's element $`\mathcal{K}_2`* on the triples of a code loop, for a central
element {lean}`w` of the loop with $`w \cdot w = 1`: it changes the sign of the last two components
and multiplies the first and the third by {lean}`w`. -/
theorem tripleFourY_apply (hw : IsMulCentral w) (hw₂ : w * w = 1) (a b c : CodeLoop θ) :
    tripleFourY w (a, b, c) = (w * a, -b, -(w * c)) := by
  simpa only [← conj_triality_inv_tripleFourX, MulAut.conj_apply, inv_inv, Equiv.Perm.mul_apply,
    triality_apply, triality_inv_apply] using
    congrArg (triality⁻¹ ·) (tripleFourX_apply hw hw₂ b c a)

/-- *The action of Conway's element $`\mathcal{K}_3`* on the triples of a code loop, for a central
element {lean}`w` of the loop with $`w \cdot w = 1`: it changes the sign of the first and the third
component and multiplies the first two by {lean}`w`. -/
theorem tripleFourZ_apply (hw : IsMulCentral w) (hw₂ : w * w = 1) (a b c : CodeLoop θ) :
    tripleFourZ w (a, b, c) = (-(w * a), w * b, -c) := by
  simpa only [← conj_triality_inv_tripleFourY, MulAut.conj_apply, inv_inv, Equiv.Perm.mul_apply,
    triality_apply, triality_inv_apply] using
    congrArg (triality⁻¹ ·) (tripleFourY_apply hw hw₂ b c a)

/-- Conway's element $`\mathcal{K}_1` is an involution, for a central element {lean}`w` of the code
loop with $`w \cdot w = 1`. -/
theorem tripleFourX_mul_self (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    tripleFourX w * tripleFourX w = 1 := by
  ext ⟨a, b, c⟩ : 1
  simp [tripleFourX_apply hw hw₂, mul_mul_cancel_left_of_mul_self_eq_one hw₂]

/-- Conway's element $`\mathcal{K}_2` is an involution, for a central element {lean}`w` of the code
loop with $`w \cdot w = 1`. -/
theorem tripleFourY_mul_self (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    tripleFourY w * tripleFourY w = 1 := by
  simpa only [map_mul, conj_triality_inv_tripleFourX, map_one] using
    congrArg (MulAut.conj triality⁻¹) (tripleFourX_mul_self hw hw₂)

/-- Conway's element $`\mathcal{K}_3` is an involution, for a central element {lean}`w` of the code
loop with $`w \cdot w = 1`. -/
theorem tripleFourZ_mul_self (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    tripleFourZ w * tripleFourZ w = 1 := by
  simpa only [map_mul, conj_triality_inv_tripleFourY, map_one] using
    congrArg (MulAut.conj triality⁻¹) (tripleFourY_mul_self hw hw₂)

/-- *The relation $`\mathcal{K}_1 \cdot \mathcal{K}_2 = \mathcal{K}_3`* between Conway's elements,
for a central element {lean}`w` of the code loop with $`w \cdot w = 1`. -/
theorem tripleFourX_mul_tripleFourY (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    tripleFourX w * tripleFourY w = tripleFourZ w := by
  ext ⟨a, b, c⟩ : 1
  simp [tripleFourX_apply hw hw₂, tripleFourY_apply hw hw₂, tripleFourZ_apply hw hw₂,
    mul_mul_cancel_left_of_mul_self_eq_one hw₂]

/-- The relation $`\mathcal{K}_2 \cdot \mathcal{K}_3 = \mathcal{K}_1` between Conway's elements, for
a central element {lean}`w` of the code loop with $`w \cdot w = 1`. -/
theorem tripleFourY_mul_tripleFourZ (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    tripleFourY w * tripleFourZ w = tripleFourX w := by
  simpa only [map_mul, conj_triality_inv_tripleFourX, conj_triality_inv_tripleFourY,
    conj_triality_inv_tripleFourZ] using
    congrArg (MulAut.conj triality⁻¹) (tripleFourX_mul_tripleFourY hw hw₂)

/-- The relation $`\mathcal{K}_3 \cdot \mathcal{K}_1 = \mathcal{K}_2` between Conway's elements, for
a central element {lean}`w` of the code loop with $`w \cdot w = 1`. -/
theorem tripleFourZ_mul_tripleFourX (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    tripleFourZ w * tripleFourX w = tripleFourY w := by
  simpa only [map_mul, conj_triality_inv_tripleFourX, conj_triality_inv_tripleFourY,
    conj_triality_inv_tripleFourZ] using
    congrArg (MulAut.conj triality⁻¹) (tripleFourY_mul_tripleFourZ hw hw₂)

/-- *Conway's elements $`\mathcal{K}_1` and $`\mathcal{K}_2` commute*, for a central element
{lean}`w` of the code loop with $`w \cdot w = 1`. -/
theorem commute_tripleFourX_tripleFourY (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    Commute (tripleFourX w) (tripleFourY w) := by
  ext ⟨a, b, c⟩ : 1
  simp [tripleFourX_apply hw hw₂, tripleFourY_apply hw hw₂]

/-- Conway's elements $`\mathcal{K}_2` and $`\mathcal{K}_3` commute, for a central element {lean}`w`
of the code loop with $`w \cdot w = 1`. -/
theorem commute_tripleFourY_tripleFourZ (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    Commute (tripleFourY w) (tripleFourZ w) := by
  simpa only [Commute, SemiconjBy, map_mul, conj_triality_inv_tripleFourX,
    conj_triality_inv_tripleFourY] using
    congrArg (MulAut.conj triality⁻¹) (commute_tripleFourX_tripleFourY hw hw₂).eq

/-- Conway's elements $`\mathcal{K}_3` and $`\mathcal{K}_1` commute, for a central element {lean}`w`
of the code loop with $`w \cdot w = 1`. -/
theorem commute_tripleFourZ_tripleFourX (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    Commute (tripleFourZ w) (tripleFourX w) := by
  simpa only [Commute, SemiconjBy, map_mul, conj_triality_inv_tripleFourY,
    conj_triality_inv_tripleFourZ] using
    congrArg (MulAut.conj triality⁻¹) (commute_tripleFourY_tripleFourZ hw hw₂).eq

/-! ### The four-group -/

/-- *Conway's group $`K_0`*: the group of permutations of the triples of elements of a code loop
generated by Conway's elements $`\mathcal{K}_1`, $`\mathcal{K}_2` and $`\mathcal{K}_3` of an element
{lean}`w` of the loop. When {lean}`w` is central with $`w \cdot w = 1` it is a four-group,
consisting of the identity and the three elements ({forward}`mem_tripleFour_iff`,
{forward}`natCard_tripleFour`). -/
def tripleFour (w : CodeLoop θ) : Subgroup (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) :=
  Subgroup.closure {tripleFourX w, tripleFourY w, tripleFourZ w}

/-- The group $`K_0` is the subgroup generated by Conway's elements $`\mathcal{K}_1`,
$`\mathcal{K}_2` and $`\mathcal{K}_3`. -/
theorem tripleFour_def (w : CodeLoop θ) :
    tripleFour w = Subgroup.closure {tripleFourX w, tripleFourY w, tripleFourZ w} := (rfl)

/-- Conway's element $`\mathcal{K}_1` belongs to the group $`K_0`. -/
theorem tripleFourX_mem_tripleFour (w : CodeLoop θ) : tripleFourX w ∈ tripleFour w :=
  Subgroup.subset_closure (.inl rfl)

/-- Conway's element $`\mathcal{K}_2` belongs to the group $`K_0`. -/
theorem tripleFourY_mem_tripleFour (w : CodeLoop θ) : tripleFourY w ∈ tripleFour w :=
  Subgroup.subset_closure (.inr (.inl rfl))

/-- Conway's element $`\mathcal{K}_3` belongs to the group $`K_0`. -/
theorem tripleFourZ_mem_tripleFour (w : CodeLoop θ) : tripleFourZ w ∈ tripleFour w :=
  Subgroup.subset_closure (.inr (.inr rfl))

/-- The group $`K_0` is contained in the group generated by the maps $`x_d`, $`y_d`, $`z_d` and the
automorphisms in any subgroup {lean}`A`: Conway's elements are products of two of these maps. -/
theorem tripleFour_le_tripleKernel (A : Subgroup (MulAut (CodeLoop θ))) (w : CodeLoop θ) :
    tripleFour w ≤ tripleKernel A := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ (rfl | rfl | rfl)
  · exact mul_mem (tripleY_mem_tripleKernel A w) (tripleZ_mem_tripleKernel A (-w))
  · exact mul_mem (tripleZ_mem_tripleKernel A w) (tripleX_mem_tripleKernel A (-w))
  · exact mul_mem (tripleX_mem_tripleKernel A w) (tripleY_mem_tripleKernel A (-w))

/-- The group $`K_0` is generated by Conway's elements $`\mathcal{K}_1` and $`\mathcal{K}_2`, for a
central element {lean}`w` of the code loop with $`w \cdot w = 1`: the third element is their
product. -/
theorem tripleFour_eq_closure_pair (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    tripleFour w = Subgroup.closure {tripleFourX w, tripleFourY w} := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)
  · rintro _ (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (.inl rfl)
    · exact Subgroup.subset_closure (.inr rfl)
    · rw [← tripleFourX_mul_tripleFourY hw hw₂]
      exact mul_mem (Subgroup.subset_closure (.inl rfl)) (Subgroup.subset_closure (.inr rfl))
  · rintro _ (rfl | rfl)
    exacts [.inl rfl, .inr (.inl rfl)]

/-- *The elements of the group $`K_0`*, for a central element {lean}`w` of the code loop with
$`w \cdot w = 1`, are the identity and Conway's elements $`\mathcal{K}_1`, $`\mathcal{K}_2` and
$`\mathcal{K}_3`. -/
theorem mem_tripleFour_iff (hw : IsMulCentral w) (hw₂ : w * w = 1)
    {g : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)} :
    g ∈ tripleFour w ↔
      g = 1 ∨ g = tripleFourX w ∨ g = tripleFourY w ∨ g = tripleFourZ w := by
  rw [tripleFour_eq_closure_pair hw hw₂, Subgroup.mem_closure_pair_iff_of_commute_of_mul_self_eq_one
    (commute_tripleFourX_tripleFourY hw hw₂)
    (tripleFourX_mul_self hw hw₂) (tripleFourY_mul_self hw hw₂),
    tripleFourX_mul_tripleFourY hw hw₂]

/-- *The group $`K_0` has order four*, for a central element {lean}`w` of the code loop with
$`w \cdot w = 1`: Conway's elements $`\mathcal{K}_1` and $`\mathcal{K}_2` are distinct and differ
from the identity, by their values at the triple $`(1, 1, 1)`. -/
theorem natCard_tripleFour (hw : IsMulCentral w) (hw₂ : w * w = 1) :
    Nat.card (tripleFour w) = 4 := by
  have h₁ : tripleFourX w (1, 1, 1) = (-1, -w, w) := by
    rw [tripleFourX_apply hw hw₂, mul_one]
  have h₂ : tripleFourY w (1, 1, 1) = (w, -1, -w) := by
    rw [tripleFourY_apply hw hw₂, mul_one]
  rw [tripleFour_eq_closure_pair hw hw₂]
  refine Subgroup.natCard_closure_pair_of_commute_of_mul_self_eq_one
    (commute_tripleFourX_tripleFourY hw hw₂)
    (tripleFourX_mul_self hw hw₂) (tripleFourY_mul_self hw hw₂) (fun h ↦ ?_) (fun h ↦ ?_)
    (fun h ↦ ?_)
  · simpa [h₁] using Equiv.congr_fun h (1, 1, 1)
  · simpa [h₂] using Equiv.congr_fun h (1, 1, 1)
  · simpa [h₁, h₂] using Equiv.congr_fun h (1, 1, 1)

/-! ### The normalizer of the four-group -/

/-- *The triality normalizes the group $`K_0`*: conjugation by its inverse permutes Conway's
elements $`\mathcal{K}_1`, $`\mathcal{K}_2` and $`\mathcal{K}_3` cyclically. -/
theorem triality_mem_normalizer_tripleFour (w : CodeLoop θ) :
    triality ∈ Subgroup.normalizer
      (tripleFour w : Set (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))) := by
  rw [← inv_mem_iff]
  refine Subgroup.normalizer_le_normalizer_closure _ (Subgroup.mem_normalizer_fintype ?_)
  rintro _ (rfl | rfl | rfl)
  · rw [← MulAut.conj_apply, conj_triality_inv_tripleFourX]
    exact .inr (.inl rfl)
  · rw [← MulAut.conj_apply, conj_triality_inv_tripleFourY]
    exact .inr (.inr rfl)
  · rw [← MulAut.conj_apply, conj_triality_inv_tripleFourZ]
    exact .inl rfl

/-- A permutation of the triples of a code loop that commutes with Conway's elements
$`\mathcal{K}_1`, $`\mathcal{K}_2` and $`\mathcal{K}_3` normalizes the group $`K_0` that they
generate. -/
theorem mem_normalizer_tripleFour_of_commute
    {g : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)} (h₁ : Commute g (tripleFourX w))
    (h₂ : Commute g (tripleFourY w)) (h₃ : Commute g (tripleFourZ w)) :
    g ∈ Subgroup.normalizer
      (tripleFour w : Set (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))) :=
  Subgroup.normalizer_le_normalizer_closure _ (Subgroup.centralizer_le_normalizer _
    (Subgroup.mem_centralizer_iff.mpr <| by
      rintro _ (rfl | rfl | rfl)
      exacts [h₁.eq.symm, h₂.eq.symm, h₃.eq.symm]))

/-- *The maps $`x_d` normalize the group $`K_0`*, for a central element {lean}`w` of the code loop
with $`w \cdot w = 1`: they commute with Conway's elements $`\mathcal{K}_1`, $`\mathcal{K}_2` and
$`\mathcal{K}_3`. -/
theorem tripleX_mem_normalizer_tripleFour (hw : IsMulCentral w) (hw₂ : w * w = 1)
    (d : CodeLoop θ) :
    tripleX d ∈ Subgroup.normalizer
      (tripleFour w : Set (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))) := by
  have h₁ : Commute (tripleX d) (tripleFourX w) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourX_apply hw hw₂, ← hw.left_assoc, ← hw.left_comm]
  have h₂ : Commute (tripleX d) (tripleFourY w) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourY_apply hw hw₂, ← hw.left_assoc, ← hw.left_comm]
  have h₃ : Commute (tripleX d) (tripleFourZ w) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourZ_apply hw hw₂, ← hw.left_assoc, ← hw.left_comm]
  exact mem_normalizer_tripleFour_of_commute h₁ h₂ h₃

/-- *The even automorphisms normalize the group $`K_0`*: for a central element {lean}`w` of the code
loop with $`w \cdot w = 1`, an automorphism {lean}`f` of the loop that fixes $`-1` and {lean}`w`
commutes with Conway's elements $`\mathcal{K}_1`, $`\mathcal{K}_2` and $`\mathcal{K}_3`. -/
theorem tripleAut_mem_normalizer_tripleFour (hw : IsMulCentral w) (hw₂ : w * w = 1)
    {f : MulAut (CodeLoop θ)} (hf : f (-1) = -1) (hfw : f w = w) :
    tripleAut f ∈ Subgroup.normalizer
      (tripleFour w : Set (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))) := by
  have hneg := apply_neg_of_apply_neg_one f hf
  have h₁ : Commute (tripleAut f) (tripleFourX w) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourX_apply hw hw₂, hneg, hfw]
  have h₂ : Commute (tripleAut f) (tripleFourY w) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourY_apply hw hw₂, hneg, hfw]
  have h₃ : Commute (tripleAut f) (tripleFourZ w) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourZ_apply hw hw₂, hneg, hfw]
  exact mem_normalizer_tripleFour_of_commute h₁ h₂ h₃

/-- *The maps $`x_{\tau} \cdot \nu_f` of the odd automorphisms {lean}`f` normalize the group
$`K_0`*: for a central element {lean}`w` of the code loop with $`w \cdot w = 1` and an automorphism
{lean}`f` of the loop that fixes $`-1` and sends {lean}`w` to $`-w`, conjugation by
$`x_{\tau} \cdot \nu_f` fixes Conway's element $`\mathcal{K}_1` and exchanges $`\mathcal{K}_2` and
$`\mathcal{K}_3`. -/
theorem tripleSwap_mul_tripleAut_mem_normalizer_tripleFour (hw : IsMulCentral w)
    (hw₂ : w * w = 1) {f : MulAut (CodeLoop θ)} (hf : f (-1) = -1) (hfw : f w = -w) :
    tripleSwap * tripleAut f ∈ Subgroup.normalizer
      (tripleFour w : Set (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))) := by
  have hneg := apply_neg_of_apply_neg_one f hf
  have hc (x : CodeLoop θ) : x * w = w * x := (hw.comm x).eq.symm
  have h₁ : tripleSwap * tripleAut f * tripleFourX w =
      tripleFourX w * (tripleSwap * tripleAut f) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourX_apply hw hw₂, hneg, hfw, CodeLoop.mul_eq_one_iff_inv_eq.mp hw₂, hc]
  have h₂ : tripleSwap * tripleAut f * tripleFourY w =
      tripleFourZ w * (tripleSwap * tripleAut f) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourY_apply hw hw₂, tripleFourZ_apply hw hw₂, hneg, hfw,
      CodeLoop.mul_eq_one_iff_inv_eq.mp hw₂, hc]
  have h₃ : tripleSwap * tripleAut f * tripleFourZ w =
      tripleFourY w * (tripleSwap * tripleAut f) := Equiv.ext fun ⟨a, b, c⟩ ↦ by
    simp [tripleFourY_apply hw hw₂, tripleFourZ_apply hw hw₂, hneg, hfw,
      CodeLoop.mul_eq_one_iff_inv_eq.mp hw₂, hc]
  refine Subgroup.normalizer_le_normalizer_closure _ (Subgroup.mem_normalizer_fintype ?_)
  rintro _ (rfl | rfl | rfl)
  · rw [mul_inv_eq_of_eq_mul h₁]
    exact .inl rfl
  · rw [mul_inv_eq_of_eq_mul h₂]
    exact .inr (.inr rfl)
  · rw [mul_inv_eq_of_eq_mul h₃]
    exact .inr (.inl rfl)

/-- *The map $`x_{\tau}` does not normalize the group $`K_0`*, for a central element {lean}`w` of
the code loop with $`w \cdot w = 1` that does not lie above the zero codeword: the conjugate of
Conway's element $`\mathcal{K}_1` by $`x_{\tau}` sends the triple $`(1, 1, 1)` to $`(-1, w, -w)`,
which is not its image under an element of $`K_0`. -/
theorem tripleSwap_notMem_normalizer_tripleFour (hw : IsMulCentral w) (hw₂ : w * w = 1)
    (hw₀ : w.word ≠ 0) :
    tripleSwap ∉ Subgroup.normalizer
      (tripleFour w : Set (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))) := by
  intro h
  -- The conjugate of `𝒦₁` by `x_τ` would be one of the four elements of `K₀`.
  have hw₁ : w ≠ 1 ∧ w ≠ -1 := not_or.mp fun h ↦ hw₀ (word_eq_zero_iff.mpr h)
  have hval : (tripleSwap * tripleFourX w * tripleSwap⁻¹ : Equiv.Perm _) (1, 1, 1) =
      (-1, w, -w) := by
    simp [tripleFourX_apply hw hw₂, CodeLoop.mul_eq_one_iff_inv_eq.mp hw₂]
  obtain h | h | h | h := (mem_tripleFour_iff hw hw₂).mp
    ((Subgroup.mem_normalizer_iff.mp h _).mp (tripleFourX_mem_tripleFour w))
  all_goals rw [h] at hval
  · simp at hval
  · simp [tripleFourX_apply hw hw₂] at hval
  · simp [tripleFourY_apply hw hw₂, hw₁.2] at hval
  · simp [tripleFourZ_apply hw hw₂, hw₁.1] at hval

/-! ### The even subgroup -/

/-- *The group of the even triple maps of a code loop*: the normalizer of Conway's group $`K_0` of
an element {lean}`w` of the loop in the group of the triple maps of a subgroup {lean}`A` of
automorphisms of the loop. Suppose that {lean}`w` is central with $`w \cdot w = 1` and does not lie
above the zero codeword, that {lean}`A` contains the diagonal automorphisms, and that every element
of {lean}`A` fixes $`-1` and sends {lean}`w` to {lean}`w` or to $`-w`. Then its elements are the
products $`x_d \cdot y_e \cdot \nu_f \cdot \tau^m \cdot x_{\tau}^n` with $`f(w) = (-1)^n \cdot w`
({forward}`mem_tripleEvenGroup_iff`), and it has index two in the group of the triple maps
({forward}`relIndex_tripleEvenGroup_tripleGroup`). For the Parker loop, an element {lean}`w` above
the all-ones word and the standard automorphisms, these are the even elements of Seysen's group
$`\hat{N}`, which form Conway's group $`N` by Seysen's description of that group. -/
def tripleEvenGroup (A : Subgroup (MulAut (CodeLoop θ))) (w : CodeLoop θ) :
    Subgroup (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)) :=
  tripleGroup A ⊓ Subgroup.normalizer (tripleFour w : Set _)

/-- The group of the even triple maps is the intersection of the group of the triple maps with
the normalizer of the group $`K_0`. -/
theorem tripleEvenGroup_def (A : Subgroup (MulAut (CodeLoop θ))) (w : CodeLoop θ) :
    tripleEvenGroup A w = tripleGroup A ⊓ Subgroup.normalizer (tripleFour w : Set _) := (rfl)

/-- The group of the even triple maps is contained in the group of the triple maps. -/
theorem tripleEvenGroup_le_tripleGroup (A : Subgroup (MulAut (CodeLoop θ))) (w : CodeLoop θ) :
    tripleEvenGroup A w ≤ tripleGroup A :=
  inf_le_left

/-- The group of the even triple maps normalizes the group $`K_0`. -/
theorem tripleEvenGroup_le_normalizer_tripleFour (A : Subgroup (MulAut (CodeLoop θ)))
    (w : CodeLoop θ) :
    tripleEvenGroup A w ≤ Subgroup.normalizer
      (tripleFour w : Set (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))) :=
  inf_le_right

/-- The group $`K_0` is contained in the group of the even triple maps. -/
theorem tripleFour_le_tripleEvenGroup (A : Subgroup (MulAut (CodeLoop θ))) (w : CodeLoop θ) :
    tripleFour w ≤ tripleEvenGroup A w :=
  le_inf ((tripleFour_le_tripleKernel A w).trans (tripleKernel_le_tripleGroup A))
    Subgroup.le_normalizer

/-- *The group $`K_0` is normal in the group of the even triple maps* of a code loop. For the
Parker loop the quotient is Conway's group $`N_0`. -/
instance normal_tripleFour_subgroupOf_tripleEvenGroup (A : Subgroup (MulAut (CodeLoop θ)))
    (w : CodeLoop θ) : ((tripleFour w).subgroupOf (tripleEvenGroup A w)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (tripleFour_le_tripleEvenGroup A w)).mpr
    (tripleEvenGroup_le_normalizer_tripleFour A w)

/-- The triality belongs to the group of the even triple maps. -/
theorem triality_mem_tripleEvenGroup (A : Subgroup (MulAut (CodeLoop θ))) (w : CodeLoop θ) :
    triality ∈ tripleEvenGroup A w :=
  ⟨triality_mem_tripleGroup A, triality_mem_normalizer_tripleFour w⟩

/-- The map $`x_d` belongs to the group of the even triple maps, for a central element {lean}`w` of
the code loop with $`w \cdot w = 1`. -/
theorem tripleX_mem_tripleEvenGroup (A : Subgroup (MulAut (CodeLoop θ))) (hw : IsMulCentral w)
    (hw₂ : w * w = 1) (d : CodeLoop θ) : tripleX d ∈ tripleEvenGroup A w :=
  ⟨tripleX_mem_tripleGroup A d, tripleX_mem_normalizer_tripleFour hw hw₂ d⟩

/-- The map $`y_d` belongs to the group of the even triple maps, for a central element {lean}`w` of
the code loop with $`w \cdot w = 1`: it is the conjugate of $`x_d` by the inverse of the triality.
-/
theorem tripleY_mem_tripleEvenGroup (A : Subgroup (MulAut (CodeLoop θ))) (hw : IsMulCentral w)
    (hw₂ : w * w = 1) (d : CodeLoop θ) : tripleY d ∈ tripleEvenGroup A w := by
  rw [← conj_triality_inv_tripleX, MulAut.conj_apply]
  exact mul_mem (mul_mem (inv_mem (triality_mem_tripleEvenGroup A w))
    (tripleX_mem_tripleEvenGroup A hw hw₂ d)) (inv_mem (inv_mem (triality_mem_tripleEvenGroup A w)))

/-- The map $`z_d` belongs to the group of the even triple maps, for a central element {lean}`w` of
the code loop with $`w \cdot w = 1`: it is the conjugate of $`y_d` by the inverse of the triality.
-/
theorem tripleZ_mem_tripleEvenGroup (A : Subgroup (MulAut (CodeLoop θ))) (hw : IsMulCentral w)
    (hw₂ : w * w = 1) (d : CodeLoop θ) : tripleZ d ∈ tripleEvenGroup A w := by
  rw [← conj_triality_inv_tripleY, MulAut.conj_apply]
  exact mul_mem (mul_mem (inv_mem (triality_mem_tripleEvenGroup A w))
    (tripleY_mem_tripleEvenGroup A hw hw₂ d)) (inv_mem (inv_mem (triality_mem_tripleEvenGroup A w)))

/-- *The even automorphisms belong to the group of the even triple maps*: for a central element
{lean}`w` of the code loop with $`w \cdot w = 1`, the map $`\nu_f` of an automorphism {lean}`f` in
{lean}`A` that fixes $`-1` and {lean}`w` belongs to the group. -/
theorem tripleAut_mem_tripleEvenGroup (hw : IsMulCentral w) (hw₂ : w * w = 1)
    {f : MulAut (CodeLoop θ)} (hf : f ∈ A) (hf₁ : f (-1) = -1) (hfw : f w = w) :
    tripleAut f ∈ tripleEvenGroup A w :=
  ⟨tripleAut_mem_tripleGroup hf, tripleAut_mem_normalizer_tripleFour hw hw₂ hf₁ hfw⟩

/-- *The maps $`x_{\tau} \cdot \nu_f` of the odd automorphisms belong to the group of the even
triple maps*: for a central element {lean}`w` of the code loop with $`w \cdot w = 1`, the map
$`x_{\tau} \cdot \nu_f` of an automorphism {lean}`f` in {lean}`A` that fixes $`-1` and sends
{lean}`w` to $`-w` belongs to the group. For the Parker loop these are Conway's elements $`x_{\pi}`
of the odd automorphisms $`\pi`. -/
theorem tripleSwap_mul_tripleAut_mem_tripleEvenGroup (hw : IsMulCentral w) (hw₂ : w * w = 1)
    {f : MulAut (CodeLoop θ)} (hf : f ∈ A) (hf₁ : f (-1) = -1) (hfw : f w = -w) :
    tripleSwap * tripleAut f ∈ tripleEvenGroup A w :=
  ⟨mul_mem (tripleSwap_mem_tripleGroup A) (tripleAut_mem_tripleGroup hf),
    tripleSwap_mul_tripleAut_mem_normalizer_tripleFour hw hw₂ hf₁ hfw⟩

/-- The map $`x_{\tau}` does not belong to the group of the even triple maps, for a central element
{lean}`w` of the code loop with $`w \cdot w = 1` that does not lie above the zero codeword. -/
theorem tripleSwap_notMem_tripleEvenGroup (A : Subgroup (MulAut (CodeLoop θ)))
    (hw : IsMulCentral w) (hw₂ : w * w = 1) (hw₀ : w.word ≠ 0) : tripleSwap ∉ tripleEvenGroup A w :=
  fun h ↦ tripleSwap_notMem_normalizer_tripleFour hw hw₂ hw₀
    (tripleEvenGroup_le_normalizer_tripleFour A w h)

/-- *The group $`K_0` is not normal in the group of the triple maps*, for a central element
{lean}`w` of the code loop with $`w \cdot w = 1` that does not lie above the zero codeword: the map
$`x_{\tau}` does not normalize it. -/
theorem not_tripleGroup_le_normalizer_tripleFour (A : Subgroup (MulAut (CodeLoop θ)))
    (hw : IsMulCentral w) (hw₂ : w * w = 1) (hw₀ : w.word ≠ 0) :
    ¬ tripleGroup A ≤ Subgroup.normalizer
      (tripleFour w : Set (Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ))) :=
  fun h ↦ tripleSwap_notMem_normalizer_tripleFour hw hw₂ hw₀ (h (tripleSwap_mem_tripleGroup A))

/-- *The parity criterion for the even triple maps*: let {lean}`w` be a central element of a code
loop with $`w \cdot w = 1` that does not lie above the zero codeword, and let {lean}`f` be an
automorphism in {lean}`A` that fixes $`-1` and sends {lean}`w` to {lean}`w` or to $`-w`. For
$`n < 2` the product $`x_d \cdot y_e \cdot \nu_f \cdot \tau^m \cdot x_{\tau}^n` belongs to the group
of the even triple maps if and only if $`f(w) = (-1)^n \cdot w`. -/
theorem tripleGroup_normalForm_mem_tripleEvenGroup_iff (hw : IsMulCentral w) (hw₂ : w * w = 1)
    (hw₀ : w.word ≠ 0) (d e : CodeLoop θ) {f : MulAut (CodeLoop θ)} (hf : f ∈ A)
    (hf₁ : f (-1) = -1) (hfw : f w = w ∨ f w = -w) (m : ℕ) {n : ℕ} (hn : n < 2) :
    tripleX d * tripleY e * tripleAut f * triality ^ m * tripleSwap ^ n ∈ tripleEvenGroup A w ↔
      f w = ofSign n * w := by
  -- The factors `x_d`, `y_e` and `τ ^ m` are even, so only `ν_f * x_τ ^ n` matters.
  have hxy : tripleX d * tripleY e * triality ^ m ∈ tripleEvenGroup A w :=
    mul_mem (mul_mem (tripleX_mem_tripleEvenGroup A hw hw₂ d)
      (tripleY_mem_tripleEvenGroup A hw hw₂ e)) (pow_mem (triality_mem_tripleEvenGroup A w) m)
  have hreorder : tripleX d * tripleY e * tripleAut f * triality ^ m * tripleSwap ^ n =
      tripleX d * tripleY e * triality ^ m * (tripleAut f * tripleSwap ^ n) := by
    rw [mul_assoc (tripleX d * tripleY e), ((commute_tripleAut_triality f).pow_right m).eq]
    simp only [mul_assoc]
  have hswap := tripleSwap_notMem_tripleEvenGroup A hw hw₂ hw₀
  rw [hreorder, Subgroup.mul_mem_cancel_left _ hxy]
  interval_cases n
  · rw [pow_zero, mul_one, Nat.cast_zero, ofSign_zero, one_mul]
    refine ⟨fun h ↦ hfw.resolve_right fun h' ↦ hswap ?_,
      tripleAut_mem_tripleEvenGroup hw hw₂ hf hf₁⟩
    -- If `f` were odd, then `x_τ = (x_τ * ν_f) * ν_f⁻¹` would be even.
    have h₁ := mul_mem (tripleSwap_mul_tripleAut_mem_tripleEvenGroup hw hw₂ hf hf₁ h') (inv_mem h)
    rwa [mul_inv_cancel_right] at h₁
  · rw [pow_one, Nat.cast_one, ofSign_one, neg_one_mul, (commute_tripleAut_tripleSwap f).eq]
    refine ⟨fun h ↦ hfw.resolve_left fun h' ↦ hswap ?_,
      tripleSwap_mul_tripleAut_mem_tripleEvenGroup hw hw₂ hf hf₁⟩
    -- If `f` were even, then `x_τ = (x_τ * ν_f) * ν_f⁻¹` would be even.
    have h₁ := mul_mem h (inv_mem (tripleAut_mem_tripleEvenGroup hw hw₂ hf hf₁ h'))
    rwa [mul_inv_cancel_right] at h₁

/-- *The elements of the group of the even triple maps of a code loop*: let {lean}`w` be a central
element of the loop with $`w \cdot w = 1` that does not lie above the zero codeword, and let
{lean}`A` be a group of automorphisms of the loop that contains the diagonal automorphisms and whose
elements fix $`-1` and send {lean}`w` to {lean}`w` or to $`-w`. The elements of the group are the
products $`x_d \cdot y_e \cdot \nu_f \cdot \tau^m \cdot x_{\tau}^n` with $`d`, $`e` in the loop,
$`f` in {lean}`A`, $`m < 3`, $`n < 2` and $`f(w) = (-1)^n \cdot w`. -/
theorem mem_tripleEvenGroup_iff (hw : IsMulCentral w) (hw₂ : w * w = 1) (hw₀ : w.word ≠ 0)
    (hA : (diagonalAut θ).range ≤ A) (hsign : ∀ f ∈ A, f (-1) = -1)
    (hwA : ∀ f ∈ A, f w = w ∨ f w = -w)
    {g : Equiv.Perm (CodeLoop θ × CodeLoop θ × CodeLoop θ)} :
    g ∈ tripleEvenGroup A w ↔ ∃ d e, ∃ f ∈ A, ∃ m < 3, ∃ n < 2, f w = ofSign (n : ℕ) * w ∧
      g = tripleX d * tripleY e * tripleAut f * triality ^ m * tripleSwap ^ n := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨d, e, f, hf, m, hm, n, hn, rfl⟩ :=
      (mem_tripleGroup_iff hA).mp (tripleEvenGroup_le_tripleGroup A w hg)
    exact ⟨d, e, f, hf, m, hm, n, hn, (tripleGroup_normalForm_mem_tripleEvenGroup_iff hw hw₂ hw₀
      d e hf (hsign f hf) (hwA f hf) m hn).mp hg, rfl⟩
  · rintro ⟨d, e, f, hf, m, -, n, hn, hfw, rfl⟩
    exact (tripleGroup_normalForm_mem_tripleEvenGroup_iff hw hw₂ hw₀ d e hf (hsign f hf)
      (hwA f hf) m hn).mpr hfw

/-- *The group of the even triple maps has index two in the group of the triple maps* of a code
loop: let {lean}`w` be a central element of the loop with $`w \cdot w = 1` that does not lie above
the zero codeword, and let {lean}`A` be a group of automorphisms of the loop that contains the
diagonal automorphisms and whose elements fix $`-1` and send {lean}`w` to {lean}`w` or to $`-w`.
Then exactly one of $`g` and $`g \cdot x_{\tau}` is even, for every element $`g` of
{lean}`tripleGroup A`. -/
theorem relIndex_tripleEvenGroup_tripleGroup (hw : IsMulCentral w) (hw₂ : w * w = 1)
    (hw₀ : w.word ≠ 0) (hA : (diagonalAut θ).range ≤ A) (hsign : ∀ f ∈ A, f (-1) = -1)
    (hwA : ∀ f ∈ A, f w = w ∨ f w = -w) :
    (tripleEvenGroup A w).relIndex (tripleGroup A) = 2 := by
  refine Subgroup.relIndex_eq_two_iff.mpr ⟨tripleSwap, tripleSwap_mem_tripleGroup A, fun g hg ↦ ?_⟩
  obtain ⟨d, e, f, hf, m, -, n, hn, rfl⟩ := (mem_tripleGroup_iff hA).mp hg
  -- The parity criterion for the two values of the exponent of `x_τ`.
  have key {n : ℕ} (hn : n < 2) := tripleGroup_normalForm_mem_tripleEvenGroup_iff hw hw₂ hw₀
    d e hf (hsign f hf) (hwA f hf) m hn
  have h₀ : tripleX d * tripleY e * tripleAut f * triality ^ m ∈ tripleEvenGroup A w ↔
      f w = w := by
    simpa using key (n := 0) (by norm_num)
  have h₁ : tripleX d * tripleY e * tripleAut f * triality ^ m * tripleSwap ∈
      tripleEvenGroup A w ↔ f w = -w := by
    simpa [ofSign_one] using key (n := 1) (by norm_num)
  interval_cases n
  · rw [pow_zero, mul_one, h₀, h₁]
    obtain h | h := hwA f hf <;> simp [Xor, h]
  · rw [pow_one, mul_assoc _ tripleSwap tripleSwap, tripleSwap_mul_tripleSwap, mul_one, h₁, h₀]
    obtain h | h := hwA f hf <;> simp [Xor, h]

/-- *The order of the group of the even triple maps of a code loop* $`P` is
$`|P|^2 \cdot |A| \cdot 3`: here {lean}`w` is a central element of the loop with $`w \cdot w = 1`
that does not lie above the zero codeword, and {lean}`A` is a group of automorphisms of the loop
that contains the diagonal automorphisms and whose elements fix $`-1` and send {lean}`w` to
{lean}`w` or to $`-w`. -/
theorem natCard_tripleEvenGroup (hw : IsMulCentral w) (hw₂ : w * w = 1) (hw₀ : w.word ≠ 0)
    (hA : (diagonalAut θ).range ≤ A) (hsign : ∀ f ∈ A, f (-1) = -1)
    (hwA : ∀ f ∈ A, f w = w ∨ f w = -w) :
    Nat.card (tripleEvenGroup A w) = Nat.card (CodeLoop θ) ^ 2 * Nat.card A * 3 := by
  have h := Subgroup.relIndex_mul_card (tripleEvenGroup A w) (tripleGroup A)
  rw [inf_of_le_left (tripleEvenGroup_le_tripleGroup A w),
    relIndex_tripleEvenGroup_tripleGroup hw hw₂ hw₀ hA hsign hwA, natCard_tripleGroup hA] at h
  omega

/-- *The index of the group $`K_0` in the group of the even triple maps* of a code loop of a code
{lean}`C` is $`|C|^2 \cdot |A| \cdot 3`: here {lean}`w` is a central element of the loop with
$`w \cdot w = 1` that does not lie above the zero codeword, and {lean}`A` is a group of
automorphisms of the loop that contains the diagonal automorphisms and whose elements fix $`-1` and
send {lean}`w` to {lean}`w` or to $`-w`. This is the order of the quotient by $`K_0`, which for the
Parker loop is Conway's group $`N_0`. -/
theorem relIndex_tripleFour_tripleEvenGroup (hw : IsMulCentral w) (hw₂ : w * w = 1)
    (hw₀ : w.word ≠ 0) (hA : (diagonalAut θ).range ≤ A) (hsign : ∀ f ∈ A, f (-1) = -1)
    (hwA : ∀ f ∈ A, f w = w ∨ f w = -w) :
    (tripleFour w).relIndex (tripleEvenGroup A w) = Nat.card C ^ 2 * Nat.card A * 3 := by
  have h := Subgroup.relIndex_mul_card (tripleFour w) (tripleEvenGroup A w)
  rw [inf_of_le_left (tripleFour_le_tripleEvenGroup A w), natCard_tripleFour hw hw₂,
    natCard_tripleEvenGroup hw hw₂ hw₀ hA hsign hwA, natCard θ] at h
  refine Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) (h.trans ?_)
  ring

end CodeLoop

end TauCeti.BinaryCode
