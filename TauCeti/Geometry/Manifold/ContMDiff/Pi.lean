/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth maps between finite products of manifolds

On finite products $`\forall i, M(i)` of charted spaces, modelled on {name}`ModelWithCorners.pi`
applied to $`I`, this file records two smoothness results:

* a finite product of $`C^n` maps is $`C^n` ({forward}`ContMDiff.piMap`), the finite-product
  analogue of Mathlib's {name}`ContMDiff.prodMap`;
* the coordinate insertion {name}`Function.update` of $`x` and $`i`, a map
  $`M(i) \to \forall j, M(j)`, the inclusion of the coordinate fiber through $`x`, is $`C^n`
  ({forward}`TauCeti.contMDiff_update`).

It also records that a family of maps which is a $`C^n` map at one index and zero at the others is
$`C^n` at every index ({forward}`ContMDiff.piSingle_apply`), as are the uncurried members of such a
family of two-variable maps ({forward}`ContMDiff.uncurry_piSingle_apply`). Joining two $`C^n`
families indexed by $`\iota` and $`\kappa` with {name}`Sum.elim` gives a $`C^n` family indexed by
$`\iota \oplus \kappa` ({forward}`ContMDiffAt.sumElim_pi`, {forward}`ContMDiff.sumElim_pi`).
Appending a $`C^n` component to a $`C^n` family of maps into normed spaces with {name}`Fin.snoc`
gives a $`C^n` family ({forward}`ContMDiffAt.finSnoc`, {forward}`ContMDiff.finSnoc`), forgetting the
last component with {name}`Fin.init` is $`C^n` ({forward}`TauCeti.contMDiff_finInit`), and taking
the dot product of two $`C^n` maps into $`\iota \to R` gives a $`C^n` map into $`R`
({forward}`ContMDiffWithinAt.dotProduct`, {forward}`ContMDiffAt.dotProduct`,
{forward}`ContMDiffOn.dotProduct`, {forward}`ContMDiff.dotProduct`).

## Main results

* {forward}`ContMDiff.piMap`: a finite product of $`C^n` maps is $`C^n`.
* {forward}`TauCeti.contMDiff_update`: a coordinate insertion is $`C^n`.
* {forward}`ContMDiff.piSingle_apply`: the members of {name}`Pi.single` of $`i` and $`f` are
  $`C^n` when $`f` is.
* {forward}`ContMDiff.uncurry_piSingle_apply`: the uncurried members of {name}`Pi.single` of $`i`
  and $`f` are $`C^n` when $`\operatorname{uncurry}(f)` is.
* {forward}`ContMDiffAt.sumElim_pi`, {forward}`ContMDiff.sumElim_pi`: joining two $`C^n` families
  with {name}`Sum.elim`.
* {forward}`ContMDiffAt.finSnoc`, {forward}`ContMDiff.finSnoc`: appending a $`C^n` component with
  {name}`Fin.snoc`.
* {forward}`TauCeti.contMDiff_finInit`: forgetting the last component with {name}`Fin.init`.
* {forward}`ContMDiffWithinAt.dotProduct`, {forward}`ContMDiffAt.dotProduct`,
  {forward}`ContMDiffOn.dotProduct`, {forward}`ContMDiff.dotProduct`: the dot product of two $`C^n`
  maps into $`\iota \to R` is $`C^n`.
-/

public section

open Function
open scoped ContDiff Manifold

section DotProduct

variable {𝕜 E H M R ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedRing R] [NormedAlgebra 𝕜 R] [Fintype ι] {n : WithTop ℕ∞} {s : Set M} {x : M}
  {f g : M → ι → R}

/-- The dot product of two maps into $`\iota \to R` that are $`C^n` within {lean}`s` at {lean}`x` is
$`C^n` within {lean}`s` at {lean}`x`. -/
theorem ContMDiffWithinAt.dotProduct (hf : ContMDiffWithinAt I 𝓘(𝕜, ι → R) n f s x)
    (hg : ContMDiffWithinAt I 𝓘(𝕜, ι → R) n g s x) :
    ContMDiffWithinAt I 𝓘(𝕜, R) n (fun y ↦ f y ⬝ᵥ g y) s x :=
  ContMDiffWithinAt.sum fun i _ ↦
    (contDiff_mul (𝕜 := 𝕜) (𝔸 := R)).comp_contMDiffWithinAt
      ((contMDiffWithinAt_pi_module_iff.1 hf i).prodMk_space
        (contMDiffWithinAt_pi_module_iff.1 hg i))

/-- The dot product of two maps into $`\iota \to R` that are $`C^n` at {lean}`x` is $`C^n` at
{lean}`x`. -/
nonrec theorem ContMDiffAt.dotProduct (hf : ContMDiffAt I 𝓘(𝕜, ι → R) n f x)
    (hg : ContMDiffAt I 𝓘(𝕜, ι → R) n g x) :
    ContMDiffAt I 𝓘(𝕜, R) n (fun y ↦ f y ⬝ᵥ g y) x :=
  hf.dotProduct hg

/-- The dot product of two maps into $`\iota \to R` that are $`C^n` on {lean}`s` is $`C^n` on
{lean}`s`. -/
theorem ContMDiffOn.dotProduct (hf : ContMDiffOn I 𝓘(𝕜, ι → R) n f s)
    (hg : ContMDiffOn I 𝓘(𝕜, ι → R) n g s) :
    ContMDiffOn I 𝓘(𝕜, R) n (fun y ↦ f y ⬝ᵥ g y) s :=
  fun y hy ↦ (hf y hy).dotProduct (hg y hy)

/-- The dot product of two $`C^n` maps into $`\iota \to R` is $`C^n`. -/
theorem ContMDiff.dotProduct (hf : ContMDiff I 𝓘(𝕜, ι → R) n f)
    (hg : ContMDiff I 𝓘(𝕜, ι → R) n g) :
    ContMDiff I 𝓘(𝕜, R) n (fun y ↦ f y ⬝ᵥ g y) :=
  fun y ↦ (hf y).dotProduct (hg y)

end DotProduct

section FinSnoc

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ} {E' : Fin (k + 1) → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace 𝕜 (E' i)]
  {F : M → ∀ j : Fin k, E' j.castSucc} {g : M → E' (Fin.last k)}

/-- Appending a $`C^n` component {lean}`g` to a $`C^n` family {lean}`F` with {name}`Fin.snoc` gives
a $`C^n` family. -/
theorem ContMDiffAt.finSnoc {n : WithTop ℕ∞} {x : M}
    (hF : ContMDiffAt I 𝓘(𝕜, ∀ j : Fin k, E' j.castSucc) n F x)
    (hg : ContMDiffAt I 𝓘(𝕜, E' (Fin.last k)) n g x) :
    ContMDiffAt I 𝓘(𝕜, ∀ i, E' i) n (fun y ↦ Fin.snoc (α := E') (F y) (g y)) x := by
  refine contMDiffAt_pi_module_iff.2 fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simpa using hg
  | cast j => simpa using contMDiffAt_pi_module_iff.1 hF j

/-- Appending a $`C^n` component {lean}`g` to a $`C^n` family {lean}`F` with {name}`Fin.snoc` gives
a $`C^n` family. -/
theorem ContMDiff.finSnoc {n : WithTop ℕ∞} (hF : ContMDiff I 𝓘(𝕜, ∀ j : Fin k, E' j.castSucc) n F)
    (hg : ContMDiff I 𝓘(𝕜, E' (Fin.last k)) n g) :
    ContMDiff I 𝓘(𝕜, ∀ i, E' i) n (fun y ↦ Fin.snoc (α := E') (F y) (g y)) :=
  fun x ↦ (hF x).finSnoc (hg x)

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] in
/-- Forgetting the last component with {name}`Fin.init` is $`C^n`. -/
theorem TauCeti.contMDiff_finInit {n : WithTop ℕ∞} :
    ContMDiff 𝓘(𝕜, ∀ i, E' i) 𝓘(𝕜, ∀ j : Fin k, E' j.castSucc) n (Fin.init (α := E')) :=
  contMDiff_iff_contDiff.2 (contDiff_pi.2 fun j ↦ contDiff_pi.1 contDiff_id j.castSucc)

end FinSnoc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners 𝕜 (E i) (H i)}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  {n : WithTop ℕ∞}

/-- A finite product of $`C^n` maps between manifolds is $`C^n`. -/
theorem ContMDiff.piMap {E' : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace 𝕜 (E' i)] {H' : ι → Type*}
    [∀ i, TopologicalSpace (H' i)] {I' : ∀ i, ModelWithCorners 𝕜 (E' i) (H' i)} {M' : ι → Type*}
    [∀ i, TopologicalSpace (M' i)] [∀ i, ChartedSpace (H' i) (M' i)] {f : ∀ i, M i → M' i}
    (hf : ∀ i, ContMDiff (I i) (I' i) n (f i)) :
    ContMDiff (ModelWithCorners.pi I) (ModelWithCorners.pi I') n (Pi.map f) :=
  contMDiff_pi_iff.2 fun i ↦ (hf i).comp contMDiff_apply

/-- The family which is a $`C^n` map {lean}`f` at the index {lean}`i` and zero at the other indices
is $`C^n` at every index. -/
theorem ContMDiff.piSingle_apply {κ : Type*} [DecidableEq κ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [Zero M'] {f : M → M'}
    (hf : ContMDiff I I' n f) (i j : κ) : ContMDiff I I' n ((Pi.single i f : κ → M → M') j) := by
  rcases eq_or_ne j i with rfl | h
  · simpa using hf
  · rw [Pi.single_eq_of_ne h]
    exact contMDiff_const

/-- If the uncurried map {lean}`uncurry f` is $`C^n`, then so is the uncurried map at every index of
the family which is {lean}`f` at the index {lean}`i` and zero at the other indices. -/
theorem ContMDiff.uncurry_piSingle_apply {κ : Type*} [DecidableEq κ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {X Y : Type*}
    [TopologicalSpace (X × Y)] [ChartedSpace H (X × Y)] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [Zero M'] {f : X → Y → M'}
    (hf : ContMDiff I I' n (uncurry f)) (i j : κ) :
    ContMDiff I I' n (uncurry ((Pi.single i f : κ → X → Y → M') j)) := by
  rw [Pi.apply_single (fun _ ↦ uncurry) (fun _ ↦ rfl) i f j]
  exact hf.piSingle_apply i j

section SumElim

variable {κ : Type*} [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] {f : M → ι → N} {g : M → κ → N}

/-- Joining two families $`f : M \to \iota \to N` and $`g : M \to \kappa \to N` that are $`C^n` at
{lean}`x` into one family indexed by $`\iota \oplus \kappa` with {name}`Sum.elim` gives a family
that is $`C^n` at {lean}`x`. -/
theorem ContMDiffAt.sumElim_pi {x : M}
    (hf : ContMDiffAt I (ModelWithCorners.pi fun _ : ι ↦ I') n f x)
    (hg : ContMDiffAt I (ModelWithCorners.pi fun _ : κ ↦ I') n g x) :
    ContMDiffAt I (ModelWithCorners.pi fun _ : ι ⊕ κ ↦ I') n (fun y ↦ Sum.elim (f y) (g y)) x :=
  contMDiffAt_pi_iff.2 fun
    | .inl i => contMDiffAt_pi_iff.1 hf i
    | .inr j => contMDiffAt_pi_iff.1 hg j

/-- Joining two $`C^n` families $`f : M \to \iota \to N` and $`g : M \to \kappa \to N` into one
family indexed by $`\iota \oplus \kappa` with {name}`Sum.elim` gives a $`C^n` family. -/
theorem ContMDiff.sumElim_pi (hf : ContMDiff I (ModelWithCorners.pi fun _ : ι ↦ I') n f)
    (hg : ContMDiff I (ModelWithCorners.pi fun _ : κ ↦ I') n g) :
    ContMDiff I (ModelWithCorners.pi fun _ : ι ⊕ κ ↦ I') n (fun y ↦ Sum.elim (f y) (g y)) :=
  fun x ↦ (hf x).sumElim_pi (hg x)

end SumElim

namespace TauCeti

variable [DecidableEq ι]

/-- The coordinate insertion {name}`Function.update` of $`x` and $`i`, a map
$`M(i) \to \forall j, M(j)`, the inclusion of the {lean}`i`-th coordinate fiber through {lean}`x`,
is $`C^n`. -/
theorem contMDiff_update (x : ∀ i, M i) (i : ι) :
    ContMDiff (I i) (ModelWithCorners.pi I) n (update x i) := by
  refine contMDiff_pi_iff.2 fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [update_self]
    exact contMDiff_id
  · simpa [hj] using contMDiff_const

end TauCeti
