/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction

import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.Abelian
import TauCeti.CategoryTheory.Abelian.Images
import TauCeti.CategoryTheory.ObjectProperty.ContainsZero
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler--Poincaré for finitely supported complexes of arbitrary shape

Let $`C` be an abelian category, $`c : \operatorname{ComplexShape}(\iota)` a complex shape equipped
with alternating signs ({name}`ComplexShape.EulerCharSigns`), and
$`K : \operatorname{HomologicalComplex}(C, c)` a complex whose terms vanish outside a finite set
$`s : \operatorname{Finset}(\iota)`. Suppose $`P : \operatorname{ObjectProperty}(C)` contains a zero
object and is closed under kernels and cokernels (for instance, a weak Serre class or a Serre
class), every term {name}`HomologicalComplex.X` of $`K` at $`i` for $`i \in s` lies in $`P`, and
$`v : C \to G` is a function into an abelian group that is additive on short exact sequences whose
terms lie in $`P`.

This file proves the general Euler--Poincaré identity
({forward}`HomologicalComplex.sum_χ_smul_X_eq_sum_χ_smul_homology`):

$$`\sum_{i \in s} \chi_c(i) \cdot v(X_i(K)) = \sum_{i \in s} \chi_c(i) \cdot v(H_i(K)).`

The argument needs neither closure of $`P` under extensions nor any order or direct-sum regrouping
on the index type $`\iota`. At each index $`i`, the two canonical short exact sequences
$`0 \longrightarrow \ker g \longrightarrow X_2 \longrightarrow \operatorname{coim}(g) \longrightarrow 0`
and $`0 \longrightarrow im f \longrightarrow \ker g \longrightarrow H \longrightarrow 0` for
{name}`HomologicalComplex.sc` of $`K` at $`i` stay inside $`P` and yield
$`v(X_i(K)) = v(H_i(K)) + v(\operatorname{im}(d_{\operatorname{prev}(i), i})) + v(\operatorname{im}(d_{i, \operatorname{next}(i)}))`
({name}`CategoryTheory.ShortComplex.additive_X₂_eq_homology_add_image_add_image`). Weighting by
{name}`ComplexShape.χ` of $`c` at $`i` and summing over $`i \in s`, each relation
{name}`ComplexShape.Rel` of $`c` between $`i` and $`j` appears once from $`i` with sign
{name}`ComplexShape.χ` of $`c` at $`i` and once from $`j` with sign $`\chi_c(j) = -\chi_c(i)`, so
all boundary terms cancel pairwise.

Specializing to $`P = \top` yields the identity for any {name}`TauCeti.AbelianK0.AdditiveInvariant`
({forward}`HomologicalComplex.sum_χ_smul_obj_X_eq_sum_χ_smul_obj_homology`). For the specialization
to {name}`ModuleCat` Euler characteristics, see
{module -checked}`TauCeti.Algebra.Homology.EulerCharacteristic.Finite`.

## References

* Stacks Project, Tag 02MO (weak Serre subcategories) and Tag 0754 (characterisation by kernels,
  cokernels and extensions).
* Charles A. Weibel, _An Introduction to Homological Algebra_, Sections 1.3 and 1.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

private lemma sum_χ_smul_abelianImage_d_add_eq_zero [c.EulerCharSigns]
    (K : HomologicalComplex C c) {P : ObjectProperty C} [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] {G : Type*} [AddCommGroup G] {v : C → G}
    (hv : P.IsAdditiveOn v) (s : Finset ι) :
    (∑ i ∈ s, ∑ j ∈ s, (c.χ i : ℤ) • v (Abelian.image (K.d i j))) +
      (∑ j ∈ s, ∑ i ∈ s, (c.χ j : ℤ) • v (Abelian.image (K.d i j))) = 0 := by
  classical
  rw [Finset.sum_comm (s := s) (t := s) (f := fun j i ↦
      (c.χ j : ℤ) • v (Abelian.image (K.d i j))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hrel : c.Rel i j
  · simp only [c.χ_next hrel, Units.val_neg, neg_smul, add_neg_cancel]
  · simp [hv.eq_zero_of_isZero (K.isZero_abelianImage_d_of_not_rel hrel)]

/-- *Euler--Poincaré for a finitely supported complex of arbitrary shape.* Let {lean}`c` be a
complex shape with alternating signs ({name}`ComplexShape.EulerCharSigns`),
{lean}`K : HomologicalComplex C c` a complex vanishing outside a finite set {lean}`s`, and {lean}`P`
a property containing zero and closed under kernels and cokernels such that
{name}`HomologicalComplex.X` of $`K` at $`i` lies in {lean}`P` for every $`i \in s`. Then for any
function $`v : C \to G` into an abelian group that is additive on short exact sequences in
{lean}`P`,

```leanTerm
∑ i ∈ s, (c.χ i : ℤ) • v (K.X i) = ∑ i ∈ s, (c.χ i : ℤ) • v (K.homology i)
``` -/
theorem sum_χ_smul_X_eq_sum_χ_smul_homology [c.EulerCharSigns]
    (K : HomologicalComplex C c) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    {G : Type*} [AddCommGroup G] (v : C → G) (hv : P.IsAdditiveOn v)
    (s : Finset ι) (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) (hsP : ∀ i ∈ s, P (K.X i)) :
    ∑ i ∈ s, (c.χ i : ℤ) • v (K.X i) =
      ∑ i ∈ s, (c.χ i : ℤ) • v (K.homology i) := by
  have hP := P.prop_of_mem_or_isZero hs hsP
  have hX (i : ι) : v (K.X i) =
      v (K.homology i) + v (Abelian.image (K.d (c.prev i) i)) +
        v (Abelian.image (K.d i (c.next i))) :=
    (K.sc i).additive_X₂_eq_homology_add_image_add_image P v hv (hP _) (hP _) (hP _)
  have hout (i : ι) :
      v (Abelian.image (K.d i (c.next i))) = ∑ j ∈ s, v (Abelian.image (K.d i j)) :=
    hv.eq_sum_of_isZero s (fun j ↦ Abelian.image (K.d i j)) (c.next i)
      (fun _ _ hne ↦ K.isZero_abelianImage_d_of_not_rel fun h ↦ hne (c.next_eq' h).symm)
      (fun hmem ↦ TauCeti.Abelian.isZero_abelianImage_of_isZero_tgt _ (hs _ hmem))
  have hin (j : ι) :
      v (Abelian.image (K.d (c.prev j) j)) = ∑ i ∈ s, v (Abelian.image (K.d i j)) :=
    hv.eq_sum_of_isZero s (fun i ↦ Abelian.image (K.d i j)) (c.prev j)
      (fun _ _ hne ↦ K.isZero_abelianImage_d_of_not_rel fun h ↦ hne (c.prev_eq' h).symm)
      (fun hmem ↦ TauCeti.Abelian.isZero_abelianImage_of_isZero_src _ (hs _ hmem))
  calc ∑ i ∈ s, (c.χ i : ℤ) • v (K.X i)
      = ∑ i ∈ s, ((c.χ i : ℤ) • v (K.homology i) +
          (c.χ i : ℤ) • v (Abelian.image (K.d i (c.next i))) +
          (c.χ i : ℤ) • v (Abelian.image (K.d (c.prev i) i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hX i, smul_add, smul_add]
        abel
    _ = ∑ i ∈ s, (c.χ i : ℤ) • v (K.homology i) +
        (∑ i ∈ s, ∑ j ∈ s, (c.χ i : ℤ) • v (Abelian.image (K.d i j))) +
        (∑ j ∈ s, ∑ i ∈ s, (c.χ j : ℤ) • v (Abelian.image (K.d i j))) := by
        simp only [Finset.sum_add_distrib, hout, hin, Finset.smul_sum]
    _ = ∑ i ∈ s, (c.χ i : ℤ) • v (K.homology i) := by
        rw [add_assoc, sum_χ_smul_abelianImage_d_add_eq_zero K hv s, add_zero]

/-- *Euler--Poincaré for an additive invariant on a finitely supported complex of arbitrary
shape.* This is the specialization of {name}`HomologicalComplex.sum_χ_smul_X_eq_sum_χ_smul_homology`
to $`P = \top`. -/
theorem sum_χ_smul_obj_X_eq_sum_χ_smul_obj_homology [c.EulerCharSigns]
    (K : HomologicalComplex C c) {G : Type*} [AddCommGroup G]
    (v : TauCeti.AbelianK0.AdditiveInvariant C G)
    (s : Finset ι) (hs : ∀ i : ι, i ∉ s → IsZero (K.X i)) :
    ∑ i ∈ s, (c.χ i : ℤ) • v.obj (K.X i) =
      ∑ i ∈ s, (c.χ i : ℤ) • v.obj (K.homology i) :=
  K.sum_χ_smul_X_eq_sum_χ_smul_homology ⊤ v.obj (v.isAdditiveOn ⊤) s hs (fun _ _ ↦ trivial)

end Abelian

end HomologicalComplex
