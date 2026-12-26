/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Flat.LocalCriterion
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius on the completion of a local ring

Let $`R` be a Noetherian local ring of characteristic $`p` and let $`\hat{R}` be its completion at
the maximal ideal $`\mathfrak{m}`. If the Frobenius endomorphism $`x \mapsto x^p` of $`R` is flat,
then so is the Frobenius endomorphism of $`\hat{R}`
({forward}`TauCeti.AdicCompletion.flat_frobenius`).

Frobenius commutes with the flat map $`R \to \hat{R}`, so $`\hat{R}` is flat over $`R` through
$`R \to \hat{R} \to \hat{R}`, the second map being Frobenius. Since $`\mathfrak{m} \hat{R}` is the
maximal ideal of $`\hat{R}`, flatness over the fibres
({name}`RingHom.Flat.of_comp_of_map_maximalIdeal_eq`) then makes Frobenius of $`\hat{R}` flat. No
finiteness of Frobenius is needed. This is the step that lets Kunz's characterization of regular
rings by flatness of Frobenius be checked on complete local rings, where Cohen's structure theorem
applies.

The completion of a Noetherian local ring is of characteristic $`p` by
{name}`AdicCompletion.expChar`, since the ring is Hausdorff for the adic topology of its maximal
ideal by Krull's intersection theorem.

## Main results

* {forward}`TauCeti.AdicCompletion.flat_frobenius`: if Frobenius of a Noetherian local ring is flat,
  so is Frobenius of its completion.

## References

* [Stacks Project, Tag 00MP](https://stacks.math.columbia.edu/tag/00MP), flatness over the fibres.
* B. Bhatt and P. Scholze, _Projectivity of the Witt vector affine Grassmannian_,
  Invent. Math. 209 (2017), proof of Corollary 11.35.
-/

public section

open IsLocalRing

namespace TauCeti.AdicCompletion

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (p : ℕ) [ExpChar R p]

/-- *Frobenius flatness passes to the completion.* If the Frobenius endomorphism of a
Noetherian local ring {lean}`R` is flat, so is the Frobenius endomorphism of its completion at the
maximal ideal. -/
theorem flat_frobenius (h : (frobenius R p).Flat) :
    (frobenius (AdicCompletion (maximalIdeal R) R) p).Flat := by
  refine RingHom.Flat.of_comp_of_map_maximalIdeal_eq (algebraMap R _) _ ?_
    AdicCompletion.maximalIdeal_eq_map.symm
  -- Frobenius commutes with `R → R̂`, which is flat.
  have hcomm : (frobenius (AdicCompletion (maximalIdeal R) R) p).comp (algebraMap R _) =
      (algebraMap R _).comp (frobenius R p) :=
    RingHom.ext fun x ↦ ((algebraMap R _).map_frobenius p x).symm
  rw [hcomm]
  exact h.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)

end TauCeti.AdicCompletion
