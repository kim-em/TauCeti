/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacePermutation.Archimedean
public import TauCeti.NumberTheory.ClassFieldTheory.Global.SemilocalUnits
public import TauCeti.NumberTheory.NumberField.Global.Ideles.InfiniteIdeles
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Herbrand quotient of the infinite ideles

Let $`L/K` be a cyclic extension of number fields. This file computes the Herbrand quotient of the
infinite ideles $`L_{\infty}^x = \prod_w L_w^x` of $`L`, as a representation of
$`\operatorname{Gal}(L/K)`:

```
h(L_∞ˣ) = ∏_v [L_w : K_v],
```

the product running over the infinite places $`v` of $`K`, with $`w` any place of $`L` above $`v`
({forward (full := TauCeti.ClassFieldTheory.herbrandQuotient_infiniteIdelesRep)}`herbrandQuotient_infiniteIdelesRep`).
A factor is $`2` when $`v` is real and the places above it are complex, and $`1` otherwise, so this
is the Herbrand quotient of the permutation lattice
$`\mathbb{Z}[\operatorname{places}(of, L, at, \infty)]`
({forward (full := TauCeti.ClassFieldTheory.herbrandQuotient_infiniteIdelesRep_eq_herbrandQuotient_ofMulAction)}`herbrandQuotient_infiniteIdelesRep_eq_herbrandQuotient_ofMulAction`).

This is the archimedean factor of the Herbrand quotient of the $`S`-ideles
$`I_{L,S} = L_{\infty}^x \times \prod_{w \in S} L_w^x \times \prod_{w \notin S} \mathcal{O}_w^x`,
which enters the computation $`h(C_L) = h(I_{L,S}) / h(U_{L,S}) = [L : K]` behind the first
fundamental inequality. The comparison with the permutation lattice matches the logarithmic
computation of the $`S`-units, which embeds them in the real representation spanned by the same
lattice.

The proof decomposes the infinite ideles as the product over $`v` of the semi-local units
$`(K_v \otimes_{K} L)^x` ({name}`TauCeti.GlobalNumberFields.infiniteIdelesPiIso`), takes the
Herbrand quotient factor by factor ({name}`TauCeti.TateCohomology.herbrandQuotient_pi`), and uses
the archimedean local computation
{name}`TauCeti.ClassFieldTheory.herbrandQuotient_infiniteSemilocalUnitsRep`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.herbrandQuotient_infiniteIdelesRep`:
  $`h(L_{\infty}^x) = \prod_v [L_w : K_v]`.
* {forward}`TauCeti.ClassFieldTheory.herbrandQuotient_infiniteIdelesRep_eq_herbrandQuotient_ofMulAction`:
  $`h(L_{\infty}^x)` is the Herbrand quotient of the permutation lattice on the infinite places of
  $`L`.
* {forward}`TauCeti.ClassFieldTheory.finite_tateCohomology_infiniteIdelesRep`: the Tate cohomology
  of the infinite ideles is finite in degrees $`0` and $`-1`.

## References

* J. S. Milne, _Class Field Theory_, Chapter VII, §2 and the proof of Theorem 4.3.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §2.
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace Module
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]

/-- *The Herbrand quotient of the infinite ideles.* For a cyclic extension $`L/K` of number fields,
the infinite ideles $`L_{\infty}^x` have Herbrand quotient $`\prod_v [L_w : K_v]` as a
representation of $`\operatorname{Gal}(L/K)`, the product running over the infinite places $`v` of
{lean}`K`. The places {lean}`w` above each $`v` may be chosen arbitrarily. -/
theorem herbrandQuotient_infiniteIdelesRep
    (w : ∀ v : InfinitePlace K, {w : InfinitePlace L // w.LiesOver v}) :
    TateCohomology.herbrandQuotient (infiniteIdelesRep K L) =
      ∏ v, (finrank v.Completion (w v).val.Completion : ℚ) := by
  rw [TateCohomology.herbrandQuotient_eq_of_iso (infiniteIdelesPiIso K L),
    TateCohomology.herbrandQuotient_pi (fun v ↦ infiniteSemilocalUnitsRep L v) Finset.univ
      (by simp) (by simp)]
  exact Finset.prod_congr rfl fun v _ ↦ herbrandQuotient_infiniteSemilocalUnitsRep v (w v).val

/-- *The infinite ideles and the archimedean place lattice* have the same Herbrand quotient: for a
cyclic extension $`L/K` of number fields, $`h(L_{\infty}^x)` is the Herbrand quotient of the
permutation lattice on the infinite places of {lean}`L`, namely $`2^r` with $`r` the number of
infinite places of {lean}`K` ramified in {lean}`L`
({name}`herbrandQuotient_ofMulAction_infinitePlace`). -/
theorem herbrandQuotient_infiniteIdelesRep_eq_herbrandQuotient_ofMulAction :
    TateCohomology.herbrandQuotient (infiniteIdelesRep K L) =
      TateCohomology.herbrandQuotient (Rep.ofMulAction ℤ (L ≃ₐ[K] L) (InfinitePlace L)) := by
  classical
  have hw (v : InfinitePlace K) : ∃ w : InfinitePlace L, w.LiesOver v := by
    obtain ⟨w, rfl⟩ := comap_surjective (K := L) v
    exact ⟨w, inferInstance⟩
  rw [herbrandQuotient_infiniteIdelesRep fun v ↦ ⟨(hw v).choose, (hw v).choose_spec⟩,
    herbrandQuotient_ofMulAction_infinitePlace_eq_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have := (hw v).choose_spec
  rw [finrank_completion_eq_ite v (hw v).choose]
  split <;> simp

/-- For a cyclic extension $`L/K` of number fields, the Herbrand quotient of the infinite ideles
$`L_{\infty}^x` is nonzero: it is the power of $`2` given by
{name}`herbrandQuotient_infiniteIdelesRep_eq_herbrandQuotient_ofMulAction`. -/
theorem herbrandQuotient_infiniteIdelesRep_ne_zero :
    TateCohomology.herbrandQuotient (infiniteIdelesRep K L) ≠ 0 := by
  rw [herbrandQuotient_infiniteIdelesRep_eq_herbrandQuotient_ofMulAction,
    herbrandQuotient_ofMulAction_infinitePlace]
  exact pow_ne_zero _ two_ne_zero

/-- *The Tate cohomology of the infinite ideles is finite* in degrees $`0` and $`-1`, for a cyclic
extension $`L/K` of number fields. -/
theorem finite_tateCohomology_infiniteIdelesRep :
    Finite (tateCohomology (infiniteIdelesRep K L) 0) ∧
      Finite (tateCohomology (infiniteIdelesRep K L) (-1)) :=
  TateCohomology.finite_tateCohomology_of_herbrandQuotient_ne_zero
    herbrandQuotient_infiniteIdelesRep_ne_zero

end TauCeti.ClassFieldTheory
