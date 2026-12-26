/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Finite
public import TauCeti.Algebra.Colimit.FinitePresentation
public import TauCeti.RingTheory.Etale.NoetherianDescent
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite étale algebras over directed colimits of rings

Let $`R = \varinjlim G` (the direct limit {name}`Ring.DirectLimit` of $`G` along $`f`) be the
colimit of a directed system of commutative rings $`G(i)`, indexed by a nonempty directed preorder.
No finiteness or noetherian hypothesis is imposed on the $`G(i)`. This file shows that every finite
étale $`R`-algebra $`S` comes from a finite stage: there are an index $`i` and a finite étale
$`G(i)`-algebra $`S_i` with $`S \simeq R \otimes_{G(i)} S_i` as $`R`-algebras.

By {name}`Algebra.Etale.exists_subalgebra_fg_of_finite`, $`S` is the base change of a finite étale
algebra $`S_0` over a subring $`R_0` of $`R` of finite type over $`\mathbb{Z}`. Such a subring is
finitely presented over $`\mathbb{Z}`, so its inclusion into $`R` factors through some $`G(i)`
({name}`RingHom.exists_of_comp_eq_of_finitePresentation`), and $`S_i = G i \otimes_{R_0} S_0` works.

The index set must be nonempty: the colimit of the empty system is $`\mathbb{Z}`, and the finite
étale $`\mathbb{Z}`-algebra $`\mathbb{Z} \times \mathbb{Z}` comes from no stage.

## Main results

* {forward}`Ring.DirectLimit.exists_etale_finite_algEquiv_tensorProduct`: a finite étale algebra
  over the colimit is the base change of a finite étale algebra over some stage.
* {forward}`Ring.DirectLimit.finiteEtale_essSurj`: the same statement in the category
  {name}`CommAlgCat.FiniteEtale`, for the base change functors from the stages.

## References

* K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory: foundations_, Astérisque 371 (2015),
  Remark 1.2.9.
* [Stacks Project, Lemma 10.143.3 (8)](https://stacks.math.columbia.edu/tag/00U2) for the
  noetherian models of étale algebras.
-/

public section

universe v u

open TensorProduct CommAlgCat

namespace Ring.DirectLimit

variable {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {G : ι → Type u}
  [∀ i, CommRing (G i)] {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]

/-- A finite étale algebra over a directed colimit of rings is the base change of a finite étale
algebra over some stage. -/
theorem exists_etale_finite_algEquiv_tensorProduct (S : Type*) [CommRing S]
    [Algebra (DirectLimit G (f · · ·)) S] [Algebra.Etale (DirectLimit G (f · · ·)) S]
    [Module.Finite (DirectLimit G (f · · ·)) S] :
    ∃ i, ∃ (Sᵢ : Type u) (_ : CommRing Sᵢ) (_ : Algebra (G i) Sᵢ),
      Algebra.Etale (G i) Sᵢ ∧ Module.Finite (G i) Sᵢ ∧
      letI := (of G (f · · ·) i).toAlgebra
      Nonempty (S ≃ₐ[DirectLimit G (f · · ·)] DirectLimit G (f · · ·) ⊗[G i] Sᵢ) := by
  exact TauCeti.Algebra.exists_etale_finite_algEquiv_tensorProduct_of_factorization G
    (of G (f · · ·))
    (fun _ _ _ g ↦ g.exists_of_comp_eq_of_finitePresentation) S

/-- Every finite étale algebra over a directed colimit of rings is, up to isomorphism, the base
change of a finite étale algebra over some stage. -/
theorem finiteEtale_essSurj (S : FiniteEtale.{max v u} (DirectLimit G (f · · ·))) :
    ∃ i, ∃ Sᵢ : FiniteEtale.{u} (G i),
      letI := (of G (f · · ·) i).toAlgebra
      Nonempty ((FiniteEtale.baseChange (G i) (DirectLimit G (f · · ·))).obj Sᵢ ≅ S) := by
  obtain ⟨i, Sᵢ, _, _, _, _, ⟨e⟩⟩ := exists_etale_finite_algEquiv_tensorProduct (f := f) S.obj
  let := (of G (f · · ·) i).toAlgebra
  exact ⟨i, .of (G i) Sᵢ, ⟨FiniteEtale.isoMk e.symm⟩⟩

end Ring.DirectLimit
