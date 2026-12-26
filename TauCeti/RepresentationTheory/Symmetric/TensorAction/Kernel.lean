/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.SignedMurphy
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Faithful
import scripts.DocRoles

set_option doc.verso true

/-!
# Signed Murphy elements in the kernel of the place action

The group algebra $`R[\mathfrak{S}_n]` acts on the tensor space $`(R^d)^{\otimes n}` by permuting
the tensor places. Härterich's lemma identifies the kernel of this action, over every commutative
ring $`R`, with the span of Murphy's signed elements $`y_{st}` ({name}`TauCeti.signedMurphyElement`)
whose common shape has first row longer than $`d`. This file proves that these elements do lie in
the kernel.

The reason is the pigeonhole principle. The element $`y_{st} = d(s)^{-1} y_{\mu} d(t)` factors
through the signed sum $`y_{\mu}` over the row group of the row-reading tableau, which contains
every transposition of the $`\mu_1` places in its first row. When $`\mu_1 > d`, every basis tensor
$`v_I` repeats a letter at two of those places, so the transposition of those places fixes $`v_I`;
it pairs off the terms of $`y_{\mu} v_I` with opposite signs. This argument is
{name}`TauCeti.permTensorActionAlgHom_subgroupCharSum_sign_eq_zero`, and works over every
commutative ring, with no assumption that $`2` is a nonzerodivisor.

## Main results

* {forward}`TauCeti.permTensorActionAlgHom_signedMurphyElement_eq_zero`: if the first row of $`\mu`
  is longer than $`d`, then $`y_{st}` acts by zero on $`(R^d)^{\otimes n}`.
* {forward}`TauCeti.span_signedMurphyElement_le_ker_permTensorActionAlgHom`: the span of these
  signed Murphy elements lies in the kernel of the place action.

## References

* M. Härterich, _Murphy bases of generalized Temperley–Lieb algebras_, Arch. Math. 72 (1999),
  Lemma 3.
* S. Doty, _Schur–Weyl duality in positive characteristic_, Contemp. Math. 478 (2009), §6.
-/

public section

open scoped TensorProduct

namespace TauCeti

open StandardYoungTableau YoungTableau

variable {R : Type*} [CommRing R] {d n : ℕ}

/-- *Signed Murphy elements with a long first row kill tensor space.* If the first row of the
partition {lean}`μ` of {lean}`n` is longer than {lean}`d`, then Murphy's signed element $`y_{st}`
acts by zero on $`(R^d)^{\otimes n}`, over every commutative ring {lean}`R`. -/
theorem permTensorActionAlgHom_signedMurphyElement_eq_zero {μ : n.Partition}
    (h : d < (YoungDiagram.ofPartition μ).rowLen 0)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    permTensorActionAlgHom R d n (signedMurphyElement R μ s t) = 0 := by
  classical
  set row := (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
  -- The signed row sum of `t^μ` kills the tensor space on the labels of the diagram.
  have hrow : permTensorActionAlgHom R d (YoungDiagram.ofPartition μ).card
      (subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R _)) (rowSubgroup row)) = 0 :=
    permTensorActionAlgHom_subgroupCharSum_sign_eq_zero
      (X := Finset.univ.filter fun k => rowIndex row k = 0)
      (by rwa [card_filter_rowIndex_eq])
      fun i hi j hj => swap_mem_rowSubgroup (by simp_all)
  -- Hence so does `d(s)⁻¹ y_μ d(t)`, and transporting the labels to `Fin n` preserves this.
  have hrange := map_reindex_range_permTensorAction_asAlgebraHom R d n
    (YoungDiagram.card_ofPartition μ)
    (MonoidAlgebra.single (relabelPerm s.toTableau row)⁻¹ 1 *
      subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R _)) (rowSubgroup row) *
      MonoidAlgebra.single (relabelPerm t.toTableau row) 1)
  rw [← permTensorActionAlgHom_def, ← permTensorActionAlgHom_def, map_mul, map_mul, hrow,
    mul_zero, zero_mul, LinearMap.range_zero, Submodule.map_bot, eq_comm,
    LinearMap.range_eq_bot] at hrange
  rw [signedMurphyElement_def]
  exact hrange

variable (R d n) in
/-- *Härterich's lemma, the easy inclusion.* The span of Murphy's signed elements whose shape has
first row longer than {lean}`d` lies in the kernel of the place action of $`R[\mathfrak{S}_n]` on
$`(R^d)^{\otimes n}`, over every commutative ring {lean}`R`. -/
theorem span_signedMurphyElement_le_ker_permTensorActionAlgHom :
    Submodule.span R {a | ∃ (μ : n.Partition)
        (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)),
        d < (YoungDiagram.ofPartition μ).rowLen 0 ∧ a = signedMurphyElement R μ s t} ≤
      LinearMap.ker (permTensorActionAlgHom R d n).toLinearMap := by
  rw [Submodule.span_le]
  rintro _ ⟨μ, s, t, h, rfl⟩
  exact permTensorActionAlgHom_signedMurphyElement_eq_zero h s t

end TauCeti
