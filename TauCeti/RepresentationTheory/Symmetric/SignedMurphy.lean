/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Algebra.MonoidAlgebra.Antipode
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Murphy's signed elements of the symmetric group algebra

Let $`\mu` be a partition of $`n`, let $`t^{\mu}` be its row-reading tableau, and for a standard
$`\mu`-tableau $`t` let $`d(t)` be the permutation of the labels relabelling $`t` to $`t^{\mu}`. Put
$`y_{\mu} = \sum_{w \in \mathfrak{S}_{\mu}} \operatorname{sgn}(w) w`, the signed sum over the row
group of $`t^{\mu}`. Murphy's signed element of a pair $`s, t` of standard $`\mu`-tableaux is

$`y_{st} = d(s)^{-1} y_{\mu} d(t) \in R[\mathfrak{S}_n]`,

over any commutative ring $`R`. The sign automorphism $`w \mapsto \operatorname{sgn}(w) w` carries
Murphy's element $`x_{st} = d(s)^{-1} x_{\mu} d(t)`, built from the unsigned row sum $`x_{\mu}`, to
$`\operatorname{sgn}(d(s)) \operatorname{sgn}(d(t)) y_{st}`. The coefficients of $`y_{st}` are read
off the rows of $`s` and $`t`: the permutations occurring in $`y_{st}` are exactly those carrying
each row of $`t` onto the same row of $`s`, each with its sign twisted by
$`\operatorname{sgn}(d(s)) \operatorname{sgn}(d(t))`
({forward}`TauCeti.signedMurphyElement_coeff_permCongrHom`). The antipode $`w \mapsto w^{-1}`
interchanges $`y_{st}` and $`y_{ts}` ({forward}`TauCeti.antipode_signedMurphyElement`).

The labels of a $`\mu`-tableau form $`\operatorname{Fin}(\operatorname{card}(\mu))`, where $`\mu` is
viewed as a Young diagram; the elements are transported to $`R[\mathfrak{S}_n]` along
{name}`YoungDiagram.card_ofPartition`.

These elements describe the kernel of the place action of $`R[\mathfrak{S}_n]` on
$`(R^d)^{\otimes n}` (Härterich's lemma): the elements whose shape has first row longer than $`d`
act by zero, as proved in
{module -checked}`TauCeti.RepresentationTheory.Symmetric.TensorAction.Kernel`.

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra 152 (1992), §4.
* S. Doty, _Schur–Weyl duality in positive characteristic_, Contemp. Math. 478 (2009), §§5–6.
* M. Härterich, _Murphy bases of generalized Temperley–Lieb algebras_, Arch. Math. 72 (1999),
  Lemma 3.
-/

public section

namespace TauCeti

open StandardYoungTableau YoungTableau

variable (R : Type*) [CommRing R] {n : ℕ}

open scoped Classical in
/-- *Murphy's signed element* $`y_{st} = d(s)^{-1} y_{\mu} d(t)` of a pair of standard tableaux of
shape {lean}`μ`, where $`y_{\mu}` is the signed sum over the row group of the row-reading tableau
$`t^{\mu}` and $`d(t)` relabels {lean}`t` to $`t^{\mu}`. It lies in the group algebra
$`R[\mathfrak{S}_n]`, the labels of the tableaux being identified with {lean}`Fin n` along
{name}`YoungDiagram.card_ofPartition`. -/
noncomputable def signedMurphyElement (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
    (MonoidAlgebra.single
        (relabelPerm s.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau)⁻¹ 1 *
      subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R _))
        (rowSubgroup (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
      MonoidAlgebra.single
        (relabelPerm t.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) 1)

open scoped Classical in
/-- Unfolding {name}`TauCeti.signedMurphyElement`: the transport to $`R[\mathfrak{S}_n]` of
$`d(s)^{-1} y_{\mu} d(t)`. -/
theorem signedMurphyElement_def (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    signedMurphyElement R μ s t =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
        (MonoidAlgebra.single
            (relabelPerm s.toTableau
              (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau)⁻¹ 1 *
          subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R _))
            (rowSubgroup (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
          MonoidAlgebra.single
            (relabelPerm t.toTableau
              (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) 1) :=
  (rfl)

variable {R}

/-- *The coefficients of Murphy's signed element.* A permutation {lean}`σ` of the labels occurs in
$`y_{st}` exactly when it carries each row of {lean}`t` onto the same row of {lean}`s`, and then
with coefficient $`\operatorname{sgn}(d(s)) \operatorname{sgn}(d(t)) \operatorname{sgn}(\sigma)`.
The permutation is transported to $`\mathfrak{S}_n` along {name}`YoungDiagram.card_ofPartition`. -/
theorem signedMurphyElement_coeff_permCongrHom (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ))
    (σ : Equiv.Perm (Fin (YoungDiagram.ofPartition μ).card)) :
    (signedMurphyElement R μ s t).coeff
        ((finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom σ) =
      if ∀ k, rowIndex s.toTableau (σ k) = rowIndex t.toTableau k then
        (((Equiv.Perm.sign
            (relabelPerm s.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
          Equiv.Perm.sign
            (relabelPerm t.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
          Equiv.Perm.sign σ : ℤˣ) : ℤ) : R)
      else 0 := by
  classical
  rw [signedMurphyElement_def, MonoidAlgebra.coeff_domCongr, MulEquiv.symm_apply_apply,
    MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply, inv_inv,
    subgroupCharSum_coeff, ← mul_assoc, relabelPerm_mul_mul_inv_relabelPerm_mem_rowSubgroup_iff,
    one_mul, mul_one]
  split_ifs
  · simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
      coe_signLinearCharacter_apply, map_mul, Equiv.Perm.sign_inv]
    push_cast
    ring
  · rfl

/-- *The antipode interchanges the two tableaux*: $`S(y_{st}) = y_{ts}`, since inversion reverses
$`d(s)^{-1} y_{\mu} d(t)` and fixes the signed row sum $`y_{\mu}`. -/
@[simp]
theorem antipode_signedMurphyElement (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    HopfAlgebra.antipode R (signedMurphyElement R μ s t) = signedMurphyElement R μ t s := by
  classical
  rw [signedMurphyElement_def, signedMurphyElement_def, MonoidAlgebra.antipode_domCongr,
    HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib,
    MonoidAlgebra.antipode_single, MonoidAlgebra.antipode_single, inv_inv,
    antipode_subgroupCharSum _ _ fun _ _ => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
        coe_signLinearCharacter_apply, Equiv.Perm.sign_inv],
    ← mul_assoc]
  simp

end TauCeti
