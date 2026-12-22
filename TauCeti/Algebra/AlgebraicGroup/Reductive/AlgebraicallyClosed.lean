/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Reductivity over perfect and algebraically closed fields

Over a perfect field $`k`, {name}`AlgebraicClosure` $`k` over $`k` is separable algebraic, so
formation of the unipotent radical commutes with passage to the geometric fibre
({name}`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_iff`).
Reductivity can therefore be tested directly by triviality of the unipotent radical over $`k`.

Since algebraically closed fields are perfect, this criterion applies in particular over
{name}`AlgebraicClosure` $`k`, to the geometric fibre of a reductive group. That fibre is itself
reductive, because reductivity is preserved by every field extension
({name (scope := "TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange")}`TauCeti.reductiveCommHopfAlgProperty.baseChange`).
Results proved over algebraically closed fields can thus be applied to the geometric fibre and
descended.

## Main declarations

* {forward}`TauCeti.reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation`:
  over a perfect field, reductivity is equivalent to smoothness, geometric connectedness and
  triviality of the unipotent radical over the ground field.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Chapters 6 and 19.
-/

public section

namespace TauCeti

universe u

/-- Over a perfect field, reductivity is equivalent to smoothness, geometric connectedness and
triviality of the unipotent radical over the ground field. -/
theorem reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation
    (k : Type u) [Field k] [PerfectField k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    reductiveCommHopfAlgProperty k H ↔
      Algebra.Smooth k H ∧
        geometricallyConnectedCommHopfAlgProperty k H.obj ∧
          FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H =
            HopfIdeal.augmentation k H := by
  rw [reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_baseChange_eq_augmentation,
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_iff]

end TauCeti
