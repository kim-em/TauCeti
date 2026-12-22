/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Faithful
import scripts.DocRoles

set_option doc.verso true

/-!
# Reductivity through a faithful representation

Let $`k` be a field of characteristic zero and $`H` the coordinate Hopf algebra of a geometrically
connected affine group of finite type over $`k`. Given a faithful representation $`M` of $`H`, the
group is reductive exactly when $`M` is completely reducible
({forward}`TauCeti.reductiveCommHopfAlgProperty_iff_isCompletelyReducible_of_isFaithful`): reductive
groups in characteristic zero have completely reducible representations
({name}`TauCeti.Comodule.isCompletelyReducible_of_reductive`), and conversely a faithful completely
reducible representation makes a connected group reductive
({name}`TauCeti.reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible`).

For a closed subgroup of $`\operatorname{GL}_n`, given by a surjective Hopf algebra morphism
$`f : O(\operatorname{GL}_n) \to H`, the standard representation
{name}`TauCeti.GeneralLinear.corestrictStandardComodule` applied to $`k`, $`n` and $`f` on $`k^n` is
faithful, so $`H` is reductive exactly when this representation is completely reducible
({forward}`TauCeti.reductiveCommHopfAlgProperty_iff_isCompletelyReducible_corestrictStandardComodule`).

This is the form in which reductivity of a Mumford–Tate group is proved:
$`\operatorname{MT}(V) \subseteq \operatorname{GL}(V)` is geometrically connected, and $`V` is
completely reducible under it when $`V` is polarizable.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §22.
* J. S. Milne, _Shimura varieties and moduli_, proof of Corollary 6.5.
-/

public section

namespace TauCeti

universe u

/-- *A connected group in characteristic zero with a faithful representation {lean}`M` is reductive
exactly when {lean}`M` is completely reducible.* -/
theorem reductiveCommHopfAlgProperty_iff_isCompletelyReducible_of_isFaithful
    {k : Type u} [Field k] [CharZero k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hconnected : geometricallyConnectedCommHopfAlgProperty k H.obj)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M)) :
    reductiveCommHopfAlgProperty k H ↔ Comodule.IsCompletelyReducible k H M :=
  ⟨fun hH ↦ Comodule.isCompletelyReducible_of_reductive hH,
    reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible H hconnected hM⟩

/-- *A connected closed subgroup of $`\operatorname{GL}_n` in characteristic zero is reductive
exactly when its standard representation is completely reducible.* -/
theorem reductiveCommHopfAlgProperty_iff_isCompletelyReducible_corestrictStandardComodule
    {k : Type u} [Field k] [CharZero k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hconnected : geometricallyConnectedCommHopfAlgProperty k H.obj) {n : ℕ}
    (f : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] H) (hf : Function.Surjective f) :
    reductiveCommHopfAlgProperty k H ↔
      letI := GeneralLinear.corestrictStandardComodule k n f
      Comodule.IsCompletelyReducible k H (Fin n → k) := by
  let _ := GeneralLinear.corestrictStandardComodule k n f
  exact reductiveCommHopfAlgProperty_iff_isCompletelyReducible_of_isFaithful H hconnected
    (GeneralLinear.isFaithful_corestrictStandardComodule k n f hf)

end TauCeti
