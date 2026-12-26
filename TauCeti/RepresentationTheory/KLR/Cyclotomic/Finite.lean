/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Integral
import TauCeti.RepresentationTheory.KLR.Spanning

set_option doc.verso true

/-!
# Finite generation of cyclotomic quiver Hecke algebras

The cyclotomic algebra on finitely many colours is a finite module over its coefficient
ring, for every choice of parameters. No field, domain, Noetherian, homogeneity or
filteredness assumption is needed.

Importing this module supplies, by typeclass inference, the {name}`Module.Finite` instance
for {name}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra` $`P`, $`n`, $`\Lambda` over $`k`.
Together with the generic instance
{name (scope := "TauCeti.RingTheory.Idempotents.Corner.Basic")}`IsIdempotentElem.finite_corner`
this also makes every idempotent corner of the cyclotomic algebra, such as each fixed-content
block, a finite module over $`k`.

## Main results

* The instance {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.instFinite`, from dot integrality
  and {name}`TauCeti.KLR.QuiverHeckeAlgebra.finite_of_surjective_of_finite_adjoin_y`, which needs
  only reduced-crossing spanning, not the independence or faithfulness of the polynomial
  representation.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.3 and Corollary 4.4.
* R. Rouquier, _Quiver Hecke algebras and 2-Lie algebras_, §3.2, for reduced-crossing
  spanning.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

namespace CyclotomicQuiverHeckeAlgebra

variable {Λ : I → ℕ}

/-- Every cyclotomic quiver Hecke algebra on finitely many colours is a finite module over
its coefficient ring, for all parameters and every dominant weight. -/
instance : Module.Finite k (CyclotomicQuiverHeckeAlgebra P n Λ) :=
  QuiverHeckeAlgebra.finite_of_surjective_of_finite_adjoin_y mkAlgHom mkAlgHom_surjective
    (QuiverHeckeAlgebra.finite_adjoin_range_comp_y mkAlgHom isIntegral_mkAlgHom_y)

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
