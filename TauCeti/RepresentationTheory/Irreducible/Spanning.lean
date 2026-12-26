/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.Spanning
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.OfGL
import scripts.DocRoles

set_option doc.verso true

/-!
# Irreducibility of the reductions of a spanning matrix representation

If the image of a monoid homomorphism $`u` from $`M` to $`M_n(R)` spans the matrix algebra
$`M_n(R)`, then for every ring homomorphism $`f \colon R \to k` to a field the representation
$`g \mapsto f(u(g))` (with $`f` applied entrywise) of $`M` on $`k^n` is irreducible, for $`n`
nonempty: its image spans $`M_n(k)` ({name}`Matrix.span_range_map_eq_top`), and a monoid acting
through a spanning image acts irreducibly
({name}`AlgHom.isIrreducible_toMonoidHom_comp_of_span_eq_top`). Since spanning survives every
extension of $`k`, the reduction is even absolutely irreducible. For $`R` local and $`f` the residue
map this is the absolute irreducibility of the residual representation.

## Main results

* {forward}`MonoidHom.isIrreducible_map_of_span_range_eq_top`: a spanning $`u` from $`M` to
  $`M_n(R)` has irreducible reductions along every ring homomorphism to a field.
* {forward}`MonoidHom.isIrreducible_ofGL_map_of_span_range_eq_top`: the same for a homomorphism
  $`\rho` from $`M` to $`\operatorname{GL}_n(R)` whose values span $`M_n(R)`, stated with
  {name}`Representation.ofGL`.

## Provenance

Adapted from the source's lemma that an invariant submodule is trivial or everything when the image
spans in
[src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean)
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module Submodule

namespace MonoidHom

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- *A spanning image has absolutely irreducible reductions.* If the image of a monoid homomorphism
$`u` from $`M` to $`M_n(R)` spans $`M_n(R)`, then for every ring homomorphism {lean}`f : R →+* k` to
a field and {lean}`n` nonempty, the representation $`g \mapsto f(u(g))` (with $`f` applied
entrywise) of {lean}`M` on $`k^n` is irreducible: its image spans $`M_n(k)`
({name}`Matrix.span_range_map_eq_top`), so it stays irreducible after any extension of {lean}`k`.
For {lean}`R` local and {lean}`f` the residue map this is the absolute irreducibility of the
residual representation. -/
theorem isIrreducible_map_of_span_range_eq_top {M k : Type*} [Monoid M] [Field k] [Nonempty n]
    (u : M →* Matrix n n R) (hu : span R (Set.range u) = ⊤) (f : R →+* k) :
    Representation.IsIrreducible
      (((Matrix.toLinAlgEquiv' (R := k) (n := n)).toAlgHom : Matrix n n k →* End k (n → k)).comp
        ((f.mapMatrix (m := n)).toMonoidHom.comp u)) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := n)).toAlgHom.isIrreducible_toMonoidHom_comp_of_span_eq_top
    (Matrix.toLinAlgEquiv' (R := k) (n := n)).surjective
    ((f.mapMatrix (m := n)).toMonoidHom.comp u)
    (Matrix.span_range_map_eq_top f hu)

/-- *A spanning image in $`\operatorname{GL}_n` has absolutely irreducible reductions.* If the
values of a monoid homomorphism $`\rho` from $`M` to $`\operatorname{GL}_n(R)` span $`M_n(R)`, then
for every ring homomorphism {lean}`f : R →+* k` to a field and {lean}`n` nonempty, the
representation of {lean}`M` on $`k^n` given by {lean}`ρ` followed by {lean}`f` is irreducible. This
is {name}`MonoidHom.isIrreducible_map_of_span_range_eq_top` for the underlying matrices of
{lean}`ρ`.
-/
theorem isIrreducible_ofGL_map_of_span_range_eq_top {R M k : Type*} [CommRing R] [Monoid M]
    [Field k] [Nonempty n] (ρ : M →* Matrix.GeneralLinearGroup n R)
    (hρ : span R (Set.range fun g ↦ (ρ g : Matrix n n R)) = ⊤) (f : R →+* k) :
    (Representation.ofGL ((Matrix.GeneralLinearGroup.map f).comp ρ)).IsIrreducible := by
  convert isIrreducible_map_of_span_range_eq_top ((Units.coeHom (Matrix n n R)).comp ρ) hρ f
    using 1
  ext g : 1
  refine LinearMap.ext fun v ↦ ?_
  rw [Representation.ofGL_apply, MonoidHom.comp_apply,
    Matrix.GeneralLinearGroup.val_map_apply]
  simp

end MonoidHom
