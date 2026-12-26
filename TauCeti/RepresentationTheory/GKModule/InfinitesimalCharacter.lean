/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.RepresentationTheory.GKModule.Schur
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint covariance of the enveloping-algebra action on $`(\mathfrak{g}, K)`-modules

Let $`M` be a $`(\mathfrak{g}, K)`-module, so that
$`\rho g [x, v] = [\operatorname{Ad} g\, x, \rho g\, v]` for $`g \in K` and $`x \in \mathfrak{g}`.
Each $`\operatorname{Ad} g` is a Lie algebra endomorphism of $`\mathfrak{g}` and induces an algebra
endomorphism $`\operatorname{Ad} g` of $`U(\mathfrak{g})`. The covariance extends from
$`\mathfrak{g}` to the whole enveloping algebra:
$`\rho g (u v) = (\operatorname{Ad} g\, u) (\rho g\, v)`.

Consequently a central element of $`U(\mathfrak{g})` fixed by $`\operatorname{Ad} g` acts by an
operator commuting with $`\rho g`. When $`\operatorname{Ad}(K)` fixes the centre
$`Z(U(\mathfrak{g}))` pointwise, the action of $`Z(U(\mathfrak{g}))` commutes with $`K`, and Schur's
lemma gives the infinitesimal character of an irreducible admissible $`(\mathfrak{g}, K)`-module
from the adjoint action alone.

## Main statements

* {forward}`TauCeti.GKModule.map_representation`: the action of $`K` is covariant for the actions of
  $`K` and of $`U(\mathfrak{g})`.
* {forward}`TauCeti.GKModule.map_centralAction_of_map_eq`: a central element of $`U(\mathfrak{g})`
  fixed by $`\operatorname{Ad} g` acts by an operator commuting with $`\rho g`.
* {forward}`TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter_of_map_eq`: an
  irreducible admissible $`(\mathfrak{g}, K)`-module has an infinitesimal character when
  $`\operatorname{Ad}(K)` fixes $`Z(U(\mathfrak{g}))`.
* {forward}`TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter_of_trivial`: in
  particular when $`K` acts trivially on $`\mathfrak{g}`.

## References

* J. Bernstein and B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti.GKModule

open Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- *Adjoint covariance of the $`U(\mathfrak{g})`-action.* The action of $`g \in K` on a
$`(\mathfrak{g}, K)`-module intertwines the action of $`u \in U(\mathfrak{g})` with that of its
image under the algebra endomorphism of $`U(\mathfrak{g})` induced by {lean}`Ad g`. -/
theorem map_representation (M : GKModule Ad V) (g : K) (u : UniversalEnvelopingAlgebra k 𝔤)
    (v : V) :
    M.ρ g (representation k 𝔤 V u v) =
      representation k 𝔤 V (map k (Ad.toLieHom g) u) (M.ρ g v) :=
  _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie _ (M.ρ g)
    (fun x w ↦ by rw [toLieHom_apply]; exact M.map_lie g x w) u v

/-- A central element of $`U(\mathfrak{g})` fixed by the algebra endomorphism induced by
{lean}`Ad g` acts on a $`(\mathfrak{g}, K)`-module by an operator commuting with $`\rho g`. -/
theorem map_centralAction_of_map_eq (M : GKModule Ad V) {g : K}
    {z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)}
    (hz : map k (Ad.toLieHom g) (z : UniversalEnvelopingAlgebra k 𝔤) = z) (v : V) :
    M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v) := by
  rw [centralAction_apply, centralAction_apply, map_representation, hz]

/-- *An irreducible admissible $`(\mathfrak{g}, K)`-module has an infinitesimal character* when the
algebra endomorphisms of $`U(\mathfrak{g})` induced by $`\operatorname{Ad}(K)` fix the centre
$`Z(U(\mathfrak{g}))` pointwise. The centre then commutes with {lean}`K` by
{name}`TauCeti.GKModule.map_centralAction_of_map_eq`, and
{name}`TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter` applies. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter_of_map_eq [IsAlgClosed k]
    {M : GKModule Ad V} (hM : M.IsIrreducible) (hadm : M.ρ.HasFiniteMultiplicities)
    (hZ : ∀ (g : K) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)),
      map k (Ad.toLieHom g) (z : UniversalEnvelopingAlgebra k 𝔤) = z) :
    ∃ χ : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 V χ :=
  hM.exists_hasInfinitesimalCharacter hadm fun g z ↦ M.map_centralAction_of_map_eq (hZ g z)

/-- *An irreducible admissible $`(\mathfrak{g}, K)`-module for the trivial action of {lean}`K` on
{lean}`𝔤` has an infinitesimal character*: $`\operatorname{Ad} g` induces the identity of
$`U(\mathfrak{g})`. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter_of_trivial [IsAlgClosed k]
    {M : GKModule (Representation.trivial k K 𝔤) V} (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) :
    ∃ χ : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 V χ := by
  refine hM.exists_hasInfinitesimalCharacter_of_map_eq hadm fun g z ↦ ?_
  have : (Representation.trivial k K 𝔤).toLieHom g = LieHom.id :=
    LieHom.ext fun _ ↦ by simp
  rw [this, map_id, AlgHom.id_apply]

end TauCeti.GKModule
