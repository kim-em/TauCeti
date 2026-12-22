/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Cosyzygy
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimension shifting for the cohomology of comodules

Let $`H` be a flat bialgebra over a commutative ring $`R`, for example the coordinate ring of a flat
affine group scheme $`G`, and let $`V` be an $`H`-comodule. The coaction is an injective morphism
from $`V` into the cofree comodule $`V \otimes H`, which has no cohomology in positive degrees. Let
$`\operatorname{cosyzygy}(V)` be the cokernel. The long exact sequence gives isomorphisms
$`H^{n+1}(H, \operatorname{cosyzygy}(V)) \cong H^{n+2}(H, V)`.

So if the cohomology of all comodules vanishes in one degree $`n + 1`, then it vanishes in all
degrees $`m \ge n + 1`. Thus the cohomological dimension of $`G` is at most $`n` if and only if
$`H^{n+1}(G, V) = 0` for all representations $`V`.

## Main definitions

* {forward}`TauCeti.ComoduleCat.cohomologyCosyzygyIso`: the dimension shifting isomorphism.

## Main results

* {forward}`TauCeti.ComoduleCat.isZero_cohomology_of_le`: vanishing in one positive degree for all
  comodules gives vanishing in all higher degrees.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., I.4.
-/

public section

open CategoryTheory Limits

universe u v w

namespace TauCeti.ComoduleCat

open Comodule Comodule.Cohomology

attribute [local instance] Comodule.cofree

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H] [Module.Flat R H]
variable (V : ComoduleCat.{u, v, max v w} R H)

/-- *Dimension shifting*: the connecting map
$`H^{n+1}(H, \operatorname{cosyzygy}(V)) \cong H^{n+2}(H, V)` of the sequence
$`0 \to V \to V \otimes H \to \operatorname{cosyzygy}(V) \to 0` is an isomorphism. -/
noncomputable def cohomologyCosyzygyIso (n : ℕ) :
    cohomology.{u, v, max v w} R H (cosyzygy V) (n + 1) ≅
      cohomology.{u, v, max v w} R H V (n + 2) :=
  (map_cochainComplexFunctor_shortExact (shortExact_cosyzygySequence V)).δIso
    (n + 1) (n + 2) rfl
    (isZero_cohomology_succ_cofree.{u, v, w} R H V n)
    (isZero_cohomology_succ_cofree.{u, v, w} R H V (n + 1))

/-- The forward map of {name}`cohomologyCosyzygyIso` is the connecting map. -/
@[simp]
theorem cohomologyCosyzygyIso_hom (n : ℕ) : (cohomologyCosyzygyIso.{u, v, w} V n).hom =
    δ.{u, v, w} (shortExact_cosyzygySequence V) (n + 1) (n + 2) rfl :=
  (rfl)

/-- If $`H^{n+1}(H, V) = 0` for all comodules {lean}`V`, then $`H^m(H, V) = 0` for all comodules
{lean}`V` and all $`m \ge n + 1`. -/
theorem isZero_cohomology_of_le {n : ℕ}
    (h : ∀ V : ComoduleCat.{u, v, max v w} R H, IsZero (cohomology.{u, v, max v w} R H V (n + 1)))
    {m : ℕ} (hm : n + 1 ≤ m) : IsZero (cohomology.{u, v, max v w} R H V m) := by
  induction m, hm using Nat.le_induction generalizing V with
  | base => exact h V
  | succ m hm ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact (ih (cosyzygy V)).of_iso (cohomologyCosyzygyIso V _).symm

end TauCeti.ComoduleCat
