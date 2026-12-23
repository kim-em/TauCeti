/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a sheaf supported on a semilocal scheme by a vector bundle

Let $`f : Z \longrightarrow X` be a morphism from an affine scheme $`Z` whose ring of global
functions has finitely many maximal ideals, for instance a scheme finite over a field, and let $`E`
be a finite locally free sheaf of constant rank $`r` on $`X`. For every sheaf of modules $`G` on
$`Z`,

$`E \otimes f_* G \cong f_*(f^* E \otimes G) \cong f_*(G^r) \cong (f_* G)^r`,

by the projection formula and because the vector bundle $`f^* E` on the semilocal scheme $`Z` is
trivial. Consequently the truncated Euler characteristic over a field $`k` is multiplied by the
rank: $`\chi(X, E \otimes f_* G) = r \cdot \chi(X, f_* G)`.

Applied to the inclusion of a closed subscheme finite over $`k`, this computes the Euler
characteristic of a sheaf with finite support twisted by a vector bundle. Indeed, if $`X` is locally
of finite type over $`k`, a quasi-coherent sheaf $`M` of finite type with finite support is the
pushforward of a module on its scheme-theoretic support $`V(\operatorname{Ann} M)`, which is finite
over $`k` ({name}`AlgebraicGeometry.Scheme.Modules.isFinite_subschemeι_annihilator_comp`), so
$`\chi(X, E \otimes M) = r \cdot \chi(X, M)`. On a curve this is the input showing that a
modification of a vector bundle $`E` with finitely supported cokernel changes the degree of
$`V \otimes E` by $`\operatorname{rank} V` times the change in the degree of $`E`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.eulerCharBelow_tensor_pushforward`:
  $`\chi(X, E \otimes f_* G) = r \cdot \chi(X, f_* G)` for every truncation degree, with no
  finiteness hypothesis.
* {forward}`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensor_of_finite_support`:
  $`\chi(X, E \otimes M) = r \cdot \chi(X, M)` for a coherent sheaf $`M` with finite support on a
  scheme locally of finite type over $`k`.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ),
  where $`\chi(X, E \otimes F) = r \cdot \chi(X, F)` is shown for a coherent sheaf $`F` with finite
  support.
-/

public section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}} (f : Z ⟶ X) [IsAffine Z] [Finite (MaximalSpectrum Γ(Z, ⊤))]

/-- *Twisting by a vector bundle multiplies the Euler characteristic by the rank.* Let {lean}`Z` be
an affine scheme with finitely many closed points, $`f : Z \longrightarrow X` a morphism and
{lean}`E` a vector bundle of constant rank {lean}`r` on {lean}`X`. For every sheaf of modules
{lean}`G` on {lean}`Z`, the truncated Euler characteristic over {lean}`k` satisfies
$`\chi(X, E \otimes f_* G) = r \cdot \chi(X, f_* G)`: the pullback of {lean}`E` to the semilocal
scheme {lean}`Z` is trivial, so $`E \otimes f_* G \cong (f_* G)^r` by the projection formula. -/
theorem eulerCharBelow_tensor_pushforward (k : Type u) [Field k] [X.Over (Spec (.of k))] {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X r) (G : Z.Modules) (n : ℕ) :
    eulerCharBelow k X (E.obj.obj ⊗ (pushforward f).obj G) n =
      r * eulerCharBelow k X ((pushforward f).obj G) n := by
  rw [eulerCharBelow_congr k (f.tensorPushforwardIsoBiproduct E G),
    eulerCharBelow_biproduct_const, Fintype.card_fin]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- *Twisting a finitely supported sheaf by a vector bundle multiplies the Euler characteristic by
the rank.* Let {lean}`X` be a scheme locally of finite type over a field {lean}`k`, {lean}`E` a
vector bundle of constant rank {lean}`r` on {lean}`X` and {lean}`M` a quasi-coherent sheaf of finite
type whose support $`\{x \mid M_x \ne 0\}` is finite. Then
$`\chi(X, E \otimes M) = r \cdot \chi(X, M)` for every truncation degree. -/
theorem eulerCharBelow_tensor_of_finite_support (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) (n : ℕ) :
    eulerCharBelow k X (E.obj.obj ⊗ M) n = r * eulerCharBelow k X M n := by
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  -- Use the finite scheme-theoretic support and its pushforward presentation of `M`.
  obtain ⟨Z, ι, _, _, G, _, _, -, ⟨e⟩⟩ :=
    exists_iso_pushforward_of_finite_support M (X ↘ Spec (.of k)) hM
  have : IsLocallyArtinian Z := .of_locallyQuasiFinite (ι ≫ X ↘ Spec (.of k))
  have : IsAffine Z := isAffine_of_isAffineHom (ι ≫ X ↘ Spec (.of k))
  rw [eulerCharBelow_congr k (whiskerLeftIso E.obj.obj e), eulerCharBelow_congr k e,
    Scheme.Hom.eulerCharBelow_tensor_pushforward]

end AlgebraicGeometry.Scheme.Modules
