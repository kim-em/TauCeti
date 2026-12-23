/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteScheme
public import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic of a sheaf with finite support

Let $`X` be a scheme locally of finite type over a field $`k` and $`M` a quasi-coherent sheaf of
finite type on $`X` whose support $`\{x \mid M_x \neq 0\}` is finite. Then $`M` has no cohomology in
positive degrees, and its Euler characteristic is a sum of local contributions:

$`\chi(X, M) = \dim_k \Gamma(X, M) = \sum_x [\kappa(x) : k] \cdot \ell_{\mathcal{O}_{X,x}}(M_x)`

({forward}`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finsum_of_finite_support` and
{forward}`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_finite_support`).
Only the finitely many points of the support contribute. No properness or dimension hypothesis is
needed.

The sheaf $`M` is the direct image of $`G = \iota^* M` along the inclusion
$`\iota : Z \longrightarrow X` of its scheme-theoretic support $`Z = V(\operatorname{Ann} M)`, which
is finite over $`k` ({name}`AlgebraicGeometry.Scheme.Modules.isFinite_subschemeι_annihilator_comp`).
Direct image along a closed immersion preserves cohomology, and on the affine scheme $`Z` the sheaf
$`G` has no higher cohomology. On $`Z`, the ring $`A = \Gamma(Z, \mathcal{O}_Z)` is a finite
$`k`-algebra, hence the product of its localizations, so the finite $`A`-module $`\Gamma(Z, G)` is
the product of its localizations $`A_{\mathfrak{q}} \otimes_A \Gamma(Z, G) \cong G_z` at the points
$`z` of $`Z`; the $`k`-dimension of the module $`G_z` over the local $`k`-algebra
$`\mathcal{O}_{Z,z}` is $`\mathcal{l}(G_z) \cdot [\kappa(z) : k]`
({name}`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_isFinite`). Finally,
$`\iota` identifies the stalk $`G_z` with $`M_{\iota z}`, and lengths over $`\mathcal{O}_{Z,z}` with
lengths over $`\mathcal{O}_{X,\iota z}`
({name}`AlgebraicGeometry.Scheme.Modules.length_stalk_pushforward`).

## Main results

* {name}`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_isFinite`: on a scheme
  $`Z` finite over $`k`, $`\dim_k \Gamma(Z, G) = \Sigma_z [\kappa(z) : k] \cdot \mathcal{l}(G_z)`
  for a coherent sheaf $`G`.
* {forward}`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_finite_support`: a
  coherent sheaf with finite support has no cohomology in positive degrees.
* {forward}`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finsum_of_finite_support`: the Euler
  characteristic of a coherent sheaf with finite support, truncated in any positive degree, is
  $`\Sigma_x [\kappa(x) : k] \cdot \mathcal{l}(M_x)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_finite_support`:
  the same formula for $`\dim_k \Gamma(X, M)`.

## References

* [The Stacks Project, Lemma 33.33.3](https://stacks.math.columbia.edu/tag/0AYT): for a coherent
  sheaf $`F` with zero-dimensional support, $`H^0(X, F) = \bigoplus_x F_x`, $`H^i(X, F) = 0` for
  $`i > 0` and $`\chi(X, F) = \dim_k H^0(X, F)`.
-/

public section

open CategoryTheory TopologicalSpace Module TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

include k in
/-- *A sheaf with finite support has no higher cohomology.* On a scheme locally of finite type over
a field {lean}`k`, a quasi-coherent sheaf of finite type with finite support has $`H^i(X, M) = 0`
for all $`i > 0`. -/
theorem subsingleton_cohomology_succ_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) (i : ℕ) :
    Subsingleton (Cohomology M (i + 1)) := by
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  obtain ⟨Z, ι, _, hfin, G, _, _, -, ⟨e⟩⟩ :=
    exists_iso_pushforward_of_finite_support M (X ↘ Spec (.of k)) hM
  -- The structure morphism of `Z` is the finite composite supplied by the support lemma.
  let : Z.Over (Spec (.of k)) := ⟨ι ≫ X ↘ Spec (.of k)⟩
  have : IsFinite (Z ↘ Spec (.of k)) := hfin
  have : ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  -- `Hⁱ(X, ι_* G) = Hⁱ(Z, G)`, which vanishes for `i > 0` on the affine scheme `Z`.
  have := subsingleton_cohomology_succ_of_isAffineHom (Z ↘ Spec (.of k)) G i
  exact ((cohomologyBaseLinearEquivOfIso k e (i + 1)).trans
    (ι.cohomologyPushforwardBaseLinearEquiv k G (i + 1))).toEquiv.subsingleton

/-- *The Euler characteristic of a sheaf with finite support is a sum of local lengths.* Let
{lean}`X` be a scheme locally of finite type over a field {lean}`k` and {lean}`M` a quasi-coherent
sheaf of finite type whose support $`\{x \mid M_x \neq 0\}` is finite. Then
$`\chi(X, M) = \sum_x [\kappa(x) : k] \cdot \ell_{\mathcal{O}_{X,x}}(M_x)`, the sum running over the
finitely many points of the support. Since {lean}`M` has no cohomology in positive degrees
({name}`Scheme.Modules.subsingleton_cohomology_succ_of_finite_support`), the truncation degree
$`n + 1` may be any positive integer. -/
theorem eulerCharBelow_eq_finsum_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) (n : ℕ) :
    eulerCharBelow k X M (n + 1) = ((∑ᶠ x : X, (X ↘ Spec (.of k)).residueDegree x *
      (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat : ℕ) : ℤ) := by
  have hχ : eulerCharBelow k X M (n + 1) = finrank k (Cohomology M 0) := by
    induction n with
    | zero => simp [eulerCharBelow_succ]
    | succ n ih =>
      have := subsingleton_cohomology_succ_of_finite_support k M hM n
      rw [eulerCharBelow_succ, ih, Module.finrank_zero_of_subsingleton (M := Cohomology M (n + 1)),
        Nat.cast_zero, mul_zero, add_zero]
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  obtain ⟨Z, ι, _, hfin, G, _, _, hι, ⟨e⟩⟩ :=
    exists_iso_pushforward_of_finite_support M (X ↘ Spec (.of k)) hM
  -- The structure morphism of `Z` is the finite composite supplied by the support lemma.
  let : Z.Over (Spec (.of k)) := ⟨ι ≫ X ↘ Spec (.of k)⟩
  have : IsFinite (Z ↘ Spec (.of k)) := hfin
  have : ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  rw [hχ, finrank_cohomology_congr k e 0, ι.finrank_cohomology_pushforward k G 0,
    finrank_cohomology_zero_eq_finrank_globalSections,
    finrank_globalSections_eq_finsum_of_isFinite k G]
  congr 1
  -- Reindex the sum over `Z` by the points of `X`; the points off `Z` have `M_x = 0`.
  refine (finsum_congr fun z ↦ ?_).trans
    (TauCeti.finsum_comp_eq_of_injective ι.isClosedEmbedding.injective
      (fun x ↦ (X ↘ Spec (.of k)).residueDegree x *
        (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat) (fun x hx ↦ ?_))
  · rw [← comp_over ι (Spec (.of k)), Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks ι, mul_one,
      ← length_stalk_pushforward ι G z]
    let ε : M.presheaf.stalk (ι z) ≃ₗ[X.presheaf.stalk (ι z)]
        ((pushforward ι).obj G).presheaf.stalk (ι z) :=
      PresheafOfModules.stalkLinearEquivCommRing (ι z) ((toPresheafOfModules X).mapIso e)
    rw [ε.length_eq]
  · have : Subsingleton (M.presheaf.stalk x) := by
      rw [hι] at hx
      exact not_nontrivial_iff_subsingleton.mp hx
    simp [Module.length_eq_zero]

/-- *The global sections of a sheaf with finite support.* Let {lean}`X` be a scheme locally of
finite type over a field {lean}`k` and {lean}`M` a quasi-coherent sheaf of finite type with finite
support. Then $`\dim_k \Gamma(X, M) = \sum_x [\kappa(x) : k] \cdot \ell_{\mathcal{O}_{X,x}}(M_x)`.
-/
theorem finrank_globalSections_eq_finsum_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) :
    finrank k Γ(M, ⊤) = ∑ᶠ x : X, (X ↘ Spec (.of k)).residueDegree x *
      (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat := by
  have h := eulerCharBelow_eq_finsum_of_finite_support k M hM 0
  rw [eulerCharBelow_succ, eulerCharBelow_zero, pow_zero, one_mul, zero_add,
    finrank_cohomology_zero_eq_finrank_globalSections] at h
  exact_mod_cast h

end AlgebraicGeometry.Scheme.Modules
