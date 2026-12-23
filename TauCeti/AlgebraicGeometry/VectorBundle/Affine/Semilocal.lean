/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.Modules.Biprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector bundles on semilocal affine schemes are free

A finitely generated flat module over a semilocal ring which has the same rank $`n` at every maximal
ideal is free of rank $`n` (Mathlib's {name}`Module.free_of_flat_of_finrank_eq`, Stacks 02M9).
Through the equivalence
{name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquiv)}`FiniteLocallyFreeSheaf.finiteProjectiveEquiv`
between finitely generated projective modules and finite locally free sheaves on an affine scheme, a
finite locally free sheaf of constant rank $`n` on an affine scheme whose ring of global functions
has finitely many maximal ideals is the free sheaf on $`n` generators.

This applies to every scheme finite over a field $`k`: its ring of global functions is a
finite-dimensional $`k`-algebra, hence Artinian, hence semilocal. So on such a scheme, for instance
on the closed subscheme cut out by an effective Cartier divisor on a curve, every vector bundle of
constant rank is trivial. For schemes finite over a field this is the higher-rank analogue of the
triviality of line bundles on discrete schemes
({name (scope := "TauCeti.AlgebraicGeometry.LineBundle.LocalRing")}`TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_discreteTopology`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum`:
  over a semilocal ring $`R`, a finite locally free sheaf of constant rank $`n` on
  $`\operatorname{Spec} R` is free on $`n` generators;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isAffine`:
  the same on an affine scheme with semilocal ring of global functions;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isFinite`:
  on a scheme finite over a field, every vector bundle of constant rank $`r` is $`\mathcal{O}^r`;
* {forward}`AlgebraicGeometry.Scheme.Hom.tensorPushforwardIsoBiproduct`: for a morphism
  $`f : Z \longrightarrow X` from such an affine scheme $`Z` and a vector bundle $`E` of constant
  rank $`r` on $`X`, $`E \otimes f_* G \cong (f_* G)^{\oplus r}` for every sheaf of modules $`G` on
  $`Z`, by the projection formula.

## References

* [The Stacks Project, Tag 02M9](https://stacks.math.columbia.edu/tag/02M9)
-/

public section

open CategoryTheory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf

/-- *Vector bundles over a semilocal ring are free.* If {lean}`R` has finitely many maximal ideals,
a finite locally free sheaf {lean}`E` on {lean}`Spec R` of rank {lean}`n` at every point is
isomorphic to the free sheaf on {lean}`n` generators. -/
theorem nonempty_iso_free_of_finite_maximalSpectrum {R : CommRingCat.{u}}
    [Finite (MaximalSpectrum R)] (E : FiniteLocallyFreeSheaf (Spec R)) {n : ℕ}
    (hn : ∀ x, E.rank x = n) : Nonempty (E ≅ free (Spec R) (ULift.{u} (Fin n))) := by
  obtain ⟨_, _⟩ := finite_projective_moduleSpecΓ E
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq R (moduleSpecΓFunctor.obj E.obj) n
    fun P ↦ by
      let _ := Ideal.Quotient.field P.asIdeal
      -- The rank of `R ⧸ P ⊗ Γ E` over the field `R ⧸ P` is its rank at the zero ideal, which
      -- is the rank of `Γ E` at the preimage `P` of the zero ideal.
      have h := Module.rankAtStalk_baseChange (R := R) (S := R ⧸ P.asIdeal)
        (M := moduleSpecΓFunctor.obj E.obj) ⟨⊥, Ideal.isPrime_bot⟩
      have hP : PrimeSpectrum.comap (algebraMap R (R ⧸ P.asIdeal)) ⟨⊥, Ideal.isPrime_bot⟩ =
          ⟨P.asIdeal, P.isMaximal.isPrime⟩ :=
        PrimeSpectrum.ext (by
          simp [Ideal.Quotient.algebraMap_eq, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker])
      rw [Module.rankAtStalk_eq_finrank_of_free, hP] at h
      exact h.trans ((rank_apply_eq_rankAtStalk E ⟨P.asIdeal, P.isMaximal.isPrime⟩).symm.trans
          (hn _))
  exact ⟨isoFreeOfBasis E (b.reindex Equiv.ulift.symm)⟩

namespace FixedRank

variable {X : Scheme.{u}} {r : ℕ}

/-- *Vector bundles on a semilocal affine scheme are free.* On an affine scheme {lean}`X` whose ring
of global functions has finitely many maximal ideals, every finite locally free sheaf of constant
rank {lean}`r` is isomorphic to the free sheaf $`\mathcal{O}_X^r`. -/
theorem nonempty_iso_free_of_isAffine [IsAffine X] [Finite (MaximalSpectrum Γ(X, ⊤))]
    (E : FixedRank X r) : Nonempty (E ≅ free X r) := by
  let φ := X.isoSpec
  obtain ⟨e⟩ := nonempty_iso_free_of_finite_maximalSpectrum
    ((FiniteLocallyFreeSheaf.pullback φ.inv).obj E.obj)
    fun x ↦ by rw [← pullback_obj_obj]; exact rank_apply _ x
  -- Pulling the trivialisation on `Spec Γ(X, ⊤)` back along `X ≅ Spec Γ(X, ⊤)` trivialises `E`.
  exact ⟨ObjectProperty.isoMk _ (((FiniteLocallyFreeSheaf.pullbackId X).app E.obj).symm ≪≫
    eqToIso (congrArg (fun f ↦ (FiniteLocallyFreeSheaf.pullback f).obj E.obj)
      φ.hom_inv_id.symm) ≪≫
    ((FiniteLocallyFreeSheaf.pullbackComp φ.hom φ.inv).app E.obj).symm ≪≫
    (FiniteLocallyFreeSheaf.pullback φ.hom).mapIso e ≪≫
    FiniteLocallyFreeSheaf.pullbackFreeIso φ.hom _ ≪≫ eqToIso (free_obj X r).symm)⟩

/-- *Vector bundles on a scheme finite over a field are free.* If {lean}`X` is finite over a field
{lean}`k`, every finite locally free sheaf of constant rank {lean}`r` on {lean}`X` is isomorphic to
$`\mathcal{O}_X^r`: the ring of global functions of {lean}`X` is a finite-dimensional
{lean}`k`-algebra, hence semilocal. -/
theorem nonempty_iso_free_of_isFinite (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [IsFinite (X ↘ Spec (.of k))] (E : FixedRank X r) : Nonempty (E ≅ free X r) := by
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of k))
  let _ : Algebra k Γ(X, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop).hom.toAlgebra
  have : Module.Finite k Γ(X, ⊤) := (X ↘ Spec (.of k)).moduleFinite_appTop rfl
  have : IsArtinianRing Γ(X, ⊤) := .of_finite k Γ(X, ⊤)
  exact nonempty_iso_free_of_isAffine E

end FixedRank

end FiniteLocallyFreeSheaf

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

variable {X Z : Scheme.{u}} (f : Z ⟶ X) [IsAffine Z] [Finite (MaximalSpectrum Γ(Z, ⊤))]

/-- *Twisting a direct image from a semilocal affine scheme by a vector bundle.* Let {lean}`Z` be an
affine scheme with finitely many closed points, $`f : Z \longrightarrow X` a morphism and {lean}`E`
a vector bundle of constant rank {lean}`r` on {lean}`X`. For every sheaf of modules {lean}`G` on
{lean}`Z`, $`E \otimes f_* G \cong (f_* G)^{\oplus r}`, through the projection formula
$`E \otimes f_* G \cong f_* (f^* E \otimes G)` and a chosen trivialization
$`f^* E \cong \mathcal{O}_Z^r` of the pullback of {lean}`E` to the semilocal scheme {lean}`Z`; the
isomorphism depends on that choice. -/
noncomputable def tensorPushforwardIsoBiproduct {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank X r)
    (G : Z.Modules) :
    E.obj.obj ⊗ (pushforward f).obj G ≅ ⨁ fun _ : Fin r ↦ (pushforward f).obj G :=
  have : HasBiproduct (C := Z.Modules) fun _ : ULift.{u} (Fin r) ↦ G :=
    HasBiproduct.of_hasCoproduct _
  -- `f^* E ≅ 𝒪_Z^r`, so `f^* E ⊗ G ≅ G ⊗ 𝒪_Z^r ≅ G^{⊕r}`.
  let e := (FiniteLocallyFreeSheaf.FixedRank.nonempty_iso_free_of_isAffine
    ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E)).some
  let e₁ : ((FiniteLocallyFreeSheaf.pullback f).obj E.obj).obj ≅
      SheafOfModules.free (R := Z.ringCatSheaf) (ULift.{u} (Fin r)) :=
    eqToIso (congrArg (·.obj) (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f E).symm) ≪≫
      (isFiniteLocallyFree Z).ι.mapIso
        ((FiniteLocallyFreeSheaf.isConstantRank Z r).ι.mapIso e) ≪≫
      eqToIso (by
        rw [ObjectProperty.ι_obj, ObjectProperty.ι_obj, FiniteLocallyFreeSheaf.FixedRank.free_obj,
          FiniteLocallyFreeSheaf.free_obj])
  let e₂ : ((FiniteLocallyFreeSheaf.pullback f).obj E.obj).obj ⊗ G ≅
      ⨁ fun _ : Fin r ↦ G :=
    whiskerRightIso e₁ G ≪≫ β_ _ G ≪≫
      -- `Z.ringCatSheaf` and `TauCeti.SheafOfModules.ringCatSheaf Z.sheaf` are definitionally
      -- equal.
      (G.biproductConstIsoTensorFree (R := Z.sheaf) (ULift.{u} (Fin r))).symm ≪≫
      biproduct.whiskerEquiv (f := fun _ : ULift.{u} (Fin r) ↦ G)
        (g := fun _ : Fin r ↦ G) Equiv.ulift fun _ ↦ Iso.refl _
  -- The projection formula, then `f_*` preserving the finite biproduct.
  (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f E.obj).app G ≪≫
    (pushforward f).mapIso e₂ ≪≫ (pushforward f).mapBiproduct _

end AlgebraicGeometry.Scheme.Hom
