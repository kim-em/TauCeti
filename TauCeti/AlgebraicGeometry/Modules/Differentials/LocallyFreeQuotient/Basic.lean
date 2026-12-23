/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally free quotients of the sheaf of differentials

For a commutative ring $`k`, a scheme $`X` over $`\operatorname{Spec} k` and $`d : \mathbb{N}`, the
sheaf of relative differentials $`\Omega_{X/k}` _admits a locally free quotient of rank $`d`_ when
there is an epimorphism of $`\mathcal{O}_X`-modules $`\Omega_{X/k} \longrightarrow E` onto a finite
locally free sheaf $`E` of constant rank $`d`. This is the condition of Nobile's triviality
criterion for the Nash blowup and the hypothesis of the differential smoothness criteria.

On the empty scheme the predicate holds for every $`d`, the zero sheaf having every constant rank.
The predicate is sensitive to the characteristic: for the cusp $`y^2 = x^3` and $`d = 1` it holds
over $`\mathbb{F}_2`, where $`dx` is torsion and $`dx \mapsto 0`, $`dy \mapsto 1` is a free
quotient, but not over $`\mathbb{Q}`.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.HasLocallyFreeQuotientOfDifferentials)}`HasLocallyFreeQuotientOfDifferentials`
  applied to $`k`, $`X` and $`d`: $`\Omega_{X/k}` admits a locally free quotient of rank $`d`;
* {forward (full := TauCeti.AlgebraicGeometry.hasLocallyFreeQuotientOfDifferentials_iff)}`hasLocallyFreeQuotientOfDifferentials_iff`:
  the defining existential condition;
* {forward (full := TauCeti.AlgebraicGeometry.hasLocallyFreeQuotientOfDifferentials_of_isEmpty)}`hasLocallyFreeQuotientOfDifferentials_of_isEmpty`
  and
  {forward (full := TauCeti.AlgebraicGeometry.hasLocallyFreeQuotientOfDifferentials_zero)}`hasLocallyFreeQuotientOfDifferentials_zero`:
  the predicate holds for every rank on the empty scheme, and for rank $`0` on every scheme;
* {forward (full := TauCeti.AlgebraicGeometry.HasLocallyFreeQuotientOfDifferentials.of_isOpenImmersion)}`HasLocallyFreeQuotientOfDifferentials.of_isOpenImmersion`
  and
  {forward (full := TauCeti.AlgebraicGeometry.HasLocallyFreeQuotientOfDifferentials.restrict)}`HasLocallyFreeQuotientOfDifferentials.restrict`:
  the predicate passes to open subschemes;
* {forward (full := TauCeti.AlgebraicGeometry.hasLocallyFreeQuotientOfDifferentials_of_smoothOfRelativeDimension)}`hasLocallyFreeQuotientOfDifferentials_of_smoothOfRelativeDimension`:
  on a scheme smooth of relative dimension $`d`, the identity of $`\Omega_{X/k}` witnesses the
  predicate;
* {forward (full := TauCeti.AlgebraicGeometry.hasLocallyFreeQuotientOfDifferentials_of_smooth)}`hasLocallyFreeQuotientOfDifferentials_of_smooth`:
  a smooth scheme pure of dimension $`d` over a field has a locally free quotient of rank $`d` of
  its differentials;
* {forward (full := TauCeti.AlgebraicGeometry.le_of_hasLocallyFreeQuotientOfDifferentials)}`le_of_hasLocallyFreeQuotientOfDifferentials`:
  on a nonempty scheme smooth of relative dimension $`d`, there is no locally free quotient of rank
  greater than $`d`;
* {forward (full := TauCeti.AlgebraicGeometry.HasLocallyFreeQuotientOfDifferentials.exists_surjective_stalk)}`HasLocallyFreeQuotientOfDifferentials.exists_surjective_stalk`:
  the forward direction of the stalk criterion, that at every point $`x` there is a surjective
  $`\mathcal{O}_{X,x}`-linear map $`\Omega_{\mathcal{O}_{X,x}/k} \to \mathcal{O}_{X,x}^d`. The stalk
  of a locally free quotient $`\Omega_{X/k} \longrightarrow E` at $`x` is surjective, $`E_x` is free
  of rank $`d`, and the stalk of $`\Omega_{X/k}` is $`\Omega_{\mathcal{O}_{X,x}/k}`;
* {forward (full := TauCeti.AlgebraicGeometry.HasLocallyFreeQuotientOfDifferentials.le_finrank_kaehlerDifferential_stalk)}`HasLocallyFreeQuotientOfDifferentials.le_finrank_kaehlerDifferential_stalk`:
  the rank $`d` of a locally free quotient is at most the rank of $`\Omega_{\mathcal{O}_{X,x}/k}` at
  any point $`x` where that module is finitely generated.

## References

* A. Nobile, _Notes on Nash modification_, Section 2 and Proposition 2.3.
* D. Duarte and L. Núñez-Betancourt, _Nash blowups in prime characteristic_, Lemma 2.4.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [CommRing k]

/-- The sheaf of relative differentials $`\Omega_{X/k}` admits a locally free quotient of rank
{lean}`d`: there are a finite locally free $`\mathcal{O}_X`-module $`E` of constant rank {lean}`d`
and an epimorphism of $`\mathcal{O}_X`-modules $`\Omega_{X/k} \longrightarrow E`. -/
def HasLocallyFreeQuotientOfDifferentials (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ) :
    Prop :=
  ∃ (E : FiniteLocallyFreeSheaf.FixedRank X d) (q : X.relativeDifferentials k ⟶ E.obj.obj), Epi q

/-- $`\Omega_{X/k}` admits a locally free quotient of rank {lean}`d` if and only if there is an
epimorphism from it onto a finite locally free sheaf of constant rank {lean}`d`. -/
theorem hasLocallyFreeQuotientOfDifferentials_iff (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (d : ℕ) :
    HasLocallyFreeQuotientOfDifferentials k X d ↔
      ∃ (E : FiniteLocallyFreeSheaf.FixedRank X d) (q : X.relativeDifferentials k ⟶ E.obj.obj),
        Epi q :=
  Iff.rfl

/-- On the empty scheme, $`\Omega_{X/k}` admits a locally free quotient of every rank {lean}`d`. -/
theorem hasLocallyFreeQuotientOfDifferentials_of_isEmpty (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsEmpty X] (d : ℕ) : HasLocallyFreeQuotientOfDifferentials k X d :=
  ⟨FiniteLocallyFreeSheaf.FixedRank.free X d, 0,
    Scheme.Modules.Hom.epi_of_forall_exists_surjective_smul _ fun x ↦ isEmptyElim x⟩

/-- On every scheme, $`\Omega_{X/k}` admits a locally free quotient of rank $`0`, namely the zero
quotient. -/
theorem hasLocallyFreeQuotientOfDifferentials_zero (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    HasLocallyFreeQuotientOfDifferentials k X 0 :=
  have h : Limits.IsZero (FiniteLocallyFreeSheaf.FixedRank.free X 0).obj.obj := by
    rw [FiniteLocallyFreeSheaf.FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]
    exact TauCeti.SheafOfModules.isZero_free _
  ⟨FiniteLocallyFreeSheaf.FixedRank.free X 0, 0, h.epi _⟩

variable {k}

namespace HasLocallyFreeQuotientOfDifferentials

/-- A locally free quotient of rank {lean}`d` of $`\Omega_{X/k}` restricts along an open immersion
$`f : Y \longrightarrow X` over $`\operatorname{Spec} k`: the pullback of the quotient, composed
with the identification of $`\Omega_{Y/k}` with the restriction of $`\Omega_{X/k}`, is a locally
free quotient of rank {lean}`d` of $`\Omega_{Y/k}`. -/
theorem of_isOpenImmersion {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (f : Y ⟶ X) [IsOpenImmersion f] [f.IsOver (Spec (.of k))] {d : ℕ}
    (h : HasLocallyFreeQuotientOfDifferentials k X d) :
    HasLocallyFreeQuotientOfDifferentials k Y d := by
  obtain ⟨E, q, hq⟩ := h
  refine ⟨(FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E,
    (relativeDifferentialsRestrictIso k f).inv ≫
      (Scheme.Modules.restrictFunctorIsoPullback f).hom.app _ ≫
      (Scheme.Modules.pullback f).map q ≫ eqToHom (by simp), ?_⟩
  -- Pullback is a left adjoint, so it preserves epimorphisms.
  exact epi_comp' inferInstance (epi_comp' inferInstance (epi_comp' inferInstance inferInstance))

/-- A locally free quotient of rank {lean}`d` of $`\Omega_{X/k}` restricts to every open subscheme
of {lean}`X`. -/
theorem restrict {X : Scheme.{u}} [X.Over (Spec (.of k))] {d : ℕ}
    (h : HasLocallyFreeQuotientOfDifferentials k X d) (V : X.Opens) :
    HasLocallyFreeQuotientOfDifferentials k V d :=
  h.of_isOpenImmersion V.ι

/-- *Stalk criterion, forward direction.* If $`\Omega_{X/k}` admits a locally free quotient of rank
{lean}`d`, then at every point {lean}`x` of {lean}`X` there is a surjective
$`\mathcal{O}_{X,x}`-linear map from the Kähler differentials $`\Omega_{\mathcal{O}_{X,x}/k}` onto
$`\mathcal{O}_{X,x}^d`. -/
theorem exists_surjective_stalk {X : Scheme.{u}} [X.Over (Spec (.of k))] {d : ℕ}
    (h : HasLocallyFreeQuotientOfDifferentials k X d) (x : X) :
    ∃ g : Ω[X.presheaf.stalk x⁄k] →ₗ[X.presheaf.stalk x] (Fin d → X.presheaf.stalk x),
      Function.Surjective g := by
  obtain ⟨E, q, _⟩ := h
  let b := Module.finBasisOfFinrankEq _ _
    ((FiniteLocallyFreeSheaf.finrank_stalk E.obj x).trans (E.rank_apply x))
  refine ⟨b.equivFun.toLinearMap ∘ₗ q.stalkₗ x ∘ₗ
    (X.relativeDifferentialsStalkEquiv k x).symm.toLinearMap, ?_⟩
  exact b.equivFun.surjective.comp
    ((q.stalkₗ_surjective_of_epi x).comp (LinearEquiv.surjective _))

/-- If $`\Omega_{X/k}` admits a locally free quotient of rank {lean}`d`, then {lean}`d` is at most
the rank of the Kähler differentials $`\Omega_{\mathcal{O}_{X,x}/k}` at every point {lean}`x` of
{lean}`X` where they are finitely generated over $`\mathcal{O}_{X,x}`. -/
theorem le_finrank_kaehlerDifferential_stalk {X : Scheme.{u}} [X.Over (Spec (.of k))] {d : ℕ}
    (h : HasLocallyFreeQuotientOfDifferentials k X d) (x : X)
    [Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k]] :
    d ≤ Module.finrank (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] := by
  obtain ⟨g, hg⟩ := h.exists_surjective_stalk x
  simpa using LinearMap.finrank_le_finrank_of_surjective hg

end HasLocallyFreeQuotientOfDifferentials

variable (k) (X : Scheme.{u}) [X.Over (Spec (.of k))]

variable (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]

/-- On a scheme smooth of relative dimension {lean}`d` over $`\operatorname{Spec} k`, the identity
of $`\Omega_{X/k}`, which is finite locally free of constant rank {lean}`d`, is a locally free
quotient of rank {lean}`d`. -/
theorem hasLocallyFreeQuotientOfDifferentials_of_smoothOfRelativeDimension :
    HasLocallyFreeQuotientOfDifferentials k X d :=
  ⟨FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials k X d, eqToHom (by simp),
    inferInstance⟩

/-- *No locally free quotient of excess rank on a smooth scheme.* If {lean}`X` is nonempty and
smooth of relative dimension {lean}`d` over $`\operatorname{Spec} k` and $`\Omega_{X/k}` admits a
locally free quotient of rank {lean}`e`, then $`e \le d`. -/
theorem le_of_hasLocallyFreeQuotientOfDifferentials [Nonempty X] {e : ℕ}
    (h : HasLocallyFreeQuotientOfDifferentials k X e) : e ≤ d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  simpa [finrank_kaehlerDifferential_stalk k X d x] using h.le_finrank_kaehlerDifferential_stalk x

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ}

variable (k X d) in
/-- *A smooth scheme has a locally free quotient of its differentials.* If {lean}`X` is smooth over
a field {lean}`k` and pure of dimension {lean}`d`, then $`\Omega_{X/k}` admits a locally free
quotient of rank {lean}`d`. -/
theorem hasLocallyFreeQuotientOfDifferentials_of_smooth [Smooth (X ↘ Spec (.of k))]
    (h : IsPureDimensional d X) : HasLocallyFreeQuotientOfDifferentials k X d := by
  have : SmoothOfRelativeDimension d (X ↘ Spec (.of k)) := smoothLocusOfDim_eq_top_iff.mp <| by
    rw [smoothLocusOfDim_eq_smoothLocus h, Scheme.Hom.smoothLocus_eq_top]
  exact hasLocallyFreeQuotientOfDifferentials_of_smoothOfRelativeDimension k X d

end Field

end

end TauCeti.AlgebraicGeometry
