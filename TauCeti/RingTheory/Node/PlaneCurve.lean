/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import TauCeti.RingTheory.LocalRing.Coordinates
public import TauCeti.RingTheory.Node.Cotangent.Basic
public import TauCeti.RingTheory.Node.Hessian
import TauCeti.RingTheory.Smooth.Jacobian
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import scripts.DocRoles

set_option doc.verso true

/-!
# The local ring at a node is a plane curve singularity

Let $`K` be a field and let $`A = Q / (g_1, \ldots, g_c)` be a quotient of a local $`K`-algebra
$`Q`, essentially of finite type and formally smooth over $`K`, whose differentials $`\Omega_{Q/K}`
are free of rank $`c + 1`: for instance the local ring at a point of a curve cut out by $`c`
equations in affine $`(c + 1)`-space. Suppose that the singular locus of $`A`, cut out by the first
Fitting ideal of $`\Omega_{A/K}`, is unramified over $`K` and contains the closed point, as at a
node of a nodal curve over $`K`. This file shows that $`A` is then a plane curve singularity whose
quadratic part is nondegenerate: $`A \cong P / (f)`, where $`P` is a formally smooth local
$`K`-algebra, the local ring of a smooth surface, with coordinates $`y_1, y_2` (they generate
$`\mathfrak{m}_P`, and $`dy_1, dy_2` is a basis of $`\Omega_{P/K}`), $`f \in \mathfrak{m}_P^2`, and
the Hessian determinant of $`f` with respect to $`y_1, y_2` is a unit. Writing
$`f = a y_1^2 + b y_1 y_2 + c y_2^2`, the last condition says that $`b^2 - 4ac` is a unit
({name}`TauCeti.isUnit_det_hessian_iff_isUnit_discrim`), so that the quadratic part of $`f` cuts out
two distinct tangent lines, possibly conjugate over a separable quadratic extension of the residue
field. These are the tangent directions of the two branches through the node.

The smoothness of $`Q` is essential: freeness of $`\Omega_{Q/K}` alone does not make $`Q` regular in
positive characteristic. For instance, in characteristic $`p`, the quotient of
$`K[x, y, z]_{x, y, z} / (z^p)` by $`z - x^p` and $`x y` is $`K[x, y]_{x, y} / (x^{p^2}, x y)`.
It satisfies the hypotheses on $`A` without being a node, since the corresponding $`P` is the
nonreduced ring $`K[x, y]_{x, y} / (x^{p^2})`.

The proof assembles three facts: the residue field at a node is separable over $`K`, so $`Q` has
coordinates ({name}`TauCeti.exists_coordinates`); the cotangent space at a node is a plane
({name}`TauCeti.finrank_cotangentSpace_eq_two`), so $`A` is a hypersurface in a local ring $`P` with
two coordinates ({name}`TauCeti.exists_hypersurface_presentation`), which is formally smooth because
the differentials of the relations cutting it out extend to a basis of $`\Omega_{Q/K}`
({name}`TauCeti.formallySmooth_quotient_of_basis_kaehlerDifferential`); and the nodal criterion
forces the Hessian of that hypersurface to be nondegenerate
({name}`TauCeti.mem_maximalIdeal_sq_and_isUnit_det_hessian_of_formallyUnramified`).

A presentation $`S = K[x_1, \ldots, x_{c+1}] / (f_1, \ldots, f_c)`, such as a standard syntomic
presentation of relative dimension one, localizes at every prime $`q` of $`S` to such a quotient,
with $`Q` the localization of the polynomial ring, which is formally smooth. So the theorem applies
at every point of the singular locus of $`S` when that singular locus is unramified over $`K`.

## Main results

* {forward}`TauCeti.exists_hypersurface_presentation_of_formallyUnramified`: the local ring at a
  node of a quotient of $`Q` by $`c` relations is a plane curve singularity with nondegenerate
  quadratic part.
* {forward}`Algebra.Presentation.exists_hypersurface_presentation_of_formallyUnramified`: the same
  for the localization at a singular point of an algebra presented by $`c + 1` generators and $`c`
  relations.

## References

* [Stacks Project, Section 53.19, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46): nodes of
  curves, defined by a nondegenerate quadratic form in two variables.
* [Stacks Project, Lemma 53.20.1, Tag 0C58](https://stacks.math.columbia.edu/tag/0C58): the
  singular-locus criterion for families of nodal curves.
-/

public section

noncomputable section

open IsLocalRing KaehlerDifferential Module

namespace TauCeti

variable {K Q A ι σ : Type*} [Field K] [CommRing Q] [Algebra K Q] [IsLocalRing Q]
  [Algebra.EssFiniteType K Q] [Algebra.FormallySmooth K Q] [CommRing A] [Algebra K A]
  [Algebra.EssFiniteType K A] [Fintype ι] [Fintype σ]
  [Algebra.FormallyUnramified K (A ⧸ fittingIdeal A Ω[A⁄K] 1)]

/-- *The local ring at a node is a plane curve singularity.* Let {lean}`Q` be a local
{lean}`K`-algebra, essentially of finite type and formally smooth over a field {lean}`K`, whose
differentials {lean}`Ω[Q⁄K]` have a basis indexed by {lean}`ι`, and let $`\pi : Q \to A` be a
surjection whose kernel is generated by $`|\iota| - 1` relations $`g : \sigma \to Q`. Suppose that
$`A / \operatorname{Fitt}_1(\Omega_{A/K})` is unramified over {lean}`K` and that
$`\operatorname{Fitt}_1(\Omega_{A/K})` is a proper ideal. Then all relations but one, $`g s_0`, cut
out a formally smooth local ring $`P = Q / (g s : s \ne s_0)` with coordinates
$`y : \operatorname{Fin}(2) \to Q`: the images of the $`y_j` generate $`\mathfrak{m}_P` and their
differentials form a basis of $`\Omega_{P/K}`. The image $`f` of $`g s_0` in $`P` lies in
$`\mathfrak{m}_P^2` and has a unit Hessian determinant, and {lean}`π` induces a {lean}`K`-algebra
isomorphism $`P / (f) \simeq A`. -/
theorem exists_hypersurface_presentation_of_formallyUnramified (b : Basis ι Q Ω[Q⁄K])
    (π : Q →ₐ[K] A) (hπ : Function.Surjective π) {g : σ → Q}
    (hg : RingHom.ker (π : Q →+* A) = Ideal.span (Set.range g))
    (hσ : Fintype.card σ + 1 = Fintype.card ι)
    (hsing : fittingIdeal A Ω[A⁄K] 1 ≠ ⊤) :
    ∃ (s₀ : σ) (_ : IsLocalRing (Q ⧸ Ideal.span (g '' {s₀}ᶜ))) (y : Fin 2 → Q)
      (b' : Basis (Fin 2) (Q ⧸ Ideal.span (g '' {s₀}ᶜ)) Ω[(Q ⧸ Ideal.span (g '' {s₀}ᶜ))⁄K]),
      Algebra.FormallySmooth K (Q ⧸ Ideal.span (g '' {s₀}ᶜ)) ∧
      maximalIdeal (Q ⧸ Ideal.span (g '' {s₀}ᶜ)) =
        Ideal.span (Set.range (Ideal.Quotient.mk _ ∘ y)) ∧
      (∀ j, b' j = D K _ (Ideal.Quotient.mk _ (y j))) ∧
      Ideal.Quotient.mk _ (g s₀) ∈ maximalIdeal (Q ⧸ Ideal.span (g '' {s₀}ᶜ)) ^ 2 ∧
      IsUnit (hessian (fun i ↦ (b'.coord i).compDer (D K _)) (Ideal.Quotient.mk _ (g s₀))).det ∧
      ∃ φ : ((Q ⧸ Ideal.span (g '' {s₀}ᶜ)) ⧸
          Ideal.span {Ideal.Quotient.mk (Ideal.span (g '' {s₀}ᶜ)) (g s₀)}) ≃ₐ[K] A,
        ∀ q, φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ q)) = π q := by
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hsing (Subsingleton.elim _ _)
  have : IsLocalRing A := .of_surjective' (π : Q →+* A) hπ
  have : IsLocalHom π := ⟨(IsLocalHom.of_surjective (π : Q →+* A) hπ).map_nonunit⟩
  -- The residue field of `Q` is that of `A`, which is étale over `K` at a node.
  have := formallyEtale_residueField_of_fittingIdeal_ne_top hsing
  have hκ : Function.Bijective (ResidueField.mapAlgHom π) := by
    refine ⟨RingHom.injective _, fun z ↦ ?_⟩
    obtain ⟨q, rfl⟩ := (residue_surjective.comp hπ) z
    exact ⟨residue Q q, ResidueField.mapAlgHom_residue π q⟩
  have : Algebra.FormallyEtale K (ResidueField Q) := .of_equiv (AlgEquiv.ofBijective _ hκ).symm
  -- Choose coordinates of `Q`; since the cotangent space of `A` is a plane, `A` is a hypersurface
  -- in a local ring with two coordinates.
  have : IsNoetherianRing Q := Algebra.EssFiniteType.isNoetherianRing K Q
  obtain ⟨x, b₀, hx, hb₀⟩ := exists_coordinates (IsNoetherian.noetherian _) b
  have h2 := finrank_cotangentSpace_eq_two hsing
  have := exists_hypersurface_presentation b₀ hx hb₀ (π : Q →+* A) hπ hg (by omega)
  rw [h2] at this
  obtain ⟨s₀, hloc, y, b', hQy, hy', hb', hf2, φ, hφ⟩ := this
  -- The differentials of the relations `g s` with `s ≠ s₀` and of the `yⱼ` form a basis of
  -- `Ω[Q⁄K]`, so `P` is formally smooth by the Jacobian criterion.
  have hsmooth : Algebra.FormallySmooth K (Q ⧸ Ideal.span (g '' {s₀}ᶜ)) := by
    classical
    rw [Set.image_eq_range]
    refine b₀.formallySmooth_quotient_of_coordinates
      (fun i ↦ hx ▸ Ideal.subset_span ⟨i, rfl⟩) hb₀ (y := y) ?_ ?_
    · rw [Fintype.card_compl_set, Set.card_singleton, Fintype.card_fin]
      have := Fintype.card_pos_iff.2 ⟨s₀⟩
      omega
    · rwa [← Set.image_eq_range]
  -- `φ` is a `K`-algebra isomorphism, so it carries the singular locus of `A` to that of `P ⧸ (f)`,
  -- which is therefore unramified and contains the closed point.
  let φ' : ((Q ⧸ Ideal.span (g '' {s₀}ᶜ)) ⧸
      Ideal.span {Ideal.Quotient.mk (Ideal.span (g '' {s₀}ᶜ)) (g s₀)}) ≃ₐ[K] A :=
    AlgEquiv.ofCommutes (e := φ) fun k ↦ (hφ (algebraMap K Q k)).trans (π.commutes k)
  have hfit := fittingIdeal_kaehlerDifferential_eq_map_algEquiv φ' 1
  have : Algebra.FormallyUnramified K (((Q ⧸ Ideal.span (g '' {s₀}ᶜ)) ⧸
      Ideal.span {Ideal.Quotient.mk (Ideal.span (g '' {s₀}ᶜ)) (g s₀)}) ⧸
      fittingIdeal _ Ω[((Q ⧸ Ideal.span (g '' {s₀}ᶜ)) ⧸
        Ideal.span {Ideal.Quotient.mk (Ideal.span (g '' {s₀}ᶜ)) (g s₀)})⁄K]
        (Fintype.card (Fin 2) - 1)) :=
    .of_equiv (Ideal.quotientEquivAlg _ _ φ' hfit).symm
  have hsing' : fittingIdeal _ Ω[((Q ⧸ Ideal.span (g '' {s₀}ᶜ)) ⧸
        Ideal.span {Ideal.Quotient.mk (Ideal.span (g '' {s₀}ᶜ)) (g s₀)})⁄K]
      (Fintype.card (Fin 2) - 1) ≠ ⊤ := fun h ↦ hsing <| by
    rw [hfit]
    simp only [Fintype.card_fin] at h
    rw [h, Ideal.map_top]
  exact ⟨s₀, hloc, y, b', hsmooth, hy', hb', hf2,
    (mem_maximalIdeal_sq_and_isUnit_det_hessian_of_formallyUnramified b' hy' hb' hsing').2, φ',
    hφ⟩

end TauCeti

namespace Algebra.Presentation

open TauCeti

variable {K S ι σ : Type*} [Field K] [CommRing S] [Algebra K S] [Algebra.EssFiniteType K S]
  [Fintype ι] [Fintype σ] [Algebra.FormallyUnramified K (S ⧸ fittingIdeal S Ω[S⁄K] 1)]

/-- *The local ring at a node of a presented curve is a plane curve singularity.* Let
$`S = K[x_1, \ldots, x_{c+1}] / (f_1, \ldots, f_c)` be presented over a field {lean}`K` by $`c + 1`
generators and $`c` relations, with $`S / \operatorname{Fitt}_1(\Omega_{S/K})` unramified over
{lean}`K`, and let {lean}`q` be a prime of {lean}`S` containing
$`\operatorname{Fitt}_1(\Omega_{S/K})`. Let {lean}`Q` be the localization of the polynomial ring at
the inverse image of {lean}`q`, and $`g(s)` the image in {lean}`Q` of the relation $`f_s`. Then all
relations but one, $`g s_0`, cut out a formally smooth local ring $`P = Q / (g s : s \ne s_0)` with
coordinates $`y : \operatorname{Fin}(2) \to Q`, the image $`f` of $`g s_0` in {lean}`P` lies in
$`\mathfrak{m}_P^2` and has a unit Hessian determinant, and $`P / (f)` is isomorphic to the
localization of {lean}`S` at {lean}`q`, compatibly with the maps from the polynomial ring. -/
theorem exists_hypersurface_presentation_of_formallyUnramified (P : Presentation K S ι σ)
    (hP : Fintype.card σ + 1 = Fintype.card ι) (q : Ideal S) [q.IsPrime]
    (hq : fittingIdeal S Ω[S⁄K] 1 ≤ q) (Q : Type*) [CommRing Q] [Algebra P.Ring Q] [Algebra K Q]
    [IsScalarTower K P.Ring Q] [IsLocalization.AtPrime Q (q.comap (algebraMap P.Ring S))] :
    ∃ (s₀ : σ) (_ : IsLocalRing (Q ⧸ Ideal.span ((algebraMap P.Ring Q ∘ P.relation) '' {s₀}ᶜ)))
      (y : Fin 2 → Q)
      (b' : Basis (Fin 2) (Q ⧸ Ideal.span ((algebraMap P.Ring Q ∘ P.relation) '' {s₀}ᶜ))
        Ω[(Q ⧸ Ideal.span ((algebraMap P.Ring Q ∘ P.relation) '' {s₀}ᶜ))⁄K]),
      Algebra.FormallySmooth K (Q ⧸ Ideal.span ((algebraMap P.Ring Q ∘ P.relation) '' {s₀}ᶜ)) ∧
      maximalIdeal (Q ⧸ Ideal.span ((algebraMap P.Ring Q ∘ P.relation) '' {s₀}ᶜ)) =
        Ideal.span (Set.range (Ideal.Quotient.mk _ ∘ y)) ∧
      (∀ j, b' j = D K _ (Ideal.Quotient.mk _ (y j))) ∧
      Ideal.Quotient.mk _ (algebraMap P.Ring Q (P.relation s₀)) ∈
        maximalIdeal (Q ⧸ Ideal.span ((algebraMap P.Ring Q ∘ P.relation) '' {s₀}ᶜ)) ^ 2 ∧
      IsUnit (hessian (fun i ↦ (b'.coord i).compDer (D K _))
        (Ideal.Quotient.mk _ (algebraMap P.Ring Q (P.relation s₀)))).det ∧
      ∃ φ : ((Q ⧸ Ideal.span ((algebraMap P.Ring Q ∘ P.relation) '' {s₀}ᶜ)) ⧸
          Ideal.span {(Ideal.Quotient.mk (Ideal.span ((algebraMap P.Ring Q ∘ P.relation) '' {s₀}ᶜ))
            (algebraMap P.Ring Q (P.relation s₀)))}) ≃ₐ[K] Localization.AtPrime q,
        ∀ r : P.Ring, φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (algebraMap P.Ring Q r))) =
          algebraMap S (Localization.AtPrime q) (algebraMap P.Ring S r) := by
  set q' := q.comap (algebraMap P.Ring S)
  let A := Localization.AtPrime q
  have : IsLocalRing Q := IsLocalization.AtPrime.isLocalRing Q q'
  have : Algebra.EssFiniteType P.Ring Q := .of_isLocalization Q q'.primeCompl
  have : Algebra.EssFiniteType K Q := .comp K P.Ring Q
  have : Algebra.FormallyEtale P.Ring Q := .of_isLocalization q'.primeCompl
  have : Algebra.FormallySmooth K Q := .comp K P.Ring Q
  -- Localizing `P.Ring → S` gives a surjection `Q → A` whose kernel is generated by the relations.
  have hT : q'.primeCompl.map (algebraMap P.Ring S) = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective _ P.algebraMap_surjective q
  have : IsLocalization (q'.primeCompl.map (algebraMap P.Ring S)) A := by
    rw [hT]
    infer_instance
  let π₀ : Q →+* A :=
    IsLocalization.map A (algebraMap P.Ring S) (hT.symm ▸ q'.primeCompl.le_comap_map)
  have hπ₀ (r : P.Ring) : π₀ (algebraMap P.Ring Q r) = algebraMap S A (algebraMap P.Ring S r) :=
    IsLocalization.map_eq _ _
  let π : Q →ₐ[K] A := { π₀ with
    commutes' := fun k ↦ by
      rw [IsScalarTower.algebraMap_apply K P.Ring Q k]
      exact (hπ₀ _).trans (by rw [← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]) }
  have hπ : Function.Surjective π :=
    IsLocalization.map_surjective_of_surjective _ _ _ P.algebraMap_surjective
  have hker : RingHom.ker (π : Q →+* A) =
      Ideal.span (Set.range (algebraMap P.Ring Q ∘ P.relation)) := by
    rw [Set.range_comp, ← Ideal.map_span, P.span_range_relation_eq_ker]
    exact IsLocalization.ker_map (S := Q) A (algebraMap P.Ring S) hT
  -- The differentials of `Q` are free on the `dxᵢ`.
  let b : Basis ι Q Ω[Q⁄K] :=
    (isBaseChange_of_formallyEtale K P.Ring Q).basis (mvPolynomialBasis K ι)
  -- The singular locus of `A` is unramified and contains the closed point.
  have := formallyUnramified_localization_quotient_fittingIdeal (K := K) q.primeCompl
  have hsing : fittingIdeal A Ω[A⁄K] 1 ≠ ⊤ := by
    rw [(isBaseChange_of_formallyEtale K S A).fittingIdeal_eq_map 1]
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      ((Ideal.map_mono hq).trans (Localization.AtPrime.map_eq_maximalIdeal (I := q)).le)
  obtain ⟨s₀, hloc, y, b', hsm, hy, hb', hf2, hH, φ, hφ⟩ :=
    TauCeti.exists_hypersurface_presentation_of_formallyUnramified b π hπ hker hP hsing
  exact ⟨s₀, hloc, y, b', hsm, hy, hb', hf2, hH, φ, fun r ↦ (hφ _).trans (hπ₀ r)⟩

end Algebra.Presentation
