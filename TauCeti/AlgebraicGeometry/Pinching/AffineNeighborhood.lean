/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatible affine neighbourhoods of a pinching datum

Let $`i : Z \longrightarrow Y` be a closed immersion and $`g : Z \longrightarrow Z'` a closed map of
schemes, such as a finite morphism, and let $`z'` be a point of $`Z'` whose fibre $`g^{-1}(z')` is
finite. Suppose the finite set $`i(g^{-1}(z'))` lies in an affine open $`W` of $`Y`. Then there are
affine opens $`U \subseteq Y` and $`V \subseteq Z'` with $`z' \in V` and $`i^{-1}(U) = g^{-1}(V)`,
that is $`U \cap Z = g^{-1}(V)`. In particular $`U` contains $`i(g^{-1}(z'))`. Moreover $`U` and
$`V` can be chosen inside any prescribed open neighbourhoods of $`i(g^{-1}(z'))` and $`z'`, so such
compatible pairs form a basis of neighbourhoods.

These are the charts on which Ferrand pinches $`Y` along $`g`: over a compatible pair the pinched
scheme is the spectrum of the fibre product of rings
$`\Gamma(Y, U) \times_{\Gamma(Z, U \cap Z)} \Gamma(Z', V)`, and the basis property lets the affine
pinches over overlapping pairs be compared on smaller compatible pairs.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_preimage_eq_preimage`: compatible
  affine neighbourhoods $`U` and $`V` with $`i^{-1}(U) = g^{-1}(V)`, inside prescribed
  neighbourhoods.

## References

* D. Ferrand, _Conducteur, descente et pincement_, Bull. Soc. Math. France 131 (2003),
  Théorème 7.1 B and its proof.
* [Stacks Project, Lemma 37.14.2](https://stacks.math.columbia.edu/tag/0E25).
-/

public section

namespace AlgebraicGeometry.Scheme.Hom

variable {Z Y Z' : Scheme}

/-- *Compatible affine neighbourhoods* (Ferrand). Let $`i : Z \longrightarrow Y` be a closed
immersion and $`g : Z \longrightarrow Z'` a closed map, and let $`z' : Z'` have finite fibre
$`g^{-1}(z')` whose image under {lean}`i` lies in an affine open {lean}`W` of {lean}`Y`. Then for
all open neighbourhoods {lean}`U₀` of $`i(g^{-1}(z'))` and {lean}`V₀` of {lean}`z'` there are affine
opens $`U \le U_0` of {lean}`Y` and $`V \le V_0` of {lean}`Z'` with $`z' \in V` and
$`i^{-1}(U) = g^{-1}(V)`. Taking $`U_0 = W` and $`V_0 = \top` gives a single compatible pair.

A finite {lean}`g` is closed with finite fibres
({name (scope := "Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed")}`AlgebraicGeometry.Scheme.Hom.isClosedMap`,
{name (scope := "Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite")}`AlgebraicGeometry.Scheme.Hom.finite_preimage_singleton`).
-/
theorem exists_isAffineOpen_preimage_eq_preimage (i : Z ⟶ Y) (g : Z ⟶ Z')
    [IsClosedImmersion i] (hg : IsClosedMap g) {z' : Z'} (hfin : (g ⁻¹' {z'}).Finite)
    {W : Y.Opens} (hW : IsAffineOpen W) (hgW : g ⁻¹' {z'} ⊆ i ⁻¹ᵁ W)
    {U₀ : Y.Opens} (hgU₀ : g ⁻¹' {z'} ⊆ i ⁻¹ᵁ U₀) {V₀ : Z'.Opens} (hV₀ : z' ∈ V₀) :
    ∃ (U : Y.Opens) (V : Z'.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧ U ≤ U₀ ∧ V ≤ V₀ ∧
      z' ∈ V ∧ i ⁻¹ᵁ U = g ⁻¹ᵁ V := by
  set F := g ⁻¹' {z'}
  -- Shrink `W` to an affine basic open `W'` that still contains `i(F)` and lies in `U₀`.
  obtain ⟨r, hFr, hrU₀⟩ := hW.exists_basicOpen_superset_le (hfin.image i)
    (Set.image_subset_iff.mpr hgW) (Set.image_subset_iff.mpr hgU₀)
  set W' := Y.basicOpen r
  have hW' : IsAffineOpen W' := hW.basicOpen r
  have hiW' : IsAffineOpen (i ⁻¹ᵁ W') := hW'.preimage i
  have hFW' : F ⊆ i ⁻¹ᵁ W' := Set.image_subset_iff.mp hFr
  -- An affine `V' ∋ z'` inside `V₀`, and a basic open `D(s)` of the affine `i⁻¹(W')` between
  -- `F` and `g⁻¹(V')`.
  obtain ⟨V', hV', hzV', hV'V₀⟩ := exists_isAffineOpen_mem_and_subset hV₀
  have hFV' : F ⊆ g ⁻¹ᵁ V' := fun z hz ↦ g.mem_preimage.mpr (hz.symm ▸ hzV')
  obtain ⟨s, hFs, hsV'⟩ := hiW'.exists_basicOpen_superset_le hfin hFW' hFV'
  -- Since `g` is closed, shrink `V'` to a basic open `D(h) ∋ z'` with `g⁻¹(D(h)) ⊆ D(s)`.
  obtain ⟨M, hM, hMs⟩ := Filter.mem_comap.mp
    (hg.comap_nhds_le ((Z.basicOpen s).isOpen.mem_nhdsSet.mpr hFs))
  obtain ⟨M', hM'M, hM', hzM'⟩ := mem_nhds_iff.mp hM
  obtain ⟨h, hhM, hzh⟩ := hV'.exists_basicOpen_le (V := ⟨M', hM'⟩) ⟨z', hzM'⟩ hzV'
  have hgh : g ⁻¹ᵁ Z'.basicOpen h ≤ Z.basicOpen s := fun _ hx ↦ hMs (hM'M (hhM hx))
  -- `g⁻¹(D(h))` is a basic open of `D(s)`, hence of `i⁻¹(W')`; lift its equation along `i`.
  obtain ⟨t, ht⟩ := hiW'.basicOpen_basicOpen_is_basicOpen s (g.appLE V' _ hsV' h)
  rw [Scheme.basicOpen_appLE, inf_eq_right.mpr hgh] at ht
  obtain ⟨e, rfl⟩ := i.app_surjective W' hW' t
  refine ⟨Y.basicOpen e, Z'.basicOpen h, hW'.basicOpen e, hV'.basicOpen h,
    (Y.basicOpen_le e).trans hrU₀, (Z'.basicOpen_le h).trans hV'V₀, hzh, ?_⟩
  rw [Scheme.preimage_basicOpen, ht]

end AlgebraicGeometry.Scheme.Hom
