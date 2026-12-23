/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
public import TauCeti.RingTheory.Grassmannian.Isotropic
import TauCeti.RingTheory.Grassmannian.Chart.Isotropic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The isotropic Grassmannian

Let $`\omega` be a bilinear form on a module $`M` over a commutative ring $`R`. A point of the
Grassmannian scheme $`G(k, M) = \operatorname{scheme}(R, M, k)` over $`\operatorname{Spec} A` is an
$`A`-submodule $`N` of $`A \otimes_{R} M` whose quotient is finite projective of constant rank $`k`
({name}`Module.Grassmannian.schemeHomEquiv`); it is _isotropic_ when the base change $`\omega_A` of
$`\omega` vanishes on $`N \times N`. This file constructs the *isotropic Grassmannian*, the closed
subscheme of $`G(k, M)` over which the tautological submodule is isotropic, and proves that it
represents the isotropic points: a morphism $`\operatorname{Spec} A \longrightarrow G(k, M)` over
$`\operatorname{Spec} R` factors through it exactly when the point it classifies is isotropic. For a
nondegenerate alternating form on $`R^{2m}` and quotient rank $`k = 2m - r`, this is the
Grassmannian of rank-$`r` isotropic subbundles. Nothing is assumed about the form or about $`2`, so
this covers characteristic $`2` with an actual alternating form.

The closed subscheme is the instance {name}`Module.Grassmannian.schemeIdealLocus` of the general
construction of closed subschemes of $`G(k, M)` cut out by ideals of points: isotropy is cut out by
the ideal {name}`Module.Grassmannian.isotropicLocus` of the values of $`\omega_A` on $`N \times N`,
whose formation commutes with base change ({name}`Module.Grassmannian.isotropicLocus_map`). Over an
affine open $`U` of $`G(k, M)`, the ideal of the isotropic Grassmannian is
{name (full := Module.Grassmannian.isotropicLocus)}`isotropicLocus` of the point over
$`\Gamma(G(k, M), U)` classifying the inclusion of $`U`.

## Main definitions

* {forward}`Module.Grassmannian.schemeIsotropicLocus`: the ideal sheaf on $`G(k, M)` of the
  isotropic Grassmannian of $`\omega`.
* {forward}`Module.Grassmannian.schemeIsotropicLocusHomEquiv`: for an $`R`-algebra $`A`, the
  isotropic points of $`G(k, A \otimes_{R} M; A)` are the morphisms from $`\operatorname{Spec} A`
  to the isotropic Grassmannian over $`\operatorname{Spec} R`.

## Main results

* {forward}`Module.Grassmannian.comap_toSchemeHom_schemeIsotropicLocus`: the inverse image of the
  isotropic Grassmannian along the morphism $`\operatorname{Spec} A \longrightarrow G(k, M)`
  classifying a point $`N` is the zero scheme of $`\operatorname{isotropicLocus}(N, \omega)`.
* {forward}`Module.Grassmannian.schemeIsotropicLocus_le_ker_toSchemeHom_iff`: *the universal
  property*; the morphism classifying $`N` factors through the isotropic Grassmannian exactly when
  $`N` is isotropic for $`\omega_A`.
* {forward}`Module.Grassmannian.exists_field_point_le_orthogonal` represents any point by an
  isotropic subspace over a field and identifies its image in the ambient Grassmannian.
* {forward}`Module.Grassmannian.isEmpty_subscheme_schemeIsotropicLocus_of_two_mul_lt_card`: the
  isotropic Grassmannian of a form with unit Gram determinant on a free module of rank $`n` is empty
  when $`2 k < n`.
* {forward}`Module.Grassmannian.nonempty_subscheme_schemeIsotropicLocus_of_toMatrix_eq_J`: for a
  symplectic basis of a module of rank $`2m`, it is nonempty over a nontrivial ring when
  $`m \le k \le 2m`.
* {forward}`Module.Grassmannian.nonempty_subscheme_schemeIsotropicLocus_iff`: for a symplectic basis
  of a module of rank $`2m` over a nontrivial ring, it is nonempty exactly when $`m \le k \le 2m`.

For a form with unit Gram determinant on a free module of rank $`n`, the isotropic Grassmannian of
quotient rank $`k` is empty when $`2 k < n`, since its points over residue fields would be isotropic
subspaces of more than half the dimension
({forward}`Module.Grassmannian.isEmpty_subscheme_schemeIsotropicLocus_of_two_mul_lt_card`); it is
also empty when $`k > n`, since a quotient of an $`n`-dimensional space has dimension at most $`n`.
For a symplectic basis of a module of rank $`2m`, the base point of the standard isotropic chart
shows that it is nonempty over a nontrivial ring when $`m \le k \le 2m`
({forward}`Module.Grassmannian.nonempty_subscheme_schemeIsotropicLocus_of_toMatrix_eq_J`), and this
range is sharp ({forward}`Module.Grassmannian.nonempty_subscheme_schemeIsotropicLocus_iff`). With
$`k = 2m - r`, the Grassmannian of rank-$`r` isotropic subbundles of a symplectic module of rank
$`2m` over a nontrivial ring is empty exactly when $`r > m`.

For $`M` finite over $`R`, the isotropic Grassmannian is proper over $`\operatorname{Spec} R` by
instance inference, as a closed subscheme of the proper Grassmannian scheme
({name (scope := "TauCeti.AlgebraicGeometry.Grassmannian.Proper")}`Module.Grassmannian.isProper_toSpec`).

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7, for
  closed conditions on the Grassmannian.
* E. Artin, _Geometric Algebra_ (1957), Chapter III, for the dimension bound on isotropic
  subspaces.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Scheme.IdealSheafData

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}

variable (k) in
/-- The ideal sheaf of the *isotropic Grassmannian* of a bilinear form {lean}`ω` on {lean}`M`: the
closed subscheme of the Grassmannian scheme $`G(k, M)` over which the tautological submodule is
isotropic for {lean}`ω`. A morphism $`\operatorname{Spec} A \longrightarrow G(k, M)` over
$`\operatorname{Spec} R`, classifying a point $`N` of $`G(k, A \otimes_{R} M; A)`, factors through
this closed subscheme exactly when $`N` is isotropic for the base change of {lean}`ω` to $`A`
({forward}`Module.Grassmannian.schemeIsotropicLocus_le_ker_toSchemeHom_iff`). Over an affine open
$`U`, its ideal is {name}`Module.Grassmannian.isotropicLocus` of the point over
$`\Gamma(G(k, M), U)` classifying the inclusion of $`U`. -/
noncomputable def schemeIsotropicLocus (ω : LinearMap.BilinForm R M) :
    (scheme R M k).IdealSheafData :=
  schemeIdealLocus (R := R) (M := M) (k := k) (fun N ↦ N.isotropicLocus ω)
    fun f N ↦ isotropicLocus_map f N ω

variable (k) in
/-- The isotropic Grassmannian is the closed locus of the isotropy ideals. -/
theorem schemeIsotropicLocus_def (ω : LinearMap.BilinForm R M) :
    schemeIsotropicLocus k ω =
      schemeIdealLocus (fun N ↦ N.isotropicLocus ω) (fun f N ↦ isotropicLocus_map f N ω) := (rfl)

/-- *The inverse image of the isotropic Grassmannian along a point.* For an {lean}`R`-algebra
{lean}`A` and a point {lean}`N` of {lean}`G(k, A ⊗[R] M; A)`, the inverse image of the isotropic
Grassmannian along the morphism $`\operatorname{Spec} A \longrightarrow G(k, M)` classifying
{lean}`N` is the zero scheme of {lean}`N.isotropicLocus ω`. -/
theorem comap_toSchemeHom_schemeIsotropicLocus (ω : LinearMap.BilinForm R M) {A : Type u}
    [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    (schemeIsotropicLocus k ω).comap (toSchemeHom N) =
      ofIdealTop ((N.isotropicLocus ω).map (Scheme.ΓSpecIso (.of A)).inv.hom) :=
  comap_toSchemeHom_schemeIdealLocus (R := R) (M := M) (k := k) (fun N ↦ N.isotropicLocus ω)
    (fun f N ↦ isotropicLocus_map f N ω) N

/-- *The universal property of the isotropic Grassmannian.* For an {lean}`R`-algebra {lean}`A`, the
morphism $`\operatorname{Spec} A \longrightarrow G(k, M)` classifying a point {lean}`N` of
{lean}`G(k, A ⊗[R] M; A)` factors through the isotropic Grassmannian exactly when {lean}`N` is
isotropic for the base change $`\omega_A` of {lean}`ω`, that is, when {lean}`N` lies in its own
orthogonal for $`\omega_A`. -/
theorem schemeIsotropicLocus_le_ker_toSchemeHom_iff (ω : LinearMap.BilinForm R M) {A : Type u}
    [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    schemeIsotropicLocus k ω ≤ (toSchemeHom N).ker ↔
      N.toSubmodule ≤ (ω.baseChange A).orthogonal N.toSubmodule :=
  (schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := M) (k := k)
    (fun N ↦ N.isotropicLocus ω) (fun f N ↦ isotropicLocus_map f N ω) N).trans
    (isotropicLocus_eq_bot_iff N ω)

variable (k) in
/-- *The isotropic Grassmannian represents the isotropic points of the Grassmannian.* For an
{lean}`R`-algebra {lean}`A`, the points $`N` of {lean}`G(k, A ⊗[R] M; A)` which are isotropic for
the base change $`\omega_A` of {lean}`ω` are in bijection with the morphisms from
$`\operatorname{Spec} A` to the isotropic Grassmannian over $`\operatorname{Spec} R`. The bijection
composes with the inclusion into $`G(k, M)` to the morphism classifying $`N`
({forward}`Module.Grassmannian.schemeIsotropicLocusHomEquiv_apply_comp_subschemeι` and
{forward}`Module.Grassmannian.toSchemeHom_schemeIsotropicLocusHomEquiv_symm_apply`). -/
noncomputable def schemeIsotropicLocusHomEquiv (ω : LinearMap.BilinForm R M) (A : Type u)
    [CommRing A] [Algebra R A] :
    {N : G(k, A ⊗[R] M; A) // N.toSubmodule ≤ (ω.baseChange A).orthogonal N.toSubmodule} ≃
      {h : Spec (.of A) ⟶ (schemeIsotropicLocus k ω).subscheme //
        h ≫ (schemeIsotropicLocus k ω).subschemeι ≫ toSpec R M k =
          Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  (Equiv.subtypeEquivRight fun N ↦ (isotropicLocus_eq_bot_iff N ω).symm).trans
    (schemeIdealLocusHomEquiv (R := R) (M := M) (k := k) (fun N ↦ N.isotropicLocus ω)
      (fun f N ↦ isotropicLocus_map f N ω) A)

/-- The morphism to the isotropic Grassmannian corresponding to an isotropic point {lean}`N`,
followed by the inclusion into the Grassmannian scheme, is the morphism classifying {lean}`N`. -/
@[reassoc (attr := simp)]
theorem schemeIsotropicLocusHomEquiv_apply_comp_subschemeι (ω : LinearMap.BilinForm R M)
    {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : G(k, A ⊗[R] M; A) // N.toSubmodule ≤ (ω.baseChange A).orthogonal N.toSubmodule}) :
    (schemeIsotropicLocusHomEquiv k ω A N).val ≫ (schemeIsotropicLocus k ω).subschemeι =
      toSchemeHom N.val :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := R) (M := M) (k := k)
    (fun N ↦ N.isotropicLocus ω) (fun f N ↦ isotropicLocus_map f N ω) _

/-- The isotropic point corresponding to a morphism {lean}`h` to the isotropic Grassmannian is the
point classified by {lean}`h` followed by the inclusion into the Grassmannian scheme. -/
@[simp]
theorem toSchemeHom_schemeIsotropicLocusHomEquiv_symm_apply (ω : LinearMap.BilinForm R M)
    {A : Type u} [CommRing A] [_alg : Algebra R A]
    (h : {h : Spec (.of A) ⟶ (schemeIsotropicLocus k ω).subscheme //
      h ≫ (schemeIsotropicLocus k ω).subschemeι ≫ toSpec R M k =
        Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((schemeIsotropicLocusHomEquiv k ω A).symm h).val =
      h.val ≫ (schemeIsotropicLocus k ω).subschemeι :=
  toSchemeHom_schemeIdealLocusHomEquiv_symm_apply (R := R) (M := M) (k := k)
    (fun N ↦ N.isotropicLocus ω) (fun f N ↦ isotropicLocus_map f N ω) h

/-- A point of the isotropic Grassmannian gives, at its residue field $`K`, a point of
$`G(k, K \otimes_{R} M; K)` that is isotropic for $`\omega_K` and maps to the image of the given
point in the ambient Grassmannian. -/
theorem exists_field_point_le_orthogonal {ω : LinearMap.BilinForm R M}
    (x : (schemeIsotropicLocus k ω).subscheme) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra R K) (N : G(k, K ⊗[R] M; K))
      (p : Spec (.of K)), N.toSubmodule ≤ (ω.baseChange K).orthogonal N.toSubmodule ∧
        toSchemeHom N p = (schemeIsotropicLocus k ω).subschemeι x := by
  let Z := (schemeIsotropicLocus k ω).subscheme
  -- the residue field at `x` is an `R`-algebra through the structure morphism of `Z`
  let K : Type u := Z.residueField x
  obtain ⟨φ, hφ⟩ := Spec.map_surjective
    (Z.fromSpecResidueField x ≫ (schemeIsotropicLocus k ω).subschemeι ≫ toSpec R M k)
  let alg : Algebra R K := φ.hom.toAlgebra
  have hφ' : Z.fromSpecResidueField x ≫ (schemeIsotropicLocus k ω).subschemeι ≫
      toSpec R M k = Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    exact hφ.symm
  let N := (schemeIsotropicLocusHomEquiv k ω K).symm ⟨Z.fromSpecResidueField x, hφ'⟩
  have hp : toSchemeHom N.val =
      Z.fromSpecResidueField x ≫ (schemeIsotropicLocus k ω).subschemeι :=
    toSchemeHom_schemeIsotropicLocusHomEquiv_symm_apply (k := k) (A := K) (_alg := alg) ω
      ⟨_, hφ'⟩
  have hpx : toSchemeHom N.val (default : Spec (.of K)) =
      (schemeIsotropicLocus k ω).subschemeι x := by
    rw [hp, Scheme.Hom.comp_apply, Z.fromSpecResidueField_apply]
  exact ⟨K, inferInstance, alg, N.val, default, N.property, hpx⟩

/-- *The isotropic Grassmannian of a large rank is empty.* Let {lean}`ω` be a bilinear form on a
free module {lean}`M` with basis {lean}`b` indexed by {lean}`ι`, whose Gram matrix has unit
determinant. If $`2 k < |\iota|`, the isotropic Grassmannian of quotient rank {lean}`k` is the empty
scheme. For a symplectic form on $`R^{2m}` and $`k = 2m - r`, this says that there are no isotropic
subbundles of rank $`r > m`. -/
theorem isEmpty_subscheme_schemeIsotropicLocus_of_two_mul_lt_card {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι R M) {ω : LinearMap.BilinForm R M}
    (hω : IsUnit (LinearMap.BilinForm.toMatrix b ω).det) (hk : 2 * k < Fintype.card ι) :
    IsEmpty (schemeIsotropicLocus k ω).subscheme := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K, _, _, N, -, hN, -⟩ := exists_field_point_le_orthogonal x
  have := card_le_two_mul_of_le_orthogonal b hω hN
  omega

/-- *The isotropic Grassmannian of a symplectic module is nonempty in the expected range.* Let
{lean}`b` be a symplectic basis of {lean}`M` indexed by $`\iota \oplus \iota`, with Gram matrix
{name}`Matrix.J` for {lean}`ω`, so {lean}`M` has rank $`2m` with $`m = |\iota|`. Over a nontrivial
ring, the isotropic Grassmannian of quotient rank {lean}`k` with $`m \le k \le 2m` is nonempty:
relabelling {lean}`b` by
$`\iota \simeq \operatorname{Fin}(2m - k) \oplus \operatorname{Fin}(k - m)`, it has the point over
{lean}`R` given by the span of the first $`2m - k` vectors $`b(\operatorname{inl}(i))`, the base
point of the standard isotropic chart.
-/
theorem nonempty_subscheme_schemeIsotropicLocus_of_toMatrix_eq_J [Nontrivial R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis (ι ⊕ ι) R M) {ω : LinearMap.BilinForm R M}
    (hb : LinearMap.BilinForm.toMatrix b ω = Matrix.J ι R) (hk₁ : Fintype.card ι ≤ k)
    (hk₂ : k ≤ 2 * Fintype.card ι) :
    Nonempty (schemeIsotropicLocus k ω).subscheme := by
  -- relabel `b` as a symplectic basis indexed by `(Fin r ⊕ κ) ⊕ (Fin r ⊕ κ)`
  let σ : ι ≃ Fin (2 * Fintype.card ι - k) ⊕ Fin (k - Fintype.card ι) :=
    Fintype.equivOfCardEq (by simp; omega)
  let b' := b.reindex (σ.sumCongr σ)
  have hb' : LinearMap.BilinForm.toMatrix b' ω = Matrix.J _ R := by
    rw [← Matrix.reindex_sumCongr_J R σ, ← hb]
    ext i j
    simp [b', LinearMap.BilinForm.toMatrix_apply]
  let e : Fin k ≃ Fin (k - Fintype.card ι) ⊕ (Fin (2 * Fintype.card ι - k) ⊕
      Fin (k - Fintype.card ι)) :=
    Fintype.equivFinOfCardEq (by simp; omega) |>.symm
  -- the base point of the standard isotropic chart, an isotropic point over `R`
  let N := (isotropicChartEquiv b' e R hb').symm 0
  let h := schemeIsotropicLocusHomEquiv k ω R
    ⟨N.val.val, (isotropicLocus_eq_bot_iff _ ω).mp N.property⟩
  obtain ⟨p⟩ : Nonempty (Spec (.of R)) := inferInstance
  exact ⟨h.val p⟩

/-- *The nonemptiness range of the isotropic Grassmannian.* Let {lean}`b` be a symplectic basis of
{lean}`M` indexed by $`\iota \oplus \iota`, with Gram matrix {name}`Matrix.J` for {lean}`ω`, so
{lean}`M` has rank $`2m` with $`m = |\iota|`. Over a nontrivial ring, the isotropic Grassmannian of
quotient rank {lean}`k` is nonempty exactly when $`m \le k \le 2m`. With $`k = 2m - r`, the
isotropic subbundles of rank $`r` form a nonempty scheme exactly when $`r \le m`. -/
theorem nonempty_subscheme_schemeIsotropicLocus_iff [Nontrivial R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis (ι ⊕ ι) R M) {ω : LinearMap.BilinForm R M}
    (hb : LinearMap.BilinForm.toMatrix b ω = Matrix.J ι R) :
    Nonempty (schemeIsotropicLocus k ω).subscheme ↔
      Fintype.card ι ≤ k ∧ k ≤ 2 * Fintype.card ι := by
  refine ⟨fun ⟨x⟩ ↦ ?_, fun h ↦
    nonempty_subscheme_schemeIsotropicLocus_of_toMatrix_eq_J b hb h.1 h.2⟩
  obtain ⟨K, _, _, N, -, hN, -⟩ := exists_field_point_le_orthogonal x
  have h₁ := card_le_two_mul_of_le_orthogonal b (hb ▸ Matrix.isUnit_det_J ι R) hN
  -- a quotient of `K ⊗[R] M` has dimension at most `2m`
  have := Module.Finite.of_basis (b.baseChange K)
  have h₂ := Submodule.finrank_quotient_le N.toSubmodule
  rw [finrank_quotient, Module.finrank_eq_card_basis (b.baseChange K)] at h₂
  simp only [Fintype.card_sum] at h₁ h₂
  omega

end Module.Grassmannian
