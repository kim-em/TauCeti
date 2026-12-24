/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Prod

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of reduced forms: maps, symmetries and products

Symplectic reduction produces a manifold $`Z` with smooth maps $`i : Z \to M` into a manifold with a
form $`\sigma` and $`p : Z \to Q` onto a manifold with a form $`\eta`, such that
$`p^* \eta = i^* \sigma`. For Marsden–Weinstein–Meyer reduction, $`Z = \mu^{-1}(c)`, $`i` is its
inclusion, $`p : Z \to Z / G_c` the orbit projection and $`\eta` the reduced symplectic form
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ReducedForm")}`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_isSymplectic_mpullback_eq_mpullback`).
This file proves that such data are compatible with maps and products. As there, $`p` is assumed
surjective with surjective differentials (for instance a surjective submersion), which makes $`p^*`
injective on forms, so that $`\eta` is determined by $`i^* \sigma`.

* *Maps.* Let $`(i', p', \eta')` be data of the same kind for $`(M', \sigma')`, and let
  $`\varphi_Z : Z \to Z'` carry $`i^* \sigma` to $`i'^* \sigma'`, that is
  $`\varphi_Z^* (i'^* \sigma') = i^* \sigma`. This holds when $`\varphi_Z` is the restriction of a
  map $`\varphi : M \to M'` with $`\varphi^* \sigma' = \sigma` and
  $`i' \circ \varphi_Z = \varphi \circ i`, such as a $`G`-equivariant symplectic map, restricted to
  the levels. Then a map $`\varphi_Q : Q \to Q'` with $`\varphi_Q \circ p = p' \circ \varphi_Z`
  pulls the reduced form back to the reduced form, $`\varphi_Q^* \eta' = \eta`
  ({forward}`TauCeti.SmoothForm.mpullback_eq_of_mpullback_eq`). If $`p` is a surjective submersion
  out of a boundaryless manifold and $`\varphi_Z` carries the fibres of $`p` into fibres of $`p'`,
  such a smooth $`\varphi_Q` exists and is unique
  ({forward}`TauCeti.SmoothForm.existsUnique_comp_eq_and_mpullback_eq`). The fibre condition holds
  when the fibres of $`p` are the orbits of a group $`K` and $`\varphi_Z` intertwines the action of
  $`K` with an action of a group $`K'` over $`p'`, as the restriction of an equivariant map to the
  levels intertwines the stabilizers.
* *Symmetries.* Smooth invariant maps descend: a smooth map $`f` on $`M` with $`f \circ i` constant
  on the fibres of $`p` is $`F \circ p` on $`Z` for a unique smooth $`F` on $`Q`
  ({name}`Manifold.IsSubmersion.existsUnique_contMDiff_comp_eq` applied to $`f \circ i`), as in the
  reduction of Hamiltonian dynamics of
  {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction`. An action of a monoid $`L`
  on $`Z` by smooth maps preserving $`i^* \sigma` and the fibres of $`p`, such as a symmetry of
  $`(M, \sigma)` commuting with the action of $`G` and preserving $`\mu`, restricted to a level,
  descends to an action of $`L` on $`Q` by smooth maps preserving $`\eta`
  ({forward}`TauCeti.SmoothForm.exists_comp_eq_and_mpullback_eq_of_smul`).
* *Recognizing the reduced space.* Let $`\eta` be nondegenerate, as the reduced symplectic form is.
  A smooth surjection $`\Psi : Z \to N` onto a manifold of the dimension of $`Q`, with the same
  fibres as $`p` and with $`\Psi^* \tau = p^* \eta` for a form $`\tau` on $`N`, descends to a
  diffeomorphism $`\Phi : Q \to N` with $`\Phi \circ p = \Psi` and $`\Phi^* \tau = \eta`
  ({forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq`). So $`(N, \tau)` is
  the reduced space, as for the cotangent bundle of the orbit space in cotangent reduction at zero.
* *Products.* The product of the data $`(i_1, p_1, \eta_1)` and $`(i_2, p_2, \eta_2)` is reduction
  data for the product form:
  $`(p_1 \times p_2)^* (\eta_1 \boxplus \eta_2) = (i_1 \times i_2)^* (\sigma_1 \boxplus \sigma_2)`
  ({forward}`TauCeti.SmoothTwoForm.mpullback_prodMap_prod_eq_mpullback_prodMap_prod`). So the
  reduced form of the product is the product of the reduced forms
  ({forward}`TauCeti.SmoothTwoForm.eq_prod_of_mpullback_prodMap_eq`).

Except for the recognition of the reduced space, no statement needs the forms to be closed or
nondegenerate, and none needs $`i` to be an immersion.

## Main results

* {forward}`TauCeti.SmoothForm.mpullback_eq_of_mpullback_eq`: maps of reduction data pull reduced
  forms back to reduced forms.
* {forward}`TauCeti.SmoothForm.existsUnique_comp_eq_and_mpullback_eq`: a fibre-preserving map of
  levels induces a unique smooth map of the reduced spaces, which pulls back the reduced form.
* {forward}`TauCeti.SmoothForm.exists_comp_eq_and_mpullback_eq_of_smul`: an action on the level
  preserving the restricted form and the fibres descends to an action on the reduced space
  preserving the reduced form.
* {forward}`TauCeti.SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq`: a manifold with a
  form, receiving a surjection from the level with the fibres of the orbit projection which pulls
  its form back to the restricted form, is the reduced space.
* {forward}`TauCeti.SmoothTwoForm.mpullback_prodMap_prod_eq_mpullback_prodMap_prod`,
  {forward}`TauCeti.SmoothTwoForm.eq_prod_of_mpullback_prodMap_eq`: reduction of products.

## References

* J. Marsden, A. Weinstein, _Reduction of symplectic manifolds with symmetry_, Reports on
  Mathematical Physics 5 (1974), 121–130.
* J.-P. Ortega, T. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in Mathematics 222,
  Birkhäuser, 2004.
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M EZ HZ Z EQ HQ Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ 1 Z]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ 1 Q]
  {E' H' M' EZ' HZ' Z' EQ' HQ' Q' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [NormedAddCommGroup EZ'] [NormedSpace ℝ EZ'] [TopologicalSpace HZ']
  {IZ' : ModelWithCorners ℝ EZ' HZ'} [TopologicalSpace Z'] [ChartedSpace HZ' Z']
  [IsManifold IZ' 1 Z']
  [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} [TopologicalSpace Q'] [ChartedSpace HQ' Q']
  [IsManifold IQ' 1 Q']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {σ : SmoothForm I M F k} {η : SmoothForm IQ Q F k} {i : Z → M} {p : Z → Q}
  {σ' : SmoothForm I' M' F k} {η' : SmoothForm IQ' Q' F k} {i' : Z' → M'} {p' : Z' → Q'}
  {φZ : Z → Z'}

/-- *Maps of reduction data pull reduced forms back to reduced forms.* Let $`p^* \eta = i^* \sigma`
and $`p'^* \eta' = i'^* \sigma'`, where {lean}`p` is surjective with surjective differentials. If
{lean}`φZ : Z → Z'` satisfies $`\varphi_Z^* (i'^* \sigma') = i^* \sigma`, then every smooth
{lean}`φQ : Q → Q'` with {lean}`φQ ∘ p = p' ∘ φZ` satisfies $`\varphi_Q^* \eta' = \eta`. -/
theorem mpullback_eq_of_mpullback_eq (hi : ContMDiff IZ I ∞ i) (hp : ContMDiff IZ IQ ∞ p)
    (hi' : ContMDiff IZ' I' ∞ i') (hp' : ContMDiff IZ' IQ' ∞ p')
    (hpi : mpullback p hp η = mpullback i hi σ) (hpi' : mpullback p' hp' η' = mpullback i' hi' σ')
    (hsurj : Surjective p) (hdp : ∀ z, Surjective (mfderiv IZ IQ p z))
    (hφZ : ContMDiff IZ IZ' ∞ φZ) (hφZσ : mpullback φZ hφZ (mpullback i' hi' σ') = mpullback i hi σ)
    {φQ : Q → Q'} (hφQ : ContMDiff IQ IQ' ∞ φQ) (hpφ : φQ ∘ p = p' ∘ φZ) :
    mpullback φQ hφQ η' = η := by
  refine mpullback_injective_of_surjective hp hsurj hdp ?_
  -- `p^* φQ^* η' = φZ^* p'^* η' = φZ^* i'^* σ' = i^* σ = p^* η`.
  rw [hpi, ← hφZσ, ← hpi']
  simp only [mpullback_mpullback, hpφ]

/-- *A map of levels induces a map of reduced spaces.* Let $`p^* \eta = i^* \sigma` and
$`p'^* \eta' = i'^* \sigma'`, where {lean}`p` is a surjective smooth submersion out of a
boundaryless manifold. If a smooth map {lean}`φZ : Z → Z'` with
$`\varphi_Z^* (i'^* \sigma') = i^* \sigma` carries each fibre of {lean}`p` into a fibre of
{lean}`p'`, there is a unique map $`\varphi_Q : Q \to Q'` with
$`\varphi_Q \circ p = p' \circ \varphi_Z`; it is smooth and satisfies $`\varphi_Q^* \eta' = \eta`.
-/
theorem existsUnique_comp_eq_and_mpullback_eq [IZ.Boundaryless] (hi : ContMDiff IZ I ∞ i)
    (hp : IsSubmersion IZ IQ ∞ p) (hi' : ContMDiff IZ' I' ∞ i') (hp' : ContMDiff IZ' IQ' ∞ p')
    (hpi : mpullback p hp.contMDiff η = mpullback i hi σ)
    (hpi' : mpullback p' hp' η' = mpullback i' hi' σ') (hsurj : Surjective p)
    (hφZ : ContMDiff IZ IZ' ∞ φZ) (hφZσ : mpullback φZ hφZ (mpullback i' hi' σ') = mpullback i hi σ)
    (hfib : FactorsThrough (p' ∘ φZ) p) :
    ∃! φQ : Q → Q', φQ ∘ p = p' ∘ φZ ∧
      ∃ hφQ : ContMDiff IQ IQ' ∞ φQ, mpullback φQ hφQ η' = η := by
  obtain ⟨φQ, ⟨hφQ, hpφ⟩, -⟩ :=
    hp.existsUnique_contMDiff_comp_eq hsurj le_rfl (hp'.comp hφZ) hfib
  exact ⟨φQ, ⟨hpφ, hφQ, mpullback_eq_of_mpullback_eq hi hp.contMDiff hi' hp' hpi hpi' hsurj
      (hp.surjective_mfderiv (by simp)) hφZ hφZσ hφQ hpφ⟩,
    fun ψ hψ ↦ hsurj.injective_comp_right (hψ.1.trans hpφ.symm)⟩

/-- *Symmetries descend to the reduced space.* Let $`p^* \eta = i^* \sigma`, where {lean}`p` is a
surjective smooth submersion out of a boundaryless manifold. Let a monoid {lean}`L` act on {lean}`Z`
by smooth maps preserving $`i^* \sigma` and carrying fibres of {lean}`p` into fibres of {lean}`p`,
as a symmetry of $`(M, \sigma)` commuting with the action of $`G` and preserving $`\mu` acts on a
level $`\mu^{-1}(c)` and permutes the orbits of the stabilizer $`G_c`. Then the action descends
along {lean}`p` to an action of {lean}`L` on {lean}`Q` by smooth maps preserving {lean}`η`: there
are maps $`\varphi l : Q \to Q` with $`\varphi l \circ p = p \circ (l \cdot \cdot)`,
$`\varphi 1 = id` and $`\varphi(l \cdot l') = \varphi(l) \circ \varphi(l')`, each smooth with
$`(\varphi l)^* \eta = \eta`. -/
theorem exists_comp_eq_and_mpullback_eq_of_smul [IZ.Boundaryless] {L : Type*} [Monoid L]
    [MulAction L Z] (hi : ContMDiff IZ I ∞ i) (hp : IsSubmersion IZ IQ ∞ p)
    (hpi : mpullback p hp.contMDiff η = mpullback i hi σ) (hsurj : Surjective p)
    (hL : ∀ l : L, ContMDiff IZ IZ ∞ fun z : Z ↦ l • z)
    (hLσ : ∀ l : L, mpullback (fun z : Z ↦ l • z) (hL l) (mpullback i hi σ) = mpullback i hi σ)
    (hfib : ∀ l : L, FactorsThrough (fun z ↦ p (l • z)) p) :
    ∃ φ : L → Q → Q, (∀ l, φ l ∘ p = fun z ↦ p (l • z)) ∧ φ 1 = id ∧
      (∀ l l', φ (l * l') = φ l ∘ φ l') ∧ ∀ l, ∃ hφ : ContMDiff IQ IQ ∞ (φ l),
        mpullback (φ l) hφ η = η := by
  choose φ hφ using fun l : L ↦ existsUnique_comp_eq_and_mpullback_eq hi hp hi hp.contMDiff hpi
    hpi hsurj (hL l) (hLσ l) (hfib l)
  have hpφ (l : L) : φ l ∘ p = fun z ↦ p (l • z) := (hφ l).1.1
  -- The descended maps form an action of `L` on `Q`, since `p` is surjective and equivariant.
  let : SMul L Q := ⟨φ⟩
  let : MulAction L Q := hsurj.mulAction p fun l z ↦ (congrFun (hpφ l) z).symm
  exact ⟨φ, hpφ, funext (one_smul L), fun l l' ↦ funext (mul_smul l l'), fun l ↦ (hφ l).1.2⟩

end SmoothForm

namespace SmoothTwoForm

section Recognition

variable {EZ HZ Z EQ HQ Q EN HN N : Type*}
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z] [ChartedSpace HZ Z]
  [IsManifold IZ ∞ Z]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  [BoundarylessManifold IQ Q]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {p : Z → Q} {Ψ : Z → N} {η : SmoothTwoForm IQ Q} {τ : SmoothTwoForm IN N}

/-- *Recognizing a reduced space.* Let $`p : Z \to Q` be a surjective smooth submersion out of a
boundaryless manifold and {lean}`η` a nondegenerate two-form on {lean}`Q`, such as the orbit
projection of a level onto a reduced space and the reduced symplectic form. Let $`\Psi : Z \to N` be
a smooth surjection onto a manifold of the dimension of {lean}`Q`, whose fibres are those of
{lean}`p`, and which pulls a two-form {lean}`τ` back to $`p^* \eta`. Then {lean}`Ψ` descends to a
diffeomorphism $`\Phi : Q \to N` with $`\Phi \circ p = \Psi` and $`\Phi^* \tau = \eta`. -/
theorem exists_diffeomorph_comp_eq_and_mpullback_eq (hp : IsSubmersion IZ IQ ∞ p)
    (hpsurj : Surjective p) (hη : η.IsNondegenerate) (hΨ : ContMDiff IZ IN ∞ Ψ)
    (hΨsurj : Surjective Ψ) (hfib : ∀ z z', Ψ z = Ψ z' ↔ p z = p z')
    (hdim : Module.finrank ℝ EQ = Module.finrank ℝ EN)
    (hpΨ : SmoothForm.mpullback Ψ hΨ τ = SmoothForm.mpullback p hp.contMDiff η) :
    ∃ Φ : Q ≃ₘ⟮IQ, IN⟯ N, ⇑Φ ∘ p = Ψ ∧ SmoothForm.mpullback Φ Φ.contMDiff τ = η := by
  obtain ⟨Φ, ⟨hΦ, hΦp⟩, -⟩ :=
    hp.existsUnique_contMDiff_comp_eq hpsurj le_rfl hΨ fun z z' h ↦ (hfib z z').2 h
  -- `p^* Φ^* τ = Ψ^* τ = p^* η`, and pulling back along `p` is injective.
  have hpull : SmoothForm.mpullback Φ hΦ τ = η := by
    refine SmoothForm.mpullback_injective_of_surjective hp.contMDiff hpsurj
      (hp.surjective_mfderiv (by simp)) ?_
    rw [SmoothForm.mpullback_mpullback, ← hpΨ]
    simp only [hΦp]
  have hbij : Bijective Φ := by
    refine ⟨fun y y' hyy' ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := hpsurj y
      obtain ⟨z', rfl⟩ := hpsurj y'
      rw [← comp_apply (f := Φ), ← comp_apply (f := Φ), hΦp] at hyy'
      exact (hfib z z').1 hyy'
    · obtain ⟨z, rfl⟩ := hΨsurj x
      exact ⟨p z, congrFun hΦp z⟩
  -- Since `Φ^* τ = η` is nondegenerate, the differential of `Φ` is injective.
  have hinj (y : Q) : Injective (mfderiv IQ IN Φ y) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦
      isNondegenerate_iff_separatingLeft.1 hη y v fun w ↦ ?_
    rw [← hpull, SmoothForm.eval₂_mpullback, hv, SmoothBundleForm.eval₂_zero_left]
  have hloc : IsLocalDiffeomorph IQ IN ∞ Φ := fun y ↦
    isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ) hΦ.contMDiffOn isOpen_univ
      (Set.mem_univ y) BoundarylessManifold.isInteriorPoint (by simp) (hinj y) hdim
  refine ⟨hloc.diffeomorphOfBijective hbij, ?_, ?_⟩ <;>
    simp only [IsLocalDiffeomorph.coe_diffeomorphOfBijective, hΦp, hpull]

end Recognition

variable {E₁ H₁ M₁ EZ₁ HZ₁ Z₁ EQ₁ HQ₁ Q₁ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup EZ₁] [NormedSpace ℝ EZ₁] [TopologicalSpace HZ₁]
  {IZ₁ : ModelWithCorners ℝ EZ₁ HZ₁} [TopologicalSpace Z₁] [ChartedSpace HZ₁ Z₁]
  [IsManifold IZ₁ ∞ Z₁]
  [NormedAddCommGroup EQ₁] [NormedSpace ℝ EQ₁] [TopologicalSpace HQ₁]
  {IQ₁ : ModelWithCorners ℝ EQ₁ HQ₁} [TopologicalSpace Q₁] [ChartedSpace HQ₁ Q₁]
  [IsManifold IQ₁ ∞ Q₁]
  {E₂ H₂ M₂ EZ₂ HZ₂ Z₂ EQ₂ HQ₂ Q₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup EZ₂] [NormedSpace ℝ EZ₂] [TopologicalSpace HZ₂]
  {IZ₂ : ModelWithCorners ℝ EZ₂ HZ₂} [TopologicalSpace Z₂] [ChartedSpace HZ₂ Z₂]
  [IsManifold IZ₂ ∞ Z₂]
  [NormedAddCommGroup EQ₂] [NormedSpace ℝ EQ₂] [TopologicalSpace HQ₂]
  {IQ₂ : ModelWithCorners ℝ EQ₂ HQ₂} [TopologicalSpace Q₂] [ChartedSpace HQ₂ Q₂]
  [IsManifold IQ₂ ∞ Q₂]
  {σ₁ : SmoothTwoForm I₁ M₁} {η₁ : SmoothTwoForm IQ₁ Q₁} {i₁ : Z₁ → M₁} {p₁ : Z₁ → Q₁}
  {σ₂ : SmoothTwoForm I₂ M₂} {η₂ : SmoothTwoForm IQ₂ Q₂} {i₂ : Z₂ → M₂} {p₂ : Z₂ → Q₂}
  (hi₁ : ContMDiff IZ₁ I₁ ∞ i₁) (hp₁ : ContMDiff IZ₁ IQ₁ ∞ p₁)
  (hi₂ : ContMDiff IZ₂ I₂ ∞ i₂) (hp₂ : ContMDiff IZ₂ IQ₂ ∞ p₂)
  (hpi₁ : SmoothForm.mpullback p₁ hp₁ η₁ = SmoothForm.mpullback i₁ hi₁ σ₁)
  (hpi₂ : SmoothForm.mpullback p₂ hp₂ η₂ = SmoothForm.mpullback i₂ hi₂ σ₂)
include hpi₁ hpi₂

/-- *The product of reduction data is reduction data for the product form.* If
$`p_1^* \eta_1 = i_1^* \sigma_1` and $`p_2^* \eta_2 = i_2^* \sigma_2`, then
$`(p_1 \times p_2)^* (\eta_1 \boxplus \eta_2) = (i_1 \times i_2)^* (\sigma_1 \boxplus \sigma_2)` on
$`Z_1 \times Z_2`. -/
theorem mpullback_prodMap_prod_eq_mpullback_prodMap_prod :
    SmoothForm.mpullback (Prod.map p₁ p₂) (hp₁.prodMap hp₂) (η₁.prod η₂) =
      SmoothForm.mpullback (Prod.map i₁ i₂) (hi₁.prodMap hi₂) (σ₁.prod σ₂) := by
  rw [mpullback_prodMap_prod hp₁ hp₂, mpullback_prodMap_prod hi₁ hi₂, hpi₁, hpi₂]

/-- *The reduced form of a product is the product of the reduced forms.* If
$`p_1^* \eta_1 = i_1^* \sigma_1` and $`p_2^* \eta_2 = i_2^* \sigma_2`, where {lean}`p₁` and
{lean}`p₂` are surjective with surjective differentials, then every form {lean}`η` on
$`Q_1 \times Q_2` with $`(p_1 \times p_2)^* \eta = (i_1 \times i_2)^* (\sigma_1 \boxplus \sigma_2)`
is the product form $`\eta_1 \boxplus \eta_2`. -/
theorem eq_prod_of_mpullback_prodMap_eq (hsurj₁ : Surjective p₁)
    (hdp₁ : ∀ z, Surjective (mfderiv IZ₁ IQ₁ p₁ z)) (hsurj₂ : Surjective p₂)
    (hdp₂ : ∀ z, Surjective (mfderiv IZ₂ IQ₂ p₂ z)) {η : SmoothTwoForm (IQ₁.prod IQ₂) (Q₁ × Q₂)}
    (hη : SmoothForm.mpullback (Prod.map p₁ p₂) (hp₁.prodMap hp₂) η =
      SmoothForm.mpullback (Prod.map i₁ i₂) (hi₁.prodMap hi₂) (σ₁.prod σ₂)) :
    η = η₁.prod η₂ := by
  refine SmoothForm.mpullback_injective_of_surjective (hp₁.prodMap hp₂)
    (hsurj₁.prodMap hsurj₂) (fun z ↦ ?_)
    (hη.trans (mpullback_prodMap_prod_eq_mpullback_prodMap_prod hi₁ hp₁ hi₂ hp₂ hpi₁ hpi₂).symm)
  rw [mfderiv_prodMap ((hp₁ z.1).mdifferentiableAt (by simp)) ((hp₂ z.2).mdifferentiableAt
    (by simp))]
  exact (hdp₁ z.1).prodMap (hdp₂ z.2)

end SmoothTwoForm

end TauCeti
