/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Flat
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import TauCeti.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.CategoryTheory.Limits.Shapes.Kernels
import scripts.DocRoles

set_option doc.verso true

/-!
# A finite projective complex computing the cohomology of every base change

Let $`R` be a Noetherian ring, $`X` a scheme over $`R` and $`M` a quasi-coherent sheaf on $`X` which
is flat over $`R`, that is whose stalks are flat $`R`-modules. Suppose that $`X` is covered by
finitely many opens $`U 0, \ldots, U (N - 1)` whose nonempty finite intersections are affine, for
instance a finite affine open cover of a quasi-compact scheme with affine diagonal, and that the
cohomology modules $`H^n(X, M)` are finitely generated over $`R`, as they are for a coherent sheaf
on a proper scheme. This file constructs a complex $`P` of finitely generated projective
$`R`-modules, concentrated in degrees $`0, \ldots, N - 1`, with a morphism $`\psi` from $`P` to the
ordered Čech complex of $`M` which remains a quasi-isomorphism after every extension of scalars, so
that for every ring map $`R \to R'`, with base change $`Y = X \times_R R'` and projection
$`g : Y \longrightarrow X`,

$`H^n(Y, g^* M) \cong H^n(R' \otimes_R P)` for every $`n`

({forward}`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback`). This is
the complex of Mumford's _Abelian Varieties_, §5, and of Stacks Lemma 0B91: the cohomology of $`M`
on all base changes of $`X`, in particular on all its fibres $`X \times_R \kappa(p)`, is computed by
one bounded complex of finite projective modules. It is the source of the semicontinuity theorem and
of the theorem on cohomology and base change.

The proof feeds the ordered Čech complex of $`M` into the algebraic lemma of Mumford and
Grothendieck, {name}`CochainComplex.exists_quasiIso_finite_projective`. The Čech complex
$`\check{C}(U, M)` of the $`R`-modules of sections of $`M` consists of flat modules
({name}`AlgebraicGeometry.Scheme.Modules.flat_cechComplexFunctor_obj_X_of_flat_stalk`), computes
$`H^n(X, M)` ({name}`AlgebraicGeometry.Scheme.Modules.homologyCechComplexLinearEquiv`), and after
extension of scalars to $`R'` computes $`H^n(Y, g^* M)`
({module}`TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange`), but it is unbounded. Ordering the
cover, the ordered Čech complex $`\check{C}_o(U, M)` of strictly increasing tuples vanishes in
degrees $`\ge N` ({name}`TauCeti.CategoryTheory.isZero_strictMonoCechComplexFunctor_obj_X`) and is
homotopy equivalent to $`\check{C}(U, M)`
({name}`TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv`). The homotopy equivalence
survives extension of scalars, and the terms of $`\check{C}_o(U, M)` are direct summands of those of
$`\check{C}(U, M)`, hence flat. So $`\check{C}_o(U, M)`, extended from $`\mathbb{N}` to
$`\mathbb{Z}`, is a bounded complex of flat modules with finitely generated cohomology which
computes the cohomology of every base change of $`M`, and Mumford's lemma replaces it by a finite
projective complex compatibly with every base change.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.orderedCechComplex`: the ordered Čech complex
  $`\check{C}_o(U, M)` of $`R`-modules, extended to $`\mathbb{Z}`.
* {forward}`TauCeti.AlgebraicGeometry.orderedCechComplexToExtend`: the homotopy equivalence
  ({forward}`TauCeti.AlgebraicGeometry.homotopyEquivalences_orderedCechComplexToExtend`) from
  $`\check{C}_o(U, M)` to the Čech complex $`\check{C}(U, M)` extended to $`\mathbb{Z}`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.nonempty_linearEquiv_homology_orderedCechComplex` and
  {forward}`TauCeti.AlgebraicGeometry.nonempty_linearEquiv_homology_extendScalars_orderedCechComplex`:
  $`\check{C}_o(U, M)` computes the cohomology of $`M`, and after extension of scalars to $`R'` the
  cohomology of its pullback to $`X \times_R R'`.
* {forward}`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback`: the
  complex $`P` above, with the quasi-isomorphism $`\psi : P \longrightarrow \check{C}_o(U, M)`.
* {forward}`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback_of_compactSpace`:
  such a complex for a quasi-compact scheme with affine diagonal, built from a finite affine open
  cover.
* {forward}`TauCeti.AlgebraicGeometry.isIso_kernelComparison_cech_of_isIso_kernelComparison_ordered`
  and
  {forward}`TauCeti.AlgebraicGeometry.epi_kernelComparison_cech_iff_epi_kernelComparison_ordered`:
  for a complex with a map to $`\check{C}_o(U, M)` which is an isomorphism on $`H^0` before and
  after extension of scalars, the comparison map of extension of scalars on the kernel of its first
  differential is an isomorphism, or an epimorphism, exactly when that of $`\check{C}(U, M)` is; the
  two comparison maps are isomorphic as arrows.

## References

* D. Mumford, _Abelian Varieties_, Tata Institute, 1970, §5, the lemma on cohomology and base
  change and its proof.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Proposition III.12.2 and
  Lemma III.12.3.
* [The Stacks Project, Lemma 0B91](https://stacks.math.columbia.edu/tag/0B91).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {ι : Type u}
  (U : ι → X.Opens) (M : X.Modules)

variable (R) in
/-- The ordered Čech complex of the {lean}`R`-modules of sections of {lean}`M` for an ordered family
of opens {lean}`U`, the complex of strictly increasing tuples of members of {lean}`U`, extended from
$`\mathbb{N}` to $`\mathbb{Z}` by zero in negative degrees. -/
abbrev orderedCechComplex [LinearOrder ι] : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((strictMonoCechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).extend
    embeddingUpNat

variable (R) in
/-- The comparison from the ordered Čech complex $`\check{C}_o(U, M)` to the Čech complex
$`\check{C}(U, M)`, both extended from $`\mathbb{N}` to $`\mathbb{Z}`: the extension of the inverse
of {name}`TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv`. -/
def orderedCechComplexToExtend [LinearOrder ι] :
    orderedCechComplex R U M ⟶
      ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).extend
        embeddingUpNat :=
  HomologicalComplex.extendMap
    (strictMonoCechComplexHomotopyEquiv U ((sectionsBasePresheafFunctor R).obj M)).inv
    embeddingUpNat

variable (R) in
/-- {name}`orderedCechComplexToExtend` is the extension from $`\mathbb{N}` to $`\mathbb{Z}` of the
inverse of {name}`TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv`. -/
lemma orderedCechComplexToExtend_def [LinearOrder ι] :
    orderedCechComplexToExtend R U M = HomologicalComplex.extendMap
      (strictMonoCechComplexHomotopyEquiv U ((sectionsBasePresheafFunctor R).obj M)).inv
      embeddingUpNat :=
  (rfl)

variable (R) in
/-- The comparison from the ordered to the full Čech complex is a homotopy equivalence. -/
lemma homotopyEquivalences_orderedCechComplexToExtend [LinearOrder ι] :
    HomologicalComplex.homotopyEquivalences (ModuleCat R) (.up ℤ)
      (orderedCechComplexToExtend R U M) :=
  (HomologicalComplex.homotopyEquivalences_extendMap_iff _ embeddingUpNat).2
    ⟨(strictMonoCechComplexHomotopyEquiv U _).symm, rfl⟩

/-- The ordered Čech complex of a sheaf whose stalks are flat over {lean}`R`, for a finite family of
opens with affine nonempty finite intersections, consists of flat {lean}`R`-modules: its terms are
direct summands of those of the Čech complex. -/
private lemma flat_orderedCechComplex_X [LinearOrder ι] [Finite ι] [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) (i : ℤ) :
    Module.Flat R ((orderedCechComplex R U M).X i) := by
  rcases lt_or_ge i 0 with hi | hi
  · have :=
      ModuleCat.subsingleton_of_isZero ((orderedCechComplex R U M).isZero_of_isStrictlyGE 0 i hi)
    infer_instance
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  let P := (sectionsBasePresheafFunctor R).obj M
  have := flat_cechComplexFunctor_obj_X_of_flat_stalk R U M hU (fun _ x ↦ hM x) n
  -- The restriction to strictly increasing tuples is split surjective, so the ordered term is a
  -- retract of the flat term of the Čech complex.
  have hO : Module.Flat R (((strictMonoCechComplexFunctor U).obj P).X n) :=
    Module.Flat.of_retract (section_ (((toStrictMonoCechComplex U).app P).f n)).hom
      (((toStrictMonoCechComplex U).app P).f n).hom
      (by rw [← ModuleCat.hom_comp, IsSplitEpi.id, ModuleCat.hom_id])
  exact Module.Flat.of_linearEquiv
    (HomologicalComplex.extendXIso _ embeddingUpNat (embeddingUpNat_f n)).toLinearEquiv

/-- In degrees at least the number of members of {lean}`U`, the ordered Čech complex is zero. -/
private lemma isStrictlyLE_orderedCechComplex [LinearOrder ι] [Finite ι] :
    (orderedCechComplex R U M).IsStrictlyLE (Nat.card ι - 1) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  exact (isZero_strictMonoCechComplexFunctor_obj_X U (by omega) _).of_iso
    (HomologicalComplex.extendXIso _ embeddingUpNat (embeddingUpNat_f n))

variable [Finite ι] (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
  (hcover : ⨆ i, U i = ⊤)

omit [Finite ι] in
include hU hcover in
/-- The cohomology of the ordered Čech complex of a quasi-coherent sheaf, for a finite cover with
affine nonempty finite intersections, is the cohomology of the sheaf. -/
lemma nonempty_linearEquiv_homology_orderedCechComplex [LinearOrder ι]
    [M.IsQuasicoherent] (n : ℕ) :
    Nonempty ((orderedCechComplex R U M).homology n ≃ₗ[R] Cohomology M n) :=
  let P := (sectionsBasePresheafFunctor R).obj M
  ⟨(HomologicalComplex.extendHomologyIso _ embeddingUpNat (embeddingUpNat_f n) ≪≫
    ((strictMonoCechComplexHomotopyEquiv U P).toHomologyIso n).symm).toLinearEquiv ≪≫ₗ
      homologyCechComplexLinearEquiv U hU hcover M n⟩

include hU hcover in
/-- After extension of scalars along any $`R \to R'`, the ordered Čech complex of a quasi-coherent
sheaf, for a finite cover with affine nonempty finite intersections, computes the cohomology of
the pullback of the sheaf to the base change $`Y = X \times_R R'`. -/
lemma nonempty_linearEquiv_homology_extendScalars_orderedCechComplex [LinearOrder ι]
    [M.IsQuasicoherent] {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}}
    [Y.Over (Spec (.of R'))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (n : ℕ) :
    Nonempty ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
      _).obj (orderedCechComplex R U M)).homology n ≃ₗ[R']
        Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R R')
  let P := (sectionsBasePresheafFunctor R).obj M
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top
      H M U hU hcover n
  -- `Hⁿ(R' ⊗ Čₒ(U, M)) ≅ Hⁿ(R' ⊗ Č(U, M)) ≅ Hⁿ(Y, g^* M)`, extension of scalars preserving the
  -- homotopy equivalence `Č(U, M) ≃ Čₒ(U, M)`.
  let O := (strictMonoCechComplexFunctor U).obj P
  let e₁ : ((F.mapHomologicalComplex _).obj (orderedCechComplex R U M)).homology n ≅
      (((F.mapHomologicalComplex _).obj O).extend embeddingUpNat).homology n :=
    HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendIso F O embeddingUpNat) n
  let e₂ : (((F.mapHomologicalComplex _).obj O).extend embeddingUpNat).homology n ≅
      ((F.mapHomologicalComplex _).obj O).homology n :=
    HomologicalComplex.extendHomologyIso _ embeddingUpNat (embeddingUpNat_f n)
  let e₃ : ((F.mapHomologicalComplex _).obj O).homology n ≅
      ((F.mapHomologicalComplex _).obj ((cechComplexFunctor U).obj P)).homology n :=
    ((F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U P)).toHomologyIso n).symm
  exact ⟨(e₁ ≪≫ e₂ ≪≫ e₃).toLinearEquiv ≪≫ₗ e⟩

include hU hcover in
/-- *A finite projective complex computing the cohomology of every base change.* Let {lean}`R` be a
Noetherian ring, {lean}`X` a scheme over {lean}`R` and {lean}`M` a quasi-coherent sheaf on {lean}`X`
with stalks flat over {lean}`R`. Let {lean}`U` be a finite ordered family of opens covering
{lean}`X` whose nonempty finite intersections are affine, and suppose that every cohomology module
$`H^n(X, M)` is finitely generated over {lean}`R`. Then there is a complex $`P` of finitely
generated projective {lean}`R`-modules, concentrated in degrees $`0` to $`N - 1` where $`N` is the
number of members of {lean}`U`, with a morphism $`\psi : P \longrightarrow \check{C}_o(U, M)` to the
ordered Čech complex ({name}`TauCeti.AlgebraicGeometry.orderedCechComplex`) which remains a
quasi-isomorphism after extension of scalars along every ring map $`R \to R'`. In particular, for
every base change $`Y = X \times_R R'` given as a pullback square, $`H^n(Y, g^* M)` is the $`n`-th
cohomology of the complex $`R' \otimes_R P` obtained by extension of scalars. -/
theorem exists_finite_projective_complex_cohomology_pullback [LinearOrder ι] [IsNoetherianRing R]
    [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (ψ : P ⟶ orderedCechComplex R U M),
      P.IsStrictlyGE 0 ∧ P.IsStrictlyLE (Nat.card ι - 1) ∧
      (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧ QuasiIso ψ ∧
      (∀ (R' : Type u) [CommRing R'] (f : R →+* R'),
        QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map ψ)) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X), IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R'))) → ∀ n : ℕ,
        Nonempty ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
          _).obj P).homology n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  let K := orderedCechComplex R U M
  have := isStrictlyLE_orderedCechComplex (R := R) U M
  have hK (i : ℤ) : Module.Finite R (K.homology i) := by
    rcases lt_or_ge i 0 with hi | hi
    · have : Subsingleton (K.homology i) := ModuleCat.subsingleton_of_isZero
        ((K.sc i).isZero_homology_of_isZero_X₂ (K.isZero_of_isStrictlyGE 0 i hi))
      exact Module.Finite.of_finite
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨e⟩ := nonempty_linearEquiv_homology_orderedCechComplex (R := R) U M hU hcover n
    exact Module.Finite.equiv e.symm
  obtain ⟨P, ψ, hP₀, hP₁, hP, hψ₀, hψ⟩ := CochainComplex.exists_quasiIso_finite_projective K 0
    (Nat.card ι - 1) (flat_orderedCechComplex_X U M hU hM) hK
  refine ⟨P, ψ, hP₀, hP₁, hP, hψ₀, hψ, fun R' _ _ Y _ g H n ↦ ?_⟩
  have := hψ R' (algebraMap R R')
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_extendScalars_orderedCechComplex U M hU hcover H n
  exact ⟨(asIso (HomologicalComplex.homologyMap
    (((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex _).map ψ) n)).toLinearEquiv
      ≪≫ₗ e⟩


/-- *A finite projective complex computing the cohomology of every base change*, for a quasi-compact
scheme. Let {lean}`R` be a Noetherian ring, {lean}`X` a quasi-compact scheme over {lean}`R` with
affine diagonal and {lean}`M` a quasi-coherent sheaf on {lean}`X` with stalks flat over {lean}`R`
and finitely generated cohomology. Then there is a complex $`P` of finitely generated projective
{lean}`R`-modules, concentrated in nonnegative degrees, with $`H^n(P) \cong H^n(X, M)`, such that
for every base change $`Y = X \times_R R'` given as a pullback square, $`H^n(Y, g^* M)` is the
$`n`-th cohomology of $`R' \otimes_R P`. It is
{name}`exists_finite_projective_complex_cohomology_pullback` for an ordered finite affine open
cover, whose finite intersections are affine as {lean}`X` has affine diagonal. -/
theorem exists_finite_projective_complex_cohomology_pullback_of_compactSpace [IsNoetherianRing R]
    [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))] [M.IsQuasicoherent]
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) :
    ∃ P : CochainComplex (ModuleCat.{u} R) ℤ, P.IsStrictlyGE 0 ∧
      (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
      (∀ n : ℕ, Nonempty (P.homology n ≃ₗ[R] Cohomology M n)) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
        (g : Y ⟶ X), IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R'))) → ∀ n : ℕ,
        Nonempty ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
          _).obj P).homology n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨P, ψ, hP₀, -, hP, hψ, -, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  refine ⟨P, hP₀, hP, fun n ↦ ?_, hPY⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_orderedCechComplex (R := R) U M hU hcover n
  exact ⟨(asIso (HomologicalComplex.homologyMap ψ n)).toLinearEquiv ≪≫ₗ e⟩

section KernelComparison

omit [Finite ι]

variable {R' : Type u} [CommRing R'] [Algebra R R'] [LinearOrder ι]
  (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsStrictlyGE 0]
  (ψ : P ⟶ orderedCechComplex R U M) [QuasiIsoAt ψ 0]
  [QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
    (.up ℤ)).map ψ) 0]

/-- A nonnegative complex {lean}`P` with a map {lean}`ψ` to the ordered Čech complex of {lean}`M`
for {lean}`U`, which is an isomorphism on degree-zero cohomology before and after extension of
scalars along $`R \to R'`, has the same comparison map of extension of scalars on the kernel of the
differential from degree zero to degree one as the Čech complex of {lean}`M` for {lean}`U`, up to
isomorphism of arrows. So extension of scalars preserves one of these kernels, or preserves it up to
an epimorphism, exactly when it does so for the other. -/
private noncomputable def kernelComparisonCechArrowIso :
    Arrow.mk (kernelComparison (P.d 0 1) (ModuleCat.extendScalars (algebraMap R R'))) ≅
      Arrow.mk (kernelComparison (((cechComplexFunctor U).obj
        ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
        (ModuleCat.extendScalars (algebraMap R R'))) := by
  let F := ModuleCat.extendScalars (algebraMap R R')
  let S := (sectionsBasePresheafFunctor R).obj M
  let C := (cechComplexFunctor U).obj S
  let C' := C.extend embeddingUpNat
  let θ : orderedCechComplex R U M ⟶ C' := orderedCechComplexToExtend R U M
  have hθ := homotopyEquivalences_orderedCechComplexToExtend R U M
  have : QuasiIso θ := homotopyEquivalences_le_quasiIso _ _ _ hθ
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map θ) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (F.homotopyEquivalences_mapHomologicalComplex_map θ hθ)
  let e₀ := C.extendXIso embeddingUpNat (embeddingUpNat_f 0)
  let e₁ := C.extendXIso embeddingUpNat (embeddingUpNat_f 1)
  have he : C'.d 0 1 ≫ e₁.hom = e₀.hom ≫ C.d 0 1 :=
    C.extend_d_comp_extendXIso_hom embeddingUpNat (embeddingUpNat_f 0) (embeddingUpNat_f 1)
  have he' : F.map (C'.d 0 1) ≫ (F.mapIso e₁).hom = (F.mapIso e₀).hom ≫ F.map (C.d 0 1) := by
    simpa only [Functor.mapIso_hom, ← F.map_comp] using F.congr_map he
  have : IsIso (kernel.map _ _ _ _ he) := (kernel.mapIso _ _ e₀ e₁ he).isIso_hom
  have : IsIso (kernel.map _ _ _ _ he') :=
    (kernel.mapIso _ _ (F.mapIso e₀) (F.mapIso e₁) he').isIso_hom
  -- Pass from `P` to the ordered Čech complex, then to the extended Čech complex, and return from
  -- the extended complex to its original degree-zero differential.
  exact F.kernelComparisonArrowIsoOfQuasiIsoAtZero ψ ≪≫
    F.kernelComparisonArrowIsoOfQuasiIsoAtZero θ ≪≫
      kernelComparisonArrowIso F (C'.d 0 1) (C.d 0 1) e₀.hom e₁.hom he

include ψ in
/-- Preservation of the first kernel under scalar extension transfers from a nonnegative
complex to the Čech complex via the ordered Čech complex and degree-zero quasi-isomorphisms. -/
theorem isIso_kernelComparison_cech_of_isIso_kernelComparison_ordered
    [IsIso (kernelComparison (P.d 0 1) (ModuleCat.extendScalars (algebraMap R R')))] :
    IsIso (kernelComparison (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
      (ModuleCat.extendScalars (algebraMap R R'))) :=
  ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (kernelComparisonCechArrowIso U M P ψ)).1 ‹_›

include ψ in
/-- Extension of scalars preserves the kernel of the first differential of the Čech complex up to an
epimorphism exactly when it does so for a nonnegative complex {lean}`P` mapping to the ordered Čech
complex by a map which is an isomorphism on degree-zero cohomology before and after extension of
scalars. -/
theorem epi_kernelComparison_cech_iff_epi_kernelComparison_ordered :
    Epi (kernelComparison (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
      (ModuleCat.extendScalars (algebraMap R R'))) ↔
      Epi (kernelComparison (P.d 0 1) (ModuleCat.extendScalars (algebraMap R R'))) :=
  ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (kernelComparisonCechArrowIso U M P ψ)).symm

end KernelComparison

end TauCeti.AlgebraicGeometry
