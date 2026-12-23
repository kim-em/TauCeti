/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.RingTheory.Spectrum.Prime.Semicontinuity
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Semicontinuity of cohomology on the fibres

## The semicontinuity theorem

Let $`R` be a Noetherian ring, $`X` a quasi-compact scheme over $`R` with affine diagonal, for
instance a separated one, and $`M` a quasi-coherent sheaf on $`X` which is flat over $`R` and whose
cohomology modules $`H^n(X, M)` are finitely generated, as for a coherent sheaf flat over $`R` on a
proper scheme. For a prime $`p` of $`R`, write $`X_p = X \times_R \kappa(p)` for the fibre and
$`M_p` for the pullback of $`M` to it. Then $`p \mapsto \dim_{\kappa(p)} H^n(X_p, M_p)` is an upper
semicontinuous function on $`\operatorname{Spec} R`, in every degree $`n`
({forward}`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber`). Indeed the
cohomology of every fibre is computed by a single bounded complex $`P` of finite projective
$`R`-modules, $`H^n(X_p, M_p) \cong H^n(\kappa(p) \otimes_R P)`
({name}`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback`), and the
dimension of the fibre homology of such a complex is upper semicontinuous
({name}`HomologicalComplex.upperSemicontinuous_finrank_homology_extendScalars`).

## First cohomology on the fibres of a two-affine cover

Let $`X` be a scheme over a commutative ring $`R`, covered by affine opens $`U` and $`V` with affine
intersection, and let $`M` be a quasicoherent sheaf on $`X`. For a prime $`p` of $`R`, write
$`X_p = X \times_R \kappa(p)` for the fibre and $`M_p` for the pullback of $`M` to it. Here $`H^1`
is the top cohomology, and it commutes with every base change of $`R`
({name}`TauCeti.AlgebraicGeometry.nonempty_linearEquiv_tensor_cohomology_one_pullback`), so
$`H^1(X_p, M_p) \cong \kappa(p) \otimes_R H^1(X, M)`. When $`H^1(X, M)` is a finite $`R`-module this
file deduces:

* $`\dim_{\kappa(p)} H^1(X_p, M_p)` is an upper semicontinuous function of
  $`p \in \operatorname{Spec} R`;
* $`H^1(X_p, M_p) = 0` exactly when $`p` lies outside the support of $`H^1(X, M)`, and then $`H^1`
  vanishes after base change to $`R_f` for some $`f \notin p`;
* $`H^1(X, M) = 0` exactly when $`H^1(X_p, M_p) = 0` at every closed point $`p` of
  $`\operatorname{Spec} R`.

Unlike the general semicontinuity theorem, these statements need no flatness of $`M` or of $`X` over
$`R`, because top cohomology commutes with every base change. For instance, $`\mathbb{P}^1_R` has
such a cover, and every quasicoherent sheaf of finite type on it has finite $`H^1` over any ring
({name (scope := "TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic")}`TauCeti.AlgebraicGeometry.projectiveLine.finite_cohomology_one`).

The fibres in the statements over all of $`\operatorname{Spec} R` are the concrete pullbacks
$`\operatorname{pullback}(X \searrow \operatorname{Spec} R, \operatorname{Spec} \kappa(p) \to \operatorname{Spec} R)`;
the pointwise statements accept any pullback square.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber`: the
  semicontinuity theorem, upper semicontinuity of $`p \mapsto \dim_{\kappa(p)} H^n(X_p, M_p)` for
  $`M` flat over a Noetherian base with finitely generated cohomology.
* {forward}`TauCeti.AlgebraicGeometry.finrank_cohomology_one_pullback_eq_finrank_fiber`:
  $`\dim_{\kappa(p)} H^1(X_p, M_p) = \dim_{\kappa(p)} \kappa(p) \otimes_R H^1(X, M)`.
* {forward}`TauCeti.AlgebraicGeometry.subsingleton_cohomology_one_pullback_iff_notMem_support`:
  $`H^1(X_p, M_p) = 0` if and only if $`p \notin \operatorname{Supp} H^1(X, M)`.
* {forward}`TauCeti.AlgebraicGeometry.exists_notMem_subsingleton_cohomology_one_away`: vanishing of
  $`H^1` on a fibre spreads to the base change to some $`R_f` with $`f \notin p`.
* {forward}`TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_one_fiber`: upper
  semicontinuity of $`p \mapsto \dim_{\kappa(p)} H^1(X_p, M_p)`.
* {forward}`TauCeti.AlgebraicGeometry.subsingleton_cohomology_one_iff_forall_isMaximal`:
  $`H^1(X, M) = 0` if and only if $`H^1` vanishes on every closed fibre.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem III.12.8 and
  Theorem III.12.11.
* D. Mumford, _Abelian Varieties_, §5, Corollaries (a) and (b).
* [The Stacks Project, Lemma 0BDN](https://stacks.math.columbia.edu/tag/0BDN), semicontinuity.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens} (hU : IsAffineOpen U)
  (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)

section Fiber

variable (p : PrimeSpectrum R) {Y : Scheme.{u}} [Y.Over (Spec (.of p.asIdeal.ResidueField))]
  {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))

include hU hV hInter hUV H in
/-- On a two-affine cover with affine intersection, the dimension of $`H^1` of a quasicoherent sheaf
on the fibre $`Y = X \times_R \kappa(p)` is the dimension of the fibre
$`\kappa(p) \otimes_R H^1(X, M)` of $`H^1(X, M)` at {lean}`p`. -/
theorem finrank_cohomology_one_pullback_eq_finrank_fiber :
    finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback g).obj M) 1) =
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 1)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H M hU hV hInter hUV
  exact e.finrank_eq.symm

include hU hV hInter hUV H in
/-- On a two-affine cover with affine intersection, if $`H^1(X, M)` is a finite {lean}`R`-module,
then $`H^1` of {lean}`M` on the fibre $`Y = X \times_R \kappa(p)` vanishes exactly when {lean}`p`
lies outside the support of $`H^1(X, M)`. -/
theorem subsingleton_cohomology_one_pullback_iff_notMem_support
    [Module.Finite R (Cohomology M 1)] :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) 1) ↔
      p ∉ Module.support R (Cohomology M 1) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H M hU hV hInter hUV
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    not_nontrivial_iff_subsingleton]
  exact e.toEquiv.subsingleton_congr.symm

include hU hV hInter hUV H in
/-- *Vanishing of $`H^1` spreads out from a fibre.* On a two-affine cover with affine intersection,
if $`H^1(X, M)` is a finite {lean}`R`-module and $`H^1` of {lean}`M` vanishes on the fibre
$`X \times_R \kappa(p)`, then there is $`f \notin p` such that $`H^1` of {lean}`M` vanishes after
base change to $`R_f`, that is over the basic open neighbourhood $`D(f)` of {lean}`p`. -/
theorem exists_notMem_subsingleton_cohomology_one_away [Module.Finite R (Cohomology M 1)]
    (h : Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) 1)) :
    ∃ f ∉ p.asIdeal, Subsingleton (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))))).obj M) 1) := by
  have := Module.notMem_support_iff.mp
    ((subsingleton_cohomology_one_pullback_iff_notMem_support M hU hV hInter hUV p H).mp h)
  obtain ⟨f, hf, hsub⟩ := LocalizedModule.exists_subsingleton_away (M := Cohomology M 1) p.asIdeal
  refine ⟨f, hf, ?_⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback
    (Y := pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))))
    (IsPullback.of_hasPullback _ _) M hU hV hInter hUV
  -- `H¹` after base change to `R_f` is `R_f ⊗_R H¹(X, M)`, the localization of `H¹(X, M)` at `f`.
  exact (e.symm.toEquiv.trans (LocalizedModule.equivTensorProduct (Submonoid.powers f)
    (Cohomology M 1)).symm.toEquiv).subsingleton

end Fiber

include hU hV hInter hUV in
/-- *Semicontinuity of $`H^1` on the fibres.* On a two-affine cover with affine intersection, if
$`H^1(X, M)` is a finite {lean}`R`-module, then the dimension of $`H^1` of {lean}`M` on the fibre
$`X \times_R \kappa(p)` is an upper semicontinuous function of $`p \in \operatorname{Spec} R`. No
flatness hypothesis is imposed on {lean}`M`. -/
theorem upperSemicontinuous_finrank_cohomology_one_fiber [Module.Finite R (Cohomology M 1)] :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1) := by
  convert Module.upperSemicontinuous_finrank_fiber (R := R) (Cohomology M 1) using 2 with p
  exact finrank_cohomology_one_pullback_eq_finrank_fiber M hU hV hInter hUV p
    (IsPullback.of_hasPullback _ _)

include hU hV hInter hUV in
/-- *$`H^1` vanishes if it vanishes on the closed fibres.* On a two-affine cover with affine
intersection, if $`H^1(X, M)` is a finite {lean}`R`-module, then $`H^1(X, M) = 0` if and only if
$`H^1` of {lean}`M` vanishes on the fibre $`X \times_R \kappa(p)` at every maximal ideal $`p` of
{lean}`R`. -/
theorem subsingleton_cohomology_one_iff_forall_isMaximal [Module.Finite R (Cohomology M 1)] :
    Subsingleton (Cohomology M 1) ↔ ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1) := by
  refine Iff.trans ?_ (forall_congr' fun p ↦ imp_congr_right fun _ ↦
    (subsingleton_cohomology_one_pullback_iff_notMem_support M hU hV hInter hUV p
      (IsPullback.of_hasPullback _ _)).symm)
  rw [← Module.support_eq_empty_iff (R := R), Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h p _ ↦ h p, fun h p hp ↦ ?_⟩
  -- The support is closed under specialization, so it meets the closed points if nonempty.
  obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  exact h ⟨m, hm.isPrime⟩ hm (Module.mem_support_mono hpm hp)

/-- *The semicontinuity theorem.* Let {lean}`R` be a Noetherian ring, {lean}`X` a quasi-compact
scheme over {lean}`R` with affine diagonal, and {lean}`M` a quasi-coherent sheaf on {lean}`X` with
stalks flat over {lean}`R` whose cohomology modules $`H^n(X, M)` are finitely generated. Then in
every degree {lean}`n`, the dimension of $`H^n` of {lean}`M` on the fibre $`X \times_R \kappa(p)` is
an upper semicontinuous function of $`p \in \operatorname{Spec} R`. -/
theorem upperSemicontinuous_finrank_cohomology_fiber [IsNoetherianRing R] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) (n : ℕ) :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  obtain ⟨P, -, hP, -, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP n).1
  have := (hP (n + 1)).2
  convert P.upperSemicontinuous_finrank_homology_extendScalars (CochainComplex.next ℤ n)
    using 2 with p
  obtain ⟨e⟩ := hPY p.asIdeal.ResidueField (pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) _
    (IsPullback.of_hasPullback _ _) n
  exact e.finrank_eq.symm

end TauCeti.AlgebraicGeometry
