/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.StrictHenselization.Local
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Etale.StandardEtale
import TauCeti.RingTheory.Unramified.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps from étale algebras to the strict henselization

Let $`\operatorname{algebra}(R, \Omega)` be the colimit of the pointed étale neighbourhoods of
$`(R, \Omega)` and {forward_lean (ns := TauCeti.StrictHenselization)}`toTarget` the $`R`-algebra map
$`\operatorname{algebra}(R, \Omega) \to \Omega` induced by their pointings. For an étale
$`R`-algebra $`A`, composing with {forward_lean (ns := TauCeti.StrictHenselization)}`toTarget` is a
bijection from $`R`-algebra maps $`A \to \operatorname{algebra}(R, \Omega)` to $`R`-algebra maps
$`A \to \Omega`
({forward (full := TauCeti.StrictHenselization.toTarget_comp_bijective)}`toTarget_comp_bijective`).
Surjectivity holds because a point $`A \to \Omega` makes $`A` itself a pointed neighbourhood, whose
stage map lifts the point. Injectivity holds for every essentially finite type unramified $`A`,
because the kernel of {forward_lean (ns := TauCeti.StrictHenselization)}`toTarget` lies in the
Jacobson radical of the colimit
({forward (full := TauCeti.StrictHenselization.toTarget_comp_injective)}`toTarget_comp_injective`).

For a local ring $`R` and a separable closure $`\Omega` of its residue field, this is the statement
of Stacks, Tag 04GT, with $`S = R`, about the strict henselization. In the form given there
({forward (full := TauCeti.StrictHenselization.existsUnique_algHom_of_etale)}`existsUnique_algHom_of_etale`),
a point of $`A` is a prime $`\mathfrak{q}` of $`A` with an $`R`-embedding
$`\kappa(\mathfrak{q}) \to \Omega`, and the map $`A \to R^{sh}` it determines pulls the maximal
ideal back to $`\mathfrak{q}`.

## Main results

* {forward}`TauCeti.StrictHenselization.toTarget_comp_injective`: maps from an essentially finite
  type unramified algebra to the colimit are determined by their composites with
  {forward_lean (ns := TauCeti.StrictHenselization)}`toTarget`.
* {forward}`TauCeti.StrictHenselization.toTarget_comp_bijective`: for an étale algebra, composition
  with {forward_lean (ns := TauCeti.StrictHenselization)}`toTarget` is bijective.
* {forward}`TauCeti.StrictHenselization.existsUnique_algHom_of_etale`: the form of Stacks, Tag 04GT,
  for a field $`\Omega`.
* {forward}`TauCeti.StrictHenselization.toTarget_surjective`: for a local ring $`R` and a separable
  algebraic extension $`\Omega` of its residue field,
  {forward_lean (ns := TauCeti.StrictHenselization)}`toTarget` is surjective. Each element of
  $`\Omega` is the point of a standard étale algebra, built from a monic lift of its minimal
  polynomial.

## References

* Stacks Project, Tags 04GP and 04GT.
-/

public section

open IsLocalRing

universe u w

namespace TauCeti.StrictHenselization

section Pointed

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- Maps from an essentially finite type unramified {lean}`R`-algebra to the colimit of pointed
étale neighbourhoods are determined by their composites with {name}`toTarget`. -/
theorem toTarget_comp_injective (A : Type w) [CommRing A] [Algebra R A]
    [Algebra.EssFiniteType R A] [Algebra.FormallyUnramified R A] :
    Function.Injective ((toTarget R Ω).comp : (A →ₐ[R] algebra R Ω) → A →ₐ[R] Ω) := by
  intro f g h
  apply TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq R A _
    (ker_toTarget_le_jacobson R Ω)
  ext a
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun h a

/-- Every point of an étale {lean}`R`-algebra {lean}`A` in the universe of {lean}`R` and {lean}`Ω`
lifts through {name}`toTarget`: the point makes {lean}`A` a pointed neighbourhood, and its stage map
is a lift. -/
private theorem exists_toTarget_comp_eq_of_small (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Etale R A] (point : A →ₐ[R] Ω) :
    ∃ f : A →ₐ[R] algebra R Ω, (toTarget R Ω).comp f = point :=
  ⟨stage R Ω (.mk' A point), (toTarget_comp_stage R Ω _).trans (Neighbourhood.point_mk' A point)⟩

/-- *Étale algebras map to the pointed colimit through their points.* For an étale {lean}`R`-algebra
{lean}`A`, every {lean}`R`-algebra map $`A \to \Omega` lifts uniquely through {name}`toTarget` to an
{lean}`R`-algebra map {lean}`A → algebra R Ω`. For a local ring {lean}`R` and a separable closure
{lean}`Ω` of its residue field, {lean}`algebra R Ω` is the strict henselization. -/
@[stacks 04GT "S = R, pointed-colimit form"]
theorem toTarget_comp_bijective (A : Type w) [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Function.Bijective ((toTarget R Ω).comp : (A →ₐ[R] algebra R Ω) → A →ₐ[R] Ω) := by
  refine ⟨toTarget_comp_injective R Ω A, fun point ↦ ?_⟩
  -- Replace `A` by an isomorphic quotient of a polynomial ring, which lives in `Type u`.
  obtain ⟨n, s, hs⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R A)
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  have : Algebra.Etale R
      (MvPolynomial (Fin n) R ⧸ RingHom.ker (s : MvPolynomial (Fin n) R →+* A)) :=
    .of_equiv e.symm
  obtain ⟨f, hf⟩ := exists_toTarget_comp_eq_of_small R Ω _ (point.comp e.toAlgHom)
  refine ⟨f.comp e.symm.toAlgHom, ?_⟩
  rw [← AlgHom.comp_assoc, hf, AlgHom.comp_assoc]
  ext a
  simp

end Pointed

section Field

variable (R : Type u) {Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]

/-- *Points of étale algebras, Stacks form.* Let {lean}`Ω` be a field. For an étale
{lean}`R`-algebra {lean}`A`, a prime $`\mathfrak{q}` of {lean}`A` and an {lean}`R`-algebra map
$`\varphi : \kappa(\mathfrak{q}) \to \Omega`, there is a unique {lean}`R`-algebra map
$`f : A \to \operatorname{algebra}(R, \Omega)` inducing {lean}`φ` on residue fields, and it pulls
the maximal ideal of {lean}`algebra R Ω` back to $`\mathfrak{q}`. For a local ring {lean}`R` and a
separable closure {lean}`Ω` of its residue field, {lean}`algebra R Ω` is the strict henselization,
and a prime $`\mathfrak{q}` admitting such a {lean}`φ` lies over the maximal ideal of {lean}`R`. -/
@[stacks 04GT "S = R"]
theorem existsUnique_algHom_of_etale (A : Type w) [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (q : Ideal A) [q.IsPrime] (φ : q.ResidueField →ₐ[R] Ω) :
    ∃! f : A →ₐ[R] algebra R Ω, (maximalIdeal (algebra R Ω)).comap f = q ∧
      ∀ a : A, toTarget R Ω (f a) = φ (algebraMap A q.ResidueField a) := by
  let point := φ.comp (IsScalarTower.toAlgHom R A q.ResidueField)
  obtain ⟨f, hf⟩ := (toTarget_comp_bijective R Ω A).2 point
  refine ⟨f, ⟨?_, fun a ↦ DFunLike.congr_fun hf a⟩, fun g hg ↦
    (toTarget_comp_bijective R Ω A).1 (hf ▸ AlgHom.ext hg.2)⟩
  ext a
  rw [← ker_toTarget_eq_maximalIdeal, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply, hf, AlgHom.comp_apply, map_eq_zero,
    IsScalarTower.coe_toAlgHom', Ideal.algebraMap_residueField_eq_zero]

end Field

section SeparableExtension

variable (R Ω : Type u) [CommRing R] [IsLocalRing R] [Field Ω] [Algebra R Ω]
  [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
  [Algebra.IsSeparable (ResidueField R) Ω]

open Polynomial in
/-- *The residue field of the strict henselization.* If {lean}`Ω` is a separable algebraic extension
of the residue field of the local ring {lean}`R`, for instance a separable closure, then every
element of {lean}`Ω` is the point of an element of the colimit. With
{name}`ker_toTarget_eq_maximalIdeal`, this identifies the residue field of the strict henselization
with {lean}`Ω`. -/
@[stacks 04GP "(5), surjectivity"]
theorem toTarget_surjective : Function.Surjective (toTarget R Ω) := by
  intro α
  -- Lift the minimal polynomial of `α` to a monic polynomial `p` over `R`. Its root `α` is
  -- simple, so the standard étale algebra of `p` has a point sending its root to `α`.
  have hsep := Algebra.IsSeparable.isSeparable (ResidueField R) α
  obtain ⟨p, hp, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap R (ResidueField R))
      (minpoly (ResidueField R) α)).mpr fun _ ↦ Ideal.Quotient.mk_surjective _)
    (minpoly.monic (Algebra.IsSeparable.isIntegral (ResidueField R) α))
  have hroot : aeval α p = 0 := by
    rw [← aeval_map_algebraMap (ResidueField R), hp, minpoly.aeval]
  have hderiv : aeval α (derivative p) ≠ 0 := by
    rw [← aeval_map_algebraMap (ResidueField R), ← derivative_map, hp]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  let P : StandardEtalePair R :=
    { f := p, monic_f := hmonic, g := derivative p, cond := ⟨1, 0, 1, by simp⟩ }
  have hP : P.HasMap α := ⟨hroot, isUnit_iff_ne_zero.mpr hderiv⟩
  obtain ⟨f, hf⟩ := (toTarget_comp_bijective R Ω P.Ring).2 (P.lift α hP)
  exact ⟨f P.X, by rw [← AlgHom.comp_apply, hf, P.lift_X]⟩

end SeparableExtension

end TauCeti.StrictHenselization
