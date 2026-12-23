/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.AffineFiber
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.AlgebraicGeometry.FiniteEtale.Conservative
import TauCeti.AlgebraicGeometry.Scheme.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.RootsOfUnity.PowFiber
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import scripts.DocRoles

set_option doc.verso true

/-!
# Kummer covers and their geometric fibres

Let $`R` be a commutative ring, $`t` a unit of $`R` and $`n` a natural number invertible in $`R`.
The _Kummer cover_ $`\operatorname{Spec} R[x]/(x^n - t) \longrightarrow \operatorname{Spec} R`
extracts an $`n`-th root of $`t`; it is finite étale ({name}`TauCeti.standardTameCover_etale`). For
$`R = K[T, T^{-1}]` and $`t = T` it is the power map $`z \mapsto z^n` of the multiplicative group
$`\mathbb{G}_m` over $`K`, whose fibre over $`1` is the group $`\mu_n` of $`n`-th roots of unity.
The fibres over $`1` of the covers of all degrees $`n` invertible in $`R` form the inverse system of
the $`\mu_n` under the power maps. For $`R = K[T, T^{-1}]` with $`K` a field of characteristic zero,
every $`n \ne 0` is invertible and the limit of this system is the Tate module of $`\mathbb{G}_m`
over $`K`; for $`K` of characteristic $`p > 0` only the prime-to-$`p` part is reached, since
$`\mathbb{G}_m` then also has covers, such as Artin–Schreier covers, which are not Kummer covers.

This file constructs the Kummer covers as finite étale $`\operatorname{Spec} R`-schemes, surjective
onto $`\operatorname{Spec} R`, on which $`t` acquires an $`n`-th root, together with the maps
between them and their deck transformations, and computes them on geometric fibres:

* for $`n \mid m`, the map
  {forward (full := TauCeti.FiniteEtaleScheme.kummerCoverMap)}`kummerCoverMap` from the cover of
  degree $`m` to the cover of degree $`n` sends the root $`x_n` to $`x_m^{m / n}`; these maps are
  compatible with composition;
* the $`n`-th roots of unity $`\zeta` of $`R` act on $`R[x]/(x^n - t)` by $`x \mapsto \zeta x`
  ({name}`TauCeti.standardTameCoverAut`), hence on the cover of degree $`n` by deck transformations
  ({forward (full := TauCeti.FiniteEtaleScheme.kummerCoverDeck)}`kummerCoverDeck`), compatibly with
  the maps {forward (full := TauCeti.FiniteEtaleScheme.kummerCoverMap)}`kummerCoverMap`;
* at a geometric point $`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} R`, given by
  an $`R`-algebra structure on a separably closed field $`\Omega`, the fibre of the cover of degree
  $`n` is the set of $`n`-th roots of the image of $`t` in $`\Omega`
  ({forward (full := TauCeti.FiniteEtaleScheme.kummerCoverFiberEquiv)}`kummerCoverFiberEquiv`), a
  set with $`n` elements
  ({forward (full := TauCeti.FiniteEtaleScheme.card_kummerCoverFiber)}`card_kummerCoverFiber`). The
  map {forward (full := TauCeti.FiniteEtaleScheme.kummerCoverMap)}`kummerCoverMap` acts on fibres by
  $`\omega \mapsto \omega^{m / n}` and the deck transformation of $`\zeta` by multiplication by the
  image of $`\zeta`. When $`t` maps to $`1` the fibre is the group $`\mu_n(\Omega)` of $`n`-th roots
  of unity of $`\Omega`
  ({forward (full := TauCeti.FiniteEtaleScheme.kummerCoverFiberEquivRootsOfUnity)}`kummerCoverFiberEquivRootsOfUnity`).

## Main definitions

* {forward}`TauCeti.FiniteEtaleScheme.kummerAlgebra` applied to $`t`, $`n` and $`hn`: the finite
  étale $`R`-algebra $`R[x]/(x^n - t)`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCover` applied to $`t`, $`n` and $`hn`: its spectrum, a
  finite étale $`\operatorname{Spec} R`-scheme.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverMap`: for $`n \mid m`, the map from the Kummer
  cover of degree $`m` to that of degree $`n`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverDeck`: the automorphism $`x \mapsto \zeta x` of the
  Kummer cover of degree $`n`, for an $`n`-th root of unity $`\zeta` of $`R`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquiv`: the geometric fibre of the Kummer
  cover of degree $`n` is the set of $`n`-th roots of $`t` in $`\Omega`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquivRootsOfUnity`: when $`t` maps to $`1` in
  $`\Omega`, that fibre is $`\mu_n(\Omega)`.

## Main results

* {forward}`TauCeti.FiniteEtaleScheme.surjective_kummerCover_hom`: the Kummer cover is surjective,
  so it is a finite étale covering of $`\operatorname{Spec} R`.
* {forward}`TauCeti.FiniteEtaleScheme.exists_pow_eq_kummerCover_appTop`: on the Kummer cover, $`t`
  becomes the $`n`-th power of a unit.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverMap_comp`: the maps between Kummer covers are
  compatible with composition.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquiv_map_kummerCoverMap`: on fibres, the map
  from degree $`m` to degree $`n` is $`\omega \mapsto \omega^{m / n}`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverDeck_one`,
  {forward}`TauCeti.FiniteEtaleScheme.kummerCoverDeck_mul`: the deck transformations form an action
  of the $`n`-th roots of unity.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverDeck_hom_comp_kummerCoverMap`: the maps between
  Kummer covers intertwine the deck transformations of $`\zeta` and of $`\zeta^{m / n}`.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquiv_map_kummerCoverDeck`: on fibres, the
  deck transformation of $`\zeta` is multiplication by the image of $`\zeta`.
* {forward}`TauCeti.FiniteEtaleScheme.card_kummerCoverFiber`: the geometric fibre of the Kummer
  cover of degree $`n` has cardinality $`n`.
* {forward}`TauCeti.FiniteEtaleScheme.exists_fiber_map_kummerCoverDeck_eq`: when every $`n`-th root
  of unity of $`\Omega` comes from $`R`, the deck transformations act transitively on the geometric
  fibre.
* {forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquivRootsOfUnity_map_kummerCoverMap`,
  {forward}`TauCeti.FiniteEtaleScheme.kummerCoverFiberEquivRootsOfUnity_map_kummerCoverDeck`: on the
  fibres $`\mu_n(\Omega)` over $`1`, the maps between covers are the power maps and the deck
  transformations are multiplications.

## References

* A. Grothendieck, _SGA 1_, Exposé XIII, §2.
* T. Szamuely, _Galois groups and fundamental groups_, Example 4.6.12 (2).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial

universe u

namespace TauCeti.FiniteEtaleScheme

variable {R : CommRingCat.{u}} (t : Rˣ)

section Cover

variable (n : ℕ) (hn : IsUnit (n : R))

-- An `abbrev`, so that maps out of the underlying algebra, such as points of geometric fibres,
-- are `R`-algebra maps out of `R[x]/(x ^ n - t)`.
/-- The Kummer algebra $`R[x]/(x^n - t)` for a unit {lean}`t` of {lean}`R` and an exponent {lean}`n`
invertible in {lean}`R`, as a finite étale {lean}`R`-algebra. -/
noncomputable abbrev kummerAlgebra : CommAlgCat.FiniteEtale.{u} R :=
  haveI := standardTameCover_etale (A := R) t.isUnit hn
  haveI : Module.Finite R (standardTameCover R (t : R) n) := by
    rcases eq_or_ne n 0 with rfl | hn₀
    · -- For `n = 0` the ring `R` is trivial, since `0` is invertible in it.
      have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hn)
      exact (monic_of_subsingleton _).finite_adjoinRoot
    · have : NeZero n := ⟨hn₀⟩
      infer_instance
  CommAlgCat.FiniteEtale.of R (standardTameCover R (t : R) n)

/-- *The Kummer cover* $`\operatorname{Spec} R[x]/(x^n - t) \longrightarrow \operatorname{Spec} R`
of degree {lean}`n` along a unit {lean}`t`, as a finite étale {lean}`Spec R`-scheme. It is étale
because {lean}`n` and {lean}`t` are invertible in {lean}`R`. -/
-- The body is exposed: the fibre equivalences below are built from `specFiberEquiv`, whose domain
-- is the fibre of `(spec R).obj (op (kummerAlgebra t n hn))`, so their statements need to unfold
-- `kummerCover` by definition.
@[expose] noncomputable def kummerCover : FiniteEtaleScheme (Spec R) :=
  (spec R).obj (op (kummerAlgebra t n hn))

/-- The Kummer cover is the spectrum of the Kummer algebra. -/
theorem kummerCover_def : kummerCover t n hn = (spec R).obj (op (kummerAlgebra t n hn)) :=
  (rfl)

/-- The Kummer cover over {lean}`Spec R` is Mathlib's algebraic spectrum of the Kummer algebra. -/
theorem kummerCover_obj :
    (kummerCover t n hn).obj = (algSpec R).obj (op (kummerAlgebra t n hn).obj) :=
  spec_obj_obj R (op (kummerAlgebra t n hn))

/-- The Kummer cover is surjective. For $`R \ne 0` its coordinate algebra is free of rank
$`n \ge 1`, hence faithfully flat; for $`R = 0` the base {lean}`Spec R` is empty. -/
instance surjective_kummerCover_hom : Surjective (kummerCover t n hn).obj.hom := by
  rw [kummerCover_obj, algSpec_obj_hom]
  rcases eq_or_ne n 0 with rfl | hn₀
  · have hZero : IsUnit (0 : R) := by simpa using hn
    have : Subsingleton R := subsingleton_iff_zero_eq_one.1 (isUnit_zero_iff.1 hZero)
    have : IsEmpty (Spec R) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact ⟨fun x ↦ isEmptyElim x⟩
  · exact Scheme.surjective_specMap_standardTameCover R (t : R) hn₀

/-- *The Kummer cover extracts an {lean}`n`-th root of {lean}`t`.* On the Kummer cover, the pullback
of {lean}`t`, viewed as a global section of {lean}`Spec R`, is the {lean}`n`-th power of a unit: the
root $`x` of $`x^n - t`. -/
theorem exists_pow_eq_kummerCover_appTop :
    ∃ v : Γ((kummerCover t n hn).obj.left, ⊤)ˣ,
      v ^ n = Units.map (kummerCover t n hn).obj.hom.appTop.hom.toMonoidHom
        (Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom t) := by
  rw [kummerCover_obj]
  exact Scheme.exists_pow_eq_specMap_standardTameCover t n

end Cover

section SpecMap

variable {n m k : ℕ} {hn : IsUnit (n : R)} {hm : IsUnit (m : R)} {hk : IsUnit (k : R)}

/-- The morphism of Kummer covers that {lean}`spec R` attaches to a morphism of Kummer algebras. -/
private noncomputable def kummerSpecMap (f : kummerAlgebra t n hn ⟶ kummerAlgebra t m hm) :
    kummerCover t m hm ⟶ kummerCover t n hn :=
  (spec R).map f.op

private theorem kummerSpecMap_id : kummerSpecMap t (𝟙 (kummerAlgebra t n hn)) = 𝟙 _ :=
  (spec R).map_id _

private theorem kummerSpecMap_comp (f : kummerAlgebra t n hn ⟶ kummerAlgebra t m hm)
    (g : kummerAlgebra t m hm ⟶ kummerAlgebra t k hk) :
    kummerSpecMap t g ≫ kummerSpecMap t f = kummerSpecMap t (f ≫ g) :=
  ((spec R).map_comp _ _).symm

end SpecMap

section Map

variable {n m : ℕ} (hn : IsUnit (n : R)) (hm : IsUnit (m : R))

/-- The morphism of finite étale algebras underlying {forward}`kummerCoverMap`. -/
private noncomputable def kummerAlgebraMap (h : n ∣ m) :
    kummerAlgebra t n hn ⟶ kummerAlgebra t m hm :=
  ObjectProperty.homMk (CommAlgCat.ofHom (rootChartTransition R (t : R) h))

private theorem kummerAlgebraMap_hom_hom (h : n ∣ m) :
    (kummerAlgebraMap t hn hm h).hom.hom = rootChartTransition R (t : R) h :=
  (rfl)

/-- For $`n \mid m`, the map of Kummer covers from degree {lean}`m` to degree {lean}`n`, given on
coordinate algebras by $`x_n \mapsto x_m^{m / n}`; on points, it raises an {lean}`m`-th root of
{lean}`t` to the power $`m / n`. -/
noncomputable def kummerCoverMap (h : n ∣ m) : kummerCover t m hm ⟶ kummerCover t n hn :=
  kummerSpecMap t (kummerAlgebraMap t hn hm h)

/-- The map of Kummer covers of $`n \mid n` is the identity. -/
@[simp]
theorem kummerCoverMap_refl : kummerCoverMap t hn hn (dvd_refl n) = 𝟙 _ := by
  have : kummerAlgebraMap t hn hn (dvd_refl n) = 𝟙 _ := by
    ext : 2
    simp only [kummerAlgebraMap_hom_hom, ObjectProperty.FullSubcategory.id_hom, CommAlgCat.hom_id]
    rcases eq_or_ne n 0 with rfl | hn₀
    · -- For `n = 0` the ring `R` is trivial, and so is the Kummer algebra.
      have : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hn)
      have : Subsingleton (standardTameCover R (t : R) 0) := Module.subsingleton R _
      exact AlgHom.ext fun _ ↦ Subsingleton.elim _ _
    · have : NeZero n := ⟨hn₀⟩
      exact rootChartTransition_self _
  rw [kummerCoverMap, this, kummerSpecMap_id]

/-- The maps between Kummer covers are compatible with composition. -/
@[reassoc (attr := simp)]
theorem kummerCoverMap_comp {k : ℕ} (hk : IsUnit (k : R)) (h₁ : n ∣ m) (h₂ : m ∣ k) :
    kummerCoverMap t hm hk h₂ ≫ kummerCoverMap t hn hm h₁ =
      kummerCoverMap t hn hk (h₁.trans h₂) := by
  have : kummerAlgebraMap t hn hm h₁ ≫ kummerAlgebraMap t hm hk h₂ =
      kummerAlgebraMap t hn hk (h₁.trans h₂) := by
    ext : 2
    simp [kummerAlgebraMap_hom_hom, rootChartTransition_comp_rootChartTransition]
  rw [kummerCoverMap, kummerCoverMap, kummerCoverMap, kummerSpecMap_comp, this]

end Map

section Deck

variable {n : ℕ} (hn : IsUnit (n : R))

/-- The automorphism of the Kummer algebra underlying {forward}`kummerCoverDeck`. -/
private noncomputable def kummerAlgebraDeck (ζ : rootsOfUnity n R) :
    kummerAlgebra t n hn ≅ kummerAlgebra t n hn :=
  CommAlgCat.FiniteEtale.isoMk (standardTameCoverAut (t : R) ζ)

private theorem kummerAlgebraDeck_hom_hom_hom (ζ : rootsOfUnity n R) :
    (kummerAlgebraDeck t hn ζ).hom.hom.hom = (standardTameCoverAut (t : R) ζ : _ →ₐ[R] _) :=
  (rfl)

/-- The deck transformation of the Kummer cover of degree {lean}`n` attached to an {lean}`n`-th root
of unity {lean}`ζ` of {lean}`R`, given on coordinate algebras by $`x \mapsto \zeta x`
({name}`TauCeti.standardTameCoverAut`). -/
noncomputable def kummerCoverDeck (ζ : rootsOfUnity n R) :
    kummerCover t n hn ≅ kummerCover t n hn :=
  (spec R).mapIso (kummerAlgebraDeck t hn ζ).op

private theorem kummerCoverDeck_hom (ζ : rootsOfUnity n R) :
    (kummerCoverDeck t hn ζ).hom = kummerSpecMap t (kummerAlgebraDeck t hn ζ).hom :=
  (rfl)

/-- The deck transformation of the root of unity $`1` is the identity. -/
@[simp]
theorem kummerCoverDeck_one : kummerCoverDeck t hn 1 = Iso.refl _ := by
  have : kummerAlgebraDeck t hn 1 = Iso.refl _ := by
    ext : 3
    exact AlgHom.ext fun x ↦ by simp [kummerAlgebraDeck_hom_hom_hom]
  ext : 1
  rw [kummerCoverDeck_hom, this, Iso.refl_hom, kummerSpecMap_id, Iso.refl_hom]

/-- The deck transformations compose according to the multiplication of roots of unity. -/
theorem kummerCoverDeck_mul (ζ ξ : rootsOfUnity n R) :
    kummerCoverDeck t hn (ζ * ξ) = kummerCoverDeck t hn ζ ≪≫ kummerCoverDeck t hn ξ := by
  have : kummerAlgebraDeck t hn (ζ * ξ) = kummerAlgebraDeck t hn ξ ≪≫ kummerAlgebraDeck t hn ζ := by
    ext : 3
    exact AlgHom.ext fun x ↦ by simp [kummerAlgebraDeck_hom_hom_hom]
  ext : 1
  rw [Iso.trans_hom, kummerCoverDeck_hom, kummerCoverDeck_hom, kummerCoverDeck_hom,
    kummerSpecMap_comp, this, Iso.trans_hom]

/-- For $`n \mid m`, the map of Kummer covers from degree {lean}`m` to degree {lean}`n` intertwines
the deck transformation of an {lean}`m`-th root of unity {lean}`ζ` with that of the {lean}`n`-th
root of unity $`\zeta^{m / n}`. -/
@[reassoc]
theorem kummerCoverDeck_hom_comp_kummerCoverMap {m : ℕ} (hm : IsUnit (m : R)) (h : n ∣ m)
    (ζ : rootsOfUnity m R) (ξ : rootsOfUnity n R) (hξ : (ξ : Rˣ) = ζ ^ (m / n)) :
    (kummerCoverDeck t hm ζ).hom ≫ kummerCoverMap t hn hm h =
      kummerCoverMap t hn hm h ≫ (kummerCoverDeck t hn ξ).hom := by
  have : kummerAlgebraMap t hn hm h ≫ (kummerAlgebraDeck t hm ζ).hom =
      (kummerAlgebraDeck t hn ξ).hom ≫ kummerAlgebraMap t hn hm h := by
    ext : 2
    simp [kummerAlgebraMap_hom_hom, kummerAlgebraDeck_hom_hom_hom,
      standardTameCoverAut_comp_rootChartTransition (t : R) h ζ ξ hξ]
  rw [kummerCoverDeck_hom, kummerCoverDeck_hom, kummerCoverMap, kummerSpecMap_comp,
    kummerSpecMap_comp, this]

end Deck

section Fiber

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
variable (n : ℕ) (hn : IsUnit (n : R))

/-- *The geometric fibre of a Kummer cover.* At the geometric point
$`\operatorname{Spec} \Omega \longrightarrow \operatorname{Spec} R` given by an {lean}`R`-algebra
structure on a separably closed field {lean}`Ω`, the fibre of the Kummer cover of degree {lean}`n`
along {lean}`t` is the set of {lean}`n`-th roots of the image of {lean}`t` in {lean}`Ω`. A point of
the fibre goes to the value at the root $`x` of the corresponding {lean}`R`-algebra map
$`R[x]/(x^n - t) \to \Omega` ({forward}`coe_kummerCoverFiberEquiv_apply`). -/
noncomputable def kummerCoverFiberEquiv :
    (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn) ≃
      {ω : Ω // ω ^ n = algebraMap R Ω t} :=
  (specFiberEquiv R Ω (kummerAlgebra t n hn)).trans <|
    (AdjoinRoot.algHomEquiv Ω (X ^ n - C (t : R))).trans <|
      Equiv.subtypeEquivRight fun ω ↦ by
        rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]

/-- The {lean}`n`-th root of {lean}`t` attached to a point of the fibre of the Kummer cover is the
value at the root of the corresponding {lean}`R`-algebra map $`R[x]/(x^n - t) \to \Omega`
({name}`specFiberEquiv`). -/
theorem coe_kummerCoverFiberEquiv_apply
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    (kummerCoverFiberEquiv t Ω n hn y : Ω) =
      specFiberEquiv R Ω (kummerAlgebra t n hn) y (AdjoinRoot.root _) :=
  -- `Equiv.trans` and `Equiv.subtypeEquivRight` unfold to the value of `AdjoinRoot.algHomEquiv`.
  AdjoinRoot.coe_algHomEquiv_apply _

variable {Ω n} {m : ℕ} (hm : IsUnit (m : R))

/-- On geometric fibres, the map of Kummer covers from degree {lean}`m` to degree $`n \mid m` raises
an {lean}`m`-th root of {lean}`t` to the power $`m / n`. -/
@[simp]
theorem kummerCoverFiberEquiv_map_kummerCoverMap (h : n ∣ m)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t m hm)) :
    (kummerCoverFiberEquiv t Ω n hn
        ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).map
          (kummerCoverMap t hn hm h) y) : Ω) =
      (kummerCoverFiberEquiv t Ω m hm y : Ω) ^ (m / n) := by
  rw [coe_kummerCoverFiberEquiv_apply, coe_kummerCoverFiberEquiv_apply]
  -- `kummerCoverMap` is the spectrum of `kummerAlgebraMap`, so `specFiberEquiv_map` applies.
  refine (DFunLike.congr_fun (specFiberEquiv_map R Ω (kummerAlgebraMap t hn hm h) y)
    (AdjoinRoot.root _)).trans ?_
  rw [AlgHom.comp_apply, kummerAlgebraMap_hom_hom, rootChartTransition_root, map_pow]

/-- On geometric fibres, the deck transformation of an {lean}`n`-th root of unity {lean}`ζ` of
{lean}`R` multiplies an {lean}`n`-th root of {lean}`t` by the image of {lean}`ζ`. -/
@[simp]
theorem kummerCoverFiberEquiv_map_kummerCoverDeck (ζ : rootsOfUnity n R)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    (kummerCoverFiberEquiv t Ω n hn
        ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).map
          (kummerCoverDeck t hn ζ).hom y) : Ω) =
      algebraMap R Ω (ζ : Rˣ) * kummerCoverFiberEquiv t Ω n hn y := by
  rw [coe_kummerCoverFiberEquiv_apply, coe_kummerCoverFiberEquiv_apply]
  -- `kummerCoverDeck` is the spectrum of the isomorphism of algebras `kummerAlgebraDeck`.
  refine (DFunLike.congr_fun (specFiberEquiv_map R Ω (kummerAlgebraDeck t hn ζ).hom y)
    (AdjoinRoot.root _)).trans ?_
  rw [AlgHom.comp_apply, kummerAlgebraDeck_hom_hom_hom]
  simp [-AdjoinRoot.algebraMap_eq]

/-- The geometric fibre of a Kummer cover is nonempty, since the Kummer cover is surjective. -/
theorem nonempty_fiber_kummerCover :
    Nonempty ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :=
  (nonempty_fiber_obj_iff_range_subset_range _ _).mpr
    ((kummerCover t n hn).obj.hom.surjective.range_eq ▸ Set.subset_univ _)

/-- The {lean}`n`-th roots of {lean}`t` in {lean}`Ω` attached to points of the geometric fibre are
nonzero. -/
@[simp]
theorem kummerCoverFiberEquiv_ne_zero
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    (kummerCoverFiberEquiv t Ω n hn y : Ω) ≠ 0 := by
  have : NeZero n := .of_neZero_natCast Ω (h := ⟨hn.natCast_ne_zero_of_algebra⟩)
  refine ne_zero_pow (NeZero.ne n) ?_
  rw [(kummerCoverFiberEquiv t Ω n hn y).property]
  exact (t.isUnit.map (algebraMap R Ω)).ne_zero

/-- If every {lean}`n`-th root of unity of {lean}`Ω` comes from an {lean}`n`-th root of unity of
{lean}`R`, the deck transformations of the Kummer cover act transitively on its geometric fibre: any
two {lean}`n`-th roots of {lean}`t` in {lean}`Ω` differ by an {lean}`n`-th root of unity of
{lean}`R`. -/
theorem exists_fiber_map_kummerCoverDeck_eq
    (hμ : Function.Surjective (restrictRootsOfUnity (algebraMap R Ω) n))
    (y y' : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    ∃ ζ : rootsOfUnity n R, (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).map
      (kummerCoverDeck t hn ζ).hom y = y' := by
  have : NeZero n := .of_neZero_natCast Ω (h := ⟨hn.natCast_ne_zero_of_algebra⟩)
  set e := kummerCoverFiberEquiv t Ω n hn
  obtain ⟨ω, hω⟩ := (pow_eq_pow_iff_exists_rootsOfUnity_smul (NeZero.ne n)).mp
    ((e y).property.trans (e y').property.symm)
  obtain ⟨ζ, rfl⟩ := hμ ω
  refine ⟨ζ, e.injective (Subtype.ext ?_)⟩
  rw [kummerCoverFiberEquiv_map_kummerCoverDeck, ← hω, rootsOfUnity.smul_eq_mul,
    restrictRootsOfUnity_coe_apply]

variable (Ω n)

/-- Over a separably closed field {lean}`Ω`, the geometric fibre of the degree-{lean}`n` Kummer
cover has cardinality {lean}`n`: since {lean}`n` is invertible in {lean}`R`, hence in {lean}`Ω`, the
nonzero element {lean}`algebraMap R Ω t` has exactly {lean}`n` distinct {lean}`n`-th roots. -/
theorem card_kummerCoverFiber :
    Nat.card ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj
      (kummerCover t n hn)) = n := by
  have : NeZero (n : Ω) := ⟨hn.natCast_ne_zero_of_algebra⟩
  have : NeZero n := .of_neZero_natCast Ω
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  obtain ⟨y⟩ := nonempty_fiber_kummerCover t (Ω := Ω) hn
  rw [Nat.card_congr ((kummerCoverFiberEquiv t Ω n hn).trans (Equiv.subtypeEquivRight
      fun ω ↦ (Polynomial.mem_nthRootsFinset (NeZero.pos n) _).symm)), Nat.card_eq_finsetCard]
  exact hζ.card_nthRootsFinset_of_pow_eq (kummerCoverFiberEquiv t Ω n hn y).property
    (t.isUnit.map (algebraMap R Ω)).ne_zero

/-- *The fibre over $`1` of a Kummer cover is $`\mu_n`.* When {lean}`t` maps to $`1` in the
separably closed field {lean}`Ω`, for instance for the power map $`z \mapsto z^n` of $`\mathbb{G}_m`
at a geometric point over $`1`, the geometric fibre of the Kummer cover of degree {lean}`n` is the
group of {lean}`n`-th roots of unity of {lean}`Ω`. -/
noncomputable def kummerCoverFiberEquivRootsOfUnity (h : algebraMap R Ω t = 1) :
    (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn) ≃
      rootsOfUnity n Ω :=
  haveI : NeZero n := .of_neZero_natCast Ω (h := ⟨hn.natCast_ne_zero_of_algebra⟩)
  (kummerCoverFiberEquiv t Ω n hn).trans <|
    (Equiv.subtypeEquivRight fun ω ↦ by rw [mem_nthRoots (NeZero.pos n), h]).trans
      (rootsOfUnityEquivNthRoots Ω n).symm

/-- The root of unity attached to a point of the fibre over $`1` of the Kummer cover is the
corresponding {lean}`n`-th root of {lean}`t`. -/
@[simp]
theorem coe_kummerCoverFiberEquivRootsOfUnity_apply (h : algebraMap R Ω t = 1)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    ((kummerCoverFiberEquivRootsOfUnity t Ω n hn h y : Ωˣ) : Ω) =
      kummerCoverFiberEquiv t Ω n hn y :=
  (rfl)

variable {Ω n}

/-- On the fibres $`\mu_n(\Omega)` over $`1`, the map of Kummer covers from degree {lean}`m` to
degree $`n \mid m` is the power map $`\zeta \mapsto \zeta^{m / n}`. -/
@[simp]
theorem kummerCoverFiberEquivRootsOfUnity_map_kummerCoverMap (h : algebraMap R Ω t = 1)
    (hd : n ∣ m)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t m hm)) :
    (kummerCoverFiberEquivRootsOfUnity t Ω n hn h
        ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).map
          (kummerCoverMap t hn hm hd) y) : Ωˣ) =
      (kummerCoverFiberEquivRootsOfUnity t Ω m hm h y : Ωˣ) ^ (m / n) :=
  Units.ext (by simp)

/-- On the fibre $`\mu_n(\Omega)` over $`1`, the deck transformation of an {lean}`n`-th root of
unity {lean}`ζ` of {lean}`R` is multiplication by the image of {lean}`ζ` in $`\mu_n(\Omega)`. -/
@[simp]
theorem kummerCoverFiberEquivRootsOfUnity_map_kummerCoverDeck (h : algebraMap R Ω t = 1)
    (ζ : rootsOfUnity n R)
    (y : (fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).obj (kummerCover t n hn)) :
    kummerCoverFiberEquivRootsOfUnity t Ω n hn h
        ((fiber (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))).map
          (kummerCoverDeck t hn ζ).hom y) =
      restrictRootsOfUnity (algebraMap R Ω) n ζ * kummerCoverFiberEquivRootsOfUnity t Ω n hn h y :=
  Subtype.ext (Units.ext (by simp))

end Fiber

end TauCeti.FiniteEtaleScheme
