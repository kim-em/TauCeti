/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\alpha_p` is the kernel of the Frobenius endomorphism of the additive group

Over a base ring $`R` of prime characteristic $`p`, the additive group
$`\mathbb{G}_a = \operatorname{Spec} R[x]` (here $`x = \iota R R 1` in {name}`SymmetricAlgebra` $`R`
$`R`) carries the *Frobenius endomorphism* $`F : \mathbb{G}_a \to \mathbb{G}_a`
({name}`TauCeti.AdditiveGroup.frobeniusEnd`, of
{module}`TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Frobenius`), which on every commutative
$`R`-algebra $`A` raises a point to its $`p`-th power, $`a \mapsto a^p`.

{module}`TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic` builds the Frobenius kernel
group scheme $`\alpha_p = \operatorname{Spec} R[x]/(x^p)` and identifies its functor of points with
the $`p`-nilpotent elements of the additive group. This file exhibits the inclusion
$`\alpha_p \hookrightarrow \mathbb{G}_a` on the functor of points and proves that $`\alpha_p` is
exactly the kernel of the Frobenius endomorphism: as subgroups of the group of
$`\mathbb{G}_a`-points, the image of the inclusion $`\alpha_p \hookrightarrow \mathbb{G}_a` equals
the kernel of the Frobenius endomorphism. This realizes
$`\alpha_p = \ker(\mathbb{G}_a --a \mapsto a^p-\to \mathbb{G}_a)` on the functor of points, the
additive companion of the identification of $`\mu_n` with the kernel of the $`n`th power
endomorphism of $`\mathbb{G}_m`
({module -checked}`TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Kernel`).

The mechanism is the worked-example points dictionary. A point of
$`\mathbb{G}_a = \operatorname{Spec} R[x]` reads off the element $`F(x) : A`
({name}`TauCeti.AdditiveGroup.gaPointsMulEquiv`); the Frobenius endomorphism raises that element to
the $`p`-th power ({name}`TauCeti.AdditiveGroup.toAdd_gaPointsMulEquiv_frobeniusEnd`), while an
included $`\alpha_p`-point reads off a $`p`-nilpotent element ($`a^p = 0`), whose $`p`-th power
vanishes. Conversely a $`\mathbb{G}_a`-point read off as an element $`a` with $`a^p = 0` is a
$`p`-nilpotent element, hence the image of the $`\alpha_p`-point attached to it
({name}`TauCeti.AlphaP.mem_range_pointsHom_iff`).
## Main declarations

* {forward}`TauCeti.AlphaP.inclusion`: the inclusion $`\alpha_p \hookrightarrow \mathbb{G}_a` on
  points, the contravariant image of the quotient map $`R[x] \twoheadrightarrow R[x]/(x^p)`.
* {forward}`TauCeti.AlphaP.inclusion_injective`: the inclusion
  $`\alpha_p \hookrightarrow \mathbb{G}_a` is injective on points.
* {forward}`TauCeti.AlphaP.mapValue_inclusion`: the inclusion
  $`\alpha_p \hookrightarrow \mathbb{G}_a` is natural in the value algebra.
* {forward}`TauCeti.AlphaP.frobeniusEnd_comp_inclusion`: the Frobenius endomorphism annihilates
  $`\alpha_p`.
* {forward}`TauCeti.AlphaP.mem_range_inclusion_iff`: a $`\mathbb{G}_a`-point lies in the image of
  $`\alpha_p` iff the Frobenius endomorphism kills it.
* {forward}`TauCeti.AlphaP.range_inclusion`: as subgroups of the $`\mathbb{G}_a`-points, the image
  of $`\alpha_p \hookrightarrow \mathbb{G}_a` is the kernel of the Frobenius endomorphism of
  $`\mathbb{G}_a`.

## See also

The Frobenius endomorphism {name}`TauCeti.AdditiveGroup.frobeniusEnd` of $`\mathbb{G}_a` is Tau
Ceti's {module}`TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Frobenius`; the Frobenius kernel
$`\alpha_p` and its $`p`-nilpotent functor of points are
{module}`TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic`. The additive-group points
dictionary {name}`TauCeti.AdditiveGroup.gaPointsMulEquiv` and the coordinate-Hopf-algebra
functoriality {name}`BialgHom.mapDomain` (with its naturality {name}`BialgHom.mapValue_mapDomain`)
are Tau Ceti's. This realizes $`\alpha_p = \ker(\operatorname{Frobenius})` on the functor of points,
the additive companion of {module -checked}`TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Kernel`.
-/

public section

open _root_.Coalgebra HopfAlgebra SymmetricAlgebra WithConv
open scoped TensorProduct

namespace TauCeti

universe u v w

/-! ### $`\alpha_p` as the kernel of the Frobenius endomorphism -/

namespace AlphaP

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
variable {A : Type v} [CommRing A] [Algebra R A]

/-- *The inclusion $`\alpha_p \hookrightarrow \mathbb{G}_a` on the functor of points.* It is the
homomorphism of convolution groups of points induced (contravariantly) by the quotient bialgebra map
$`R[x] \twoheadrightarrow R[x]/(x^p)`, i.e. pre-composition of a point of $`\alpha_p` with the
quotient map. It agrees with the underlying-element map {name}`TauCeti.AlphaP.pointsHom` through
{name}`TauCeti.AdditiveGroup.gaPointsMulEquiv`. -/
noncomputable def inclusion :
    WithConv (CoordinateRing (R := R) p →ₐ[R] A) →*
      WithConv (SymmetricAlgebra R R →ₐ[R] A) :=
  (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).symm.toMonoidHom.comp (pointsHom p)

/-- Reading an included $`\alpha_p`-point off as an element of the additive group is the
underlying-element map {name}`TauCeti.AlphaP.pointsHom`: both pre-compose the point with the
quotient map $`R[x] \twoheadrightarrow R[x]/(x^p)` and evaluate at the generator. -/
@[simp]
theorem gaPointsMulEquiv_inclusion (F : WithConv (CoordinateRing (R := R) p →ₐ[R] A)) :
    AdditiveGroup.gaPointsMulEquiv (inclusion p F) = pointsHom p F := by
  simp [inclusion]

/-- *The inclusion $`\alpha_p \hookrightarrow \mathbb{G}_a` is injective on the functor of points.*
It agrees through {name}`TauCeti.AdditiveGroup.gaPointsMulEquiv` with the injective
underlying-element map {name}`TauCeti.AlphaP.pointsHom`, so distinct $`\alpha_p`-points include to
distinct $`\mathbb{G}_a`-points. -/
theorem inclusion_injective : Function.Injective (inclusion (R := R) (A := A) p) := by
  intro F F' h
  apply pointsHom_injective (R := R) p (A := A)
  rw [← gaPointsMulEquiv_inclusion, ← gaPointsMulEquiv_inclusion, h]

variable {B : Type w} [CommRing B] [Algebra R B]

/-- *Naturality in the value algebra.* The inclusion $`\alpha_p \hookrightarrow \mathbb{G}_a`
commutes with the value-algebra functoriality {name}`AlgHom.mapValue`. -/
theorem mapValue_inclusion (χ : A →ₐ[R] B) :
    (inclusion (R := R) (A := B) p).comp
        (AlgHom.mapValue (H := CoordinateRing (R := R) p) χ) =
      (AlgHom.mapValue (H := SymmetricAlgebra R R) χ).comp (inclusion (R := R) (A := A) p) := by
  refine MonoidHom.ext fun F => ?_
  apply (AdditiveGroup.gaPointsMulEquiv (R := R) (A := B)).injective
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, gaPointsMulEquiv_inclusion,
    AdditiveGroup.gaPointsMulEquiv_mapValue, gaPointsMulEquiv_inclusion]
  apply Multiplicative.toAdd.injective
  simp
  -- `simp` leaves `(⇑χ ∘ ⇑F.ofConv) x = χ (F.ofConv x)`: the two sides differ only by the
  -- `Function.comp` wrapper that `AlgHom.mapValue` introduces, which unfolds definitionally.
  rfl

/-- *The Frobenius endomorphism annihilates $`\alpha_p`.* Composing the Frobenius endomorphism of
$`\mathbb{G}_a` after the inclusion $`\alpha_p \hookrightarrow \mathbb{G}_a` is the trivial
homomorphism of group functors: every $`\alpha_p`-point maps to a {lean}`p`-nilpotent element, whose
{lean}`p`-th power is $`0`. -/
theorem frobeniusEnd_comp_inclusion :
    (AdditiveGroup.frobeniusEnd R p (A := A)).comp (inclusion p) = 1 := by
  refine MonoidHom.ext fun F => ?_
  rw [MonoidHom.comp_apply, MonoidHom.one_apply]
  apply (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).injective
  apply Multiplicative.toAdd.injective
  rw [AdditiveGroup.toAdd_gaPointsMulEquiv_frobeniusEnd, gaPointsMulEquiv_inclusion, map_one,
    toAdd_one]
  exact (mem_range_pointsHom_iff p _).mp ⟨F, rfl⟩

/-- The Frobenius endomorphism annihilates every $`\alpha_p`-point, in element form. -/
@[simp]
theorem frobeniusEnd_inclusion (F : WithConv (CoordinateRing (R := R) p →ₐ[R] A)) :
    AdditiveGroup.frobeniusEnd R p (inclusion p F) = 1 := by
  have := DFunLike.congr_fun (frobeniusEnd_comp_inclusion (R := R) (A := A) p) F
  simpa using this

/-- *Membership in the image of $`\alpha_p \hookrightarrow \mathbb{G}_a`.* A $`\mathbb{G}_a`-point
lies in the image of the $`\alpha_p` inclusion exactly when the Frobenius endomorphism kills it:
{lean}`g` comes from $`\alpha_p` iff $`g^p = 0` in the additive group of points. -/
theorem mem_range_inclusion_iff {g : WithConv (SymmetricAlgebra R R →ₐ[R] A)} :
    g ∈ MonoidHom.range (inclusion (R := R) (A := A) p) ↔
      AdditiveGroup.frobeniusEnd R p g = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨F, rfl⟩
    exact frobeniusEnd_inclusion p F
  · intro hg
    have hval : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv g) ^ p = 0 := by
      have hpow := AdditiveGroup.toAdd_gaPointsMulEquiv_frobeniusEnd (R := R) (A := A) p g
      rw [hg, map_one, toAdd_one] at hpow
      exact hpow.symm
    obtain ⟨F, hF⟩ :=
      (mem_range_pointsHom_iff (R := R) p (AdditiveGroup.gaPointsMulEquiv g)).mpr hval
    refine ⟨F, ?_⟩
    apply (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).injective
    rw [gaPointsMulEquiv_inclusion, hF]

/-- *$`\alpha_p` is the kernel of the Frobenius endomorphism of $`\mathbb{G}_a`.* As subgroups of
the group of $`\mathbb{G}_a`-points, the image of the inclusion
$`\alpha_p \hookrightarrow \mathbb{G}_a` equals the kernel of the Frobenius endomorphism: a
$`\mathbb{G}_a`-point comes from $`\alpha_p` exactly when its {lean}`p`-th power is trivial. This
realizes $`\alpha_p = \ker(\mathbb{G}_a --a \mapsto a^p-\to \mathbb{G}_a)` on the functor of points.
-/
theorem range_inclusion :
    MonoidHom.range (inclusion (R := R) (A := A) p) =
      MonoidHom.ker (AdditiveGroup.frobeniusEnd R p (A := A)) := by
  ext g
  rw [MonoidHom.mem_ker, mem_range_inclusion_iff]

end AlphaP

end TauCeti
