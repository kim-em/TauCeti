/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The loops $`t^{\lambda}` of cocharacters

Let $`G` be the affine group over a commutative ring $`k` with coordinate Hopf algebra $`H`, and let
$`\lambda : \mathbb{G}_m \to G` be a cocharacter, presented as a bialgebra map $`l` from $`H` to
$`k[T;T^{-1}]`. For a commutative $`k`-algebra $`R`, the point

  $`t^{\lambda} = \lambda(t) \in G(R(\!(t)\!)) = LG(R)`

is the image under $`\lambda` of the unit $`t` of $`R(\!(t)\!)`. These loops index the orbits of the
positive loop group on the loop Grassmannian. This file defines them and computes them for
diagonalizable groups and split tori. Here $`R(\!(t)\!)` carries its coefficientwise $`k`-algebra
structure, as for {name}`TauCeti.HopfAlgebra.loopGroup`.

* $`t^{\lambda}` is natural in $`R`, it is the polynomial loop $`\lambda(t) \in G(R[t, t^{-1}])`
  viewed as a formal loop, and a group homomorphism $`\varphi : G \to G'` sends $`t^{\lambda}` to
  $`t^{\varphi \circ \lambda}`.
* For a group morphism $`\pi : D(M) \to G` from the diagonalizable group of a commutative group
  $`M`, $`\psi \mapsto t^{\pi \circ \psi}` is a group homomorphism from the cocharacters of $`D(M)`
  to $`LG(R)`. On $`D(M)` itself the character $`m` takes the value $`t^{\langle m, \psi \rangle}`
  on $`t^{\psi}`, so for nontrivial $`R` the map $`\psi \mapsto t^{\psi}` is injective.
* Over a nontrivial ring $`R`, a loop of $`D(M)` is $`t^{\psi} g` for at most one cocharacter
  $`\psi` and one positive loop $`g`. Over an integral domain every loop has this form; this is
  proved in {module -checked}`TauCeti.Algebra.AlgebraicGroup.LoopGroup.DiagonalizableGroup`.

## Main definitions

* {forward}`TauCeti.Cocharacter.loopPoint` $`R` $`l`: the loop $`t^{\lambda}` of a cocharacter $`l`
  over $`R`.
* {forward}`BialgHom.cocharacterLoopHom` $`R` $`\pi`: the homomorphism
  $`\psi \mapsto t^{\pi \circ \psi}` from the cocharacters of $`D(M)`.

## Main results

* {forward}`TauCeti.Cocharacter.mapValue_loopPoint` and
  {forward}`TauCeti.Cocharacter.loopGroup_map_loopPoint`: naturality in $`R`.
* {forward}`TauCeti.Cocharacter.polynomialLoopToLoop_app_genericPoint`: $`t^{\lambda}` is the
  polynomial loop $`\lambda(t)`.
* {forward}`TauCeti.Cocharacter.mapDomain_loopPoint`: functoriality in the group.
* {forward}`TauCeti.DiagonalizableGroup.pointsMulEquiv_loopPoint`: the character $`m` of $`D(M)`
  takes the value $`t^{\langle m, \psi \rangle}` on $`t^{\psi}`, and
  {forward}`TauCeti.DiagonalizableGroup.loopPoint_injective`.
* {forward}`TauCeti.DiagonalizableGroup.loopPoint_mul_eq_loopPoint_mul_iff`: uniqueness of the
  decomposition $`g = t^{\psi} g^+` of a loop of $`D(M)`.

## References

* X. Zhu, _An introduction to affine Grassmannians and the geometric Satake equivalence_, in
  _Geometry of Moduli Spaces and Representation Theory_, IAS/Park City Math. Ser. 24 (2017),
  display (2.1.2) and §2.1.
-/

public section

open CategoryTheory WithConv
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe u v w x

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace Cocharacter

section Bialgebra

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [Bialgebra k H]

variable (R : Type w) [CommSemiring R] [Algebra k R]

/-- The loop $`t^{\lambda} = \lambda(t)` of a cocharacter $`\lambda`, presented by
{lean}`l : H →ₐc[k] k[T;T⁻¹]`: the image under $`\lambda` of the unit $`t` of $`R(\!(t)\!)`, a point
of $`G(R(\!(t)\!)) = LG(R)`. -/
noncomputable def loopPoint (l : H →ₐc[k] k[T;T⁻¹]) : WithConv (H →ₐ[k] R⸨X⸩) :=
  pointsHom R⸨X⸩ l LaurentSeries.unitX

/-- $`t^{\lambda}` is the image of the unit $`t` under the map {name}`pointsHom` of the cocharacter.
-/
theorem loopPoint_def (l : H →ₐc[k] k[T;T⁻¹]) :
    loopPoint R l = pointsHom R⸨X⸩ l LaurentSeries.unitX :=
  (rfl)

variable {R} {S : Type x} [CommSemiring S] [Algebra k S]

/-- *$`t^{\lambda}` is natural in {lean}`R`.* Applying an algebra map {lean}`f : R →ₐ[k] S` to the
coefficients of $`t^{\lambda}` over {lean}`R` gives $`t^{\lambda}` over {lean}`S`. -/
theorem mapValue_loopPoint (f : R →ₐ[k] S) (l : H →ₐc[k] k[T;T⁻¹]) :
    AlgHom.mapValue (HahnSeries.mapAlgHom f) (loopPoint R l) = loopPoint S l := by
  rw [loopPoint, loopPoint, mapValue_pointsHom]
  congr 1
  exact Units.ext (by simp)

variable (R)

/-- *$`t^{\lambda}` is a polynomial loop.* Viewing the coefficients of the point $`\lambda(t)` of
$`G(R[t, t^{-1}])`, the generic point of the cocharacter, as Laurent series gives $`t^{\lambda}`. -/
theorem mapValue_toLaurentSeriesAlgHom_genericPoint (l : H →ₐc[k] k[T;T⁻¹]) :
    AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom k) (genericPoint R l) =
      loopPoint R l := by
  rw [genericPoint_eq_pointsHom, mapValue_pointsHom, loopPoint]
  congr 1
  exact Units.ext (by simp [LaurentPolynomial.genericUnit_val,
    LaurentPolynomial.toLaurentSeries_T])

/-- *$`t^{\lambda}` under a group homomorphism.* A homomorphism $`\varphi : G \to G'`, presented by
{lean}`φ : K →ₐc[k] H`, sends $`t^{\lambda}` to $`t^{\varphi \circ \lambda}`. -/
theorem mapDomain_loopPoint {K : Type*} [Semiring K] [Bialgebra k K] (φ : K →ₐc[k] H)
    (l : H →ₐc[k] k[T;T⁻¹]) :
    BialgHom.mapDomain φ (loopPoint R l) = loopPoint R (l.comp φ) := by
  rw [loopPoint, loopPoint, pointsHom_apply, pointsHom_apply, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp]

/-- *The loops of the multiplicative group.* For $`\mathbb{G}_m` and its cocharacter
$`t \mapsto t^n`, the {lean}`n`-th power of the identity, the loop $`t^{\lambda}` is the unit $`t^n`
of $`R(\!(t)\!)`. -/
theorem _root_.TauCeti.MultiplicativeGroup.pointsMulEquiv_loopPoint_powCocharacter (n : ℤ) :
    MultiplicativeGroup.pointsMulEquiv
        (loopPoint R ((BialgHom.id k k[T;T⁻¹]).powCocharacter n)) =
      LaurentSeries.unitX ^ n := by
  rw [loopPoint, BialgHom.pointsHom_powCocharacter, pointsHom_apply, BialgHom.mapDomain_id]
  simp

end Bialgebra

section HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [HopfAlgebra k H]

/-- *$`t^{\lambda}` is natural in {lean}`R`*, as a section of the loop group functor. -/
theorem loopGroup_map_loopPoint {R S : CommAlgCat.{w} k} (f : R ⟶ S) (l : H →ₐc[k] k[T;T⁻¹]) :
    (HopfAlgebra.loopGroup k H).map f (loopPoint R l) = loopPoint S l :=
  (HopfAlgebra.loopGroup_map_apply k H f _).trans (mapValue_loopPoint f.hom l)

/-- *$`t^{\lambda}` is a polynomial loop.* It is the image in $`G(R(\!(t)\!))` of the point
$`\lambda(t)` of $`G(R[t, t^{-1}])`, the generic point of the cocharacter. -/
theorem polynomialLoopToLoop_app_genericPoint (R : CommAlgCat.{w} k) (l : H →ₐc[k] k[T;T⁻¹]) :
    (HopfAlgebra.polynomialLoopToLoop k H).app R (genericPoint R l) = loopPoint R l :=
  (DFunLike.congr_fun (HopfAlgebra.polynomialLoopToLoop_app_hom k H R) _).trans
    (mapValue_toLaurentSeriesAlgHom_genericPoint R l)

end HopfAlgebra

end Cocharacter

end TauCeti

namespace BialgHom

open TauCeti TauCeti.Cocharacter

section Diagonalizable

variable {k : Type u} {H : Type v} {M : Type w} [CommRing k] [CommRing H] [CommGroup M]
  (R : Type x) [CommRing R] [Algebra k R]

section Bialgebra

variable [Bialgebra k H] (π : H →ₐc[k] MonoidAlgebra k M)

/-- The loop of the product of two cocharacters of $`D(M)` is the product of their loops. -/
theorem loopPoint_cocharacter_mul (ψ ψ' : M →* Multiplicative ℤ) :
    loopPoint R (π.cocharacter (ψ * ψ')) =
      loopPoint R (π.cocharacter ψ) * loopPoint R (π.cocharacter ψ') :=
  pointsHom_cocharacter_mul π ψ ψ' _

/-- The loop of the trivial cocharacter is $`1`. -/
@[simp]
theorem loopPoint_cocharacter_one : loopPoint R (π.cocharacter 1) = 1 :=
  pointsHom_cocharacter_one π _

/-- The homomorphism $`\psi \mapsto t^{\pi \circ \psi}` from the cocharacters of the diagonalizable
group $`D(M)` to the loops $`G(R(\!(t)\!))`, where {lean}`π` presents a group morphism
$`D(M) \to G`. -/
noncomputable def cocharacterLoopHom :
    (M →* Multiplicative ℤ) →* WithConv (H →ₐ[k] R⸨X⸩) where
  toFun ψ := loopPoint R (π.cocharacter ψ)
  map_one' := loopPoint_cocharacter_one R π
  map_mul' := loopPoint_cocharacter_mul R π

/-- The homomorphism {name}`cocharacterLoopHom` sends a cocharacter {lean}`ψ` of $`D(M)` to
$`t^{\pi \circ \psi}`. -/
@[simp]
theorem cocharacterLoopHom_apply (ψ : M →* Multiplicative ℤ) :
    cocharacterLoopHom R π ψ = loopPoint R (π.cocharacter ψ) :=
  (rfl)

end Bialgebra

end Diagonalizable

end BialgHom

namespace TauCeti

open Cocharacter

namespace DiagonalizableGroup

variable {k : Type u} {M : Type w} [CommRing k] [CommGroup M]
  (R : Type x) [CommRing R] [Algebra k R]

/-- *Characters on the loops of cocharacters.* The character {lean}`m` of $`D(M)` takes the value
$`t^{\langle m, \psi \rangle}` on the loop $`t^{\psi}` of a cocharacter {lean}`ψ`. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side.
theorem pointsMulEquiv_loopPoint (ψ : M →* Multiplicative ℤ) (m : M) :
    pointsMulEquiv (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)) m =
      LaurentSeries.unitX ^ pairing m ψ := by
  rw [loopPoint, BialgHom.pointsHom_cocharacter, BialgHom.mapDomain_id, MonoidHom.id_apply,
    pointsMulEquiv_cocharPoints]
  simp [pairing_def]

/-- Over a nontrivial ring {lean}`R`, the loop $`t^{\psi}` of $`D(M)` determines the cocharacter
$`\psi`. -/
theorem loopPoint_injective [Nontrivial R] :
    Function.Injective fun ψ : M →* Multiplicative ℤ ↦
      loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ) := by
  intro ψ ψ' h
  refine MonoidHom.ext fun m ↦ Multiplicative.toAdd.injective ?_
  have hm := congrArg (fun g ↦ pointsMulEquiv g m) h
  simp only [pointsMulEquiv_loopPoint, pairing_def] at hm
  exact LaurentSeries.unitX_zpow_injective hm

/-- The character {lean}`m` takes on a positive loop of $`D(M)`, viewed as a loop, the image in
$`R(\!(t)\!)` of its value on the positive loop. -/
theorem pointsMulEquiv_mapValue_ofPowerSeriesAlg {k : Type u} {M : Type w} [CommSemiring k]
    [CommGroup M] (R : Type x) [CommSemiring R] [Algebra k R]
    (p : WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧)) (m : M) :
    pointsMulEquiv (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p) m =
      Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) (pointsMulEquiv p m) :=
  DFunLike.congr_fun (pointsMulEquiv_mapValue _ p) m

/-- *Uniqueness of the decomposition $`t^{\psi} g`.* Over a nontrivial ring, the products
$`t^{\psi} g` of the loop of a cocharacter {lean}`ψ` of $`D(M)` and a positive loop $`g` determine
{lean}`ψ` and $`g`: for each character, $`t^n` is the image of a unit of $`R[\![t]\!]` only for
$`n = 0`.
-/
theorem loopPoint_mul_eq_loopPoint_mul_iff [Nontrivial R] {ψ ψ' : M →* Multiplicative ℤ}
    {p p' : WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧)} :
    loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ) *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p =
      loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ') *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p' ↔ ψ = ψ' ∧ p = p' := by
  refine ⟨fun h ↦ ?_, fun ⟨hψ, hp⟩ ↦ hψ ▸ hp ▸ rfl⟩
  -- For each character `t ^ (ψ m - ψ' m)` is the image of the unit power series `p' m / p m`.
  have key (m : M) := (LaurentSeries.unitX_zpow_eq_map_ofPowerSeries_iff (R := R)
    (n := pairing m ψ - pairing m ψ')
    (v := pointsMulEquiv p' m / pointsMulEquiv p m)).1 <| by
      have hm := DFunLike.congr_fun (congrArg pointsMulEquiv h) m
      simp only [map_mul, MonoidHom.mul_apply, pointsMulEquiv_loopPoint,
        pointsMulEquiv_mapValue_ofPowerSeriesAlg] at hm
      rw [zpow_sub, map_div, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
      exact hm.trans (mul_comm _ _)
  constructor
  · refine MonoidHom.ext fun m ↦ Multiplicative.toAdd.injective ?_
    simpa only [pairing_def] using sub_eq_zero.1 (key m).1
  · exact pointsMulEquiv.injective (MonoidHom.ext fun m ↦ (div_eq_one.1 (key m).2).symm)

end DiagonalizableGroup

namespace SplitTorus

variable {k : Type u} [CommRing k] {σ : Type v}

section Points

variable (R : Type w) [CommRing R] [Algebra k R]

/-- The coordinates of the loop $`t^{\psi}` of a cocharacter {lean}`ψ` of the split torus are the
powers $`t^{\psi}_i` of $`t`, for the coordinates {forward_lean}`ψᵢ = cocharEquiv ψ i` of {lean}`ψ`.
-/
@[simp]
theorem pointsMulEquiv_loopPoint (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (i : σ) :
    pointsMulEquiv (loopPoint R ((BialgHom.id k _).cocharacter ψ)) i =
      LaurentSeries.unitX ^ cocharEquiv ψ i := by
  rw [pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_loopPoint, DiagonalizableGroup.pairing_def,
    cocharEquiv_apply]

end Points

end SplitTorus

end TauCeti
