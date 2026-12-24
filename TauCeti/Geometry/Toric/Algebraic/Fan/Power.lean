/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Toric power morphisms

For a natural number $`q`, multiplication by $`q` on the lattice $`N` carries every cone of a fan
into itself, so it is an endomorphism of the fan. On the dual side it multiplies every character by
$`q`, so on the affine chart of a cone it pulls the monomial $`\chi^m` back to
$`\chi^{q \cdot m} = (\chi^m)^q` and fixes the coefficients. The induced endomorphism $`\varphi_q`
of the toric scheme is therefore the toric power morphism: it raises every character to its $`q`-th
power. For $`q = 1` it is the identity (by {forward}`TauCeti.Toric.Fan.nsmulHom_one` and
{name}`TauCeti.Toric.FanHom.algebraicMap_id`), and
$`\varphi_q \circ \varphi_r = \varphi_{q \cdot r}`.

The power morphism is a morphism over $`\operatorname{Spec} \mathbb{C}` by
{name}`TauCeti.Toric.FanHom.isOver_algebraicMap`, so it fixes the coefficients. It intertwines the
torus actions with the $`q`-th power of the dense torus by
{name (scope := "TauCeti.Geometry.Toric.Algebraic.Fan.TorusAction.Naturality")}`TauCeti.Toric.FanHom.algebraicActionMap_comp_algebraicRealizationAction`.

On a chart $`R[P_{\sigma}]` with coefficients in an arbitrary commutative ring $`R`, the same
operation is {name}`AddMonoidAlgebra.mapDomainRingHom` along $`\operatorname{nsmulAddMonoidHom}(q)`.
For $`q \ne 0` it restricts on the closed subscheme of every face of $`P_{\sigma}` to the power map
of that face
({name (scope := "TauCeti.Algebra.MonoidAlgebra.Face")}`AddSubmonoid.faceRestriction_mapDomainRingHom_nsmul`),
and the preimage of its underlying closed set is that set
({name (scope := "TauCeti.Algebra.MonoidAlgebra.Face")}`AddSubmonoid.preimage_comap_mapDomainRingHom_nsmul_zeroLocus_faceIdeal`),
so the toric strata are preserved. In characteristic $`p` and for $`q = p`, it is the relative
Frobenius: composed with the Frobenius of the coefficients it gives the absolute Frobenius
$`x \mapsto x^p`, by
{forward}`AddMonoidAlgebra.mapRingHom_frobenius_mapDomainRingHom_nsmulAddMonoidHom`.

## Main declarations

* {forward}`TauCeti.Toric.Fan.nsmulHom`: the fan endomorphism given by multiplication by $`q`.
* {forward}`TauCeti.Toric.Fan.nsmulHom_one`, {forward}`TauCeti.Toric.Fan.nsmulHom_mul`: the identity
  and composition laws of these endomorphisms.
* {forward}`TauCeti.Toric.affineCoordinateRingMap_nsmul`: on the coordinate ring of an affine chart,
  multiplication by $`q` acts by raising every monomial to its $`q`-th power.
* {forward}`TauCeti.Toric.Fan.affineToricChartι_comp_algebraicMap_nsmulHom`: the toric power
  morphism maps every affine chart to itself, by $`\operatorname{Spec}` of that ring map.

## References

* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), §8, the paragraph preceding
  Theorem 8.5.
* W. Fulton, _Introduction to Toric Varieties_, §1.4.
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative

namespace TauCeti.Toric

variable {N : Type*} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-! ### Multiplication by $`q` on cones and their affine charts -/

section Chart

variable (q : ℕ)

/-- Multiplication by {lean}`q` on the lattice is compatible with multiplication by {lean}`q` on the
ambient real vector space. -/
theorem nsmul_linearMap_id_apply_lattice (n : N) :
    (q • LinearMap.id : V →ₗ[ℝ] V) (i n) = i (nsmulAddMonoidHom q n) := by
  simp

/-- On a dual semigroup, the map induced by multiplication by {lean}`q` on the lattice is
multiplication by {lean}`q`. -/
theorem dualSemigroupMap_nsmul (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    dualSemigroupMap hi hi (nsmulAddMonoidHom q) (q • LinearMap.id)
        (nsmul_linearMap_id_apply_lattice q) (PointedCone.mapsTo_nsmul_linearMap_id q σ) =
      nsmulAddMonoidHom q := by
  ext m n
  simp

/-- On the coordinate ring of an affine chart, multiplication by {lean}`q` on the lattice acts by
raising every monomial to its {lean}`q`-th power and fixing the coefficients. -/
theorem affineCoordinateRingMap_nsmul (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    affineCoordinateRingMap hi hi (nsmulAddMonoidHom q) (q • LinearMap.id)
        (nsmul_linearMap_id_apply_lattice q) (PointedCone.mapsTo_nsmul_linearMap_id q σ) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (powMonoidHom q) := by
  refine MonoidAlgebra.algHom_ext (fun m ↦ ?_) (Subsingleton.elim _ _)
  rw [← ofAdd_toAdd m, affineCoordinateRingMap_single, dualSemigroupMap_nsmul]
  simp

/-- On the affine toric scheme of a cone, multiplication by {lean}`q` on the lattice induces
{name}`Spec` of the ring map raising every monomial to its {lean}`q`-th power. -/
theorem affineToricSchemeMap_nsmul (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    affineToricSchemeMap hi hi (nsmulAddMonoidHom q) (q • LinearMap.id)
        (nsmul_linearMap_id_apply_lattice q) (PointedCone.mapsTo_nsmul_linearMap_id q σ) =
      Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℂ (powMonoidHom q))) := by
  rw [affineToricSchemeMap_def, affineCoordinateRingMap_nsmul]
  -- `MonoidAlgebra.mapDomainAlgHom` is built with `toRingHom := MonoidAlgebra.mapDomainRingHom`.
  rfl

end Chart

/-! ### The power endomorphisms of a fan -/

namespace Fan

variable (Φ : Fan i)

/-- Multiplication by a natural number {lean}`q` on the lattice is an endomorphism of every fan,
since it carries each cone into itself. Its induced endomorphism of the toric scheme is the toric
power morphism, which raises every character to its {lean}`q`-th power. -/
def nsmulHom (q : ℕ) : FanHom Φ Φ where
  latticeMap := nsmulAddMonoidHom q
  realMap := q • LinearMap.id
  map_lattice := nsmul_linearMap_id_apply_lattice q
  map_cone σ hσ := ⟨σ, hσ, fun _ ⟨_, hx, hxy⟩ ↦
    hxy ▸ PointedCone.mapsTo_nsmul_linearMap_id q σ hx⟩

/-- The integral part of the power endomorphism is multiplication by {lean}`q`. -/
@[simp]
theorem nsmulHom_latticeMap (q : ℕ) : (Φ.nsmulHom q).latticeMap = nsmulAddMonoidHom q := (rfl)

/-- The real-linear part of the power endomorphism is multiplication by {lean}`q`. -/
@[simp]
theorem nsmulHom_realMap (q : ℕ) : (Φ.nsmulHom q).realMap = q • LinearMap.id := (rfl)

/-- Multiplication by $`1` is the identity endomorphism of a fan. -/
@[simp]
theorem nsmulHom_one : Φ.nsmulHom 1 = FanHom.id Φ :=
  FanHom.ext <| AddMonoidHom.ext fun n ↦ by simp

/-- Multiplication by $`q \cdot r` is the composite of multiplication by {lean}`r` and by {lean}`q`.
-/
theorem nsmulHom_mul (q r : ℕ) : Φ.nsmulHom (q * r) = (Φ.nsmulHom q).comp (Φ.nsmulHom r) :=
  FanHom.ext <| AddMonoidHom.ext fun n ↦ by simp [mul_nsmul']

/-! ### The toric power morphism -/

variable (q : ℕ)

/-- The toric power morphism $`\varphi_q` maps the affine chart of every cone to itself, by
{name}`Spec` of the ring map raising every monomial to its {lean}`q`-th power. -/
@[reassoc]
theorem affineToricChartι_comp_algebraicMap_nsmulHom (σ : Φ.cones) :
    Φ.affineToricChartι σ ≫ (Φ.nsmulHom q).algebraicMap =
      Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℂ (powMonoidHom q))) ≫
        Φ.affineToricChartι σ :=
  ((Φ.nsmulHom q).affineToricChartι_comp_algebraicMap_of_mapsTo σ σ
    (PointedCone.mapsTo_nsmul_linearMap_id q σ.val)).trans
    (congrArg (· ≫ Φ.affineToricChartι σ) (affineToricSchemeMap_nsmul q Φ.lattice σ.val))

/-- The toric power morphisms satisfy $`\varphi_{q \cdot r} = \varphi_q \circ \varphi_r`. -/
theorem algebraicMap_nsmulHom_mul (r : ℕ) :
    (Φ.nsmulHom (q * r)).algebraicMap =
      (Φ.nsmulHom r).algebraicMap ≫ (Φ.nsmulHom q).algebraicMap := by
  rw [nsmulHom_mul, FanHom.algebraicMap_comp]

end Fan

end TauCeti.Toric
