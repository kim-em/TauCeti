/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary
public import TauCeti.Geometry.Manifold.Projectivization.HolomorphicSphere
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic spheres in complex projective space and the line class

The Fubini–Study form $`\omega_{FS}` of $`\mathrm{CP}^{n+1}`
({name}`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`) has area $`1` on the class of a line
({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_lineClass`), and the line
class generates $`\pi_2(\mathrm{CP}^{n+1}) \cong \mathbb{Z}`. This file draws the consequences for
the areas of sphere classes and of holomorphic spheres.

* *Areas of sphere classes.* At every base point $`[v]`, the area of a class is its image under the
  isomorphism $`\pi_2(\mathrm{CP}^{n+1}, [v]) \simeq \mathbb{Z}` of the Hopf fibration
  ({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt`).
  At $`[e_1]` this holds because every class is a power of the line class; a unitary matrix carrying
  $`[e_1]` to $`[v]` preserves both the area
  ({name}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_homotopyGroupMap_smul`) and
  the isomorphism with $`\mathbb{Z}`
  ({name}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt_homotopyGroupMap_smul`). So at every base
  point the area of a sphere class is an integer
  ({forward}`TauCeti.ComplexProjectiveSpace.exists_sphereIntegral_fubiniStudyForm_eq_intCast`) and a
  sphere class is determined by its area
  ({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_injective`). In
  particular a class is carried to the line class along a path exactly when its area is $`1`
  ({forward}`TauCeti.ComplexProjectiveSpace.homotopyGroupTransport_eq_lineClass_iff`).
* *Holomorphic spheres.* The form $`\omega_{FS}` is compatible with the standard complex structure
  of $`\mathrm{CP}^{n+1}`, so the class of a holomorphic sphere
  $`u : \operatorname{OnePoint}(\mathbb{C}) \to \mathrm{CP}^{n+1}` has area its energy, which is
  nonnegative and vanishes only for constant $`u`
  ({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_zero_iff`). Hence the
  area of a holomorphic sphere is a natural number
  ({forward}`TauCeti.ComplexProjectiveSpace.exists_sphereIntegral_fubiniStudyForm_eq_natCast`), at
  least $`1` when the sphere is not constant
  ({forward}`TauCeti.ComplexProjectiveSpace.one_le_sphereIntegral_fubiniStudyForm`).
* *The line class is indecomposable.* Since every nonconstant holomorphic sphere has area at least
  $`1`, the results on families of spheres of total area less than twice a minimal area
  ({name}`TauCeti.existsUnique_not_forall_eq_of_sum_sphereIntegral_lt`) apply with minimal area
  $`1`: if the areas of finitely many holomorphic spheres add up to $`1`, exactly one of them is not
  constant
  ({forward}`TauCeti.ComplexProjectiveSpace.existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one`),
  and it has area $`1`
  ({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_of_sum_eq_one`),
  so it represents the line class. Since a class is determined by its area, this applies to the
  components of a genus-zero stable map in the line class of $`\mathrm{CP}^{n+1}`: the classes of
  its components add up to the line class, so exactly one component is not constant, and that
  component represents the line class itself.
* *Spheres of area one are lines.* A continuous map $`u` of the Riemann sphere to
  $`\mathrm{CP}^{n+1}` given, through
  {name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, by polynomials of degree at
  most $`d` without common zero and with nonzero coefficient vector of $`X^d` has area $`d`
  ({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_of_polynomial`, stated
  for {name}`TauCeti.RiemannSurface.polynomialSphere` as
  {forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_of_eq_polynomialSphere`):
  the class of a polynomial sphere is $`d` times the generator, and the area of a class is its
  degree. Every holomorphic sphere is polynomial
  ({name}`TauCeti.RiemannSurface.exists_polynomial_eq_mk`, applied through the biholomorphism
  {name}`TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization` of the two models of projective
  space), so a holomorphic sphere has area $`1` exactly when it is a line $`[x] \mapsto [A x]` of an
  injective linear map $`A : \mathbb{C}^2 \to \mathbb{C}^{n+2}`, read through the identification
  {name}`OnePoint.equivProjectivization` of the Riemann sphere with
  $`\mathbb{P}(\operatorname{Fin}(2) \to \mathbb{C})`
  ({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`). A line has
  area $`1` whether or not it is given as a holomorphic map
  ({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_of_eq_map`).

Together, the last two items say that the one nonconstant component of a genus-zero stable map in
the line class of $`\mathrm{CP}^{n+1}` is a line, the other components being constant. This is the
description of these stable maps on which the regularity of the moduli space of lines and the count
of lines through two points rest; stable maps themselves are not formalized here.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (Lemma 2.2.1: the energy of a holomorphic sphere
  is the symplectic area of its class).
* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Section 10
  (stable maps of degree one to projective space and the quantum cohomology of $`\mathbb{P}^r`).
-/

public section

open scoped Manifold ContDiff Topology Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### Areas of sphere classes -/

/-- *The line class has Fubini–Study area $`1`.* It is the class of
{lean}`TauCeti.ComplexProjectiveSpace.lineSquare n`, of area $`1`, carried to $`[e_1]` by the
identity. -/
theorem sphereIntegral_fubiniStudyForm_lineClass :
    sphereIntegral (fubiniStudyForm (n + 1)).val (mk (n + 1) (affineUnitVector 1 0))
      (lineClass n) = 1 := by
  rw [← pi2MulEquivInt_symm_ofAdd_one]
  exact sphereIntegral_fubiniStudyForm_pi2MulEquivInt_symm_ofAdd_one

/-- At the base point $`[e_1] = mk(n + 1, \operatorname{affineUnitVector}(1, 0))` the area of a
class is its degree: every class is a power of the line class, of area $`1`, and the area is
additive. -/
private theorem sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt_affineUnitVector
    (a : π_ 2 (ComplexProjectiveSpace (n + 1)) (mk (n + 1) (affineUnitVector 1 0))) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (mk (n + 1) (affineUnitVector 1 0)) a =
      Multiplicative.toAdd (pi2MulEquivInt (affineUnitVector 1 0) n.add_one_ne_zero a) := by
  set e := pi2MulEquivInt (affineUnitVector 1 0) n.add_one_ne_zero
  set k := Multiplicative.toAdd (e a)
  have ha : a = lineClass n ^ k := by
    simp [k, e, ← pi2MulEquivInt_symm_ofAdd_one, ← map_zpow, ← ofAdd_zsmul]
  simpa [sphereIntegralHom_apply, sphereIntegral_fubiniStudyForm_lineClass, ← ha] using
    map_zsmul (sphereIntegralHom (mk (n + 1) (affineUnitVector 1 0))
      (isSmoothForm_fubiniStudyForm (n + 1)) (mextDeriv_fubiniStudyForm (n + 1))) k
      (Additive.ofMul (lineClass n))

/-- *The area of a sphere class of $`\mathrm{CP}^{n+1}` is its degree.* At every base point $`[v]`,
for a unit vector {lean}`v` of $`\mathbb{C}^{n+2}`, the integral of the Fubini–Study form over a
class of $`\pi_2(\mathrm{CP}^{n+1}, [v])` is its image in $`\mathbb{Z}` under the isomorphism
{lean}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt v` of the Hopf fibration. -/
theorem sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)
    (a : π_ 2 (ComplexProjectiveSpace (n + 1)) (mk (n + 1) v)) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (mk (n + 1) v) a =
      Multiplicative.toAdd (pi2MulEquivInt v n.add_one_ne_zero a) := by
  -- A unitary matrix `A` carries `[e₁]` to `[v]`. It preserves both the area and the degree, so
  -- the statement at `[v]` is the statement at `[e₁]`.
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℂ (Fin (n + 2)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 2)))
    (affineUnitVector 1 0) v
  obtain ⟨A, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective g
  have hb : A⁻¹ • mk (n + 1)
      (Matrix.UnitaryGroup.toLinearIsometryEquiv A • affineUnitVector 1 0) =
        mk (n + 1) (affineUnitVector 1 0) := by
    rw [← smul_mk, inv_smul_smul]
  rw [← HomotopyGroup.map_map_of_comp_eq_id ⟨(A • ·), continuous_const_smul A⟩
      ⟨(A⁻¹ • ·), continuous_const_smul A⁻¹⟩ hb (smul_mk A _)
      (ContinuousMap.ext fun x ↦ smul_inv_smul A x) a,
    sphereIntegral_fubiniStudyForm_homotopyGroupMap_smul, pi2MulEquivInt_homotopyGroupMap_smul,
    sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt_affineUnitVector]

/-- *Sphere classes of $`\mathrm{CP}^{n+1}` have integral area.* At every base point {lean}`x`, the
integral of the Fubini–Study form over a class of $`\pi_2(\mathrm{CP}^{n+1}, x)` is an integer. -/
theorem exists_sphereIntegral_fubiniStudyForm_eq_intCast {x : ComplexProjectiveSpace (n + 1)}
    (a : π_ 2 (ComplexProjectiveSpace (n + 1)) x) :
    ∃ k : ℤ, sphereIntegral (fubiniStudyForm (n + 1)).val x a = k := by
  obtain ⟨v, rfl⟩ := mk_surjective (n + 1) x
  exact ⟨_, sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt v a⟩

/-- *A sphere class of $`\mathrm{CP}^{n+1}` is determined by its area.* At every base point
{lean}`x`, the integral of the Fubini–Study form is injective on $`\pi_2(\mathrm{CP}^{n+1}, x)`. -/
theorem sphereIntegral_fubiniStudyForm_injective (x : ComplexProjectiveSpace (n + 1)) :
    Function.Injective (sphereIntegral (fubiniStudyForm (n + 1)).val x) := by
  obtain ⟨v, rfl⟩ := mk_surjective (n + 1) x
  intro a b hab
  rw [sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt,
    sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt, Int.cast_inj] at hab
  exact (pi2MulEquivInt _ _).injective (Multiplicative.toAdd.injective hab)

/-- *The classes of area one are the line class.* A class of $`\pi_2(\mathrm{CP}^{n+1}, x)` is
carried to the line class {lean}`TauCeti.ComplexProjectiveSpace.lineClass n` along a path from
{lean}`x` to its base point exactly when its Fubini–Study area is $`1`. -/
theorem homotopyGroupTransport_eq_lineClass_iff {x : ComplexProjectiveSpace (n + 1)}
    (γ : Path x (mk (n + 1) (affineUnitVector 1 0))) (a : π_ 2 (ComplexProjectiveSpace (n + 1)) x) :
    homotopyGroupTransport γ a = lineClass n ↔
      sphereIntegral (fubiniStudyForm (n + 1)).val x a = 1 := by
  rw [← sphereIntegral_homotopyGroupTransport (isSmoothForm_fubiniStudyForm (n + 1))
    (mextDeriv_fubiniStudyForm (n + 1)) γ a]
  refine ⟨fun h ↦ h ▸ sphereIntegral_fubiniStudyForm_lineClass, fun h ↦ ?_⟩
  exact sphereIntegral_fubiniStudyForm_injective _
    (h.trans sphereIntegral_fubiniStudyForm_lineClass.symm)

/-! ### Holomorphic spheres -/

section Holomorphic

attribute [local instance] Complex.finrank_real_complex_fact

variable {u : OnePoint ℂ → ComplexProjectiveSpace (n + 1)}

/-- *Holomorphic spheres in $`\mathrm{CP}^{n+1}` of area zero are constant.* The Fubini–Study area
of the class $`u_*[S^2]` of a smooth holomorphic map {lean}`u` of the Riemann sphere to
$`\mathrm{CP}^{n+1}` vanishes exactly when {lean}`u` is constant. -/
theorem sphereIntegral_fubiniStudyForm_eq_zero_iff
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) = 0 ↔
      ∀ z z', u z = u z' :=
  compatible_fubiniStudyForm.tames.sphereIntegral_eq_zero_iff
    isSymplectic_fubiniStudyForm.isClosed hu hhol

/-- *Holomorphic spheres in $`\mathrm{CP}^{n+1}` have area a natural number.* The Fubini–Study area
of the class $`u_*[S^2]` of a smooth holomorphic map {lean}`u` of the Riemann sphere to
$`\mathrm{CP}^{n+1}` is a natural number. -/
theorem exists_sphereIntegral_fubiniStudyForm_eq_natCast
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u) :
    ∃ k : ℕ, sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) = k := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) = k :=
    exists_sphereIntegral_fubiniStudyForm_eq_intCast _
  have h0 := compatible_fubiniStudyForm.tames.sphereIntegral_nonneg
    (isSymplectic_fubiniStudyForm (n := n + 1)).isClosed hu hhol
  rw [hk, Int.cast_nonneg_iff] at h0
  exact ⟨k.toNat, by rw [hk, ← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩

/-- *Nonconstant holomorphic spheres in $`\mathrm{CP}^{n+1}` have area at least one.* The
Fubini–Study area of the class $`u_*[S^2]` of a smooth holomorphic map {lean}`u` of the Riemann
sphere to $`\mathrm{CP}^{n+1}` is at least $`1` unless {lean}`u` is constant. -/
theorem one_le_sphereIntegral_fubiniStudyForm
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u)
    (hnc : ¬ ∀ z z', u z = u z') :
    1 ≤ sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map ⟨u, hu.continuous⟩ rfl ⟦riemannSphereSquare⟧) := by
  obtain ⟨k, hk⟩ := exists_sphereIntegral_fubiniStudyForm_eq_natCast hu hhol
  have h0 : k ≠ 0 := by
    rintro rfl
    exact hnc ((sphereIntegral_fubiniStudyForm_eq_zero_iff hu hhol).1 (by rw [hk, Nat.cast_zero]))
  rw [hk, Nat.one_le_cast]
  exact Nat.one_le_iff_ne_zero.2 h0

end Holomorphic

/-! ### Families of holomorphic spheres of total area one -/

section Family

attribute [local instance] Complex.finrank_real_complex_fact

variable {ι : Type*} [Fintype ι] {u : ι → OnePoint ℂ → ComplexProjectiveSpace (n + 1)}
  (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (u i))
  (hhol : ∀ i, IsPseudoholomorphic
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
      (ComplexProjectiveSpace (n + 1))) (u i))
include hu hhol

/-- *Exactly one sphere of a family of total area one is not constant.* If the Fubini–Study areas of
finitely many smooth holomorphic maps $`u_i` of the Riemann sphere to $`\mathrm{CP}^{n+1}` add up to
$`1`, as for the components of a genus-zero stable map in the line class, exactly one $`u_i` is not
constant. This is {name}`TauCeti.existsUnique_not_forall_eq_of_sum_sphereIntegral_lt` for the
minimal area $`1` ({name}`TauCeti.ComplexProjectiveSpace.one_le_sphereIntegral_fubiniStudyForm`). -/
theorem existsUnique_not_forall_eq_of_sum_sphereIntegral_eq_one
    (hsum : ∑ i, sphereIntegral (fubiniStudyForm (n + 1)).val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 1) :
    ∃! i, ¬ ∀ z z', u i z = u i z' :=
  existsUnique_not_forall_eq_of_sum_sphereIntegral_lt hu hhol compatible_fubiniStudyForm.tames
    (isSymplectic_fubiniStudyForm (n := n + 1)).isClosed
    (fun _ hw hwhol hnc ↦ one_le_sphereIntegral_fubiniStudyForm hw hwhol hnc)
    (by rw [hsum]; norm_num) (by rw [hsum]; exact one_pos)

/-- *The nonconstant sphere of a family of total area one has area one.* If the Fubini–Study areas
of finitely many smooth holomorphic maps $`u_i` of the Riemann sphere to $`\mathrm{CP}^{n+1}` add up
to $`1`, a nonconstant $`u_i` has area $`1`: by
{name}`TauCeti.ComplexProjectiveSpace.homotopyGroupTransport_eq_lineClass_iff`, it represents the
line class. This is {name}`TauCeti.sphereIntegral_eq_sum_of_sum_sphereIntegral_lt` for the minimal
area $`1`. -/
theorem sphereIntegral_fubiniStudyForm_eq_one_of_sum_eq_one
    (hsum : ∑ i, sphereIntegral (fubiniStudyForm (n + 1)).val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 1)
    {i : ι} (hi : ¬ ∀ z z', u i z = u i z') :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u i OnePoint.infty)
      (HomotopyGroup.map ⟨u i, (hu i).continuous⟩ rfl ⟦riemannSphereSquare⟧) = 1 :=
  (sphereIntegral_eq_sum_of_sum_sphereIntegral_lt hu hhol compatible_fubiniStudyForm.tames
    (isSymplectic_fubiniStudyForm (n := n + 1)).isClosed
    (fun _ hw hwhol hnc ↦ one_le_sphereIntegral_fubiniStudyForm hw hwhol hnc)
    (by rw [hsum]; norm_num) hi).trans hsum

end Family

/-! ### Spheres of area one are lines -/

section Line

open Polynomial

/-- *The area of a polynomial sphere is its degree.* Let $`u : \mathbb{CP}^1 \to \mathrm{CP}^{n+1}`
be a continuous map from the Riemann sphere given by polynomials $`P_0, \ldots, P_{n+1}` of degree
at most {lean}`d` without common zero, $`u z = [P_0(z) : \cdots : P_{n+1}(z)]` at
$`z \in \mathbb{C}` and $`u \infty = [p_d]` for the nonzero vector $`p_d` of their coefficients of
$`X^d`, the points of $`\mathrm{CP}^{n+1}` read as lines through
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. Then the Fubini–Study area of the
class $`u_*[S^2]` is {lean}`d`. -/
theorem sphereIntegral_fubiniStudyForm_eq_of_polynomial {P : Fin (n + 2) → ℂ[X]} {d : ℕ}
    (hdeg : ∀ j, (P j).natDegree ≤ d) {u : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    (hinf : ∃ h : (fun j ↦ (P j).coeff d) ≠ 0,
      homeomorphProjectivization (n + 1) (u OnePoint.infty) = Projectivization.mk ℂ _ h)
    (hfin : ∀ z : ℂ, ∃ h : (fun j ↦ (P j).eval z) ≠ 0,
      homeomorphProjectivization (n + 1) (u z) = Projectivization.mk ℂ _ h) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = d := by
  -- Read the class at a base point `[v]` with `v` a unit vector, where the area is the degree of
  -- the Hopf fibration, which is `d` on a polynomial sphere.
  obtain ⟨v, hv⟩ := mk_surjective (n + 1) (u OnePoint.infty)
  have hbase : ∀ x (hx : u OnePoint.infty = x),
      sphereIntegral (fubiniStudyForm (n + 1)).val x
          (HomotopyGroup.map u hx ⟦riemannSphereSquare⟧) =
        sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
          (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) := by
    rintro x rfl
    rfl
  rw [← hbase _ hv.symm, sphereIntegral_fubiniStudyForm_eq_toAdd_pi2MulEquivInt,
    pi2MulEquivInt_map_riemannSphereSquare_of_polynomial n.add_one_ne_zero hdeg hinf hfin v
      hv.symm, toAdd_ofAdd, Int.cast_natCast]

/-- *The area of a polynomial sphere is its degree.* If a continuous map {lean}`u` of the Riemann
sphere to $`\mathrm{CP}^{n+1}` is the polynomial sphere
{lean}`TauCeti.RiemannSurface.polynomialSphere P d hc hP` of polynomials $`P_0, \ldots, P_{n+1}` of
degree at most {lean}`d`, read through
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, then the Fubini–Study area of the
class $`u_*[S^2]` is {lean}`d`. -/
theorem sphereIntegral_fubiniStudyForm_eq_of_eq_polynomialSphere {P : Fin (n + 2) → ℂ[X]}
    {d : ℕ} {hc : (fun j ↦ (P j).coeff d) ≠ 0} {hP : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0}
    (hdeg : ∀ j, (P j).natDegree ≤ d) {u : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    (hu : ∀ x, homeomorphProjectivization (n + 1) (u x) =
      RiemannSurface.polynomialSphere P d hc hP x) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = d :=
  sphereIntegral_fubiniStudyForm_eq_of_polynomial hdeg
    ⟨hc, by rw [hu, RiemannSurface.polynomialSphere_infty]⟩
    fun z ↦ ⟨hP z, by rw [hu, RiemannSurface.polynomialSphere_coe]⟩

/-- *Lines have area one.* If a continuous map {lean}`u` of the Riemann sphere to
$`\mathrm{CP}^{n+1}` is the line $`[x] \mapsto [A x]` of an injective linear map
$`A : \mathbb{C}^2 \to \mathbb{C}^{n+2}`, read through the identifications
{name}`OnePoint.equivProjectivization` of the Riemann sphere with
$`\mathbb{P}(\operatorname{Fin}(2) \to \mathbb{C})` and
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of $`\mathrm{CP}^{n+1}` with
$`\mathbb{P}(\operatorname{Fin}(n + 2) \to \mathbb{C})`, then the Fubini–Study area of the class
$`u_*[S^2]` is $`1`. -/
theorem sphereIntegral_fubiniStudyForm_eq_one_of_eq_map
    {u : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Function.Injective A)
    (hu : ∀ x, homeomorphProjectivization (n + 1) (u x) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x)) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
      (HomotopyGroup.map u rfl ⟦riemannSphereSquare⟧) = 1 := by
  -- `u` is the polynomial sphere of the linear polynomials `A e₀ X + A e₁`.
  set P : Fin (n + 2) → ℂ[X] := fun j ↦ C (A ![1, 0] j) * X + C (A ![0, 1] j) with hP
  have hne {x : Fin 2 → ℂ} (hx : x ≠ 0) : A x ≠ 0 :=
    fun h ↦ hx ((injective_iff_map_eq_zero A).1 hA x h)
  have hcoeff : (fun j ↦ (P j).coeff 1) = A ![1, 0] := by
    ext j
    simp [hP]
  have heval (z : ℂ) : (fun j ↦ (P j).eval z) = A ![z, 1] := by
    have hz : ![z, 1] = z • ![1, 0] + ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [hz, map_add, map_smul]
    ext j
    simp only [hP, eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hinf : ∃ h : (fun j ↦ (P j).coeff 1) ≠ 0,
      homeomorphProjectivization (n + 1) (u OnePoint.infty) = Projectivization.mk ℂ _ h := by
    refine ⟨by rw [hcoeff]; exact hne (by simp), ?_⟩
    rw [hu, OnePoint.equivProjectivization_apply_infinity, Projectivization.map_mk]
    exact congr(Projectivization.mk ℂ $hcoeff.symm _)
  have hfin (z : ℂ) : ∃ h : (fun j ↦ (P j).eval z) ≠ 0,
      homeomorphProjectivization (n + 1) (u z) = Projectivization.mk ℂ _ h := by
    refine ⟨by rw [heval]; exact hne (by simp), ?_⟩
    rw [hu, OnePoint.equivProjectivization_apply_coe, Projectivization.map_mk]
    exact congr(Projectivization.mk ℂ $((heval z).symm) _)
  rw [sphereIntegral_fubiniStudyForm_eq_of_polynomial (fun _ ↦ natDegree_linear_le) hinf hfin,
    Nat.cast_one]

attribute [local instance] Complex.finrank_real_complex_fact

/-- *Holomorphic spheres of area one are lines.* A holomorphic map {lean}`u` of the Riemann sphere
to $`\mathrm{CP}^{n+1}` has Fubini–Study area $`1`, that is, represents the line class, exactly when
it is a line: the map $`[x] \mapsto [A x]` of an injective linear map
$`A : \mathbb{C}^2 \to \mathbb{C}^{n+2}`, read through the identifications
{name}`OnePoint.equivProjectivization` of the Riemann sphere with
$`\mathbb{P}(\operatorname{Fin}(2) \to \mathbb{C})` and
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of $`\mathrm{CP}^{n+1}` with
$`\mathbb{P}(\operatorname{Fin}(n + 2) \to \mathbb{C})`. -/
theorem sphereIntegral_fubiniStudyForm_eq_one_iff {u : OnePoint ℂ → ComplexProjectiveSpace (n + 1)}
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (n + 1) → ℂ)
        (ComplexProjectiveSpace (n + 1))) u) :
    sphereIntegral (fubiniStudyForm (n + 1)).val (u OnePoint.infty)
        (HomotopyGroup.map ⟨u, (isPseudoholomorphic_ofComplexManifold_iff.1 hhol).continuous⟩ rfl
          ⟦riemannSphereSquare⟧) = 1 ↔
      ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Function.Injective A),
        ∀ x, homeomorphProjectivization (n + 1) (u x) =
          Projectivization.map A hA (OnePoint.equivProjectivization ℂ x) := by
  have hmd := isPseudoholomorphic_ofComplexManifold_iff.1 hhol
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hline⟩ ↦
    sphereIntegral_fubiniStudyForm_eq_one_of_eq_map (u := ⟨u, hmd.continuous⟩) hA hline⟩
  -- Read in the projectivization, `u` is holomorphic, hence given by polynomials of some degree
  -- `d`. Its area is `d`, so `d = 1`, and a polynomial sphere of degree one is a line.
  have hhol' :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (homeomorphProjectivization (n + 1) ∘ u) :=
    ((contMDiff_homeomorphProjectivization 1).mdifferentiable one_ne_zero).comp hmd
  obtain ⟨d, P, hdeg, hinf, hfin⟩ := RiemannSurface.exists_polynomial_eq_mk hhol'
  have hd : d = 1 := Nat.cast_eq_one.1 <|
    (sphereIntegral_fubiniStudyForm_eq_of_polynomial (u := ⟨u, hmd.continuous⟩) hdeg hinf
      hfin).symm.trans h
  subst hd
  obtain ⟨hc, hinf⟩ := hinf
  obtain ⟨A, hA, -, hline⟩ :=
    RiemannSurface.exists_injective_eq_map_of_natDegree_le_one hdeg hc hinf hfin
  exact ⟨A, hA, hline⟩

end Line

end TauCeti.ComplexProjectiveSpace
