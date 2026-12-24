/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere.Hurewicz
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Chern
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Examples.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.Hurewicz
import scripts.DocRoles

set_option doc.verso true

/-!
# The period group of complex projective space with its Fubini–Study form

Capped Hamiltonian Floer theory on a symplectic manifold $`(M, \sigma)` takes its coefficients over
the period group $`\Gamma` = {name}`TauCeti.Floer.SphericalPeriodGroup` $`\omega` $`c` of
homomorphisms $`\omega` and $`c` on $`H_2(M; \mathbb{Z})`, the symplectic area and the first Chern
number. {module}`TauCeti.Geometry.Symplectic.Floer.Examples.ComplexProjectiveSpace.Basic` computes
$`\Gamma` for complex projective space and arbitrary homomorphisms $`\omega` and $`c`. This file
takes the actual ones on $`\mathrm{CP}^m = \mathrm{CP}^{n+1}`, $`m \ge 1`, with its Fubini–Study
form $`\omega_{\mathrm{FS}}` ({name}`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`): the area is
the integral of $`\omega_{\mathrm{FS}}` ({name}`TauCeti.homologySphereIntegralHom`), and the first
Chern number is the clutching number of the tangent bundle with an almost complex structure tamed by
$`\omega_{\mathrm{FS}}` ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.homologyFirstChernHom`).

* *The periods of a line.* On the Hurewicz class of the coordinate line
  {forward_lean}`TauCeti.ComplexProjectiveSpace.lineSquare n` of $`\mathrm{CP}^{n+1}` the area is
  $`1`
  ({forward (full := TauCeti.ComplexProjectiveSpace.homologySphereIntegralHom_fubiniStudyForm_hurewiczIntHom_lineSquare)}`ComplexProjectiveSpace.homologySphereIntegralHom_fubiniStudyForm_hurewiczIntHom_lineSquare`,
  from {name}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_lineSquare`) and the
  first Chern number is $`m + 1 = n + 2`
  ({forward}`TauCeti.ComplexProjectiveSpace.homologyFirstChernHom_fubiniStudyForm_hurewiczIntHom_lineSquare`,
  from {name}`TauCeti.ComplexProjectiveSpace.firstChernHom_fubiniStudyForm_apply_mk_lineSquare`).
* *Monotonicity.* Since the class of a line generates $`H_2(\mathrm{CP}^m; \mathbb{Z})`, the area of
  every class is its first Chern number divided by $`m + 1`
  ({forward}`TauCeti.ComplexProjectiveSpace.homologySphereIntegralHom_fubiniStudyForm_eq_inv_mul`):
  $`\mathrm{CP}^m` with $`\omega_{\mathrm{FS}}` is spherically monotone with monotonicity constant
  $`1 / (m + 1)`.
* *The period group.* The generator $`\mathcal{l}` of $`\Gamma`, the class of the generator of
  $`\pi_2(\mathrm{CP}^m)`, which is the class of the coordinate line
  ({name}`TauCeti.Floer.SphericalPeriodGroup.projectiveSpaceGenerator_eq_ofHomotopyGroup_lineSquare`),
  has area $`1` and first Chern number $`m + 1`
  ({forward}`TauCeti.Floer.SphericalPeriodGroup.area_projectiveSpaceGenerator_fubiniStudyForm`,
  {forward}`TauCeti.Floer.SphericalPeriodGroup.chern_projectiveSpaceGenerator_fubiniStudyForm`),
  hence degree $`2 (m + 1)`. Area and first Chern number are injective on $`\Gamma`
  ({forward}`TauCeti.Floer.SphericalPeriodGroup.area_injective_projectiveSpace_fubiniStudyForm`,
  {forward}`TauCeti.Floer.SphericalPeriodGroup.chern_injective_projectiveSpace_fubiniStudyForm`),
  and $`\mathcal{l}` is the positive Chern generator
  ({forward}`TauCeti.Floer.SphericalPeriodGroup.chernEquivInt_projectiveSpaceGenerator_fubiniStudyForm`):
  $`\Gamma = \mathbb{Z} \mathcal{l}` with $`c_1(\mathcal{l}) = m + 1`, the minimal Chern number of
  $`\mathrm{CP}^m`. Since both periods of $`\mathcal{l}` are nonzero, the results of
  {module}`TauCeti.Geometry.Symplectic.Floer.Examples.ComplexProjectiveSpace.Basic` for nonvanishing
  periods apply: the class map $`H_2(\mathrm{CP}^m; \mathbb{Z}) \to \Gamma` and the coefficient
  comparison are bijective, and any two cap classes of a loop differ by a unique multiple of
  $`\mathcal{l}`. The first Chern number of a class depends only on $`c`, so for every area class
  $`\omega`, when $`c` is the Fubini–Study first Chern number on Hurewicz classes, the degree is
  injective on $`\Gamma` and its values are the multiples of $`2 (m + 1)`
  ({forward}`TauCeti.Floer.SphericalPeriodGroup.degree_injective_projectiveSpace_of_firstChernHom`,
  {forward}`TauCeti.Floer.SphericalPeriodGroup.exists_degree_eq_iff_projectiveSpace_of_firstChernHom`).
* *Laurent coefficients.* The Floer Novikov ring is the ring of formal Laurent series in the
  variable $`X = e^{-\mathcal{l}}`
  ({forward (full := TauCeti.Floer.NovikovRing.toLaurentSeries_single_neg_zsmul_projectiveSpaceGenerator_fubiniStudyForm)}`NovikovRing.toLaurentSeries_single_neg_zsmul_projectiveSpaceGenerator_fubiniStudyForm`),
  of raw degree $`-2 (m + 1)` and valuation $`\omega_{\mathrm{FS}}(\mathcal{l}) = 1`.
* *The coefficient comparison $`q^A \mapsto e^{-A}`.* The comparison from the Novikov ring indexed
  by the class group $`H_2(\mathrm{CP}^m; \mathbb{Z})` of genus-zero Gromov–Witten theory to the
  Floer Novikov ring sends $`q^{k L}`, for $`L` the class of the coordinate line, to $`X^k`
  ({forward}`TauCeti.Floer.NovikovRing.toLaurentSeries_coefficientComparison_lineSquare_single`).
  For $`k = 1` this is $`q^L \mapsto X`, the coefficient of the quantum relation $`x^{m+1} = q^L` of
  $`\mathrm{CP}^m`.
* *Recapping at a line.* Recapping a cap class of a loop in $`\mathrm{CP}^m` by
  $`k \cdot \mathcal{l}` lowers its capped action for $`\omega_{\mathrm{FS}}` by exactly $`k`
  ({forward}`TauCeti.Floer.SphericalCapClass.action_zsmul_projectiveSpaceGenerator_fubiniStudyForm_vadd`);
  in particular a cap class is determined by its capped action
  ({forward}`TauCeti.Floer.SphericalCapClass.action_injective_projectiveSpace_fubiniStudyForm`).

For $`m = 1` these are the data of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Examples.RiemannSphere`, there for the Riemann
sphere {lean}`OnePoint ℂ` and its own Fubini–Study form.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.homologySphereIntegralHom_fubiniStudyForm_eq_inv_mul`: on
  $`H_2(\mathrm{CP}^{n+1}; \mathbb{Z})` the Fubini–Study area is the first Chern number divided by
  $`n + 2`.
* {forward}`TauCeti.Floer.SphericalPeriodGroup.chernEquivInt_projectiveSpaceGenerator_fubiniStudyForm`:
  the period group of $`\mathrm{CP}^{n+1}` is $`\mathbb{Z}`, generated by the class of a line, of
  Chern number $`n + 2`.
* {forward}`TauCeti.Floer.NovikovRing.toLaurentSeries_coefficientComparison_lineSquare_single`: the
  comparison $`q^A \mapsto e^{-A}` sends $`q^{k L}` to the Laurent monomial $`X^k`.
* {forward}`TauCeti.Floer.SphericalCapClass.action_zsmul_projectiveSpaceGenerator_fubiniStudyForm_vadd`:
  recapping by $`k` lines lowers the capped action by $`k`.

## References

* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Section 11.1 (the Novikov ring and the quantum cohomology of $`\mathrm{CP}^n`).
-/

public section

noncomputable section

open AlgebraicTopology HomotopyGroup Metric
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti

variable {n : ℕ}

/-- The integral of the Fubini–Study form on `H₂(CPⁿ⁺¹; ℤ)`. -/
local notation "ω_FS" =>
  homologySphereIntegralHom (ComplexProjectiveSpace.isSmoothForm_fubiniStudyForm (n + 1))
    (ComplexProjectiveSpace.mextDeriv_fubiniStudyForm (n + 1))

/-- The first Chern number of the Fubini–Study form on `H₂(CPⁿ⁺¹; ℤ)`. -/
local notation "c₁_FS" =>
  SmoothTwoForm.IsNondegenerate.homologyFirstChernHom
    (SmoothTwoForm.IsSymplectic.isNondegenerate
      (ComplexProjectiveSpace.isSymplectic_fubiniStudyForm (n := n + 1)))

/-- The Hurewicz class in `H₂(CPⁿ⁺¹; ℤ)` of the coordinate line. -/
local notation "lineH₂" =>
  hurewiczIntHom (ComplexProjectiveSpace (n + 1)) (ComplexProjectiveSpace.affineParam 1 0) 1
    (Additive.ofMul (⟦ComplexProjectiveSpace.lineSquare n⟧ :
      π_ 2 (ComplexProjectiveSpace (n + 1)) (ComplexProjectiveSpace.affineParam 1 0)))

/-- The class of the generator of `π₂(CPⁿ⁺¹)` in the period group of the Fubini–Study form. -/
local notation "ℓ" =>
  Floer.SphericalPeriodGroup.projectiveSpaceGenerator ω_FS c₁_FS
    (ComplexProjectiveSpace.affineUnitVector 1 0) (Nat.add_one_ne_zero n)

namespace ComplexProjectiveSpace

/-- *A line has Fubini–Study area $`1`* on $`H_2(\mathrm{CP}^{n+1}; \mathbb{Z})`. -/
theorem homologySphereIntegralHom_fubiniStudyForm_hurewiczIntHom_lineSquare :
    ω_FS lineH₂ = 1 := by
  rw [homologySphereIntegralHom_hurewiczIntHom, sphereIntegralHom_apply]
  exact sphereIntegral_fubiniStudyForm_lineSquare

/-- *A line of $`\mathrm{CP}^{n+1}` has first Chern number $`n + 2`* on
$`H_2(\mathrm{CP}^{n+1}; \mathbb{Z})`. -/
theorem homologyFirstChernHom_fubiniStudyForm_hurewiczIntHom_lineSquare :
    c₁_FS lineH₂ = n + 2 := by
  rw [SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom,
    firstChernHom_fubiniStudyForm_apply_mk_lineSquare]

end ComplexProjectiveSpace

namespace Floer

open NovikovSeries PeriodGroup ComplexProjectiveSpace

namespace SphericalPeriodGroup

section FirstChernHom

/-! ### Any area class, with the Fubini–Study first Chern number

The first Chern number of a class of the period group depends only on $`c`. So the statements below
hold for every $`\omega` on $`H_2(\mathrm{CP}^{n+1}; \mathbb{Z})`, provided $`c` is the first Chern
number of the Fubini–Study form on Hurewicz classes. -/

variable {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (ComplexProjectiveSpace (n + 1))) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (ComplexProjectiveSpace (n + 1))) →+ ℤ}
  (hc : ∀ y a, c (hurewiczIntHom (ComplexProjectiveSpace (n + 1)) y 1 a) =
    isSymplectic_fubiniStudyForm.isNondegenerate.firstChernHom y a)

include hc

/-- When {lean}`c` is the first Chern number of the Fubini–Study form on Hurewicz classes, the
generator of the period group of $`\mathrm{CP}^{n+1}` has first Chern number $`n + 2`, for every
area class {lean}`ω`. -/
theorem chern_projectiveSpaceGenerator_of_firstChernHom :
    PeriodGroup.chern _ _
      (projectiveSpaceGenerator ω c (affineUnitVector 1 0) n.add_one_ne_zero) = n + 2 := by
  rw [chern_projectiveSpaceGenerator, hc,
    firstChernHom_fubiniStudyForm_apply_pi2MulEquivInt_symm_ofAdd_one]

/-- When {lean}`c` is the first Chern number of the Fubini–Study form on Hurewicz classes, the
generator of the period group of $`\mathrm{CP}^{n+1}` has degree $`2 (n + 2)`, for every area class
{lean}`ω`. -/
theorem degree_projectiveSpaceGenerator_of_firstChernHom :
    PeriodGroup.degree _ _
      (projectiveSpaceGenerator ω c (affineUnitVector 1 0) n.add_one_ne_zero) = 2 * (n + 2) := by
  rw [degree_apply, chern_projectiveSpaceGenerator_of_firstChernHom hc]

/-- *The degree is injective on the period group of $`\mathrm{CP}^{n+1}`* when {lean}`c` is the
first Chern number of the Fubini–Study form on Hurewicz classes, for every area class {lean}`ω`: the
generator has first Chern number $`n + 2 \ne 0`. -/
theorem degree_injective_projectiveSpace_of_firstChernHom :
    Function.Injective (PeriodGroup.degree _ _ : SphericalPeriodGroup ω c → ℤ) :=
  PeriodGroup.degree_injective_iff.2 <| chern_injective_of_zmultiples_eq_top
    (zmultiples_hurewiczIntHom_pi2MulEquivInt_symm (affineUnitVector 1 0) n.add_one_ne_zero) <| by
      rw [← projectiveSpaceGenerator_def, chern_projectiveSpaceGenerator_of_firstChernHom hc]
      positivity

/-- *The degrees of the period group of $`\mathrm{CP}^{n+1}` are the multiples of $`2 (n + 2)`* when
{lean}`c` is the first Chern number of the Fubini–Study form on Hurewicz classes, for every area
class {lean}`ω`.
-/
theorem exists_degree_eq_iff_projectiveSpace_of_firstChernHom (m : ℤ) :
    (∃ B : SphericalPeriodGroup ω c, PeriodGroup.degree _ _ B = m) ↔ 2 * ((n : ℤ) + 2) ∣ m := by
  have hℓ := degree_projectiveSpaceGenerator_of_firstChernHom (ω := ω) hc
  constructor
  · rintro ⟨B, rfl⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((zmultiples_projectiveSpaceGenerator (affineUnitVector 1 0) n.add_one_ne_zero).ge
        (AddSubgroup.mem_top B))
    rw [map_zsmul, hℓ, smul_eq_mul]
    exact Dvd.intro_left k rfl
  · rintro ⟨k, rfl⟩
    exact ⟨k • projectiveSpaceGenerator ω c (affineUnitVector 1 0) n.add_one_ne_zero, by
      rw [map_zsmul, hℓ, smul_eq_mul, mul_comm]⟩

/-- *Twice the first Chern number of a line divides every degree of the period group of
$`\mathrm{CP}^{n+1}`* when {lean}`c` is the first Chern number of the Fubini–Study form on Hurewicz
classes, for every area class {lean}`ω`: recapping preserves gradings modulo $`2 (n + 2)`. -/
theorem dvd_degree_projectiveSpace_of_firstChernHom (B : SphericalPeriodGroup ω c) :
    ((2 * (n + 2) : ℕ) : ℤ) ∣ PeriodGroup.degree _ _ B := by
  push_cast
  exact (exists_degree_eq_iff_projectiveSpace_of_firstChernHom hc _).1 ⟨B, rfl⟩

/-- *Every spherical class of $`\mathrm{CP}^{n+1}` with vanishing first Chern number has vanishing
area* when {lean}`c` is the first Chern number of the Fubini–Study form on Hurewicz classes, for
every area class {lean}`ω`, since the first Chern number is injective on the period group. -/
theorem ker_chern_le_ker_area_projectiveSpace_of_firstChernHom :
    (c.comp (sphericalClasses (ComplexProjectiveSpace (n + 1)) 1).subtype).ker ≤
      (ω.comp (sphericalClasses (ComplexProjectiveSpace (n + 1)) 1).subtype).ker :=
  chern_injective_iff.1 <| degree_injective_iff.1 <|
    degree_injective_projectiveSpace_of_firstChernHom hc

end FirstChernHom

/-- *The generator of the period group of $`\mathrm{CP}^{n+1}` has Fubini–Study area $`1`.* Not a
simp lemma: simp already rewrites its left-hand side by
{name}`SphericalPeriodGroup.area_projectiveSpaceGenerator`, and then evaluates it by
{name}`ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_pi2MulEquivInt_symm_ofAdd_one`. -/
theorem area_projectiveSpaceGenerator_fubiniStudyForm : PeriodGroup.area _ _ ℓ = 1 := by
  rw [projectiveSpaceGenerator_eq_ofHomotopyGroup_lineSquare, area_ofHomotopyGroup]
  exact homologySphereIntegralHom_fubiniStudyForm_hurewiczIntHom_lineSquare

/-- *The generator of the period group of $`\mathrm{CP}^{n+1}` has first Chern number $`n + 2`.* Not
a simp lemma: simp already rewrites its left-hand side by
{name}`SphericalPeriodGroup.chern_projectiveSpaceGenerator`, and then evaluates it by
{name}`ComplexProjectiveSpace.firstChernHom_fubiniStudyForm_apply_pi2MulEquivInt_symm_ofAdd_one`. -/
theorem chern_projectiveSpaceGenerator_fubiniStudyForm : PeriodGroup.chern _ _ ℓ = n + 2 :=
  chern_projectiveSpaceGenerator_of_firstChernHom
    (SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom _)

/-- *The generator of the period group of $`\mathrm{CP}^{n+1}` has degree $`2 (n + 2)`*, twice its
first Chern number: the Laurent variable $`e^{-\mathcal{l}}` has raw degree $`-2 (n + 2)`. -/
theorem degree_projectiveSpaceGenerator_fubiniStudyForm :
    PeriodGroup.degree _ _ ℓ = 2 * (n + 2) :=
  degree_projectiveSpaceGenerator_of_firstChernHom
    (SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom _)

/-- The generator of the period group of $`\mathrm{CP}^{n+1}` has positive first Chern number. -/
theorem chern_projectiveSpaceGenerator_fubiniStudyForm_pos : 0 < PeriodGroup.chern _ _ ℓ := by
  rw [chern_projectiveSpaceGenerator_fubiniStudyForm]
  positivity

end SphericalPeriodGroup

end Floer

namespace ComplexProjectiveSpace

open Floer Floer.SphericalPeriodGroup

/-- *$`\mathrm{CP}^{n+1}` is spherically monotone with constant $`1 / (n + 2)`.* For the
Fubini–Study form, the symplectic area of every class of $`H_2(\mathrm{CP}^{n+1}; \mathbb{Z})` is
its first Chern number divided by $`n + 2`. -/
theorem homologySphereIntegralHom_fubiniStudyForm_eq_inv_mul
    (A : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (ComplexProjectiveSpace (n + 1)))) :
    ω_FS A = (n + 2 : ℝ)⁻¹ * c₁_FS A := by
  have h := area_eq_mul_chern_projectiveSpace (affineUnitVector 1 0) (Nat.add_one_ne_zero n)
    chern_projectiveSpaceGenerator_fubiniStudyForm_pos.ne' ⟨A, by simp⟩
  rw [area_projectiveSpaceGenerator_fubiniStudyForm, chern_projectiveSpaceGenerator_fubiniStudyForm]
    at h
  simpa using h

end ComplexProjectiveSpace

namespace Floer

open NovikovSeries PeriodGroup ComplexProjectiveSpace

namespace SphericalPeriodGroup

/-- *On the period group of $`\mathrm{CP}^{n+1}`, area is the first Chern number divided by
$`n + 2`*, for the Fubini–Study form and its first Chern number. -/
theorem area_eq_inv_mul_chern_projectiveSpace_fubiniStudyForm
    (γ : SphericalPeriodGroup ω_FS c₁_FS) :
    PeriodGroup.area _ _ γ = (n + 2 : ℝ)⁻¹ * PeriodGroup.chern _ _ γ :=
  PeriodGroup.area_eq_mul_chern (ω := AddMonoidHom.comp ω_FS (sphericalClasses _ 1).subtype)
    (c := AddMonoidHom.comp c₁_FS (sphericalClasses _ 1).subtype)
    (fun s ↦ homologySphereIntegralHom_fubiniStudyForm_eq_inv_mul (n := n) s) γ

/-- *On the period group of $`\mathrm{CP}^{n+1}`, the first Chern number is injective*, for the
Fubini–Study form: a class of the period group is determined by its first Chern number. -/
theorem chern_injective_projectiveSpace_fubiniStudyForm :
    Function.Injective (PeriodGroup.chern _ _ : SphericalPeriodGroup ω_FS c₁_FS →+ ℤ) :=
  PeriodGroup.degree_injective_iff.1 <| degree_injective_projectiveSpace_of_firstChernHom
    (SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom _)

/-- *On the period group of $`\mathrm{CP}^{n+1}`, area is injective*, for the Fubini–Study form: a
class of the period group is determined by its area. -/
theorem area_injective_projectiveSpace_fubiniStudyForm :
    Function.Injective (PeriodGroup.area _ _ : SphericalPeriodGroup ω_FS c₁_FS →+ ℝ) :=
  PeriodGroup.area_injective_of_area_eq_mul_chern
    (fun s ↦ homologySphereIntegralHom_fubiniStudyForm_eq_inv_mul (n := n) s) (by positivity)

/-- *The class of a line in the period group.* The Hurewicz class of the coordinate line of
$`\mathrm{CP}^{n+1}` is sent to the generator $`\mathcal{l}`. Not a simp lemma: simp already
rewrites its left-hand side by {name}`SphericalPeriodGroup.ofSingularHomology_hurewiczIntHom`. -/
theorem ofSingularHomology_hurewiczIntHom_lineSquare :
    ofSingularHomology ω_FS c₁_FS (sphericalClasses_eq_top_of_simplyConnectedSpace _) lineH₂ =
      ℓ := by
  rw [ofSingularHomology_hurewiczIntHom, projectiveSpaceGenerator_eq_ofHomotopyGroup_lineSquare]

/-- On $`\mathrm{CP}^{n+1}`, every spherical class of vanishing first Chern number has vanishing
Fubini–Study area, the hypothesis of the integer coordinates
{name}`TauCeti.Floer.PeriodGroup.chernEquivInt`. -/
theorem ker_chern_le_ker_area_projectiveSpace_fubiniStudyForm :
    (AddMonoidHom.comp c₁_FS (sphericalClasses (ComplexProjectiveSpace (n + 1)) 1).subtype).ker ≤
      (AddMonoidHom.comp ω_FS (sphericalClasses (ComplexProjectiveSpace (n + 1)) 1).subtype).ker :=
  ker_chern_le_ker_area_projectiveSpace_of_firstChernHom
    (SmoothTwoForm.IsNondegenerate.homologyFirstChernHom_hurewiczIntHom _)

/-- On $`\mathrm{CP}^{n+1}` the first Chern number does not vanish on spherical classes. -/
theorem chern_ne_zero_projectiveSpace_fubiniStudyForm :
    AddMonoidHom.comp c₁_FS (sphericalClasses (ComplexProjectiveSpace (n + 1)) 1).subtype ≠ 0 :=
  fun h ↦ chern_projectiveSpaceGenerator_fubiniStudyForm_pos.ne' <| by
    rw [projectiveSpaceGenerator_eq_ofHomotopyGroup_lineSquare, chern_ofHomotopyGroup]
    exact DFunLike.congr_fun h ⟨_, hurewiczIntHom_mem_sphericalClasses _ _⟩

/-- *The class of a line is the positive Chern generator* of the period group of
$`\mathrm{CP}^{n+1}`: its integer coordinate is $`1`, so $`\Gamma = \mathbb{Z} \mathcal{l}` and the
minimal Chern number is $`n + 2`. -/
theorem chernEquivInt_projectiveSpaceGenerator_fubiniStudyForm :
    chernEquivInt ker_chern_le_ker_area_projectiveSpace_fubiniStudyForm
      chern_ne_zero_projectiveSpace_fubiniStudyForm ℓ = 1 :=
  chernEquivInt_projectiveSpaceGenerator _ _ _ _
    chern_projectiveSpaceGenerator_fubiniStudyForm_pos

end SphericalPeriodGroup

open SphericalPeriodGroup

namespace NovikovRing

/-- *Laurent coefficients of $`\mathrm{CP}^{n+1}`.* The Laurent coordinates of the Floer Novikov
ring of $`\mathrm{CP}^{n+1}` with its Fubini–Study form, for the monotonicity constant
$`1 / (n + 2)`, send the monomial $`e^{-k \mathcal{l}}` to $`X^k`: the Laurent variable $`X` is
$`e^{-\mathcal{l}}`, of raw degree $`-2 (n + 2)` and valuation $`1`. -/
theorem toLaurentSeries_single_neg_zsmul_projectiveSpaceGenerator_fubiniStudyForm {R : Type*}
    [Semiring R] (k : ℤ) (r : R) :
    NovikovRing.toLaurentSeries (ω := AddMonoidHom.comp ω_FS (sphericalClasses _ 1).subtype)
        (c := AddMonoidHom.comp c₁_FS (sphericalClasses _ 1).subtype)
        (fun s ↦ homologySphereIntegralHom_fubiniStudyForm_eq_inv_mul (n := n) s)
        chern_ne_zero_projectiveSpace_fubiniStudyForm (by positivity) (single (-(k • ℓ)) r) =
      HahnSeries.single k r :=
  NovikovRing.toLaurentSeries_single_neg_zsmul_projectiveSpaceGenerator _ _ _ _ _
    chern_projectiveSpaceGenerator_fubiniStudyForm_pos k r

/-- *The comparison $`q^A \mapsto e^{-A}` in Laurent coordinates on $`\mathrm{CP}^{n+1}`.* The
comparison out of the Novikov ring indexed by $`H_2(\mathrm{CP}^{n+1}; \mathbb{Z})` sends the
monomial $`q^{k L}` of the class $`L` of the coordinate line to the Laurent monomial $`X^k`. For
$`k = 1` this is $`q^L \mapsto X`, the coefficient of the quantum relation $`x^{n+2} = q^L` of
$`\mathrm{CP}^{n+1}`. -/
theorem toLaurentSeries_coefficientComparison_lineSquare_single {R : Type*}
    [Semiring R] (k : ℤ) (r : R) :
    NovikovRing.toLaurentSeries (ω := AddMonoidHom.comp ω_FS (sphericalClasses _ 1).subtype)
        (c := AddMonoidHom.comp c₁_FS (sphericalClasses _ 1).subtype)
        (fun s ↦ homologySphereIntegralHom_fubiniStudyForm_eq_inv_mul (n := n) s)
        chern_ne_zero_projectiveSpace_fubiniStudyForm (by positivity)
        (coefficientComparison
          (ofSingularHomology ω_FS c₁_FS (sphericalClasses_eq_top_of_simplyConnectedSpace _))
          (area_ofSingularHomology (sphericalClasses_eq_top_of_simplyConnectedSpace _))
          (single (k • lineH₂) r)) =
      HahnSeries.single k r := by
  rw [coefficientComparison_single, map_zsmul, ofSingularHomology_hurewiczIntHom_lineSquare]
  exact toLaurentSeries_single_neg_zsmul_projectiveSpaceGenerator_fubiniStudyForm k r

end NovikovRing

namespace SphericalCapClass

variable {x : ComplexProjectiveSpace (n + 1)} {γ : Ω (ComplexProjectiveSpace (n + 1)) x}

/-- *On $`\mathrm{CP}^{n+1}` a cap class is determined by its action.* For the Fubini–Study form,
its first Chern number and any time-dependent Hamiltonian, the capped action is injective on the cap
classes of a loop with a smooth based cap. -/
theorem action_injective_projectiveSpace_fubiniStudyForm
    (Ham : ℝ → ComplexProjectiveSpace (n + 1) → ℝ)
    (h : ∃ u, IsSmoothBasedCap 𝓘(ℝ, Fin (n + 1) → ℂ) γ u) :
    Function.Injective (action (c := c₁_FS) (isSmoothForm_fubiniStudyForm (n + 1))
      (mextDeriv_fubiniStudyForm (n + 1)) (homologySphereIntegralHom_hurewiczIntHom _ _ x) Ham
      h) :=
  action_injective _ Ham h area_injective_projectiveSpace_fubiniStudyForm

/-- *The action of recapping at a line.* For every time-dependent Hamiltonian, recapping a cap class
of a loop in $`\mathrm{CP}^{n+1}` by {lean}`k` lines lowers its capped action for the Fubini–Study
form by exactly {lean}`k`. -/
theorem action_zsmul_projectiveSpaceGenerator_fubiniStudyForm_vadd
    (Ham : ℝ → ComplexProjectiveSpace (n + 1) → ℝ)
    (h : ∃ u, IsSmoothBasedCap 𝓘(ℝ, Fin (n + 1) → ℂ) γ u) (k : ℤ)
    (q : SphericalCapClass ω_FS c₁_FS γ) :
    action _ _ (homologySphereIntegralHom_hurewiczIntHom _ _ x) Ham h (k • ℓ +ᵥ q) =
      -k + action _ _ (homologySphereIntegralHom_hurewiczIntHom _ _ x) Ham h q := by
  rw [action_vadd, map_zsmul, area_projectiveSpaceGenerator_fubiniStudyForm, zsmul_eq_mul,
    mul_one]

end SphericalCapClass

end Floer

end TauCeti
