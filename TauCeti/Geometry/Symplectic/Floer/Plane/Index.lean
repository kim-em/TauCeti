/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Invariance
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModelKernel
public import TauCeti.Geometry.Symplectic.Floer.Plane.Quadratic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of PSS planes with the quadratic model end

Let $`F` be a finite-dimensional complex inner product space of complex dimension $`n`, a symplectic
vector space for $`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`
({name}`TauCeti.imInnerSymplecticForm`) with the compatible complex structure $`i`, and let
$`0 < c < 2\pi`. The constant map $`0` is a finite-energy solution of the Floer equation of the
positive PSS plane for the quadratic Hamiltonian $`(c / 2) \|y\|^2`
({name}`TauCeti.Floer.PSSPlane.perturbation`), asymptotic to the constant orbit at the origin, which
is nondegenerate of Conley–Zehnder index $`-n`
({name}`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo`). This file computes the index of
the realization $`D : W^{1,2}(\mathbb{C}, F) \to L^2(\mathbb{C}, F)` of its linearized operator
({name}`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
{name}`TauCeti.Floer.PSSPlane.cylindricalWeight`), and of every operator of a PSS plane that agrees
with this model far out on the end. These are the reference values of the index of PSS planes: the
index along a plane asymptotic to another orbit differs from them by the index of a cylinder
operator glued into the end.

* *The model operator is bijective.* It is injective for $`c \ge 0`
  ({name}`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`)
  and onto for $`c < 2\pi` off $`2\pi\mathbb{Z}`
  ({name}`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`),
  so for $`0 < c < 2\pi` it is bijective
  ({forward}`TauCeti.SymplecticForm.bijective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`)
  and has index $`0`
  ({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`).
  Since the origin has Conley–Zehnder index $`-n`, this index is $`n + \operatorname{CZ}(0)`.
* *Operators with the model end.* Let $`p` be the positive or the negative PSS plane, with end sign
  $`\varepsilon = \pm1`, and let $`0 < \varepsilon c < 2\pi`. Let $`(J, K_s, K_t, u)` be data of the
  plane that agree with the model on the end $`\|w\| > r`: there $`J = i`, $`u = 0`, and
  $`(K_s, K_t)` is the perturbation of $`p` given by $`(c / 2) \|y\|^2`. If $`J` tames $`\omega`, is
  $`C^3` along $`u` and compatible with $`\omega` along $`u` over the disc $`\|w\| \le r`, $`u` is
  $`C^3` and $`(K_s, K_t)` is $`C^2` along $`u`, then the realization of the linearized operator of
  $`(J, K_s, K_t)` along $`u` is Fredholm of index $`0`
  ({forward (full := TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq)}`isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq`,
  in the namespace {name}`TauCeti.SymplecticForm`). Neither $`u` nor the structure nor the
  perturbation need solve or match anything over the disc. For the negative plane the origin has
  Conley–Zehnder index $`n`, since $`-2\pi < c < 0`, and the index $`0` is
  $`n - \operatorname{CZ}(0)`.

For the positive plane the second statement transports the first along the invariance of the index
of a PSS plane under the data over the disc, applied three times: first to the map, from $`0` to
$`u` with the standard structure
({name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pssPlane_map`), then to the
almost complex structure along $`u`, from $`i` to $`J`
({name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pssPlane_almostComplex`),
and last to the perturbation
({name (full := TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation)}`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`,
in the namespace {name}`TauCeti.SymplecticForm`). On the end every intermediate operator is that of
the model, along a map equal to $`0` near each point of the end, so it inherits the Floer equation
and the zero energy of the model there. The negative plane given by $`(c / 2) \|y\|^2` is the
positive plane given by $`(-c / 2) \|y\|^2` ({name}`TauCeti.Floer.PSSPlane.perturbation_negative`).

## Main results

* {forward}`TauCeti.SymplecticForm.bijective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`:
  for $`0 < c < 2\pi` the model operator is bijective.
* {forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`:
  for $`0 < c < 2\pi` the model operator has index $`0`.
* {forward (full := TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq)}`isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq`,
  in the namespace {name}`TauCeti.SymplecticForm`: every operator of a PSS plane whose data agree
  with the model on the end is Fredholm of index $`0`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and their Fredholm theory.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the index of $`\partial s + J \partial t + S` and its
  dependence on the asymptotic operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology ENNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The quadratic model plane is bijective.* Let {lean}`F` be a finite-dimensional complex inner
product space with the symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle` and the
complex structure $`i`, and let $`0 < c < 2\pi`. Along the constant map $`0`, the realization
$`D : W^{1,2}(\mathbb{C}, F) \to L^2(\mathbb{C}, F)` of the linearized operator of the positive PSS
plane of $`(c / 2) \|y\|^2` is bijective. -/
theorem bijective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 2 * π) :
    Bijective ((imInnerSymplecticForm F).floerConformalSobolevOperator univ
      PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) :=
  ⟨injective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc₀.le,
    surjective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc
      (ne_mul_intCast_of_mem_Ioo two_pi_pos (m := 0) ⟨by simpa using hc₀, by simpa using hc⟩)⟩

/-- *The quadratic model plane has index zero.* For $`0 < c < 2\pi`, the realization
$`D : W^{1,2}(\mathbb{C}, F) \to L^2(\mathbb{C}, F)` of the linearized operator of the positive PSS
plane of $`(c / 2) \|y\|^2` along the constant map $`0` has index $`0`. Its asymptotic orbit, the
origin, has Conley–Zehnder index $`-n`
({name}`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo`), so this is the value
$`n + \operatorname{CZ}(0)`.
-/
theorem index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 2 * π) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ
      PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index = 0 :=
  ContinuousLinearMap.index_eq_zero_of_bijective _
    (bijective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc₀ hc)

/-- A map of the plane that vanishes near a point solves there the Floer equation of the positive
PSS plane of $`(c / 2) \|y\|^2` for the standard complex structure, as the constant map $`0` does.
-/
private theorem isComplexLinearMap_perturbedFDeriv_of_eventuallyEq_zero (c : ℝ) {u : ℝ × ℝ → F}
    {z : ℝ × ℝ} (h : u =ᶠ[𝓝 z] fun _ ↦ 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
        u z : ℝ × ℝ →ₗ[ℝ] F) := by
  rw [perturbedFDeriv_congr_of_eventuallyEq _ _ _ h, perturbedFDeriv_positive_div_two_mul_norm_sq,
    ContinuousLinearMap.toLinearMap_zero]
  exact isComplexLinearMap_zero _ _

/-- A map of the plane that vanishes on the end $`\|w\| > r` has zero energy there for the positive
PSS plane of $`(c / 2) \|y\|^2`. -/
private theorem setLIntegral_floerEnergyDensity_eq_zero_of_end (c : ℝ) {u : ℝ × ℝ → F} {r : ℝ}
    (hur : ∀ z, r < ‖equivRealProdCLM.symm z‖ → u z = 0) :
    ∫⁻ z in {z | r < ‖equivRealProdCLM.symm z‖},
      ENNReal.ofReal ((imInnerSymplecticForm F).floerEnergyDensity
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
        u z) = 0 := by
  have hEo : IsOpen {z : ℝ × ℝ | r < ‖equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const (by fun_prop)
  rw [setLIntegral_congr_fun hEo.measurableSet (g := fun _ ↦ 0) fun z hz ↦ ?_, lintegral_zero]
  rw [floerEnergyDensity_congr_of_eventuallyEq _ _ _ (eventuallyEq_of_mem (hEo.mem_nhds hz) hur),
    floerEnergyDensity_def, perturbedFDeriv_positive_div_two_mul_norm_sq]
  simp

/-- The case of the positive plane of
{forward}`isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq`:
its operator is joined to the model operator by changing, over the disc, first the map, then the
almost complex structure, then the perturbation. -/
private theorem isFredholm_and_index_eq_zero_of_end_positive_div_two_mul_norm_sq
    {c : ℝ} (hc₀ : 0 < c) (hc : c < 2 * π) {J : ℝ × ℝ → F → AlmostComplexStructure F} {r : ℝ}
    {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z, ‖equivRealProdCLM.symm z‖ ≤ r → (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiff ℝ 3 u) (hur : ∀ z, r < ‖equivRealProdCLM.symm z‖ → u z = 0)
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKsr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦
        positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
    (hKtr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦
        positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index = 0 := by
  -- The data of the model: the Hamiltonian, its orbit `0` in `K = {0}`, and the standard
  -- structure, which is compatible with `ω`.
  have hH : Periodic (fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2) 1 := fun _ ↦ rfl
  have hHs : ContDiff ℝ 4 (uncurry fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2) :=
    (contDiff_div_two_mul_norm_sq ℂ c).comp contDiff_snd
  have hL := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (c / 2)
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hnd (x : ℝ → F) (_ : Periodic x 1) (_ : ∀ t, HasDerivAt x
      ((imInnerSymplecticForm F).hamiltonianVectorField (c / 2 * ‖·‖ ^ 2) (x t)) t)
      (hx : ∀ t, x t ∈ ({0} : Set F)) :
      IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow _ hL 0 1) (x 0) := by
    rw [Set.mem_singleton_iff.mp (hx 0)]
    exact isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero hL
      (ne_mul_intCast_of_mem_Ioo two_pi_pos (m := 0) ⟨by simpa using hc₀, by simpa using hc⟩)
  -- The end `‖w‖ > r` is open, so `u` vanishes near each of its points: there it solves the Floer
  -- equation and has zero, hence finite, energy, as `0` does.
  have hEo : IsOpen {z : ℝ × ℝ | r < ‖equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const (by fun_prop)
  -- The data of `u` are joined to those of the model over the disc.
  have h := isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_data _ hH hHs hL
    isCompact_singleton (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const
    (fun _ ↦ rfl) (fun _ _ _ ↦ hi) (J₀ := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (w := fun _ ↦ 0) (fun _ _ _ ↦ contDiffAt_const) hJ (fun _ _ ↦ hi.tames) hJt (fun _ _ ↦ rfl) hJr
    hu contDiff_const (fun z hz ↦ (hur z hz).symm) (fun _ _ _ _ ↦ hi) hJc
    (fun z hz ↦ Set.mem_singleton_iff.mpr (hur z hz))
    (fun z hz ↦ isComplexLinearMap_perturbedFDeriv_of_eventuallyEq_zero c
      (eventuallyEq_of_mem (hEo.mem_nhds hz) hur))
    ((setLIntegral_floerEnergyDensity_eq_zero_of_end c hur).trans_ne ENNReal.zero_ne_top) hnd
    hKs hKt hKsr hKtr
  refine ⟨h.1, h.2.trans ?_⟩
  exact index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc₀ hc

/-- *PSS planes with the quadratic model end have index zero.* Let {lean}`F` be a finite-dimensional
complex inner product space with the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`, let {lean}`p` be the positive or the
negative PSS plane, with end sign $`\varepsilon = \pm1`, and let $`0 < \varepsilon c < 2\pi`. Let
$`(J, K_s, K_t, u)` be data of the plane that agree on the end $`\|w\| > r` with the quadratic
model: there {lean}`J` is the complex structure $`i`, $`u = 0`, and $`(K_s, K_t)` is the
perturbation of the PSS plane {lean}`p` given by $`(c / 2) \|y\|^2`. Let {lean}`J` tame $`\omega`,
be $`C^3` along {lean}`u` and compatible with $`\omega` along {lean}`u` over the disc
$`\|w\| \le r`, let {lean}`u` be $`C^3` and $`(K_s, K_t)` be $`C^2` along {lean}`u`. Then the
realization $`D_u : W^{1,2}(\mathbb{C}, F) \to L^2(\mathbb{C}, F)` of the linearized Floer operator
of $`(J, K_s, K_t)` along {lean}`u` is Fredholm of index $`0`.

The negative plane given by $`(c / 2) \|y\|^2` is the positive plane given by $`(-c / 2) \|y\|^2`
({name}`TauCeti.Floer.PSSPlane.perturbation_negative`), which is why the condition is on
$`\varepsilon c`. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq
    (p : PSSPlane) {c : ℝ} (hc₀ : 0 < p.endSign * c) (hc : p.endSign * c < 2 * π)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {r : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z, ‖equivRealProdCLM.symm z‖ ≤ r → (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiff ℝ 3 u) (hur : ∀ z, r < ‖equivRealProdCLM.symm z‖ → u z = 0)
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKsr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦ p.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
    (hKtr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦ p.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index = 0 := by
  cases p with
  | positive =>
    rw [endSign_positive, one_mul] at hc₀ hc
    exact isFredholm_and_index_eq_zero_of_end_positive_div_two_mul_norm_sq hc₀ hc hJ hJt hJr hJc
      hu hur hKs hKt hKsr hKtr
  | negative =>
    rw [endSign_negative, neg_one_mul] at hc₀ hc
    have h : negative.perturbation (fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2) =
        positive.perturbation fun _ y ↦ -c / 2 * ‖y‖ ^ 2 := by
      rw [perturbation_negative]
      congr 1
      funext _ y
      ring
    rw [h] at hKsr hKtr
    exact isFredholm_and_index_eq_zero_of_end_positive_div_two_mul_norm_sq hc₀ hc hJ hJt hJr hJc
      hu hur hKs hKt hKsr hKtr

end TauCeti.SymplecticForm
