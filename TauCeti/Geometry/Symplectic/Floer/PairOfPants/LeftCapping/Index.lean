/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder.Correction
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Geometry.Symplectic.Hamiltonian.OrbitRotation
import scripts.DocRoles

set_option doc.verso true

/-!
# The index at the end member of the input-exchange family capped at $`0`

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at $`0`, $`K_c`, given by
{name}`TauCeti.Floer.cappedExchangePerturbation` applied to $`H`, $`L` and $`c` for
$`0 \le c \le 1`, on the capped surface $`\mathbb{C} \setminus \{1\}`. This file computes the index
of the linearized Floer operator at the end member $`c = 1` of the family.

The positive end chart $`\varphi'_1` of the input end at $`1` is a conformal band chart of the
capped surface ({name}`TauCeti.Floer.cappedBandChart`), and the member $`K_1` read through it is the
datum $`\operatorname{cappedCylinderComponent}(\operatorname{exchangeEndData}(H), L)` of the pair of
pants with exchanged inputs capped at $`1`
({name}`TauCeti.Floer.perturbationPullback_positiveEndChart_one_cappedExchangePerturbation_one`),
because the exchange $`w \mapsto 1 - w` carries the member $`1` to the capping family at $`1`
({name}`TauCeti.Floer.cappedCylinderComponent_exchangeEndData`). This datum is $`H_1(t) dt` near
$`+\infty` and $`H_{\infty}(t + 1/2) dt` near $`-\infty`. So along a map $`u` which solves the Floer
equation of $`K_1` on the capped surface off a compact set, whose reading $`u \circ \varphi'_1` on
the cylinder converges at $`-\infty` to a nondegenerate orbit $`x_-` of $`H_{\infty}(t + 1/2)` and
at $`+\infty` to a nondegenerate orbit $`x_+` of $`H_1`, for almost complex structures cylindrical
in the reading through $`\varphi'_1`:

* the realization
  $`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, F) \to L^2(\mathbb{C} \setminus \{1\}, F)` of the
  linearized Floer operator, for the cylindrical weight of the capped surface, is Fredholm
  ({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchange_one`);
* its index is the index along $`u \circ \varphi'_1` of the linearized operator of the continuation
  datum {name}`TauCeti.Floer.continuationHomotopy`, from $`H_{\infty}(t + 1/2)` to $`H_1`, for any
  compatible almost complex structures of that datum
  ({forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedExchange_one_eq_continuationHomotopy)}`index_floerConformalSobolevOperator_cappedExchange_one_eq_continuationHomotopy`,
  in the namespace {name}`TauCeti.SymplecticForm`);
* this index is $`\operatorname{CZ}(H_1, x_+) - \operatorname{CZ}(H_{\infty}(\cdot + 1/2), x_-)`,
  the difference of the Conley–Zehnder indices of the two orbits
  ({forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub)}`index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub`,
  in the same namespace).

Read through $`\varphi'_1`, the output end is rotated by half a period, so the orbit $`x_-` is the
rotation $`t \mapsto y(t + 1/2)` of an orbit $`y` of $`H_{\infty}` itself. Rotating the time origin
changes neither the nondegeneracy nor the Conley–Zehnder index of an orbit
({name}`TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right`,
{name}`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_add_right`), so the index is also
$`\operatorname{CZ}(H_1, x_+) - \operatorname{CZ}(H_{\infty}, y)`, in terms of the orbits of the end
Hamiltonians themselves, by
{forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub_of_rotation)}`index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub_of_rotation`
in the same namespace.

These follow by reading the operator on the cylinder through $`\varphi'_1`, which only needs the
Floer equation off a compact set
({name (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedCylindricalWeight_eq_of_isCompact)}`index_floerConformalSobolevOperator_cappedCylindricalWeight_eq_of_isCompact`,
in the namespace {name}`TauCeti.SymplecticForm`), where the index theorems of the capped cylinder
datum apply
({name (full := TauCeti.SymplecticForm.index_floerSobolevOperator_cappedCylinderComponent_eq_continuationHomotopy)}`index_floerSobolevOperator_cappedCylinderComponent_eq_continuationHomotopy`
and
{name (full := TauCeti.SymplecticForm.index_floerSobolevOperator_cappedCylinderComponent_eq_orbitConleyZehnderIndex_sub)}`index_floerSobolevOperator_cappedCylinderComponent_eq_orbitConleyZehnderIndex_sub`,
in the namespace {name}`TauCeti.SymplecticForm`). The hypotheses on the output end are stated in the
reading through $`\varphi'_1`: since
$`\varphi_1(z) = 1 + \varphi_{\infty}(z + \log 4 / 2\pi + i/2)`, near $`-\infty` this reading is the
end lift of the output end recentred at $`1`, translated by $`\log 4 / 2\pi` along the cylinder and
by half a period around it. The comparison of the index between members of the family
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Translation")}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedExchangePerturbation_eq_of_translate`,
in the same namespace) works with maps that solve the Floer equation only far out on the ends, such
as the reading of a solution of another member through a cut-off translation, which the index at
$`c = 1` computed here allows. That comparison states its output end hypotheses through the
recentred chart $`1 + \varphi'_{\infty}`; once those are translated into the reading through
$`\varphi'_1`, the value at $`c = 1` combined with that comparison gives the index at every member
of the family.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the index of the linearized operator and on
  continuation maps.
-/

public section

open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Manifold
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti

namespace SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
  (hHinf : ContDiff ℝ 3 (uncurry fun t ↦ H inf (t + 1 / 2)))
  (hHone : ContDiff ℝ 3 (uncurry (H one))) {L : ℝ} (hL : 4 < L) {Km Kp : ℝ≥0}
  (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension fun t ↦ H inf (t + 1 / 2)))
  (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension (H one))) {xm xp : ℝ → F}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H inf (t + 1 / 2)) (xm t)) t)
  (hxmper : Periodic xm 1)
  (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F)
    (ω.timeDependentHamiltonianFlow (fun t ↦ H inf (t + 1 / 2)) hXm 0 1) (xm 0))
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H one t) (xp t)) t)
  (hxpper : Periodic xp 1)
  (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H one) hXp 0 1) (xp 0))
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {J : ℝ × ℝ → F → AlmostComplexStructure F}
  (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦
    (J (positiveEndChart one p.1) p.2).toLinearMap.toContinuousLinearMap)
  (hJc : ∀ ζ y, ω.Compatible (J (positiveEndChart one ζ) y)) {R : ℝ}
  (hJRp : ∀ s t, R ≤ s → J (positiveEndChart one (s, t)) = Jp t)
  (hJRm : ∀ s t, s ≤ -R → J (positiveEndChart one (s, t)) = Jm t)
  {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 (u ∘ positiveEndChart one))
  (huxm : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) xm atBot (Icc 0 1))
  (hδm : TendstoUniformlyOn (fun s t ↦ sliceDefect
    (fun t ↦ ω.hamiltonianVectorField (H inf (t + 1 / 2))) (u ∘ positiveEndChart one) (s, t)) 0
      atBot (Icc 0 1))
  (huxp : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) xp atTop (Icc 0 1))
  (hδp : TendstoUniformlyOn (fun s t ↦ sliceDefect
    (fun t ↦ ω.hamiltonianVectorField (H one t)) (u ∘ positiveEndChart one) (s, t)) 0 atTop
      (Icc 0 1))
  (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I) u)
    ∞ (volume.restrict cappedDomain))
  (hJu : ContinuousOn (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) cappedDomain)
  {B : ℝ} (hJB : ∀ z ∈ cappedDomain, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
  (hud : ∀ z ∈ cappedDomain, DifferentiableAt ℝ u z)
  {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ cappedDomain)
  (hF : ∀ z ∈ cappedDomain \ K,
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I) u
      z = 0)
  (hFK : ContinuousOn (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I) u) K)
  (hJK : ContinuousOn
    (fun z ↦ fderiv ℝ (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (u z)) K)

include hHinf hHone hXm hXp hxm hndm hxp hndp hδm hδp in
/-- The hypotheses on the two ends, restated for the end data {lean}`exchangeEndData H` of the pair
of pants with exchanged inputs, whose datum at $`\infty` is $`H_{\infty}(t + 1/2)` and whose datum
at $`0` is $`H_1`. -/
private theorem exchangeEndData_end_hypotheses :
    ContDiff ℝ 3 (uncurry (exchangeEndData H inf)) ∧
      ContDiff ℝ 3 (uncurry (exchangeEndData H zero)) ∧
      ∃ (hXm' : LipschitzWith Km (ω.timeDependentHamiltonianSuspension (exchangeEndData H inf)))
        (hXp' : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension (exchangeEndData H zero))),
        (∀ t, HasDerivAt xm (ω.hamiltonianVectorField (exchangeEndData H inf t) (xm t)) t) ∧
        IsNondegenerateFixedPt 𝓘(ℝ, F)
          (ω.timeDependentHamiltonianFlow (exchangeEndData H inf) hXm' 0 1) (xm 0) ∧
        (∀ t, HasDerivAt xp (ω.hamiltonianVectorField (exchangeEndData H zero t) (xp t)) t) ∧
        IsNondegenerateFixedPt 𝓘(ℝ, F)
          (ω.timeDependentHamiltonianFlow (exchangeEndData H zero) hXp' 0 1) (xp 0) ∧
        TendstoUniformlyOn (fun s t ↦ sliceDefect
          (fun t ↦ ω.hamiltonianVectorField (exchangeEndData H inf t)) (u ∘ positiveEndChart one)
            (s, t)) 0 atBot (Icc 0 1) ∧
        TendstoUniformlyOn (fun s t ↦ sliceDefect
          (fun t ↦ ω.hamiltonianVectorField (exchangeEndData H zero t)) (u ∘ positiveEndChart one)
            (s, t)) 0 atTop (Icc 0 1) := by
  rw [exchangeEndData_inf, exchangeEndData_zero]
  exact ⟨hHinf, hHone, hXm, hXp, hxm, hndm, hxp, hndp, hδm, hδp⟩

include hH hHs hL hM hJu hJB hud hK hKU hF hFK hJK in
/-- The Fredholm property and the index of the linearized operator of the member $`1` on the capped
surface are those of the operator on the cylinder of the capped datum of the exchanged Hamiltonians,
along $`u \circ \varphi'_1`: the member read through $`\varphi'_1` is that datum, and its components
are $`C^2` in the target point at every point of the capped surface. The index statement assumes the
operator on the cylinder Fredholm. -/
private theorem isFredholm_iff_and_index_eq_cappedCylinderComponent_exchangeEndData :
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).IsFredholm ↔
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (cappedCylinderComponent (exchangeEndData H) L 1)
        (cappedCylinderComponent (exchangeEndData H) L Complex.I)
        (u ∘ positiveEndChart one)).IsFredholm) ∧
      ((ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (cappedCylinderComponent (exchangeEndData H) L 1)
        (cappedCylinderComponent (exchangeEndData H) L Complex.I)
        (u ∘ positiveEndChart one)).IsFredholm →
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x
            Complex.I) u).index =
        (ω.floerSobolevOperator 2
          (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
          (cappedCylinderComponent (exchangeEndData H) L 1)
          (cappedCylinderComponent (exchangeEndData H) L Complex.I)
          (u ∘ positiveEndChart one)).index) := by
  -- Off the puncture `1` the components of the member are `C²` jointly, hence in the target point.
  have hKv (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ cappedDomain) :
      ContDiff ℝ 2 fun x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x v :=
    contDiff_iff_contDiffAt.2 fun x ↦
      (contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL 1 (mem_cappedDomain.1 hz) x v).comp
        x (contDiffAt_const.prodMk contDiffAt_id)
  -- Read through `φ'_1`, the member is the capped datum of the exchanged Hamiltonians.
  have hpull (v : ℝ × ℝ) (w : ℂ) (hv : Complex.equivRealProdCLM.symm v = w) :=
    hv ▸ perturbationPullback_positiveEndChart_one_cappedExchangePerturbation_one (hH inf)
      (by linarith) v
  rw [← hpull stdComplexLineReal 1
      (by simp [stdComplexLineReal_eq, Complex.equivRealProdCLM_symm_apply]),
    ← hpull stdComplexLineImag Complex.I
      (by simp [stdComplexLineImag_eq, Complex.equivRealProdCLM_symm_apply])]
  exact ⟨ω.isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff_of_isCompact hM hJu
      hJB (hKv 1) (hKv Complex.I) hud hK hKU hF hFK hJK,
    ω.index_floerConformalSobolevOperator_cappedCylindricalWeight_eq_of_isCompact hM hJu hJB
      (hKv 1) (hKv Complex.I) hud hK hKU hF hFK hJK⟩

include hω hH hHs hHinf hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm
  hδm huxp hδp in
/-- The operator on the cylinder of the capped datum of the exchanged Hamiltonians along
$`u \circ \varphi'_1` is Fredholm. -/
private theorem isFredholm_floerSobolevOperator_cappedCylinderComponent_exchangeEndData :
    (ω.floerSobolevOperator 2
      (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
      (cappedCylinderComponent (exchangeEndData H) L 1)
      (cappedCylinderComponent (exchangeEndData H) L Complex.I)
      (u ∘ positiveEndChart one)).IsFredholm := by
  obtain ⟨hHinf', hHzero', hXm', hXp', hxm', hndm', hxp', hndp', hδm', hδp'⟩ :=
    exchangeEndData_end_hypotheses ω hHinf hHone hXm hXp hxm hndm hxp hndp hδm hδp
  exact ω.isFredholm_floerSobolevOperator_cappedCylinderComponent hω (periodic_exchangeEndData hH)
    (contDiff_uncurry_exchangeEndData hHs) hHinf' hHzero' hL hXm' hXp' hxm' hxmper hndm' hxp'
    hxpper hndp' (J := fun ζ ↦ J (positiveEndChart one ζ)) hJ hJc hJRp hJRm hu huxm hδm' huxp hδp'

include hω hH hHs hHinf hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm
  hδm huxp hδp hM hJu hJB hud hK hKU hF hFK hJK in
/-- *The end member of the input-exchange family capped at $`0` is Fredholm.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, let $`H_q` be jointly $`C^2` Hamiltonians of
period one in $`t`, with $`H_1` and $`H_{\infty}(t + 1/2)` jointly $`C^3` and their suspended vector
fields globally Lipschitz, and let $`L > 4`. Let {lean}`u` solve the Floer equation of {lean}`J` and
of the member $`K_1` of the input-exchange family capped at $`0` on the capped surface
$`\mathbb{C} \setminus \{1\}` off a compact subset {lean}`K`, with {lean}`u` differentiable and
{lean}`J` continuous and bounded along {lean}`u` on the whole capped surface, its Floer operator and
the target derivative of {lean}`J` along {lean}`u` continuous on {lean}`K`, and with an essentially
bounded coefficient field on conformal jets for the cylindrical weight $`\rho` of the capped
surface. Read through the positive end chart $`\varphi'_1` of the input end at $`1`, let {lean}`J`
be $`C^1` and {lean}`ω`-compatible, equal to $`\mathit{Jp}_t` for $`s \ge R` and to $`\mathit{Jm}_t`
for $`s \le -R`, and let {lean}`u` be $`C^1` with loops converging uniformly to a one-periodic orbit
{lean}`xm` of $`H_{\infty}(t + 1/2)` at $`-\infty` and to a one-periodic orbit {lean}`xp` of $`H_1`
at $`+\infty`, starting at nondegenerate fixed points of the time-one maps, with slice defects
tending uniformly to zero at the corresponding ends. Then the realization
$`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, F) \to L^2(\mathbb{C} \setminus \{1\}, F)` of the
linearized Floer operator of $`(J, K_1)` is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_cappedExchange_one :
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm := by
  exact (isFredholm_iff_and_index_eq_cappedCylinderComponent_exchangeEndData ω hH hHs hL hM hJu
    hJB hud hK hKU hF hFK hJK).1.2 <|
    isFredholm_floerSobolevOperator_cappedCylinderComponent_exchangeEndData ω hω hH hHs hHinf hHone
      hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm hδm huxp hδp

include hω hH hHs hHinf hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm
  hδm huxp hδp hM hJu hJB hud hK hKU hF hFK hJK in
/-- *The end member of the input-exchange family capped at $`0` has the index of the continuation
cylinders.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchange_one`, let
$`J'_-` and $`J'_+` be $`C^1` families of {lean}`ω`-compatible almost complex structures. Then the
index of the realization
$`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, F) \to L^2(\mathbb{C} \setminus \{1\}, F)` of the
linearized Floer operator of $`(J, K_1)` is the index along $`u \circ \varphi'_1` of the linearized
Floer operator of the continuation datum {name}`TauCeti.Floer.continuationHomotopy`, which is
$`H_{\infty}(t + 1/2)` near $`-\infty` and $`H_1` near $`+\infty`, with the almost complex
structures {name}`TauCeti.Floer.continuationAlmostComplex` applied to {lean}`h₀`, $`J'_-` and
$`J'_+` (written J'₋ and J'₊). In particular it does not depend on the neck length {lean}`L`, on the
Hamiltonian $`H_0` of the capped end or on {lean}`J`. -/
theorem index_floerConformalSobolevOperator_cappedExchange_one_eq_continuationHomotopy
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {Jm' Jp' : ℝ → F → AlmostComplexStructure F} {hJmt : ∀ t x, ω.Tames (Jm' t x)}
    {hJpt : ∀ t x, ω.Tames (Jp' t x)}
    (hJm' : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jm' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp' : ContDiff ℝ 1 fun p : ℝ × F ↦ (Jp' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJmc : ∀ t x, ω.Compatible (Jm' t x)) (hJpc : ∀ t x, ω.Compatible (Jp' t x)) :
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index =
      (ω.floerSobolevOperator 2
        (fun w y ↦ (continuationAlmostComplex h₀ Jm' Jp' hJmt hJpt w y).toLinearMap
          |>.toContinuousLinearMap)
        (fun _ _ ↦ 0) (continuationHomotopy (fun t ↦ H inf (t + 1 / 2)) (H one))
        (u ∘ positiveEndChart one)).index := by
  obtain ⟨hHinf', hHzero', hXm', hXp', hxm', hndm', hxp', hndp', hδm', hδp'⟩ :=
    exchangeEndData_end_hypotheses ω hHinf hHone hXm hXp hxm hndm hxp hndp hδm hδp
  have h := ω.index_floerSobolevOperator_cappedCylinderComponent_eq_continuationHomotopy hω
    (periodic_exchangeEndData hH) (contDiff_uncurry_exchangeEndData hHs) hHinf' hHzero' hL hXm'
    hXp' hxm' hxmper hndm' hxp' hxpper hndp' (J := fun ζ ↦ J (positiveEndChart one ζ)) hJ hJc hJRp
    hJRm h₀ (hJmt := hJmt) (hJpt := hJpt) hJm' hJp' hJmc hJpc hu huxm hδm' huxp hδp'
  rw [exchangeEndData_inf, exchangeEndData_zero] at h
  rw [(isFredholm_iff_and_index_eq_cappedCylinderComponent_exchangeEndData ω hH hHs hL hM hJu hJB
    hud hK hKU hF hFK hJK).2
      (isFredholm_floerSobolevOperator_cappedCylinderComponent_exchangeEndData ω hω hH hHs hHinf
        hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm hδm huxp hδp), h]

include hω hH hHs hHinf hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm
  hδm huxp hδp hM hJu hJB hud hK hKU hF hFK hJK in
/-- *The index at the end member of the input-exchange family capped at $`0`.* Under the hypotheses
of {name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchange_one`, the
realization $`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, F) \to L^2(\mathbb{C} \setminus \{1\}, F)`
of the linearized Floer operator of $`(J, K_1)` has index
$`\operatorname{CZ}(H_1, \mathit{xp}) - \operatorname{CZ}(H_{\infty}(\cdot + 1/2), \mathit{xm})`,
the difference of the Conley–Zehnder indices
({name}`TauCeti.SymplecticForm.orbitConleyZehnderIndex`) of the orbit at the input end at $`1` and
of the orbit at the output end read through $`\varphi'_1`. -/
theorem index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub :
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hHone.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex (hHinf.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) := by
  obtain ⟨hHinf', hHzero', hXm', hXp', hxm', hndm', hxp', hndp', hδm', hδp'⟩ :=
    exchangeEndData_end_hypotheses ω hHinf hHone hXm hXp hxm hndm hxp hndp hδm hδp
  have h := ω.index_floerSobolevOperator_cappedCylinderComponent_eq_orbitConleyZehnderIndex_sub hω
    (periodic_exchangeEndData hH) (contDiff_uncurry_exchangeEndData hHs) hHinf' hHzero' hL hXm'
    hXp' hxm' hxmper hndm' hxp' hxpper hndp' (J := fun ζ ↦ J (positiveEndChart one ζ)) hJ hJc hJRp
    hJRm hu huxm hδm' huxp hδp'
  rw [(isFredholm_iff_and_index_eq_cappedCylinderComponent_exchangeEndData ω hH hHs hL hM hJu hJB
    hud hK hKU hF hFK hJK).2
      (isFredholm_floerSobolevOperator_cappedCylinderComponent_exchangeEndData ω hω hH hHs hHinf
        hHone hL hXm hXp hxm hxmper hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huxm hδm huxp hδp), h,
    ω.orbitConleyZehnderIndex_congr _ _ _ _ (exchangeEndData_zero H) rfl,
    ω.orbitConleyZehnderIndex_congr _ _ _ _ (exchangeEndData_inf H) rfl]

include hω hH hHs hHone hL hXp hxp hxpper hndp hJ hJc hJRp hJRm hu huxp hδp hM hJu hJB hud hK hKU hF
  hFK hJK in
/-- *The index at the end member of the input-exchange family capped at $`0`, in terms of the orbit
of $`H_{\infty}`.* Under the hypotheses of
{name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchange_one` on the
input end, let $`H_{\infty}` be jointly $`C^3` with a globally Lipschitz suspended vector field, and
let {lean}`y` be a one-periodic orbit of $`H_{\infty}` starting at a nondegenerate fixed point of
its time-one map. Suppose that, read through $`\varphi'_1`, the loops of {lean}`u` converge
uniformly at $`-\infty` to the rotation $`t \mapsto y(t + 1/2)` of {lean}`y` by half a period, with
slice defects for $`H_{\infty}(t + 1/2)` tending uniformly to zero. Then the realization
$`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, F) \to L^2(\mathbb{C} \setminus \{1\}, F)` of the
linearized Floer operator of $`(J, K_1)` has index
$`\operatorname{CZ}(H_1, \mathit{xp}) - \operatorname{CZ}(H_{\infty}, y)`. -/
theorem
index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub_of_rotation
    (hH₃ : ContDiff ℝ 3 (uncurry (H inf))) {Ky : ℝ≥0}
    (hXy : LipschitzWith Ky (ω.timeDependentHamiltonianSuspension (H inf))) {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H inf t) (y t)) t) (hyper : Periodic y 1)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H inf) hXy 0 1) (y 0))
    (huy : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (fun t ↦ y (t + 1 / 2))
      atBot (Icc 0 1))
    (hδy : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H inf (t + 1 / 2))) (u ∘ positiveEndChart one) (s, t)) 0
        atBot (Icc 0 1)) :
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hHone.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex (hH₃.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  -- The rotated orbit `t ↦ y(t + 1/2)` of `H_∞(t + 1/2)` is nondegenerate.
  have hXm := ω.lipschitzWith_timeDependentHamiltonianSuspension_comp_add_right hXy (1 / 2)
  have hxm (t : ℝ) : HasDerivAt (fun t ↦ y (t + 1 / 2))
      (ω.hamiltonianVectorField (H inf (t + 1 / 2)) (y (t + 1 / 2))) t :=
    (hy (t + 1 / 2)).comp_add_const t (1 / 2)
  have hndm : IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (fun t ↦ H inf (t + 1 / 2)) hXm 0 1) (y (0 + 1 / 2)) := by
    rw [zero_add]
    exact ω.isNondegenerateFixedPt_timeDependentHamiltonianFlow_comp_add_right hXy hXm
      (hH₃.of_le (by norm_num)) (hH inf) hyper hy hndy
  rw [index_floerConformalSobolevOperator_cappedExchange_one_eq_orbitConleyZehnderIndex_sub ω hω hH
    hHs (hH₃.uncurry_comp_add_right _) hHone hL hXm hXp hxm
    (hyper.add_const (1 / 2)) hndm hxp hxpper hndp hJ hJc hJRp hJRm hu huy hδy huxp hδp hM hJu hJB
    hud hK hKU hF hFK hJK]
  -- Rotating the time origin by half a period does not change the index of the orbit.
  congr 1
  exact ω.orbitConleyZehnderIndex_comp_add_right (hH₃.of_le (by norm_num)) (hH inf)
    (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) hyper (1 / 2)

end SymplecticForm

end TauCeti
