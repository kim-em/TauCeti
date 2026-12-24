/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Index
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.QuadraticIndex
public import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Floor.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the quadratic model pair of pants at every slope

Let $`F` be a finite-dimensional complex inner product space of complex dimension $`n`, with the
symplectic form $`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle` and the complex structure
$`i`. Put on the three ends $`q` of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` the
quadratic Hamiltonians $`(c_q / 2) \|y\|^2` with $`c_q \notin 2\pi\mathbb{Z}`, so that the origin is
a nondegenerate constant orbit at every end, and let $`D` be the realization
$`W^{1,2}_0(S, F) \to L^2(S, F)` of the linearized operator of their pair-of-pants perturbation
along the constant map $`0`. It is Fredholm
({name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq`),
and for $`-2\pi < c_q < 0` at all three ends it is bijective, of index $`0`. This file computes its
index for all non-resonant slopes:

$`\operatorname{ind}(D) = 2 n (\lfloor c_{\infty} / 2\pi\rfloor - \lfloor c_0 / 2\pi\rfloor - \lfloor c_1 / 2\pi\rfloor - 1)`

({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_eq`).
The origin of $`(c / 2) \|y\|^2` has Conley–Zehnder index
$`\operatorname{CZ}(c) = -n (2 \lfloor c / 2\pi \rfloor + 1)`
({name}`TauCeti.orbitConleyZehnderIndex_mul_norm_sq`), so this is the index formula of the pair of
pants

$`\operatorname{ind} D = \operatorname{CZ}(c_0) + \operatorname{CZ}(c_1) - \operatorname{CZ}(c_{\infty}) - n`,

with the inputs at $`0` and $`1` and the output at $`\infty`. In the convention of
{name}`TauCeti.SymplecticForm.orbitConleyZehnderIndex` the constant orbit at a critical point $`p`
of a small Hamiltonian has index $`\operatorname{ind}_p - n`
({name (scope := "TauCeti.Geometry.Symplectic.Complex.ImInner.ConstantOrbit")}`TauCeti.SymplecticForm.orbitConleyZehnderIndex_const_eq_morseIndex_sub_finrank`),
so this index is the grading $`\mu` of the orbit as a generator of the Floer complex, and the
formula is the expected index $`\mu_0 + \mu_1 - \mu_{\infty} - n` of a pair of pants of class zero.
It holds for every pair of pants whose data agree with the quadratic model on the ends
({forward}`TauCeti.SymplecticForm.index_eq_orbitConleyZehnderIndex_of_pairOfPants_div_two_mul_norm_sq`).

*Changing one slope.* The formula follows from the model at the slopes $`c_q = -\pi` by changing
one slope at a time. If $`c` and $`c'` differ only at the end $`q`, then

$`\operatorname{ind} D(c') = \operatorname{ind} D(c) + 2 n (\lfloor \pm c_q / 2\pi \rfloor - \lfloor \pm c'_q / 2\pi \rfloor)`,

with the sign $`\pm` of the end $`q`, $`+` on the inputs and $`-` on the output
({forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_update)}`index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_update`,
in the namespace {name}`TauCeti.SymplecticForm`). The last term is the index of the operator
$`\partial s + i \partial t - c(s)` on the cylinder, with $`c` going from $`\pm c_q` to $`\pm c'_q`
({name}`TauCeti.CylinderSobolev.index_scalarCauchyRiemannOperator`): the linearized operator of the
continuation cylinder from the end Hamiltonian $`(\pm c_q / 2) \|y\|^2` to $`(\pm c'_q / 2) \|y\|^2`
in the positive end chart of $`q`, along the constant map $`0`
({name (full := TauCeti.SymplecticForm.isFredholm_and_index_floerSobolevOperator_continuationHomotopy_div_two_mul_norm_sq)}`isFredholm_and_index_floerSobolevOperator_continuationHomotopy_div_two_mul_norm_sq`,
in the namespace {name}`TauCeti.SymplecticForm`). Indeed $`0` is both a pair of pants for $`c` and a
continuation cylinder, asymptotic to the same constant orbit $`0`, and gluing them along a long neck
of the end $`q` gives $`0` again ({name}`TauCeti.Floer.preglueEnd_zero`), now a pair of pants for
the pair-of-pants perturbation with a continuation neck on $`q`. That operator has the index of the
sum
({name (full := TauCeti.SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_continuationNecks_preglueEnd)}`eventually_isFredholm_and_index_floerConformalSobolevOperator_continuationNecks_preglueEnd`,
in the namespace {name}`TauCeti.SymplecticForm`), and it agrees with the model for $`c'` beyond the
neck, so it has the index of $`D(c')`.

## Main results

* {forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_update)}`index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_update`,
  in the namespace {name}`TauCeti.SymplecticForm`: changing the slope of one end changes the index
  of the model by the index of a continuation cylinder between the two end Hamiltonians.
* {forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_eq`:
  the index of the model is
  $`2 n (\lfloor c_{\infty} / 2\pi\rfloor - \lfloor c_0 / 2\pi\rfloor - \lfloor c_1 / 2\pi\rfloor - 1)`.
* {forward}`TauCeti.SymplecticForm.index_eq_orbitConleyZehnderIndex_of_pairOfPants_div_two_mul_norm_sq`:
  every pair of pants with the quadratic model ends has index
  $`\operatorname{CZ}(c_0) + \operatorname{CZ}(c_1) - \operatorname{CZ}(c_{\infty}) - n`.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator and its computation by gluing
  cylinders into the ends.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  degree $`-n` of the pair-of-pants product.
-/

public section

noncomputable section

open Complex Real Function Set Filter Module
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-! ### Changing the slope of one end -/

omit [FiniteDimensional ℂ F] in
/-- The slope $`\pm c` of the end Hamiltonian of an end, read in its positive end chart, is
non-resonant when {lean}`c` is. -/
private theorem endSign_mul_ne_two_pi_mul {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) (q : Puncture)
    (k : ℤ) : q.endSign * c ≠ 2 * π * k := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rw [h, one_mul]
    exact hc k
  · intro h'
    rw [h] at h'
    exact hc (-k) (by push_cast; linarith)

/-- Changing one slope of a non-resonant family of slopes to a non-resonant slope gives a
non-resonant family. -/
private theorem update_ne_two_pi_mul_intCast {c : Puncture → ℝ}
    (hc : ∀ r (k : ℤ), c r ≠ 2 * π * k) (q : Puncture) {a : ℝ} (ha : ∀ k : ℤ, a ≠ 2 * π * k) :
    ∀ r (k : ℤ), update c q a r ≠ 2 * π * k := by
  intro r k
  rcases eq_or_ne r q with rfl | hr
  · rw [update_self]
    exact ha k
  · rw [update_of_ne hr]
    exact hc r k

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- Restoring the Hamiltonian of the slope $`c_q` on the end {lean}`q` undoes the change of slope.
-/
private theorem update_update_div_two_mul_norm_sq (c : Puncture → ℝ) (q : Puncture) (a : ℝ) :
    update (fun r (_ : ℝ) (y : F) ↦ update c q a r / 2 * ‖y‖ ^ 2) q
        (fun _ y ↦ c q / 2 * ‖y‖ ^ 2) =
      fun r _ y ↦ c r / 2 * ‖y‖ ^ 2 := by
  funext r
  rcases eq_or_ne r q with rfl | hr
  · rw [update_self]
  · simp only [update_of_ne hr]

/-- *Gluing a continuation cylinder into one end of the quadratic model.* If no $`c_r` and not
{lean}`a` lies in $`2\pi\mathbb{Z}`, then for some neck position $`2R` on the end {lean}`q`, the
linearized operator along $`0` of the pair-of-pants perturbation with a continuation neck on
{lean}`q`, from $`(c_q / 2) \|y\|^2` to $`(a / 2) \|y\|^2`, has the index of the model of the slopes
{lean}`c` plus that of the continuation cylinder between the end Hamiltonians
$`(\pm c_q / 2) \|y\|^2` and $`(\pm a / 2) \|y\|^2`. -/
private theorem exists_index_floerConformalSobolevOperator_continuationNecks_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc : ∀ r (k : ℤ), c r ≠ 2 * π * k) (q : Puncture) {a : ℝ}
    (ha : ∀ k : ℤ, a ≠ 2 * π * k) :
    ∃ R : ℝ, ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsContinuationPerturbation (fun r _ y ↦ c r / 2 * ‖y‖ ^ 2)
        (fun r _ y ↦ update c q a r / 2 * ‖y‖ ^ 2) (update (fun _ ↦ 0) q (2 * R))
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation (fun r _ y ↦ c r / 2 * ‖y‖ ^ 2)
        (fun r _ y ↦ update c q a r / 2 * ‖y‖ ^ 2) (update (fun _ ↦ 0) q (2 * R))
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun r _ y ↦ c r / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun r _ y ↦ c r / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index +
      2 * finrank ℂ F * (⌊q.endSign * c q / (2 * π)⌋ - ⌊q.endSign * a / (2 * π)⌋) := by
  have hupd := update_update_div_two_mul_norm_sq (F := F) c q a
  -- The continuation homotopy of the end `q`, in its positive end chart.
  have hC : continuationHomotopy
      (positiveEndHamiltonian (fun r _ (y : F) ↦ c r / 2 * ‖y‖ ^ 2) q)
      (positiveEndHamiltonian (fun r _ (y : F) ↦ update c q a r / 2 * ‖y‖ ^ 2) q) =
      continuationHomotopy (fun _ y ↦ q.endSign * c q / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ q.endSign * a / 2 * ‖y‖ ^ 2) := by
    rw [positiveEndHamiltonian_div_two_mul_norm_sq, positiveEndHamiltonian_div_two_mul_norm_sq,
      update_self]
  -- The end orbit `0` is a zero of the Hamiltonian vector fields of the end `q`.
  have hX0 (t : ℝ) := ((hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq (F := F) c q
    t).unique (hasDerivAt_const t 0))
  obtain ⟨hDv, hDvi⟩ :=
    isFredholm_and_index_floerSobolevOperator_continuationHomotopy_div_two_mul_norm_sq (F := F)
      (endSign_mul_ne_two_pi_mul (hc q) q) (endSign_mul_ne_two_pi_mul ha q)
  -- Glue the continuation cylinder `0` into the end `q` of the pair of pants `0`; both are
  -- asymptotic to the constant orbit `0` and the pre-glued map is `0` again.
  obtain ⟨R, -, hR⟩ :=
    (eventually_isFredholm_and_index_floerConformalSobolevOperator_continuationNecks_preglueEnd
      (imInnerSymplecticForm F) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun r ↦ (contDiff_div_two_mul_norm_sq ℂ (c r)).comp contDiff_snd)
      (fun r ↦ (contDiff_div_two_mul_norm_sq ℂ (update c q a r)).comp contDiff_snd)
      (fun _ ↦ 0) q (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const
      (fun _ ↦ rfl) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ _ ↦ contDiffAt_const) le_rfl (fun _ _ ↦ rfl) (x := fun _ ↦ 0)
      (hasDerivAt_zero_positiveEndHamiltonian_div_two_mul_norm_sq c q) (fun _ ↦ rfl)
      (u := fun _ ↦ 0) (v := fun _ ↦ 0) contDiffOn_const
      (fun _ _ ↦ by
        rw [hupd, pairOfPantsContinuationPerturbation_self]
        exact
          isComplexLinearMap_perturbedFDeriv_pairOfPants_div_two_mul_norm_sq_of_eventuallyEq_zero c
            EventuallyEq.rfl)
      contDiff_const (fun _ _ ↦ rfl)
      (fun z ↦ by
        rw [hC, continuationHomotopy_div_two_mul_norm_sq, floerOperator_def,
          hamiltonianVectorField_const, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
        simp)
      (fun ζ ↦ by
        rw [hC]
        exact norm_floerJetCoeff_continuationHomotopy_div_two_mul_norm_sq_le _ _ ζ)
      (C := 0) one_pos (by simp) (by simp [hX0, comp_def]) (by simp) (by simp [hX0])
      (by
        rw [hupd, pairOfPantsContinuationPerturbation_self]
        exact memLp_floerConformalJetCoeff_pairOfPants_div_two_mul_norm_sq c)
      (by
        rw [hupd, pairOfPantsContinuationPerturbation_self]
        exact isFredholm_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq hc)
      (by rw [hC]; exact hDv)).exists
  refine ⟨R, ?_⟩
  rwa [preglueEnd_zero, hupd, pairOfPantsContinuationPerturbation_self, hC, hDvi] at hR

/-- Along $`0`, the quadratic data with continuation necks have the index of the model of the
outer slopes {lean}`d`: beyond the necks they are that model. -/
private theorem index_floerConformalSobolevOperator_continuationNecks_div_two_mul_norm_sq
    (c : Puncture → ℝ) {d : Puncture → ℝ} (hd : ∀ r (k : ℤ), d r ≠ 2 * π * k)
    (L : Puncture → ℝ) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsContinuationPerturbation (fun r _ y ↦ c r / 2 * ‖y‖ ^ 2)
        (fun r _ y ↦ d r / 2 * ‖y‖ ^ 2) L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation (fun r _ y ↦ c r / 2 * ‖y‖ ^ 2)
        (fun r _ y ↦ d r / 2 * ‖y‖ ^ 2) L (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun r _ y ↦ d r / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun r _ y ↦ d r / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index := by
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hGs (r : Puncture) := (contDiff_div_two_mul_norm_sq ℂ (c r) (G := F) (n := 2)).comp
    (contDiff_snd (E := ℝ))
  have hHs (r : Puncture) := (contDiff_div_two_mul_norm_sq ℂ (d r) (G := F) (n := 2)).comp
    (contDiff_snd (E := ℝ))
  exact (isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_div_two_mul_norm_sq hd
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R := 2 + ∑ r, |L r|)
    (u := fun _ ↦ 0) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ hi.tames) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ hi) (fun _ _ ↦ contDiffAt_const) (fun _ _ _ _ ↦ rfl)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) hGs hHs _ hz 0 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsContinuationPerturbation (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) hGs hHs _ hz 0 I)
    (fun r _ _ hz ↦ pairOfPantsContinuationPerturbation_components_eq le_rfl r hz)).2

/-- *Changing the slope of one end.* Let {lean}`F` be a finite-dimensional complex inner product
space of complex dimension $`n`, with the symplectic form
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, let no $`c_r` lie in $`2\pi\mathbb{Z}`, and let
$`a \notin 2\pi\mathbb{Z}`. Replacing the slope $`c_q` of the end {lean}`q` by {lean}`a` changes the
index of the quadratic model pair of pants, the realization along $`0` of the linearized operator of
the pair-of-pants perturbation of the Hamiltonians $`(c_r / 2) \|y\|^2`, by
$`2 n (\lfloor\pm c_q / 2\pi\rfloor - \lfloor\pm a / 2\pi\rfloor)`, with the sign $`\pm` of the end
{lean}`q`: the index of the continuation cylinder from the end Hamiltonian $`(\pm c_q / 2) \|y\|^2`
to $`(\pm a / 2) \|y\|^2` in the positive end chart of {lean}`q`. -/
theorem index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_update
    {c : Puncture → ℝ} (hc : ∀ r (k : ℤ), c r ≠ 2 * π * k) (q : Puncture) {a : ℝ}
    (ha : ∀ k : ℤ, a ≠ 2 * π * k) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun r _ y ↦ update c q a r / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun r _ y ↦ update c q a r / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index =
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun r _ y ↦ c r / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun r _ y ↦ c r / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index +
      2 * finrank ℂ F * (⌊q.endSign * c q / (2 * π)⌋ - ⌊q.endSign * a / (2 * π)⌋) := by
  obtain ⟨R, hR⟩ :=
    exists_index_floerConformalSobolevOperator_continuationNecks_div_two_mul_norm_sq (F := F) hc q
      ha
  rw [← hR, index_floerConformalSobolevOperator_continuationNecks_div_two_mul_norm_sq c
    (update_ne_two_pi_mul_intCast hc q ha)]

/-! ### The index at every slope -/

/-- *The index of the quadratic model pair of pants.* Let {lean}`F` be a finite-dimensional complex
inner product space of complex dimension $`n`, with the symplectic form
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, and let no $`c_q` lie in $`2\pi\mathbb{Z}`. The
realization $`D : W^{1,2}_0(S, F) \to L^2(S, F)` of the linearized operator of the pair-of-pants
perturbation of the Hamiltonians $`(c_q / 2) \|y\|^2` along the constant map $`0` has index
$`2 n (\lfloor c_{\infty} / 2\pi\rfloor - \lfloor c_0 / 2\pi\rfloor - \lfloor c_1 / 2\pi\rfloor - 1)`.
-/
theorem index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_eq
    {c : Puncture → ℝ} (hc : ∀ q (k : ℤ), c q ≠ 2 * π * k) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index =
      2 * finrank ℂ F * (⌊c inf / (2 * π)⌋ - ⌊c zero / (2 * π)⌋ - ⌊c one / (2 * π)⌋ - 1) := by
  -- Start from the slopes `-π` at all three ends, where the model has index `0`, and change the
  -- slopes of the ends `0`, `1` and `∞` in turn.
  set c₀ : Puncture → ℝ := fun _ ↦ -π
  set c₁ := update c₀ zero (c zero)
  set c₂ := update c₁ one (c one)
  have hpi : ∀ k : ℤ, -π ≠ 2 * π * k :=
    ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1) ⟨by push_cast; linarith [pi_pos],
      by push_cast; ring_nf; linarith [pi_pos]⟩
  have hc₀ : ∀ q (k : ℤ), c₀ q ≠ 2 * π * k := fun _ ↦ hpi
  have hc₁ := update_ne_two_pi_mul_intCast hc₀ zero (hc zero)
  have hc₂ := update_ne_two_pi_mul_intCast hc₁ one (hc one)
  have hc₃ : update c₂ inf (c inf) = c := by
    funext q
    cases q <;> simp [c₂, c₁]
  have h₀ := index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq (F := F)
    (c := c₀) (fun _ ↦ by linarith [pi_pos]) (fun _ ↦ by linarith [pi_pos])
  have h₁ := index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_update (F := F)
    hc₀ zero (hc zero)
  have h₂ := index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_update (F := F)
    hc₁ one (hc one)
  have h₃ := index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_update (F := F)
    hc₂ inf (hc inf)
  rw [hc₃] at h₃
  rw [h₃, h₂, h₁, h₀]
  -- The floors of the reference slopes `±π / 2π`, and of the reversed output slope.
  have hneg : ⌊-π / (2 * π)⌋ = -1 := by
    rw [Int.floor_eq_iff, neg_div, div_mul_cancel_right₀ pi_pos.ne']
    norm_num
  have hpos : ⌊-(-π) / (2 * π)⌋ = 0 := by
    rw [Int.floor_eq_iff, neg_neg, div_mul_cancel_right₀ pi_pos.ne']
    norm_num
  have hinf : ⌊-c inf / (2 * π)⌋ = -⌊c inf / (2 * π)⌋ - 1 := by
    rw [neg_div, Int.floor_neg, ceil_div_eq_floor_div_add_one two_pi_pos.ne' (hc inf)]
    ring
  simp only [c₀, endSign_zero, endSign_one, endSign_inf, one_mul, neg_one_mul,
    ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  rw [hneg, hpos, hinf]
  ring

/-- *The index formula of a pair of pants with the quadratic model ends.* Let {lean}`F` be a
finite-dimensional complex inner product space of complex dimension $`n`, with the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`, and let no $`c_q` lie in
$`2\pi\mathbb{Z}`. Let $`(J, K_s, K_t, u)` be data on the pair of pants $`S` that agree with the
quadratic model beyond the height {lean}`R` of every end $`q`: there {lean}`J` is the complex
structure $`i`, $`u = 0`, and $`(K_s, K_t)` is the pair-of-pants perturbation of the Hamiltonians
$`(c_q / 2) \|y\|^2`. Let {lean}`J` tame $`\omega`, be $`C^1` along {lean}`u` and compatible with
$`\omega` along {lean}`u` over the core, let {lean}`u` be $`C^3` and $`(K_s, K_t)` be $`C^2` along
{lean}`u`. Then the realization $`D_u : W^{1,2}_0(S, F) \to L^2(S, F)` of the linearized Floer
operator of $`(J, K_s, K_t)` along {lean}`u`, which is Fredholm
({name}`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_div_two_mul_norm_sq`),
has index $`\operatorname{CZ}(c_0) + \operatorname{CZ}(c_1) - \operatorname{CZ}(c_{\infty}) - n`,
where $`\operatorname{CZ}(c)` is the Conley–Zehnder index of the constant orbit at the origin of
$`(c / 2) \|y\|^2`. -/
theorem index_eq_orbitConleyZehnderIndex_of_pairOfPants_div_two_mul_norm_sq
    {c : Puncture → ℝ} (hc : ∀ q (k : ℤ), c q ≠ 2 * π * k)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (∀ q, (positiveEndCoord q z).1 < R) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u z)
    (hur : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 → u z = 0)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x 1) ∧
      Kt z = fun x ↦ pairOfPantsPerturbation (fun q _ y ↦ c q / 2 * ‖y‖ ^ 2)
        (equivRealProdCLM.symm z) x I) :
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (H := fun _ y ↦ c zero / 2 * ‖y‖ ^ 2) (x := fun _ ↦ 0)
          ((contDiff_div_two_mul_norm_sq ℂ (c zero)).comp contDiff_snd) continuous_const +
        (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (H := fun _ y ↦ c one / 2 * ‖y‖ ^ 2) (x := fun _ ↦ 0)
          ((contDiff_div_two_mul_norm_sq ℂ (c one)).comp contDiff_snd) continuous_const -
        (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (H := fun _ y ↦ c inf / 2 * ‖y‖ ^ 2) (x := fun _ ↦ 0)
          ((contDiff_div_two_mul_norm_sq ℂ (c inf)).comp contDiff_snd) continuous_const -
        finrank ℂ F := by
  rw [(isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_div_two_mul_norm_sq hc
      hJ hJt hJr hJc hu hur hKs hKt hK).2,
    index_floerConformalSobolevOperator_pairOfPants_div_two_mul_norm_sq_eq hc]
  -- The origin of `(c / 2) ‖y‖²` has Conley–Zehnder index `-n (2 ⌊c / 2π⌋ + 1)`.
  have hCZ (q : Puncture) := orbitConleyZehnderIndex_mul_norm_sq (G := F) (c q / 2)
    ((contDiff_div_two_mul_norm_sq ℂ (c q)).comp contDiff_snd)
  have e₀ := hCZ zero
  have e₁ := hCZ one
  have e₂ := hCZ inf
  rw [div_div, ceil_div_eq_floor_div_add_one two_pi_pos.ne' (hc zero)] at e₀
  rw [div_div, ceil_div_eq_floor_div_add_one two_pi_pos.ne' (hc one)] at e₁
  rw [div_div, ceil_div_eq_floor_div_add_one two_pi_pos.ne' (hc inf)] at e₂
  rw [e₀, e₁, e₂]
  push_cast
  ring

end TauCeti.SymplecticForm
