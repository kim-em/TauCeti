/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Translation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Invariance
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Fredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.MapInvariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The index is constant along the capped exchange family

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at $`0`, $`K_c` = {name}`TauCeti.Floer.cappedExchangePerturbation`
applied to $`H`, $`L` and $`c` for $`0 \le c \le 1`, on the capped surface
$`\mathbb{C} \setminus \{1\}`: the input end at $`1` carries $`H_1`, the output end, recentred at
$`c`, carries $`H_{\infty}`, and the capped puncture $`0` is an interior point. At each member the
realization $`D_u : W^{1,2}_0(\mathbb{C} \setminus \{1\}, V) \to L^2(\mathbb{C} \setminus \{1\}, V)`
of the linearized operator, for the cylindrical weight of the capped surface, is Fredholm
({name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchangePerturbation`),
and its index only depends on the end data of that member
({name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_cappedExchange_data`,
{name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_cappedExchange_map`). Since
the output end moves with $`c`, this file compares different members: the index along the member
$`c` is the index along the member $`0` it is translated from
({forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedExchangePerturbation_eq_of_translate)}`index_floerConformalSobolevOperator_cappedExchangePerturbation_eq_of_translate`,
in the namespace {name}`TauCeti.SymplecticForm`). So the moduli spaces of the members of the family
have the same expected dimension, that of the member $`0`, the pair of pants with a negative plane
plumbed into its input end at $`0`.

The comparison is the deformation in $`c` of
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Translation`, for the capped
surface.

* *Cut-off translations.* The map $`\psi_c = \Phi_{-c}` ({name}`TauCeti.Floer.exchangeMap`) is the
  identity on the disc $`|z| \le 3`, which contains the input end at $`1` and the capped puncture
  $`0`, and the translation by $`-c` off the disc $`|z| < 8`, far out on the output end. For
  $`|c| \le 1` it maps the capped surface to itself
  ({name}`TauCeti.Floer.equivRealProdCLM_symm_exchangeMap_ne_one`). Data $`(J, K_0)` and a map $`u`
  of the member $`0`, read through $`\psi_c`, have the end data of the member $`c`: on the input end
  the members agree, and far out on the output end the member $`c` is the translate by $`c` of the
  member $`0`. So their linearized operator is Fredholm, with the index of the operator of
  $`(J \circ \psi_c, K_c)` along $`u \circ \psi_c`, from which it differs by a change of the
  perturbation over a compact part of the core.
* *Continuity.* These operators depend continuously on $`c \in [0, 1]` in operator norm, so they all
  have the index of the member $`0`. Over a compact annulus their coefficient fields are jointly
  continuous in $`c` and the point; on the disc $`|z| < 3` they do not move; and far out on the
  output end they are, uniformly in $`|c| \le 1`, close to the field of the member $`0`, where the
  cylindrical weight of the capped surface is that of the pair of pants.
* *Changing the data and the map over the core.* At the member $`c`, any data with the same end
  data and any map equal far out to the translate of $`u` give the same index.

## Main results

* {forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedExchangePerturbation_eq_of_translate)}`index_floerConformalSobolevOperator_cappedExchangePerturbation_eq_of_translate`,
  in the namespace {name}`TauCeti.SymplecticForm`: the linearized operator of a member $`c` of the
  capped exchange family, along a map equal far out to the translate by $`c` of a map of the member
  $`0`, has the index of the linearized operator of the member $`0`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix A, on the stability of the Fredholm index under continuous deformations.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Topology Manifold

namespace TauCeti.Floer

/-- Two functions on the plane that agree beyond the height {lean}`R` of the input end at $`1`, and
at the translated points beyond the height {lean}`R` of the output end recentred at {lean}`c`, agree
near every point of the capped surface $`\mathbb{C} \setminus \{1\}` off one of its compact subsets,
a core $`\Sigma_T`.
-/
private theorem exists_isCompact_forall_eventuallyEq_capped {α : Type*} {f g : ℝ × ℝ → α}
    (c : ℝ) {R : ℝ}
    (h₁ : ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord one z).1 → f z = g z)
    (h_inf : ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 → f (z + (c, 0)) = g (z + (c, 0))) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1} ∧
      ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → z ∉ K → f =ᶠ[𝓝 z] g := by
  have hR0 := le_max_left R 0
  have h0 := le_max_right R 0
  have hT : 0 ≤ max R 0 + 1 := by linarith
  refine ⟨cappedCore c (max R 0 + 1), isCompact_cappedCore c _,
    fun z hz ↦ mem_cappedDomain.1 (cappedCore_subset c _ hz), fun z hz hzK ↦ ?_⟩
  obtain ⟨e, he⟩ : ∃ e, max R 0 + 1 < cappedEndCoord c e z := by
    by_contra h
    exact hzK ((mem_cappedCore_iff_forall_cappedEndCoord_le hT).2
      ⟨mem_cappedDomain.2 hz, fun e ↦ not_lt.1 fun he ↦ h ⟨e, he⟩⟩)
  cases e
  · -- On the output end the point is not the centre `c`, where the coordinate is small.
    have hzc : Complex.equivRealProdCLM.symm z ≠ c := fun h ↦ by
      have := cappedEndCoord_false_le (c := c) hT (z := z)
        (by rw [h, sub_self, norm_zero]; positivity)
      linarith
    filter_upwards [(contDiffAt_cappedEndCoord_false (n := 0) hzc).continuousAt.eventually
      (lt_mem_nhds he)] with w hw
    rw [cappedEndCoord_false] at hw
    have h := h_inf (w - (c, 0)) (by linarith)
    rwa [sub_add_cancel] at h
  · filter_upwards [(contDiffAt_cappedEndCoord_true (c := c) (n := 0)
      (mem_cappedDomain.2 hz)).continuousAt.eventually (lt_mem_nhds he)] with w hw
    rw [cappedEndCoord_true] at hw
    exact h₁ w (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (by linarith))
      (by linarith)

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {L c : ℝ}

/-- For $`0 \le c \le 1`, the cut-off translation $`\psi_c = \Phi_{-c}` maps the capped surface
$`\mathbb{C} \setminus \{1\}` to itself. -/
private theorem equivRealProdCLM_symm_exchangeMap_neg_ne_one (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 1) :
    Complex.equivRealProdCLM.symm (exchangeMap (-c) z) ≠ 1 :=
  equivRealProdCLM_symm_exchangeMap_ne_one (abs_le.2 ⟨by linarith, by linarith⟩) hz

/-- On the part $`s > 0` of the input end at $`1`, every member of the capped exchange family is
the member $`0`. -/
private theorem cappedExchangePerturbation_eq_member_zero (hL : 0 ≤ L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord one z).1) (x : M) :
    cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x =
      cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x := by
  rw [cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one hL hc₀ hc₁ hz,
    cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one hL le_rfl zero_le_one hz]

/-- Beyond the height $`1` of the output end, the member $`0` of the capped exchange family is the
pair-of-pants datum. -/
private theorem cappedExchangePerturbation_zero_eq_pairOfPantsPerturbation (hL : 2 ≤ L)
    {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) (x : M) :
    cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x := by
  have h := cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord (H := H) hL le_rfl
    zero_le_one hz x
  rwa [Prod.mk_zero_zero, add_zero] at h

/-- Beyond the height $`1` of the output end, the member {lean}`c` of the capped exchange family at
$`z + (c, 0)` is the member $`0` at {lean}`z`. -/
private theorem cappedExchangePerturbation_add_eq_member_zero (hL : 2 ≤ L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) (x : M) :
    cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm (z + (c, 0))) x =
      cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x := by
  rw [cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord hL hc₀ hc₁ hz,
    cappedExchangePerturbation_zero_eq_pairOfPantsPerturbation hL hz]

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The hypotheses of the Fredholm theorem for the cut-off translates.* Let {lean}`J` be the end
structures $`J_q(t)` beyond the height {lean}`R₁` of the input end at $`1` and of the output end,
and let {lean}`u`, regular together with {lean}`J` along it on the capped surface
$`\mathbb{C} \setminus \{1\}`, solve the Floer equation of the member $`0` of the capped exchange
family there, converge uniformly to orbits $`x_q` and have slice defects tending uniformly to zero.
For $`0 \le c \le 1`, beyond the height {lean}`max R₁ 2`, the structures $`J \circ \psi_c` are the
end structures $`J_q(t)` on the input end and on the output end recentred at {lean}`c`;
$`J \circ \psi_c` and $`u \circ \psi_c` are as regular and compatible on
$`\mathbb{C} \setminus \{1\}`; $`u \circ \psi_c` solves the Floer equation of the member {lean}`c`
there, and along those ends converges uniformly to the same orbits, with slice defects tending
uniformly to zero. -/
private theorem fredholmData_comp_exchangeMap_capped (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} {L c : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {x : Puncture → ℝ → V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hJc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) (x inf) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    (∀ ζ : ℝ × ℝ, max R₁ 2 ≤ ζ.1 →
      J (exchangeMap (-c) (positiveEndChart one ζ)) = Je one ζ.2) ∧
    (∀ ζ : ℝ × ℝ, max R₁ 2 ≤ ζ.1 →
      J (exchangeMap (-c) (positiveEndChart inf ζ + (c, 0))) = Je inf ζ.2) ∧
    (∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J (exchangeMap (-c) p.1) p.2).toLinearMap.toContinuousLinearMap)
      (z, u (exchangeMap (-c) z))) ∧
    (∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContDiffAt ℝ 3 (fun z ↦ u (exchangeMap (-c) z)) z) ∧
    (∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ω.Compatible (J (exchangeMap (-c) z) (u (exchangeMap (-c) z)))) ∧
    (∀ z ∈ thricePuncturedSphereReal, max R₁ 2 ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (exchangeMap (-c) z) (u (exchangeMap (-c) z))) (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) (fun w ↦ u (exchangeMap (-c) w)) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ z : ℝ × ℝ, max R₁ 2 ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (exchangeMap (-c) (z + (c, 0))) (u (exchangeMap (-c) (z + (c, 0)))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) (fun w ↦ u (exchangeMap (-c) w)) (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V)) ∧
    TendstoUniformlyOn (fun s t ↦ u (exchangeMap (-c) (positiveEndChart one (s, t)))) (x one)
      atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ u (exchangeMap (-c) (positiveEndChart inf (s, t) + (c, 0))))
      (x inf) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        ((fun z ↦ u (exchangeMap (-c) z)) ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (exchangeMap (-c) (positiveEndChart inf ζ + (c, 0)))) (s, t)) 0 atTop
      (Icc 0 1) := by
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hR₁ := le_max_left R₁ 2
  have hR₂ := le_max_right R₁ 2
  have hU (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    equivRealProdCLM_symm_exchangeMap_neg_ne_one hc₀ hc₁ hz
  refine ⟨fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_,
    fun z hz ↦ contDiffAt_comp_exchangeMap_prod (hJ _ (hU z hz)),
    fun z hz ↦ contDiffAt_comp_exchangeMap (hu _ (hU z hz)), fun z hz ↦ hJc _ (hU z hz),
    fun z hz hzR ↦ ?_, fun z hzR ↦ ?_,
    tendstoUniformlyOn_comp_exchangeMap (q := one) (by decide) c hux,
    tendstoUniformlyOn_comp_exchangeMap_inf hcabs hux_inf,
    tendstoUniformlyOn_sliceDefect_comp_exchangeMap (q := one) (by decide) c hδ,
    tendstoUniformlyOn_sliceDefect_comp_exchangeMap_inf hcabs hδ_inf⟩
  · rw [exchangeMap_eq_self_of_pos (q := one) (by decide)
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)]
    exact hJeq ζ (hR₁.trans hζ)
  · rw [exchangeMap_neg_add_eq hcabs (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)]
    exact hJeq_inf ζ (hR₁.trans hζ)
  · -- On the input end `ψ_c` is the identity and the members agree.
    have hpos : 0 < (positiveEndCoord one z).1 := by linarith
    have hid : exchangeMap (-c) z = z := exchangeMap_eq_self_of_pos (q := one) (by decide) hpos
    exact ω.isComplexLinearMap_comp_exchangeMap (J' := fun w ↦ J (exchangeMap (-c) w))
      (by decide) c hpos (by rw [hid])
      (funext fun x ↦ DFunLike.congr_fun
        (cappedExchangePerturbation_eq_member_zero (H := H) (by linarith) hc₀ hc₁ hpos x) 1)
      (funext fun x ↦ DFunLike.congr_fun
        (cappedExchangePerturbation_eq_member_zero (H := H) (by linarith) hc₀ hc₁ hpos x)
          Complex.I)
      (hF z hz (hR₁.trans hzR))
  · -- On the output end `ψ_c` undoes the recentring, and the member `c` is a translate.
    have h1 : 1 < (positiveEndCoord inf z).1 := by linarith
    exact ω.isComplexLinearMap_comp_exchangeMap_inf (J' := fun w ↦ J (exchangeMap (-c) w)) hcabs h1
      (by rw [exchangeMap_neg_add_eq hcabs h1])
      (funext fun x ↦ DFunLike.congr_fun
        (cappedExchangePerturbation_add_eq_member_zero (H := H) hL hc₀ hc₁ h1 x) 1)
      (funext fun x ↦ DFunLike.congr_fun
        (cappedExchangePerturbation_add_eq_member_zero (H := H) hL hc₀ hc₁ h1 x) Complex.I)
      (hF_inf z (hR₁.trans hzR))

/-- *The cut-off translates of the member $`0` give a Fredholm operator of the member {lean}`c`.*
Let $`(J, K_0)` satisfy the hypotheses of the Fredholm theorem for the member $`0` of the
input-exchange family capped at $`0`, and let $`0 \le c \le 1`. Then the structures {lean}`J` and
the map {lean}`u` read through the cut-off translation $`\psi_c` satisfy them for the member
{lean}`c`, $`K_c`, so that the linearized operator of $`(J \circ \psi_c, K_c)` along
$`u \circ \psi_c` is Fredholm. -/
private theorem isFredholm_comp_exchangeMap_cappedExchangePerturbation
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hJc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) (x inf) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight
        (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (fun z ↦ u (exchangeMap (-c) z))).IsFredholm := by
  obtain ⟨hJeq', hJeq'_inf, hJ', hu', hJc', hF', hF'_inf, hux', hux'_inf, hδ', hδ'_inf⟩ :=
    ω.fredholmData_comp_exchangeMap_capped (by linarith) hc₀ hc₁ hJeq hJeq_inf hJ hu hJc hF hF_inf
      hux hux_inf hδ hδ_inf
  exact ω.isFredholm_floerConformalSobolevOperator_cappedExchangePerturbation hH hHs hL hc₀ hc₁ hX
    hx hnd hJe hJex (J := fun z ↦ J (exchangeMap (-c) z)) hJeq' hJeq'_inf hJ' hu' hJc' hF' hF'_inf
    hux' hux'_inf hδ' hδ'_inf

/-- Off a compact subset of the capped surface $`\mathbb{C} \setminus \{1\}`, the member $`0` of the
capped exchange family read through the cut-off translation $`\psi_c` is the member {lean}`c`, for
$`0 \le c \le 1`: on the input end both are the member $`0`, and far out on the output end the
member {lean}`c` is the translate by {lean}`c` of the member $`0`. -/
private theorem exists_isCompact_eqOn_cappedExchangePerturbation_comp_exchangeMap {M : Type*}
    (H : Puncture → ℝ → M → ℝ) {L c : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1} ∧
      (∀ v : ℂ, EqOn
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x v)
        (fun z x ↦ cappedExchangePerturbation H L 0
          (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x v)
        ({z | Complex.equivRealProdCLM.symm z ≠ 1} \ K)) := by
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  obtain ⟨K, hK, hKU, hKeq⟩ := exists_isCompact_forall_eventuallyEq_capped c
    (f := fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x)
    (g := fun z x ↦ cappedExchangePerturbation H L 0
      (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x) (R := 2)
    (fun z _ hz ↦ funext fun x ↦ by
      have hpos : 0 < (positiveEndCoord one z).1 := by linarith
      rw [exchangeMap_eq_self_of_pos (q := one) (by decide) hpos]
      exact cappedExchangePerturbation_eq_member_zero (by linarith) hc₀ hc₁ hpos x)
    (fun z hz ↦ funext fun x ↦ by
      have h1 : 1 < (positiveEndCoord inf z).1 := by linarith
      rw [exchangeMap_neg_add_eq hcabs h1]
      exact cappedExchangePerturbation_add_eq_member_zero hL hc₀ hc₁ h1 x)
  exact ⟨K, hK, hKU, fun v z hz ↦
    funext fun x ↦ DFunLike.congr_fun (congrFun (hKeq z hz.1 hz.2).eq_of_nhds x) v⟩

/-- *The cut-off translates of the member $`0` along the capped exchange family.* Under the
hypotheses of {name}`isFredholm_comp_exchangeMap_cappedExchangePerturbation`, with {lean}`J` tame,
the perturbation $`K_0` read through $`\psi_c` agrees with $`K_c` off a compact part of the capped
surface. So the structures, the perturbation and the map of the member $`0` read through $`\psi_c`
give a Fredholm operator, with the index of the operator of $`(J \circ \psi_c, K_c)` along
$`u \circ \psi_c`, whose coefficient field on conformal jets is essentially bounded. -/
private theorem isFredholm_and_memLp_comp_exchangeMap_capped
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hJc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) (x inf) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight
        (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x Complex.I)
      (fun z ↦ u (exchangeMap (-c) z))).IsFredholm ∧
    MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x Complex.I)
      (fun z ↦ u (exchangeMap (-c) z))) ∞
      (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}) ∧
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight
        (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x Complex.I)
      (fun z ↦ u (exchangeMap (-c) z))).index =
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight
          (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (fun z ↦ u (exchangeMap (-c) z))).index := by
  have hFred := isFredholm_comp_exchangeMap_cappedExchangePerturbation ω hH hHs hL hc₀ hc₁ hX hx hnd
    hJe hJex hJeq hJeq_inf hJ hu hJc hF hF_inf hux hux_inf hδ hδ_inf
  obtain ⟨hJeq', hJeq'_inf, hJ₃, hu₃, hJc', hF', hF'_inf, hux', hux'_inf, hδ', hδ'_inf⟩ :=
    ω.fredholmData_comp_exchangeMap_capped (by linarith) hc₀ hc₁ hJeq hJeq_inf hJ hu hJc hF hF_inf
      hux hux_inf hδ hδ_inf
  obtain ⟨K, hK, hKU, hKeq⟩ :=
    exists_isCompact_eqOn_cappedExchangePerturbation_comp_exchangeMap H (L := L) (by linarith)
      hc₀ hc₁
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hJe₁ (q : Puncture) (hq : q ≠ zero) := (hJe q hq).of_le one_le_two
  have hJ' (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    (hJ₃ z hz).of_le (m := 1) (by norm_num)
  have hu' (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    (hu₃ z hz).of_le (m := 1) (by norm_num)
  have hKs (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) (v : ℂ) : ContDiffAt ℝ 2
      (uncurry fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x v)
      (z, u (exchangeMap (-c) z)) :=
    contDiffAt_comp_exchangeMap_prod (contDiffAt_uncurry_cappedExchangePerturbation hH hHs₂ hL 0
      (equivRealProdCLM_symm_exchangeMap_neg_ne_one hc₀ hc₁ hz) _ v)
  have hxc (q : Puncture) (hq : q ≠ zero) : ContinuousOn (x q) (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hx q hq t).continuousAt).continuousOn
  refine ⟨(ω.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_data hH hHs₂ hL hc₀ hc₁
      hX hx hnd hJe₁ hJex hJeq' hJeq'_inf hJ' hu' hJc' hF' hF'_inf hux' hux'_inf hδ' hδ'_inf hK hKU
      (fun _ _ ↦ rfl) (hKeq 1) (hKeq Complex.I) (fun z y ↦ hJt _ y) (fun z y ↦ hJt _ y) hJ' hJc'
      (fun z hz ↦ hKs z hz 1) (fun z hz ↦ hKs z hz Complex.I)).2 hFred,
    ω.memLp_floerConformalJetCoeff_of_cappedExchange_data hH hHs₂ hL hc₀ hc₁ hxc hJe₁ hJeq'
      hJeq'_inf hu' hF' hF'_inf hux' hux'_inf hδ' hδ'_inf hK hKU (fun _ _ ↦ rfl) (hKeq 1)
      (hKeq Complex.I) hJ' (fun z hz ↦ hKs z hz 1) (fun z hz ↦ hKs z hz Complex.I),
    ω.index_floerConformalSobolevOperator_eq_of_cappedExchange_data hH hHs₂ hL hc₀ hc₁ hX hx hnd
      hJe₁ hJex hJeq' hJeq'_inf hJ' hu' hJc' hF' hF'_inf hux' hux'_inf hδ' hδ'_inf hK hKU
      (fun _ _ ↦ rfl) (hKeq 1) (hKeq Complex.I) (fun z y ↦ hJt _ y) (fun z y ↦ hJt _ y) hJ' hJc'
      (fun z hz ↦ hKs z hz 1) (fun z hz ↦ hKs z hz Complex.I) hFred⟩

/-- *Far out on the output end the cut-off translates are uniformly close.* Let {lean}`J` be the end
structures $`J_{\infty}(t)` beyond the height {lean}`R₁` of the output end, where {lean}`u` solves
the Floer equation of the member $`0` of the capped exchange family and converges uniformly to the
orbit $`x_{\infty}` of period one, with slice defects tending uniformly to zero. For every
$`\varepsilon > 0` there is a height $`T` beyond which, for every $`|c| \le 1`, the coefficient
field on conformal jets of the translates by $`c` of {lean}`J`, $`K_0` and {lean}`u`, for the
cylindrical weight of the capped surface, is within {lean}`ε` of that of {lean}`J`, $`K_0` and
{lean}`u`. There the weight is the cylindrical weight of the pair of pants
({name}`exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le`). -/
private theorem exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le_capped
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {L : ℝ} (hL : 2 ≤ L)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je ζ.2)
    {u : ℝ × ℝ → V}
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → DifferentiableAt ℝ u z)
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hxc : Continuous x) (hxp : Periodic x 1)
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) x atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ c : ℝ, |c| ≤ 1 → ∀ z : ℝ × ℝ, T < (positiveEndCoord inf z).1 →
      ‖ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J (z - (c, 0)) y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L 0
            (Complex.equivRealProdCLM.symm (z - (c, 0))) x 1)
          (fun z x ↦ cappedExchangePerturbation H L 0
            (Complex.equivRealProdCLM.symm (z - (c, 0))) x Complex.I)
          (fun z ↦ u (z - (c, 0))) z -
        ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z‖ ≤ ε := by
  have hco {ζ : ℝ × ℝ} (h : max R₁ 2 ≤ ζ.1) :
      max R₁ 2 ≤ (positiveEndCoord inf (positiveEndChart inf ζ)).1 := by
    rw [fst_positiveEndCoord_positiveEndChart]; exact h
  have hR₁ := le_max_left R₁ 2
  have hR₂ := le_max_right R₁ 2
  obtain ⟨T, hT⟩ := ω.exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le hH hHs hJe
    (R₁ := max R₁ 2) (fun ζ hζ ↦ hJeq ζ (hR₁.trans hζ))
    (Ks := fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
      Complex.I)
    (fun ζ hζ ↦ ⟨funext fun x ↦ DFunLike.congr_fun
        (cappedExchangePerturbation_zero_eq_pairOfPantsPerturbation hL
          (by linarith [hco hζ]) x) 1,
      funext fun x ↦ DFunLike.congr_fun
        (cappedExchangePerturbation_zero_eq_pairOfPantsPerturbation hL
          (by linarith [hco hζ]) x) Complex.I⟩)
    (fun ζ hζ ↦ hu _ (mem_thricePuncturedSphereReal_iff.1
      (positiveEndChart_mem_thricePuncturedSphereReal (by linarith))).2)
    (fun ζ hζ ↦ hF_inf _ (hR₁.trans (hco hζ))) hxc hxp hux_inf hδ_inf hε
  -- Beyond the height `1` of the output end the two weights agree.
  refine ⟨max T 1, fun c hc z hz ↦ ?_⟩
  have hw : cappedCylindricalWeight z = cylindricalWeight z :=
    cappedCylindricalWeight_eq_cylindricalWeight (by
      linarith [eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf ((le_max_right T 1).trans_lt hz)])
  rw [ω.floerConformalJetCoeff_congr_weight _ _ _ _ hw,
    ω.floerConformalJetCoeff_congr_weight _ _ _ _ hw]
  exact hT c hc z ((le_max_left T 1).trans_lt hz)

/-- *The cut-off translates of the member $`0` form a continuous family.* Under the hypotheses of
{name}`isFredholm_and_memLp_comp_exchangeMap_capped`, with the end orbit $`x_{\infty}` of period
one, the linearized operators of the structures {lean}`J`, the perturbation $`K_0` and the map
{lean}`u` read through the cut-off translations $`\psi_c` depend continuously on $`c \in [0, 1]` in
operator norm ({name}`continuousOn_floerConformalSobolevOperator_comp_exchangeMap_of_memLp`): far
out on the output end their coefficient fields are, uniformly in $`c`, close to the coefficient
field of the member $`0` ({name}`exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le_capped`).
-/
private theorem continuousOn_floerConformalSobolevOperator_comp_exchangeMap_capped
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L : ℝ} (hL : 4 < L)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : Periodic (x inf) 1)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hJc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) (x inf) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) :
    ContinuousOn (fun c ↦ (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight
          (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L 0
          (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0
          (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x Complex.I)
        (fun z ↦ u (exchangeMap (-c) z)))) (Icc 0 1) := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  refine ω.continuousOn_floerConformalSobolevOperator_comp_exchangeMap_of_memLp
    isWeight_cappedCylindricalWeight
    (fun z hz3 h ↦ by rw [h, norm_one] at hz3; norm_num at hz3)
    (fun c hcabs z hz ↦ equivRealProdCLM_symm_exchangeMap_ne_one (by rwa [abs_neg]) hz)
    (fun z hz ↦ (hJ z hz).of_le (by norm_num))
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs₂ hL 0 hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs₂ hL 0 hz (u z) Complex.I)
    (fun z hz ↦ (hu z hz).of_le (by norm_num))
    (fun c hcI ↦ (isFredholm_and_memLp_comp_exchangeMap_capped ω hH hHs hL hcI.1 hcI.2 hX hx hnd
      hJe hJex hJeq hJeq_inf hJ hu hJc hJt hF hF_inf hux hux_inf hδ hδ_inf).2.1) fun ε hε ↦ ?_
  -- Far out on the output end the fields are, uniformly in `c`, close to the field at `0`.
  exact ω.exists_forall_norm_floerConformalJetCoeff_comp_sub_sub_le_capped hH
    (hHs₂ inf) (by linarith) ((hJe inf (by decide)).of_le one_le_two) hJeq_inf
    (fun z hz ↦ (hu z hz).differentiableAt (by norm_num)) hF_inf
    (continuous_iff_continuousAt.2 fun t ↦ (hx inf (by decide) t).continuousAt) hxp hux_inf hδ_inf
    hε

/-- *The index is constant along the cut-off translates of the member $`0`.* Under the hypotheses of
{name}`continuousOn_floerConformalSobolevOperator_comp_exchangeMap_capped`, for $`0 \le c \le 1` the
linearized operator of the structures {lean}`J`, the perturbation $`K_0` and the map {lean}`u` read
through the cut-off translation $`\psi_c` has the index of the linearized operator of the member
$`0` itself: the family is continuous and Fredholm over $`[0, 1]`, and $`\psi_0` is the identity. -/
private theorem index_floerConformalSobolevOperator_comp_exchangeMap_capped
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L : ℝ} (hL : 4 < L)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : Periodic (x inf) 1)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hJc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) (x inf) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight
        (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x 1)
      (fun z x ↦ cappedExchangePerturbation H L 0
        (Complex.equivRealProdCLM.symm (exchangeMap (-c) z)) x Complex.I)
      (fun z ↦ u (exchangeMap (-c) z))).index =
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).index := by
  have h := (continuousOn_floerConformalSobolevOperator_comp_exchangeMap_capped ω hH hHs hL hX hx
    hxp hnd hJe hJex hJeq hJeq_inf hJ hu hJc hJt hF hF_inf hux hux_inf hδ
      hδ_inf).index_eq_of_isPreconnected
    (fun c hcI ↦ (isFredholm_and_memLp_comp_exchangeMap_capped ω hH hHs hL hcI.1 hcI.2 hX hx hnd
      hJe hJex hJeq hJeq_inf hJ hu hJc hJt hF hF_inf hux hux_inf hδ hδ_inf).1)
    isPreconnected_Icc ⟨hc₀, hc₁⟩ ⟨le_rfl, zero_le_one⟩
  simpa only [neg_zero, exchangeMap_zero, id] using h

/-- Structures {lean}`J₀` equal to the end structures $`J_q(t)` beyond the height {lean}`R₁` of the
two ends, read through the cut-off translation $`\psi_c`, agree beyond the height {lean}`max R₁ 2`
with structures {lean}`J₁` equal to $`J_q(t)` on the input end and on the output end recentred at
{lean}`c`, for $`0 \le c \le 1`. -/
private theorem eq_comp_exchangeMap_of_endData_capped {α : Type*} {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {Je : Puncture → ℝ → α} {J₀ J₁ : ℝ × ℝ → α} {R₁ : ℝ}
    (hJeq₀ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₀ (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq₀_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₀ (positiveEndChart inf ζ) = Je inf ζ.2)
    (hJeq₁ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₁ (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq₁_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₁ (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2) :
    (∀ z : ℝ × ℝ, max R₁ 2 ≤ (positiveEndCoord one z).1 → J₁ z = J₀ (exchangeMap (-c) z)) ∧
    ∀ z : ℝ × ℝ, max R₁ 2 ≤ (positiveEndCoord inf z).1 →
      J₁ (z + (c, 0)) = J₀ (exchangeMap (-c) (z + (c, 0))) := by
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hR₁ := le_max_left R₁ 2
  have hR₂ := le_max_right R₁ 2
  refine ⟨fun z hzR ↦ ?_, fun z hzR ↦ ?_⟩
  · have hpos : 0 < (positiveEndCoord one z).1 := by linarith
    have hz' := positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord hpos
    rw [exchangeMap_eq_self_of_pos (q := one) (by decide) hpos, ← hz',
      hJeq₁ _ (hR₁.trans hzR), hJeq₀ _ (hR₁.trans hzR)]
  · have h1 : 1 < (positiveEndCoord inf z).1 := by linarith
    have hz' := positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (zero_lt_one.trans h1)
    rw [exchangeMap_neg_add_eq hcabs h1, ← hz', hJeq₁_inf _ (hR₁.trans hzR),
      hJeq₀_inf _ (hR₁.trans hzR)]

/-- *Changing the structures at a member.* Under the hypotheses of
{name}`isFredholm_comp_exchangeMap_cappedExchangePerturbation`, with {lean}`J` tame, let {lean}`J₁`
be {lean}`ω`-tame structures, $`C^1` and {lean}`ω`-compatible on $`\mathbb{C} \setminus \{1\}`,
equal far out to $`J_q(t)` on the input end and on the output end recentred at {lean}`c`. Then
{lean}`J₁` agrees with $`J \circ \psi_c` off a compact part of the capped surface, so the linearized
operator of $`(J_1, K_c)` along $`u \circ \psi_c` is Fredholm, with the index of that of
$`(J \circ \psi_c, K_c)`. -/
private theorem isFredholm_and_index_eq_of_cappedExchange_structures
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hJc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hJt : ∀ z y, ω.Tames (J z y))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) (x inf) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1))
    {J₁ : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq₁ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₁ (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq₁_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₁ (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJ₁ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJ₁t : ∀ z y, ω.Tames (J₁ z y))
    (hJ₁c : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y, ω.Compatible (J₁ z y)) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (fun z ↦ u (exchangeMap (-c) z))).IsFredholm ∧
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      (fun z ↦ u (exchangeMap (-c) z))).index =
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight
          (fun z y ↦ (J (exchangeMap (-c) z) y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (fun z ↦ u (exchangeMap (-c) z))).index := by
  have hFred := isFredholm_comp_exchangeMap_cappedExchangePerturbation ω hH hHs hL hc₀ hc₁ hX hx hnd
    hJe hJex hJeq hJeq_inf hJ hu hJc hF hF_inf hux hux_inf hδ hδ_inf
  obtain ⟨hJeq', hJeq'_inf, hJ₃, hu₃, hJc', hF', hF'_inf, hux', hux'_inf, hδ', hδ'_inf⟩ :=
    ω.fredholmData_comp_exchangeMap_capped (by linarith) hc₀ hc₁ hJeq hJeq_inf hJ hu hJc hF hF_inf
      hux hux_inf hδ hδ_inf
  obtain ⟨hJJ, hJJ_inf⟩ :=
    eq_comp_exchangeMap_of_endData_capped hc₀ hc₁ hJeq hJeq_inf hJeq₁ hJeq₁_inf
  obtain ⟨KJ, hKJ, hKJU, hKJeq⟩ := exists_isCompact_forall_eventuallyEq_capped c
    (f := fun z ↦ J (exchangeMap (-c) z)) (g := J₁) (R := max R₁ 2)
    (fun z _ hzR ↦ (hJJ z hzR).symm) fun z hzR ↦ (hJJ_inf z hzR).symm
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hKs (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) (v : ℂ) :=
    contDiffAt_uncurry_cappedExchangePerturbation hH hHs₂ hL c hz (u (exchangeMap (-c) z)) v
  have hJe₁ (q : Puncture) (hq : q ≠ zero) := (hJe q hq).of_le one_le_two
  have hJ' (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    (hJ₃ z hz).of_le (m := 1) (by norm_num)
  have hu' (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    (hu₃ z hz).of_le (m := 1) (by norm_num)
  have hKJeq' (z : ℝ × ℝ) (hz : z ∈ {z | Complex.equivRealProdCLM.symm z ≠ 1} \ KJ) :
      J (exchangeMap (-c) z) = J₁ z :=
    (hKJeq z hz.1 hz.2).eq_of_nhds
  exact ⟨(ω.isFredholm_floerConformalSobolevOperator_iff_of_cappedExchange_data hH hHs₂ hL hc₀ hc₁
      hX hx hnd hJe₁ hJex (J := fun z ↦ J (exchangeMap (-c) z)) hJeq' hJeq'_inf hJ' hu' hJc' hF'
      hF'_inf hux' hux'_inf hδ' hδ'_inf hKJ hKJU hKJeq' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z y ↦ hJt _ y) hJ₁t (fun z hz ↦ hJ₁ z hz _) (fun z hz ↦ hJ₁c z hz _)
      (fun z hz ↦ hKs z hz 1) (fun z hz ↦ hKs z hz Complex.I)).2 hFred,
    ω.index_floerConformalSobolevOperator_eq_of_cappedExchange_data hH hHs₂ hL hc₀ hc₁ hX hx hnd
      hJe₁ hJex (J := fun z ↦ J (exchangeMap (-c) z)) hJeq' hJeq'_inf hJ' hu' hJc' hF' hF'_inf
      hux' hux'_inf hδ' hδ'_inf hKJ hKJU hKJeq' (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun z y ↦ hJt _ y) hJ₁t (fun z hz ↦ hJ₁ z hz _) (fun z hz ↦ hJ₁c z hz _)
      (fun z hz ↦ hKs z hz 1) (fun z hz ↦ hKs z hz Complex.I) hFred⟩

/-- *The index is constant along the input-exchange family capped at $`0`.* Let {lean}`V` be a
finite-dimensional real inner product space with a symplectic form {lean}`ω`, let $`H_q` be jointly
$`C^4` period-one Hamiltonians, let $`L > 4` and $`0 \le c \le 1`. On the input end at $`1` and on
the output end, let the positive end Hamiltonians $`H'_q` have globally Lipschitz suspended vector
fields, and let $`x_q` be orbits of $`H'_q` starting at nondegenerate fixed points of the time-one
maps, the output orbit of period one.

* Let {lean}`J₀` be {lean}`ω`-tame structures on $`\mathbb{C} \setminus \{1\}` which, far out on the
  input end at $`1` and on the output end, are $`C^2` families $`J_q(t)` compatible along $`x_q`,
  and let {lean}`u₀` be a map, $`C^3` together with {lean}`J₀` along it on
  $`\mathbb{C} \setminus \{1\}`, with {lean}`J₀` compatible along {lean}`u₀`, which solves the Floer
  equation of the member $`0` of the family far out on the two ends, converges there uniformly to
  the orbits $`x_q`, and whose slice defects tend uniformly to zero.
* Let {lean}`J₁` be {lean}`ω`-tame structures, $`C^1` and {lean}`ω`-compatible on
  $`\mathbb{C} \setminus \{1\}`, equal far out to $`J_q(t)` on the input end and on the output end
  recentred at {lean}`c`, and let {lean}`u₁` be a $`C^1` map on $`\mathbb{C} \setminus \{1\}` equal
  far out to {lean}`u₀` on the input end and to its translate $`z \mapsto u_0(z - c)` on the output
  end.

Then the realization
$`D_{u_1} : W^{1,2}_0(\mathbb{C} \setminus \{1\}, V) \to L^2(\mathbb{C} \setminus \{1\}, V)` of the
linearized Floer operator of $`(J_1, K_c)`, for the member $`K_c` =
{name}`TauCeti.Floer.cappedExchangePerturbation` applied to $`H`, $`L` and $`c` of the
input-exchange family capped at $`0` and the cylindrical weight of the capped surface, has the index
of the realization $`D_{u_0}` of the linearized Floer operator of $`(J_0, K_0)`.

Reading $`(J_0, K_0, u_0)` through translations $`\psi_c` of the domain by $`-c`, cut off to the
identity on the disc $`|z| \le 3`, gives data and maps with the end data of the members of the
family. Their linearized operators are Fredholm and depend continuously on {lean}`c` in operator
norm, so they all have the index of the member $`0`; at each member the data and the map over the
core do not change the index ({name}`index_floerConformalSobolevOperator_eq_of_cappedExchange_data`,
{name}`index_floerConformalSobolevOperator_eq_of_cappedExchange_map`). -/
theorem index_floerConformalSobolevOperator_cappedExchangePerturbation_eq_of_translate
    (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : Periodic (x inf) 1)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    {J₀ J₁ : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq₀ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₀ (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq₀_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₀ (positiveEndChart inf ζ) = Je inf ζ.2)
    {u₀ : ℝ × ℝ → V}
    (hJ₀ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J₀ p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u₀ z))
    (hu₀ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u₀ z)
    (hJ₀c : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J₀ z (u₀ z)))
    (hJ₀t : ∀ z y, ω.Tames (J₀ z y))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀ z (u₀ z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u₀ z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀ z (u₀ z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u₀ z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u₀ (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u₀ (positiveEndChart inf (s, t))) (x inf) atTop
      (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u₀ ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (u₀ ∘ positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1))
    (hJeq₁ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₁ (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq₁_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J₁ (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    (hJ₁ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJ₁t : ∀ z y, ω.Tames (J₁ z y))
    (hJ₁c : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ∀ y, ω.Compatible (J₁ z y))
    {u₁ : ℝ × ℝ → V} (hu₁ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u₁ z)
    (huu : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 → u₁ z = u₀ z)
    (huu_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 → u₁ (z + (c, 0)) = u₀ z) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight
      (fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u₁).index =
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight
        (fun z y ↦ (J₀ z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 0 (Complex.equivRealProdCLM.symm z) x
          Complex.I) u₀).index := by
  have hcabs : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hR₁ := le_max_left R₁ 2
  have hR₂ := le_max_right R₁ 2
  obtain ⟨-, -, hidx⟩ := isFredholm_and_memLp_comp_exchangeMap_capped ω hH hHs hL hc₀ hc₁ hX hx
    hnd hJe hJex hJeq₀ hJeq₀_inf hJ₀ hu₀ hJ₀c hJ₀t hF hF_inf hux hux_inf hδ hδ_inf
  obtain ⟨hFred₁, hidx₁⟩ := isFredholm_and_index_eq_of_cappedExchange_structures ω hH hHs hL hc₀
    hc₁ hX hx hnd hJe hJex hJeq₀ hJeq₀_inf hJ₀ hu₀ hJ₀c hJ₀t hF hF_inf hux hux_inf hδ hδ_inf hJeq₁
    hJeq₁_inf hJ₁ hJ₁t hJ₁c
  -- Far out `u₀ ∘ ψ_c` solves the Floer equation of `(J₁, K_c)`, and `u₁` agrees with it.
  obtain ⟨-, -, -, hu', -, hF', hF'_inf, hux', hux'_inf, hδ', hδ'_inf⟩ :=
    ω.fredholmData_comp_exchangeMap_capped (by linarith) hc₀ hc₁ hJeq₀ hJeq₀_inf hJ₀ hu₀ hJ₀c hF
      hF_inf hux hux_inf hδ hδ_inf
  obtain ⟨hJJ, hJJ_inf⟩ :=
    eq_comp_exchangeMap_of_endData_capped hc₀ hc₁ hJeq₀ hJeq₀_inf hJeq₁ hJeq₁_inf
  obtain ⟨Ku, hKu, hKuU, hKueq⟩ := exists_isCompact_forall_eventuallyEq_capped c
    (f := u₁) (g := fun z ↦ u₀ (exchangeMap (-c) z)) (R := max R₁ 2)
    (fun z hz hzR ↦ by
      rw [huu z hz (hR₁.trans hzR), exchangeMap_eq_self_of_pos (q := one) (by decide)
        (by linarith)])
    fun z hzR ↦ by rw [huu_inf z (hR₁.trans hzR), exchangeMap_neg_add_eq hcabs (by linarith)]
  -- Change the map from `u₁` to `u₀ ∘ ψ_c`, then the structures from `J₁` to `J₀ ∘ ψ_c`, the
  -- perturbation from `K_c` to `K_0 ∘ ψ_c`, and finally deform along the family.
  rw [ω.index_floerConformalSobolevOperator_eq_of_cappedExchange_map hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁ hX hx hnd
      (fun q hq ↦ (hJe q hq).of_le one_le_two) hJex (J := J₁) (R₁ := max R₁ 2)
      (fun ζ hζ ↦ hJeq₁ ζ (hR₁.trans hζ)) (fun ζ hζ ↦ hJeq₁_inf ζ (hR₁.trans hζ)) hKu hKuU
      (u := fun z ↦ u₀ (exchangeMap (-c) z)) (u' := u₁) (fun z hz y _ ↦ hJ₁ z hz y)
      (fun z hz ↦ (hu' z hz).of_le (by norm_num)) (fun z hz ↦ hu₁ z (hKuU hz))
      (fun z hz y _ ↦ hJ₁c z hz y) hKueq (fun z hz hzR ↦ hJJ z hzR ▸ hF' z hz hzR)
      (fun z hzR ↦ hJJ_inf z hzR ▸ hF'_inf z hzR) hux' hux'_inf hδ' hδ'_inf hFred₁,
    hidx₁, ← hidx]
  exact index_floerConformalSobolevOperator_comp_exchangeMap_capped ω hH hHs hL hX hx hxp hnd hJe
    hJex hJeq₀ hJeq₀_inf hJ₀ hu₀ hJ₀c hJ₀t hF hF_inf hux hux_inf hδ hδ_inf hc₀ hc₁

end TauCeti.SymplecticForm
