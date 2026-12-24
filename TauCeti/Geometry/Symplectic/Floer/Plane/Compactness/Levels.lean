/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit
import scripts.DocRoles

set_option doc.verso true

/-!
# Breaking PSS planes in a closed manifold converge to a chain of levels along their end

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, such as a closed symplectic
manifold, and let $`K` be the perturbation {name}`TauCeti.Floer.PSSPlane.perturbation` of a PSS
plane $`p` with end sign $`\varepsilon`, given by a period-one Hamiltonian $`H`. The
Piunikhin–Salamon–Schwarz maps, and the unit cycle of the pair-of-pants product, count solutions
$`u : \mathbb{C} \to M` of $`(du - X_K)^{0,1} = 0` which converge along the end to a one-periodic
orbit $`x_1` of the end Hamiltonian $`\varepsilon H(\varepsilon t)`. A sequence $`u_k` of such
solutions with bounded energy converges, off finitely many bubbling points, to a solution $`v` on
the plane, which converges along the end to an orbit $`x_0`
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.LimitOrbit`), and read along
the end at any heights tending to infinity it converges to a Floer cylinder of the end data
({module}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Breaking`). This file assembles all
the Floer cylinders that break off along the end into one chain of levels from $`x_0` to $`x_1`.

Read the end in the coordinates $`\ell(s, t) = \exp(2\pi (s + i t))` of the positive plane, in which
the perturbation is $`\varepsilon H(\varepsilon t) dt` far out on the end for both signs
$`\varepsilon` ({name}`TauCeti.Floer.PSSPlane.perturbation_eq_positive`). Beyond the height
$`\max T_0 2`, where the structures are a family $`J_{\infty}(t)`, the readings
$`u_k \circ \mathcal{l}` are Floer half-cylinders of these end data, with energy at most that of
$`u_k` (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive)}`isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive`).
The multi-level breaking of Floer half-cylinders along their end,
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi`,
therefore applies to the readings, with constants that depend only on the end data. Along a
subsequence there are finitely many heights $`\sigma i n`, escaping along the end and drifting
apart, at which the energy concentrates, while every window far from the base and from all the
heights carries less than a fixed energy $`\delta`. The translates of the readings at the heights
converge, off finitely many bubbling points, to levels $`v_i` running between orbits
$`\gamma 0, \ldots, \gamma m = x_1`, and the chain starts at the end orbit of any limit of the
solutions on the plane, so $`\gamma 0 = x_0` (in the same namespace,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_comp_realChart_positive)}`exists_pos_forall_exists_strictMono_levels_comp_realChart_positive`).

So, up to the bubbles, a sequence of PSS planes with a fixed asymptotic orbit breaks into the limit
plane followed by the chain of levels: a plane and Floer cylinders, the broken configurations at
the ends of the one-dimensional moduli spaces of PSS planes, whose counts give the chain map
property of the PSS maps and the closedness of the unit cycle. The bubbles at the bubbling
points, and the accounting of the energy of the necks between the plane and the levels, are not
treated here.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_comp_realChart_positive)}`exists_pos_forall_exists_strictMono_levels_comp_realChart_positive`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`: the multi-level breaking limit
  along the end of PSS planes in a closed manifold.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Chapter 12
  (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- *Breaking PSS planes in a closed manifold converge to a chain of levels along their end.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`p` be a PSS plane
with end sign $`\varepsilon`, {lean}`H` a period-one Hamiltonian which is $`C^4` on
$`\mathbb{R} \times M`, with every one-periodic orbit of the end Hamiltonian
$`\varepsilon H(\varepsilon t)` nondegenerate, and $`J(z, x)` structures on the tangent spaces of
{lean}`M` which are cylindrical far out on the end, $`J(\mathcal{l}(s, t), x) = J_{\infty}(t, x)`
for $`s \ge T_0`, where $`\mathcal{l}` is the end lift of the positive plane in real coordinates,
for structures $`J_{\infty}(t, x)` tamed by {lean}`ω` which are $`C^3` read in the chart at every
point of {lean}`M`. Let $`e : M \to F` be an injective $`C^1` map with injective differential into a
finite-dimensional normed space, such as the Whitney embedding. Then there are $`\delta > 0`,
$`L > 0` and $`\kappa > 0` with the following property.

Let $`u_k` be smooth solutions on the plane of the Floer equation for $`J(z, u)` and the
perturbation of {lean}`p` given by {lean}`H`, with energy at most $`E \ge 0`, whose readings
$`u_k(\mathcal{l}(s, 0))` converge, measured through {lean}`e`, to a one-periodic orbit $`x_1` of
$`\varepsilon H(\varepsilon t)` as $`s \to \infty`. Write $`b = \max T_0 2 + 1`. Then along a
subsequence $`\varphi` there are heights $`\sigma i n`, $`i < m`, such that:

* the heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j`, and escape along the
  end, $`\sigma i n \to \infty`, all of them above $`b`;
* at every height the energy concentrates: the window $`(\sigma i n, \sigma i n + L)` of the reading
  $`u_{\varphi n} \circ \mathcal{l}` carries energy at least $`\delta` for the end datum
  $`\varepsilon H(\varepsilon t) dt`;
* away from the heights and from the base no energy concentrates: for some $`D`, every window
  $`(s, s + L)` of $`u_{\varphi n} \circ \mathcal{l}` with $`s \ge b + D` and $`s` more than $`D`
  from every height carries energy less than $`\delta`;

and there are one-periodic orbits $`\gamma 0, \gamma 1, \ldots, \gamma m = x_1` of
$`\varepsilon H(\varepsilon t)`, finite sets $`Z_i` of the strip $`\mathbb{R} \times [0, 1)` with
$`\#(Z_i) \cdot \kappa \le E`, and levels $`v_i` of period one in $`t` such that, writing $`G_i` for
the complement of the translates $`Z_i + (0, n)`:

* $`v_i` is $`C^1` on $`G_i` and solves there the Floer equation of
  $`\varepsilon H(\varepsilon t) dt` and $`J_{\infty}(t)`;
* the translated readings $`z \mapsto u_{\varphi n}(\mathcal{l}(z + (\sigma i n, 0)))` converge to
  $`v_i` on $`G_i`, locally uniformly after applying {lean}`e`;
* the energy density of $`v_i` is integrable over the strip, with energy at most {lean}`E`;
* the loops $`t \mapsto v i (s, t)` converge to $`\gamma i` as $`s \to -\infty` and to
  $`\gamma (i + 1)` as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying
  {lean}`e`;
* the chain starts at the end orbit of the limit on the plane: along every further subsequence
  $`\chi`, if the solutions $`u_{\varphi(\chi(n))}` converge at the points $`\mathcal{l}(s, 0)`, for
  all large $`s`, to a map $`v` on the plane whose readings $`v(\mathcal{l}(s, 0))` converge to a
  one-periodic orbit $`x` of $`\varepsilon H(\varepsilon t)` as $`s \to \infty`, measured through
  {lean}`e`, then $`\gamma 0 = x`.

With no heights, $`\gamma 0 = x_1`: no Floer cylinder breaks off, and the limit plane converges to
the orbit $`x_1` of the solutions. -/
theorem exists_pos_forall_exists_strictMono_levels_comp_realChart_positive
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ L > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart positive.cylindricalEndLift (s, 0)))) atTop
        (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + L) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
            (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + L) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
              (fun z ↦ u (φ n) (realChart positive.cylindricalEndLift z)) z) <
              ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦
                u (φ n) (realChart positive.cylindricalEndLift (z + (σ i n, 0))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w x ↦ p.endSign * H (p.endSign * w.2) x) (v i) y ≤ E ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto
              (fun n ↦ e (u (φ (χ n)) (realChart positive.cylindricalEndLift (s, 0)))) atTop
              (𝓝 (e (v (realChart positive.cylindricalEndLift (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1 →
            Tendsto (fun s ↦ e (v (realChart positive.cylindricalEndLift (s, 0)))) atTop
              (𝓝 (e (x 0))) → γ 0 = x := by
  -- The end datum `ε H(ε t) dt`, as a Hamiltonian on the cylinder.
  have hHs' := contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs
  -- The end structures have period one, since the end lift does.
  have hJper : Periodic Jend 1 := fun t ↦ funext fun x ↦ by
    rw [← hJ T₀ (t + 1) x le_rfl, ← hJ T₀ t x le_rfl, realChart_cylindricalEndLift_add_one]
  -- The multi-level breaking of Floer half-cylinders of the end data.
  obtain ⟨δ, hδ, L, hL, κ, hκ, hlev⟩ := hω.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi
    hHs' (p.periodic_endSign_mul hH) hJend hJper he he_inj hde hJt hnd
  refine ⟨δ, hδ, L, hL, κ, hκ, fun u E hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  rw [perturbation_eq_positive p H] at hfl hE
  -- The readings `uₖ ∘ ℓ` solve the Floer equation of the end data on the half-cylinder
  -- `s ≥ max T₀ 2 + 1`, with energy at most `E` over the half-strip.
  have hend (k : ℕ) := isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive hω
    (p.periodic_endSign_mul hH) (hHs'.of_le (by norm_num)) hJ hJt
    ((hu k).of_le (WithTop.coe_le_coe.2 le_top)) (hfl k) hE0 (hE k)
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hv, hstart⟩ :=
    hlev (a := max T₀ 2) (b := max T₀ 2 + 1)
      (u := fun k z ↦ u k (realChart positive.cylindricalEndLift z)) (lt_add_one _)
      (fun k ↦ ((hu k).comp
        (contDiff_realChart positive.contDiff_cylindricalEndLift).contMDiff).contMDiffOn)
      (fun k s t ↦ by simp only [realChart_cylindricalEndLift_add_one])
      (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) (fun k ↦ (hend k).2.2) hx₁ hux₁
  -- The chain starts at the end orbit of a limit on the plane, read in the end lift.
  exact ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hv,
    fun χ hχ w hw x hx hwx ↦ hstart hχ (g := w ∘ realChart positive.cylindricalEndLift) hw hx hwx⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
