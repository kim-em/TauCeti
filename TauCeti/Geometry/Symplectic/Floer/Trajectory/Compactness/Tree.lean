/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.MetricSpace.Pseudo.Prod
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# A bubble tree at every bubbling point of Floer cylinders in a closed manifold

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, such as a closed symplectic
manifold. Floer cylinders are counted by the Floer differential, and they are the levels that break
off along the ends of pairs of pants, of PSS planes and of their families, where they appear as
limits of the solutions read on the necks at heights moving with the neck length. Gromov–Floer
compactness for Floer solutions of bounded energy on bands $`\sigma_k \le s \le \tau_k` of the
cylinder, with $`\sigma_k \to -\infty` and $`\tau_k \to \infty` and Floer data of period one in $`t`
and independent of $`s` near both ends, gives a subsequence converging off the translates
$`Z + (0, n)` of a finite set $`Z` of bubbling points in the strip $`\mathbb{R} \times [0, 1)`, to a
solution $`v` on the whole cylinder off those translates, and a mass $`m z \ge \delta` lost at every
$`z \in Z`, with $`\int_{\mathbb{R} \times [0, 1)} \rho(v) + \sum m z \le E_0` (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`,
in {module}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity`).

This file proves that, when every frozen structure $`J(z, \cdot)` is a smooth almost complex
structure, a further subsequence carries at every bubbling point $`z \in Z` a bubble tree of mass
$`m z` ({name}`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure $`J(z, \cdot)` frozen at $`z`:
a finite tree of $`J(z, \cdot)`-holomorphic spheres of finite area, found by rescaling the solutions
at $`z` level by level, with a mass gap. The mass of the tree at $`z` is the mass $`m z` that the
energy theorem finds lost there, and the tree is built from its concentration at $`z`. As recorded
in {module}`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`, a bubble tree does not record that no
energy is lost on the necks between its levels, so the energy identity, that the areas of the
spheres of the tree add up to $`m z`, is not proved here. All names below are in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc)}`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc`:
  solutions on the bands $`\sigma_k \le s \le \tau_k`, as on the necks of a neck-stretching family
  read at moving heights.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends)}`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends`:
  solutions on the whole cylinder, such as continuation cylinders.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_cylindrical)}`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_cylindrical`:
  Floer cylinders, for the data $`H_t dt` and $`J_t`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical)}`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical`:
  solutions of the data $`H_t dt` and $`J_t` on a half-cylinder $`s \ge a`, read at heights
  $`\sigma_k \to \infty`, as the levels breaking off the positive end of a continuation cylinder
  are.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical)}`exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical`:
  a chain of levels read at heights along such a half-cylinder, extracted again with a bubble tree
  at every bubbling point of every level, along one subsequence and between the same orbits.

The convergence, the masses and the trees all pass to a further subsequence
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp)}`tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp`).

The trees are those of
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff)}`exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff`,
in the same namespace (in {module}`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`), built on a
bounded open set about $`Z` of height two in $`t`. The solutions on the bands are solutions there
from some index on, and their energy densities, of period one in $`t`, are integrable there because
they are over one period. Chains of levels are extracted here with their trees along one
subsequence; they are attached, with the trees of the limit, to a continuation cylinder in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Tree`, and their
assembly into one stable limit configuration for the other Floer operations is not treated here.

The proof follows the one for Floer pairs of pants,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical`
(in the same namespace, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree`).

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

section OfEnds

variable {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Gromov–Floer compactness for Floer solutions on long necks in a closed manifold, with a bubble
tree at every bubbling point.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless
manifold {lean}`M`. Let $`K = K_s ds + K_t dt` have $`C^3` components and let $`J(z, x)` be almost
complex structures tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`, all of period one in
$`t` and independent of $`s` for $`s \le a` and for $`s \ge b`, with every frozen structure
$`J(z, \cdot)` a smooth almost complex structure. Let $`e : M \to F` be an injective $`C^1` map into
a normed space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the following
property.

Let $`\sigma_k \to -\infty` and $`\tau_k \to \infty`, and let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth maps of period one in $`t` which solve the
Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on the bands $`\sigma_k \le s \le \tau_k`,
with integrable Floer energy density over the rectangles $`[\sigma_k, \tau_k] \times [0, 1)` and
Floer energy over them at most $`E_0`. Then there are a subsequence $`\varphi`, a finite set $`Z` in
the strip $`\mathbb{R} \times [0, 1)` with $`\#Z \cdot \delta \le E_0`, a map $`v` of period one in
$`t` and masses $`m` such that, writing {lean}`G` for the complement of the translates $`Z + (0, n)`
of $`Z`,

* $`v` is $`C^1` on {lean}`G`, the solutions converge to it on {lean}`G` locally uniformly after
  applying {lean}`e`, and it solves the Floer equation there, with energy density integrable over
  the strip;
* every point $`z \in Z` carries a mass $`m z \ge \delta`: for small $`\varepsilon > 0` the energies
  of $`u_{\varphi n}` over $`B_{\varepsilon}(z)` converge to $`m z` plus the energy of $`v` over the
  punctured disc, and $`\int_{\mathbb{R} \times [0, 1)} \rho(v) + \sum m z \le E_0`;
* every point $`z \in Z` carries a bubble tree of mass $`m z` along $`u \circ \varphi`, for the
  smooth structure $`J_0 = J(z, \cdot)` frozen at $`z`, with a mass gap $`\eta > 0`
  ({name}`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling
  $`w \mapsto u_{\varphi n}(0 + 1 \cdot w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃σ τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (σ k) (τ k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Icc (σ k) (τ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (σ k) (τ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc
      hω hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun σ τ u E₀ hσ hτ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, -, -, hv, hvper, hconv, -, -, hvfl, hint_v, hδm, hm, hmE⟩ :=
    hacc hσ hτ hu hper hfl hint hE
  -- The trees are built on a bounded open set `U` about `Z`, of height two in `t`. From some
  -- index `N` on, `U` lies in the bands on which the solutions solve the Floer equation.
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  set U : Set (ℝ × ℝ) := ball 0 S ∩ univ ×ˢ Ioo (-1) 1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hσ.comp hφ.tendsto_atTop).eventually_ball_subset_Icc_prod
    (hτ.comp hφ.tendsto_atTop) (0 : ℝ × ℝ) S)
  have hUband (n : ℕ) : U ⊆ Icc (σ (φ (n + N))) (τ (φ (n + N))) ×ˢ Ico (0 - 1) (0 + 1) :=
    fun y hy ↦ ⟨(hN (n + N) (Nat.le_add_left N n) hy.1).1, by
      simpa using Ioo_subset_Ico_self hy.2.2⟩
  -- Energy densities of period one in `t` and integrable over one period are integrable on `U`.
  have hint_U {g : ℝ × ℝ → M} {T : Set ℝ} (hg : ∀ s t, g (s, t + 1) = g (s, t))
      (hgint : IntegrableOn (ω.floerEnergyDensity Ks Kt g) (T ×ˢ Ico 0 1))
      (hUT : U ⊆ T ×ˢ Ico (0 - 1) (0 + 1)) :
      IntegrableOn (ω.floerEnergyDensity Ks Kt g) U :=
    (integrableOn_prod_Ico_sub_add_of_periodic (μ := volume)
      (ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper hg)
      (by rwa [zero_add])).mono_set hUT
  -- One subsequence of the solutions from the index `N` on carries a tree at every point of `Z`.
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff hKs
    hKt hJ hJt he he_inj (isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo))
    (u := fun n ↦ u (φ (n + N))) (fun n ↦ (hu _).contMDiffOn)
    (fun n y hy ↦ hfl _ y (hUband n hy).1)
    (fun n ↦ hint_U (hper _) (hint _) (hUband n))
    (fun z hz ↦ ⟨hS hz, mem_univ _, by linarith [(hZ hz).2.1], (hZ hz).2.2⟩)
    (fun z _ ↦ hJ₀ z)
    ((hint_U hvper hint_v fun y hy ↦
      ⟨mem_univ _, by simpa using Ioo_subset_Ico_self hy.2.2⟩).mono_set sdiff_subset)
    (fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp (tendsto_add_atTop_nat N))
    fun z hz ↦ hδ.trans_le (hδm z hz)
  -- The subsequence along which everything holds.
  have hχN : StrictMono fun n ↦ χ n + N := fun _ _ h ↦ Nat.add_lt_add_right (hχ h) N
  exact ⟨φ ∘ fun n ↦ χ n + N, Z, v, m, hφ.comp hχN, hZ, hcard, hv, hvper,
    hconv.comp_tendsto hχN.tendsto_atTop, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχN.tendsto_atTop, hmE, htree⟩

/-- *Gromov–Floer compactness in a closed manifold for Floer data independent of $`s` near the ends,
with a bubble tree at every bubbling point.* Under the hypotheses of
{name}`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc`, there is a
threshold $`\delta > 0` with the following property. Let $`u_k : \mathbb{R} \times \mathbb{R} \to M`
be smooth solutions of the Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)`, of period one in
$`t`, with integrable Floer energy density over the strip $`\mathbb{R} \times [0, 1)` and Floer
energy over it at most $`E_0`, such as continuation cylinders. Then there are a subsequence
$`\varphi`, a finite set $`Z` of bubbling points in the strip with $`\#Z \cdot \delta \le E_0`, a
limit $`v` and masses $`m` with the conclusions of that theorem: $`v` is a solution of finite energy
off the translates of $`Z`, every $`z \in Z` carries a mass $`m z \ge \delta`, with
$`\int_{\mathbb{R} \times [0, 1)} \rho(v) + \sum m z \le E_0`, and a bubble tree of mass $`m z`
along $`u \circ \varphi`, for the smooth structure $`J(z, \cdot)` frozen at $`z`. -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc hω hKs hKt hJ
      hJt hJ₀ hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  -- Solutions on the whole cylinder are solutions on the bands `-k ≤ s ≤ k`.
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω hJt MeasurableSet.univ
    (subset_univ (Icc (-(k : ℝ)) k)) (fun z _ ↦ hfl k z) (hint k) (hE k)
  exact h1 (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    hu hper (fun k z _ ↦ hfl k z) (fun k ↦ (hband k).1) fun k ↦ (hband k).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- The convergence off the translates of a finite set {lean}`Z`, the masses at the points of
{lean}`Z` and the bubble trees there, as in
{name}`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends`, all pass to a
further subsequence $`w \circ \psi`. -/
theorem tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp
    {w : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {μ : ℝ × ℝ → ℝ}
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hball : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity Ks Kt (w n) y) atTop
      (𝓝 (μ z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    (htree : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
      ∃ η > 0, IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η w (fun _ ↦ 0) (fun _ ↦ 1) z (μ z))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (ψ n)) (e ∘ v) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity Ks Kt (w (ψ n)) y) atTop
      (𝓝 (μ z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
    ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
      ∃ η > 0, IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (w ∘ ψ) (fun _ ↦ 0) (fun _ ↦ 1) z
        (μ z) :=
  ⟨hconv.comp_tendsto hψ.tendsto_atTop,
    fun z hz ↦ (hball z hz).mono fun _ h ↦ h.comp hψ.tendsto_atTop,
    fun z hz ↦ (htree z hz).imp fun _ h ↦ ⟨h.1, h.2.imp fun _ h ↦ ⟨h.1, h.2.comp_strictMono hψ⟩⟩⟩

end OfEnds

section Cylindrical

variable {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *Gromov–Floer compactness for Floer cylinders in a closed manifold, with a bubble tree at every
bubbling point.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold
{lean}`M`, let {lean}`H` be a $`C^3` Hamiltonian of period one in time, and let $`J_t(x)` be almost
complex structures on the tangent spaces of {lean}`M`, of period one in $`t`, tamed by {lean}`ω` and
$`C^2` in the charts of {lean}`M`, with every frozen structure $`J_t` a smooth almost complex
structure. Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney
embedding. There is a threshold $`\delta > 0` with the following property. Let
$`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth solutions of the Floer equation
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0`, of period one in $`t`, with integrable
Floer energy density over the strip $`\mathbb{R} \times [0, 1)` and Floer energy over it at most
$`E_0`. Then there are a subsequence $`\varphi`, a finite set $`Z` of bubbling points in the strip
with $`\#Z \cdot \delta \le E_0`, a limit $`v` and masses $`m` such that $`v` is a Floer cylinder of
finite energy off the translates of $`Z`, every $`z \in Z` carries a mass $`m z \ge \delta`, with
$`\int_{\mathbb{R} \times [0, 1)} \rho(v) + \sum m z \le E_0`, and every $`z = (s, t) \in Z` carries
a bubble tree of mass $`m z` along $`u \circ \varphi`, for the smooth structure $`J_t` frozen at
$`z`, with a mass gap $`\eta > 0`. -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ z ↦ H z.2) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) :=
  hω.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun z ↦ hJ₀ z.2) (fun _ _ ↦ rfl)
    (fun _ t ↦ hHper t) (fun _ t ↦ hJper t) (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

/-- *Floer solutions on a half-cylinder, read at heights escaping along it, converge with a bubble
tree at every bubbling point.* Let {lean}`ω`, {lean}`H`, {lean}`J` and {lean}`e` be as in
{name}`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_cylindrical`. There is a
threshold $`\delta > 0` with the following property. Let $`u_k : \mathbb{R} \times \mathbb{R} \to M`
be smooth maps of period one in $`t` which solve the Floer equation
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0` on the half-cylinder $`s \ge a`, with
integrable Floer energy density over $`[a, \infty) \times [0, 1)` and Floer energy over it at most
$`E_0`, such as the positive ends of continuation cylinders, and let $`\sigma_k \to \infty`. Then
the translates $`w_k(z) = u_k(z + (\sigma_k, 0))` satisfy the conclusions of that theorem: along a
subsequence $`\varphi` they converge off the translates of a finite set $`Z` of bubbling points in
the strip, with $`\#Z \cdot \delta \le E_0`, to a Floer cylinder $`v` of $`H_t dt` and $`J_t`, every
$`z \in Z` carries a mass $`m z \ge \delta`, with
$`\int_{\mathbb{R} \times [0, 1)} \rho(v) + \sum m z \le E_0`, and every $`z = (s, t) \in Z` carries
a bubble tree of mass $`m z` along $`w \circ \varphi`, for the smooth structure $`J_t` frozen at
$`z`. -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃σ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, a ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (Ici a ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici a ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
              (fun w ↦ u (φ n) (w + (σ (φ n), 0))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ z ↦ H z.2) J₀ e η
            ((fun k w ↦ u k (w + (σ k, 0))) ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc
      (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
      (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
        (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun z ↦ hJ₀ z.2) (fun _ _ ↦ rfl)
      (fun _ t ↦ hHper t) (fun _ t ↦ hJper t) (a := 0) (b := 0) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      he he_inj
  refine ⟨δ, hδ, fun a σ u E₀ hσ hu hper hfl hint hE ↦ ?_⟩
  -- The translate `wₖ` solves the Floer equation on `s ≥ a - σₖ`, with energy at most `E₀` there,
  -- so on the bands `a - σₖ ≤ s ≤ k`.
  have htr (k : ℕ) := ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right
    (U := {z | a ≤ z.1}) (c := σ k) (fun z hz ↦ hfl k z hz) (hint k) (hE k)
  have hpre (k : ℕ) : (· + ((σ k, 0) : ℝ × ℝ)) ⁻¹' (Ici a ×ˢ Ico 0 1) =
      Ici (a - σ k) ×ˢ Ico 0 1 := by
    ext z
    simp
  have hfl' (k : ℕ) (z : ℝ × ℝ) (hz : z.1 ∈ Ici (a - σ k)) :=
    (htr k).1 z (by simp only [mem_preimage, mem_ofPred_eq, Prod.fst_add]; linarith [mem_Ici.1 hz])
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω (J := fun z ↦ J z.2)
    (S := Icc (a - σ k) k) (T := Ici (a - σ k)) (fun z ↦ hJt z.2) measurableSet_Ici
    Icc_subset_Ici_self (hfl' k)
    (by simpa only [hpre] using (htr k).2.1) (by simpa only [hpre] using (htr k).2.2)
  exact h (σ := fun k ↦ a - σ k) (τ := fun k ↦ (k : ℝ)) (u := fun k w ↦ u k (w + (σ k, 0)))
    (by simpa only [sub_eq_add_neg, comp_def] using
      tendsto_atBot_add_const_left atTop a (tendsto_neg_atTop_atBot.comp hσ))
    tendsto_natCast_atTop_atTop
    (fun k ↦ (hu k).comp (contDiff_id.add contDiff_const).contMDiff)
    (fun k s t ↦ by simpa only [Prod.mk_add_mk, add_zero] using hper k (s + σ k) t)
    (fun k z hz ↦ hfl' k z hz.1) (fun k ↦ (hband k).1) fun k ↦ (hband k).2

/-- *A chain of levels read at heights along a half-cylinder, with a bubble tree at every bubbling
point of every level.* Let {lean}`ω`, {lean}`H`, {lean}`J` and {lean}`e` be as in
{name}`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical`. There is a
threshold $`\delta > 0` with the following property. Let $`u_k` be smooth maps of period one in $`t`
solving the Floer equation of $`H_t dt` and $`J_t` on the half-cylinder $`s \ge a`, with energy at
most $`E_0` there, and let levels $`v i`, running from orbits $`\gamma i` to $`\gamma (i + 1)`, be
the limits of the cylinders read at heights $`\sigma i k \to \infty`, off the translates of finite
sets $`Z i`, as the levels breaking off the positive end of a continuation cylinder are. Then along
one subsequence $`\psi`, the cylinders read at the heights of every level,
$`z \mapsto u_{\psi n}(z + (\sigma i (\psi n), 0))`, converge, off the translates of a finite set
$`Z' i`, to a Floer cylinder $`v' i` of finite energy running between the same orbits $`\gamma i`
and $`\gamma (i + 1)`. Every point of $`Z' i` carries a mass at least $`\delta` and a bubble tree of
that mass along the cylinders read at the heights, and the energy of $`v' i` and the masses at
$`Z' i` together are at most $`E_0`. -/
theorem exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a E₀ : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, a ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (Ici a ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici a ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∀ ⦃m : ℕ⦄ ⦃σ : Fin m → ℕ → ℝ⦄ ⦃γ : Fin (m + 1) → ℝ → M⦄ ⦃Z : Fin m → Finset (ℝ × ℝ)⦄
        ⦃v : Fin m → ℝ × ℝ → M⦄, (∀ i, Tendsto (σ i) atTop atTop) →
      (∀ i, TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u n (z + (σ i n, 0))) (e ∘ v i)
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i}) →
      (∀ i, TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M)
        (μ : ℝ × ℝ → ℝ),
        (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z'.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))) (e ∘ v')
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v' y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v')
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z', δ ≤ μ z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
              (fun w ↦ u (ψ n) (w + (σ i (ψ n), 0))) y) atTop
          (𝓝 (μ z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v' y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v' y) +
          ∑ z ∈ Z', μ z ≤ E₀ ∧
        (∀ z ∈ Z', ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ z ↦ H z.2) J₀ e η
            ((fun k w ↦ u k (w + (σ i k, 0))) ∘ ψ) (fun _ ↦ 0) (fun _ ↦ 1) z (μ z)) ∧
        TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v' (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v' (s, t)) atTop (𝓝 (γ i.succ t)) := by
  classical
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical hH hHper hJ
      hJper hJt hJ₀ he he_inj
  refine ⟨δ, hδ, fun a E₀ u hu hper hfl hint hE m σ γ Z v hσ hconv hends ↦
    (extraction_forall_mem_finset (s := Finset.univ) (fun i _ ψ hψ ↦ ?_)
      fun i _ ψ ψ' hψ' hP ↦ ?_).imp fun _ hψ ↦ ⟨hψ.1, fun i ↦ hψ.2 i (Finset.mem_univ i)⟩⟩
  · -- The cylinders read at the heights of the level `i`, along `ψ`, converge with bubble trees.
    obtain ⟨φ, Z', v', μ, hφ, hZ', hcard, hv', hv'per, hconv', hfl', hint', hμ, hball, hsum,
      htree⟩ := h (a := a) (σ := σ i ∘ ψ) (u := fun k ↦ u (ψ k)) ((hσ i).comp hψ.tendsto_atTop)
        (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hint _) fun _ ↦ hE _
    -- Off the translates of `Z i` and `Z'` both are limits of the same cylinders, so they agree,
    -- and the new limit runs between the orbits of the level.
    have hagree {l : Filter ℝ} (hl : ∀ a, ∀ᶠ s in l, s ≠ a) :
        ∀ᶠ s in l, ∀ t, v' (s, t) = v i (s, t) :=
      (eventually_forall_eq_of_forall_fract_snd_notMem
        (fun _ hz ↦ ((hconv i).tendsto_at hz).comp (hψ.comp hφ).tendsto_atTop)
        (fun _ hz ↦ hconv'.tendsto_at hz) hl).mono fun _ h t ↦ he_inj (h t)
    have htop := hagree fun a ↦ eventually_ne_atTop a
    have hbot := hagree fun a ↦ eventually_ne_atBot a
    obtain ⟨hbotu, hbotp, htopu, htopp⟩ := hends i
    exact ⟨φ, hφ, Z', v', μ, hZ', hcard, hv', hv'per, hconv', hfl', hint', hμ, hball, hsum, htree,
      tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 hbotu).congr
        (hbot.mono fun s hs t _ ↦ congrArg e (hs t).symm)),
      fun t ↦ (hbotp t).congr' (hbot.mono fun s hs ↦ (hs t).symm),
      tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 htopu).congr
        (htop.mono fun s hs t _ ↦ congrArg e (hs t).symm)),
      fun t ↦ (htopp t).congr' (htop.mono fun s hs ↦ (hs t).symm)⟩
  · -- Everything passes to a further subsequence.
    obtain ⟨Z', v', μ, hZ', hcard, hv', hv'per, hconv', hfl', hint', hμ, hball, hsum, htree,
      hends'⟩ := hP
    obtain ⟨hconv'', hball', htree'⟩ :=
      tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp hconv' hball htree
        hψ'
    exact ⟨Z', v', μ, hZ', hcard, hv', hv'per, hconv'', hfl', hint', hμ, hball', hsum, htree',
      hends'⟩

end Cylindrical

end TauCeti.SmoothTwoForm.IsNondegenerate
