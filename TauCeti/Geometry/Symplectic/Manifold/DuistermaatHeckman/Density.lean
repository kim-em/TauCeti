/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Parametrization
public import TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Section.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Duistermaat–Heckman density as a reduced volume

Let a connected commutative Lie group $`G`, such as a torus, with $`n = \dim G`, act smoothly on a
manifold $`M` of dimension $`2(r + n)`, preserving a two-form $`\sigma`, with moment map
$`\mu : M \to \mathfrak{g}^*` ({name}`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and let
$`s : \mathfrak{g}^* \times \mathbb{R}^{2r} \to M` be a smooth section of the moment map over an
open set $`U`, $`\mu (s (c, b)) = c`, with free orbits through its values, meeting every orbit at
most once. By {name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`,
the Duistermaat–Heckman measure of the saturation $`\{g \cdot s(p) \mid p \in U\}` is $`(2\pi)^n`
times the image under $`(a, b) \mapsto \sum_j a_j B_j` of Lebesgue measure weighted by the fibre
volume density $`J(c, b) = (\sigma^r / r!)_{s(c, b)}(\partial_{b_1} s, \ldots, \partial_{b_{2r}} s)`
({name}`TauCeti.SmoothTwoForm.fiberVolumeDensity`), for a basis $`B` of $`\mathfrak{g}^*` dual to a
basis of the period lattice. This file identifies the integral of $`J` over each level with a
reduced volume.

Suppose that for each value $`c` a two-form $`\tau_c` on a manifold $`X_c` of dimension $`2r` and a
map $`q_c : \mathbb{R}^{2r} \to X_c` read the slice $`b \mapsto s (c, b)` in $`X_c`: the slice and
$`q_c` pull $`\sigma` and $`\tau_c` back to the same form. The model case is the reduced space
$`X_c = \mu^{-1}(c) / G` with its reduced form, characterized by $`\pi^* \tau_c = \iota^* \sigma`
for the orbit projection $`\pi` and the inclusion $`\iota` of the level, and
$`q_c = \pi \circ s (c, \cdot)`. Then:

* *Pointwise*, the fibre volume density is the coefficient of the reduced volume form
  $`\tau_c^r / r!` on the images of the standard basis under $`dq_c`
  ({forward}`TauCeti.SmoothTwoForm.fiberVolumeDensity_eq_volumeForm_mfderiv`);
* *on each level*, if $`q_c` is differentiable and injective on the open slice domain
  $`V_c = \{b \mid (c, b) \in U\}`, the integral of $`|J(c, \cdot)|` over a measurable subset $`W`
  of $`V_c` is the Liouville volume $`|\tau_c^r / r!|` of its image $`q_c(W)`
  ({forward}`TauCeti.SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image`);
* *the Duistermaat–Heckman measure* of the saturation is therefore, in the coordinates
  $`a \mapsto \sum_j a_j B_j` of $`\mathfrak{g}^*`, Lebesgue measure weighted by $`(2\pi)^n` times
  the reduced Liouville volume of the slice image at the level $`c = \sum_j a_j B_j`
  ({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity`).
  The same holds for the part of the saturation in a measurable invariant set $`T`, with the slice
  cut down to $`\{b \mid s(c, b) \in T\}`
  ({forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`),
  and the integrals over these slices are almost everywhere measurable in $`a`
  ({forward}`TauCeti.SmoothTwoForm.aemeasurable_setLIntegral_fiberVolumeDensity`).

This is the local form of the theorem of Duistermaat and Heckman that over regular values with free
action the Duistermaat–Heckman measure has density $`(2\pi)^n \operatorname{vol}(\mu^{-1}(c) / G)`
with respect to Lebesgue measure normalized by the weight lattice: the factor $`(2\pi)^n` is the
volume of the orbits in angle coordinates of period $`2\pi`, and the reduced volume is the
contribution of the slice. When the slice image is all of the reduced space, up to a null set, the
density is $`(2\pi)^n` times the full reduced volume. Gluing the formula for invariant parts of
saturations over countably many sections gives the global statement over free regular values, in
{module -checked}`TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.fiberVolumeDensity_eq_volumeForm_mfderiv`: the fibre volume
  density is the reduced volume density.
* {forward}`TauCeti.SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image`: its
  integral over a measurable part of a level is the reduced Liouville volume of the image of that
  part.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity`:
  the Duistermaat–Heckman measure of the saturation of a section has density $`(2\pi)^n` times the
  reduced volume of the slice.
* {forward}`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity`:
  the same for the part of the saturation in a measurable invariant set.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (Theorem 30.3 and its proof).
* V. Guillemin, _Moment Maps and Combinatorial Invariants of Hamiltonian $`T^n`-spaces_,
  Birkhäuser, 1994, Chapter 2.
-/

public section

noncomputable section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J : ModelWithCorners ℝ E'' H''} {r : ℕ}

/-- *The fibre volume density is the reduced volume density.* If the slice $`b \mapsto s (c, b)` and
a map {lean}`q` into a manifold {lean}`X` pull the two-forms {lean}`σ` and {lean}`τ` back to the
same form at {lean}`b`, then the fibre volume density of {lean}`s` at $`(c, b)` is the coefficient
of the volume form $`\tau^r / r!` at {lean}`q b` on the images under $`dq_b` of the standard basis
of $`\mathbb{R}^{2r}`. -/
theorem fiberVolumeDensity_eq_volumeForm_mfderiv {X : Type*} [TopologicalSpace X]
    [ChartedSpace H'' X] [IsManifold J ∞ X] {σ : SmoothTwoForm 𝓘(ℝ, E') M}
    {τ : SmoothTwoForm J X} {s : F × (Fin (2 * r) → ℝ) → M} {q : (Fin (2 * r) → ℝ) → X} {c : F}
    {b : Fin (2 * r) → ℝ} (hs : MDifferentiableAt 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (c, b))
    (hτ : TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (c, b)) σ.val b =
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J q τ.val b) :
    σ.fiberVolumeDensity r s (c, b) =
      (τ.volumeForm r).val (q b) fun l ↦ mfderiv 𝓘(ℝ, Fin (2 * r) → ℝ) J q b (Pi.single l 1) := by
  -- The parameter directions of `s` at `(c, b)` are the directions of the slice at `b`.
  have hinr : HasMFDerivAt 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, F × (Fin (2 * r) → ℝ))
      (fun b' : Fin (2 * r) → ℝ ↦ (c, b')) b (ContinuousLinearMap.inr ℝ F (Fin (2 * r) → ℝ)) :=
    ((hasFDerivAt_const c b).prodMk (hasFDerivAt_id b)).hasMFDerivAt
  have hd (v : Fin (2 * r) → ℝ) :
      mfderiv 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (c, b) (0, v) =
        mfderiv 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b' ↦ s (c, b')) b v := by
    have h := (hs.hasMFDerivAt.comp b hinr).mfderiv
    exact (DFunLike.congr_fun h v).symm
  -- Pullback commutes with the volume form, so the hypothesis passes to the volume forms.
  have hvol : TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b' ↦ s (c, b'))
      (σ.volumeForm r).val b =
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J q (τ.volumeForm r).val b := by
    rw [mpullback_volumeForm_apply, mpullback_volumeForm_apply, hτ]
  rw [fiberVolumeDensity_apply]
  refine ((congrArg ((σ.volumeForm r).val (s (c, b))) (funext fun l ↦ hd _)).trans
    (TauCeti.mpullback_apply (fun b' ↦ s (c, b')) (σ.volumeForm r).val b
      fun l ↦ Pi.single l 1).symm).trans ?_
  rw [hvol]
  exact TauCeti.mpullback_apply q (τ.volumeForm r).val b _

variable [FiniteDimensional ℝ E''] [Fact (finrank ℝ E'' = 2 * r)]

/-- *The fibre volume density integrates to the reduced volume.* Let {lean}`V` be an open set of
parameters $`b` of the level {lean}`c`, let $`q : \mathbb{R}^{2r} \to X` be differentiable and
injective on {lean}`V`, and let $`W \subseteq V` be measurable. If at every point of {lean}`W` the
map {lean}`s` is differentiable and {lean}`q` pulls a two-form {lean}`τ` on {lean}`X` back to the
form that the slice $`b \mapsto s (c, b)` pulls {lean}`σ` back to, then the integral over {lean}`W`
of the absolute value of the fibre volume density of {lean}`s` is the Liouville volume
$`|\tau^r / r!|` of the slice image $`q(W)`. -/
theorem lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image {X : Type*} [TopologicalSpace X]
    [ChartedSpace H'' X] [IsManifold J ∞ X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [LindelofSpace X] {σ : SmoothTwoForm 𝓘(ℝ, E') M} {τ : SmoothTwoForm J X}
    {s : F × (Fin (2 * r) → ℝ) → M} {q : (Fin (2 * r) → ℝ) → X} {c : F}
    {V W : Set (Fin (2 * r) → ℝ)} (hV : IsOpen V)
    (hq : MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J q V) (hinj : InjOn q V)
    (hW : MeasurableSet W) (hWV : W ⊆ V)
    (hs : ∀ b ∈ W, MDifferentiableAt 𝓘(ℝ, F × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') s (c, b))
    (hτ : ∀ b ∈ W, TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (c, b)) σ.val b =
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J q τ.val b) :
    ∫⁻ b in W, ENNReal.ofReal |σ.fiberVolumeDensity r s (c, b)| =
      τ.liouvilleMeasure r (q '' W) := by
  rw [liouvilleMeasure_def, ← RoughForm.lintegral_ofReal_abs_apply_mfderiv_eq_measure_image _
    (Pi.basisFun ℝ (Fin (2 * r))) hV hq hinj hW hWV, Basis.addHaar_basisFun]
  exact setLIntegral_congr_fun hW fun b hb ↦ by
    simp_rw [Pi.basisFun_apply, fiberVolumeDensity_eq_volumeForm_mfderiv (hs b hb) (hτ b hb)]

end SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  {n r : ℕ} {R : Fin n → E} {U : Set (StrongDual ℝ E × (Fin (2 * r) → ℝ))}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [FiniteDimensional ℝ E] [I.Boundaryless] [ChartedSpace H G] [CommGroup G]
  [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E'] [MulAction G M]
  [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M] in
/-- The integral of the absolute fibre volume density of a section {lean}`s` over the slice
$`\{b \mid (c, b) \in U,\ s(c, b) \in T\}` of the level $`c = \sum_j a_j B_j` is almost everywhere
measurable in $`a`, for {lean}`s` of class $`C^1` on an open set {lean}`U`, a measurable set
{lean}`T` and any family of covectors {lean}`B`. -/
theorem SmoothTwoForm.aemeasurable_setLIntegral_fiberVolumeDensity
    [MeasurableSpace M] [BorelSpace M] (σ : SmoothTwoForm 𝓘(ℝ, E') M)
    (B : Fin n → StrongDual ℝ E) {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') 1 s U)
    {T : Set M} (hT : MeasurableSet T) :
    AEMeasurable (fun a : Fin n → ℝ ↦
      ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U ∧ s (∑ j, a j • B j, b) ∈ T},
        ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, a j • B j, b)|) volume := by
  obtain ⟨hW, hf⟩ := σ.measurableSet_and_aemeasurable_fiberVolumeDensity hU hs hT
    (K := fun p : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (∑ j, p.1 j • B j, p.2)) (by fun_prop) volume
  rw [Measure.volume_eq_prod] at hf
  exact Measure.aemeasurable_setLIntegral_prodMk_preimage hW hf

/-- *The Duistermaat–Heckman density of an invariant part of the saturation of a section.* In the
setting of
{name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq`, the
pushforward along the momentum map of the Liouville measure of the part of the saturation
$`\{g \cdot s(p) \mid p \in U\}` in a measurable {lean}`G`-invariant set {lean}`T` is the image
under $`a \mapsto \sum_j a_j B_j` of Lebesgue measure with density $`(2\pi)^n` times the integral of
$`|J(c, b)|` over the slice $`\{b \mid (c, b) \in U,\ s(c, b) \in T\}` of the level
$`c = \sum_j a_j B_j`. -/
theorem SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_inter_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N) {T : Set M} (hT : MeasurableSet T)
    (hTG : ∀ g : G, ∀ x ∈ T, g • x ∈ T) :
    ((σ.liouvilleMeasure N).restrict ({x | ∃ g : G, ∃ p ∈ U, g • s p = x} ∩ T)).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          ∫⁻ b in {b | (∑ j, a j • B j, b) ∈ U ∧ s (∑ j, a j • B j, b) ∈ T},
            ENNReal.ofReal |σ.fiberVolumeDensity r s (∑ j, a j • B j, b)|).map
          fun a ↦ ∑ j, a j • B j := by
  rw [h.map_liouvilleMeasure_restrict_inter_eq B hU hs hμs hfree hinj hexp hRB hper hlat hN hT hTG]
  set L : (Fin n → ℝ) → StrongDual ℝ E := fun a ↦ ∑ j, a j • B j
  obtain ⟨hW, hf⟩ := σ.measurableSet_and_aemeasurable_fiberVolumeDensity hU (hs.of_le (by simp))
    hT (K := fun p : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ (L p.1, p.2)) (by fun_prop) volume
  rw [Measure.volume_eq_prod] at hf
  -- The image along `(a, b) ↦ L a` factors through the first projection, and the first marginal
  -- of the weighted measure integrates the weight over the slices of `W`. The `show` writes the
  -- map syntactically as `L ∘ Prod.fst` (it is so by `rfl`), the form `Measure.map_map` rewrites.
  rw [show (fun p : (Fin n → ℝ) × (Fin (2 * r) → ℝ) ↦ ∑ j, p.1 j • B j) = L ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.volume_eq_prod, ← Measure.fst.eq_1,
    Measure.fst_withDensity_restrict_prod hW hf]
  rfl

/-- *The Duistermaat–Heckman measure of the saturation of a section has density $`(2\pi)^n` times
the reduced volume of the slice.* In the setting of
{name}`TauCeti.SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq`, suppose that
for each level $`c` a map $`q_c : \mathbb{R}^{2r} \to X_c` into a manifold of dimension $`2r` with a
two-form $`\tau_c` is differentiable and injective on the slice domain
$`V_c = \{b \mid (c, b) \in U\}`, and that on $`V_c` the slice $`b \mapsto s (c, b)` and $`q_c` pull
{lean}`σ` and $`\tau_c` back to the same form, as for the reduced space $`\mu^{-1}(c) / G` with its
reduced form. Then the pushforward along the moment map of the Liouville measure of the saturation
$`\{g \cdot s(p) \mid p \in U\}` is the image under $`a \mapsto \sum_j a_j B_j` of Lebesgue measure
with density $`(2\pi)^n |\tau_c^r / r!|(q_c(V_c))` at $`c = \sum_j a_j B_j`. -/
theorem SmoothTwoForm.HamiltonianTorusData.map_liouvilleMeasure_restrict_eq_withDensity
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    {N : ℕ} [Fact (finrank ℝ E' = 2 * N)] [Fact (finrank ℝ E'' = 2 * r)]
    [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
    {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (h : σ.HamiltonianTorusData μ) (B : Basis (Fin n) ℝ (StrongDual ℝ E))
    {s : StrongDual ℝ E × (Fin (2 * r) → ℝ) → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × (Fin (2 * r) → ℝ)) 𝓘(ℝ, E') ∞ s U)
    (hμs : ∀ p ∈ U, (LinearMap.toContinuousLinearMap (μ (s p)) : StrongDual ℝ E) = p.1)
    (hfree : ∀ p ∈ U, MulAction.stabilizer G (s p) = ⊥)
    (hinj : ∀ p ∈ U, ∀ p' ∈ U, ∀ g : G, g • s p = s p' → p = p')
    (hexp : ∀ g : G, ∃ ξ : E, mulInvariantExp (I := I) (G := G) ξ = g)
    (hRB : ∀ i j, B j (R i) = if i = j then 1 else 0)
    (hper : ∀ i, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • R i : E) = 1)
    (hlat : ∀ v : E, mulInvariantExp (I := I) (G := G) ((2 * Real.pi) • v : E) = 1 →
      ∀ j, ∃ k : ℤ, B j v = k) (hN : r + n = N)
    {X : StrongDual ℝ E → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, ChartedSpace H'' (X c)]
    [∀ c, IsManifold J ∞ (X c)] [∀ c, T2Space (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)] [∀ c, LindelofSpace (X c)]
    {τ : ∀ c, SmoothTwoForm J (X c)} {q : ∀ c, (Fin (2 * r) → ℝ) → X c}
    (hq : ∀ c, MDifferentiableOn 𝓘(ℝ, Fin (2 * r) → ℝ) J (q c) {b | (c, b) ∈ U})
    (hqinj : ∀ c, InjOn (q c) {b | (c, b) ∈ U})
    (hτ : ∀ p ∈ U,
      TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) 𝓘(ℝ, E') (fun b ↦ s (p.1, b)) σ.val p.2 =
        TauCeti.mpullback 𝓘(ℝ, Fin (2 * r) → ℝ) J (q p.1) (τ p.1).val p.2) :
    ((σ.liouvilleMeasure N).restrict {x | ∃ g : G, ∃ p ∈ U, g • s p = x}).map
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)) =
      ENNReal.ofReal (2 * Real.pi) ^ n •
        (volume.withDensity fun a : Fin n → ℝ ↦
          (τ (∑ j, a j • B j)).liouvilleMeasure r
            (q (∑ j, a j • B j) '' {b | (∑ j, a j • B j, b) ∈ U})).map
          fun a ↦ ∑ j, a j • B j := by
  have hT := h.map_liouvilleMeasure_restrict_inter_eq_withDensity B hU hs hμs hfree hinj hexp hRB
    hper hlat hN MeasurableSet.univ fun _ _ _ ↦ mem_univ _
  simp only [inter_univ, mem_univ, and_true] at hT
  rw [hT]
  refine congrArg _ (congrArg _ (congrArg _ (funext fun a ↦ ?_)))
  have hV : IsOpen {b | (∑ j, a j • B j, b) ∈ U} := hU.preimage (by fun_prop)
  exact SmoothTwoForm.lintegral_fiberVolumeDensity_eq_liouvilleMeasure_image hV (hq _) (hqinj _)
    hV.measurableSet subset_rfl
    (fun b hb ↦ (hs.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp))
    fun b hb ↦ hτ (_, b) hb

end TauCeti
