/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Lift
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Riemannian.Invariant
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Subtype
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport of the levels of a proper map along a segment of regular values

Let $`\mu : M \to F` be a smooth proper map from a boundaryless manifold to a finite-dimensional
real vector space, and let $`c_0, c_1 \in F` be joined by a segment lying in an open set $`U` of
values over which every point is a regular point of $`\mu`, such as a chamber of regular values of a
moment map. This file constructs a smooth flow $`\psi` on $`M` which moves the levels over the
segment along it at unit speed: writing $`c_s = c_0 + s (c_1 - c_0)`,

$`\mu (\psi_{b - a} x) = c_b` whenever $`\mu x = c_a` and $`a, b \in [0, 1]`,

so $`\psi_{b - a}` maps the level $`\mu^{-1}(c_a)` bijectively onto the level $`\mu^{-1}(c_b)`, with
inverse $`\psi_{a - b}`. The flow commutes with every symmetry of $`\mu` that is an isometry of a
chosen metric. For a compact group acting smoothly and preserving $`\mu`, the flow can therefore be
chosen equivariant, $`\psi_t (g \cdot x) = g \cdot \psi_t x`
({forward}`TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul`). On the level
$`\mu^{-1}(c_0)`, the map $`(x, t) \mapsto \psi_t x` for $`t \in [0, 1]` moves $`\mu` linearly from
$`c_0` to $`c_1`, commutes with the action, and its differential carries each fundamental vector
field of the action to itself
({name (scope := "TauCeti.Geometry.Lie.FundamentalVectorField")}`TauCeti.mfderiv_fundamentalVectorField_of_map_smul`).
Restricted to levels that carry manifold structures for which their inclusions are smooth
embeddings, such as regular levels, the time-one map is a $`G`-equivariant diffeomorphism
$`\mu^{-1}(c_0) \simeq \mu^{-1}(c_1)`, and $`(z, t) \mapsto \psi_t z` is a smooth equivariant
homotopy from the inclusion of $`\mu^{-1}(c_0)` to that of $`\mu^{-1}(c_1)` composed with this
diffeomorphism ({forward}`TauCeti.Manifold.exists_equivariant_diffeomorph_levels`). This homotopy is
the input of the Duistermaat–Heckman variation of reduced forms
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Variation")}`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`).
For a moment map read in a basis of its Lie algebra, with the levels presented as images of
equivariant smooth embeddings, the same restriction is
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LevelFlow")}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`,
and for the regular levels themselves
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LevelFlow") (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy)}`exists_equivariant_diffeomorph_levelSubMulAction_and_homotopy`
in the namespace
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`,
both in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LevelFlow`.

The flow is that of the vector field
$`V = \rho(\mu) \operatorname{gradientLift}(I, \mu, c_1 - c_0)`: the gradient lift of the direction
$`c_1 - c_0` ({name}`TauCeti.Manifold.gradientLift`), cut off by a smooth bump $`\rho` on $`F` which
is $`1` on the segment and supported in a compact neighbourhood of it inside $`U`. It is smooth
because the gradient lift is smooth near regular points, and complete because it vanishes off the
compact preimage of the support of $`\rho`. Along a flow line, $`\mu` solves the Lipschitz equation
$`y' = \rho(y) (c_1 - c_0)`, which the straight line $`s \mapsto c_s`, $`s \in [0, 1]`, also solves;
by uniqueness of solutions a flow line through $`\mu^{-1}(c_a)` follows that line. An isometry
preserving $`\mu` preserves the gradient lift ({name}`TauCeti.Manifold.mfderiv_gradientLift`) and
the bump $`\rho \circ \mu`, so it maps flow lines to flow lines.

## Main results

* {forward}`TauCeti.Manifold.exists_flow_apply_eq_add_smul`: for a smooth Riemannian metric, a
  smooth flow moving the levels over the segment along it and commuting with the isometries
  preserving $`\mu`.
* {forward}`TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul`: for a smooth action of a
  compact group preserving $`\mu`, a smooth equivariant flow moving the levels over the segment
  along it.
* {forward}`TauCeti.Manifold.exists_equivariant_diffeomorph_levels`: the levels over the endpoints
  of the segment are equivariantly diffeomorphic, through an equivariant homotopy along which $`\mu`
  moves linearly.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3.
-/

public section

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : M → F} {U : Set F} {c₀ c₁ : F}

/-- A solution of $`y' = \rho(y) w`, for a bump {lean}`ρ` equal to $`1` on the segment
$`[c_0, c_0 + w]`, which passes through the point $`c_0 + a w` of the segment at time
$`a \in [0, 1]` runs along the segment at unit speed: $`y b = c_0 + b w` for every $`b \in [0, 1]`.
-/
private theorem apply_eq_add_smul_of_hasDerivAt {ρ : F → ℝ} {w : F} {C : NNReal}
    (hC : LipschitzWith C fun z ↦ ρ z • w) (hρ1 : ∀ s ∈ Icc (0 : ℝ) 1, ρ (c₀ + s • w) = 1)
    {y : ℝ → F} (hy : ∀ s, HasDerivAt y (ρ (y s) • w) s) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hya : y a = c₀ + a • w) : y b = c₀ + b • w := by
  -- The line `s ↦ c₀ + s w` solves the same equation on `[0, 1]`.
  have hz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ c₀ + s • w) (ρ (c₀ + s • w) • w) s := by
    rw [hρ1 s hs, one_smul]
    simpa using ((hasDerivAt_id s).smul_const w).const_add c₀
  rcases le_total a b with hab | hab
  · exact ODE_solution_unique (v := fun _ z ↦ ρ z • w) (fun _ ↦ hC)
      (HasDerivAt.continuousOn fun s _ ↦ hy s) (fun s _ ↦ (hy s).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun s hs ↦ hz s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
      (fun s hs ↦ (hz s ⟨ha.1.trans hs.1, hs.2.le.trans hb.2⟩).hasDerivWithinAt) hya
      ⟨hab, le_rfl⟩
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ z ↦ ρ z • w) (s := fun _ ↦ univ)
      (fun _ _ ↦ hC.lipschitzOnWith) (HasDerivAt.continuousOn fun s _ ↦ hy s)
      (fun s _ ↦ (hy s).hasDerivWithinAt) (fun _ _ ↦ mem_univ _)
      (HasDerivAt.continuousOn fun s hs ↦ hz s ⟨hb.1.trans hs.1, hs.2.trans ha.2⟩)
      (fun s hs ↦ (hz s ⟨hb.1.trans hs.1.le, hs.2.trans ha.2⟩).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) hya ⟨le_rfl, hab⟩

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The gradient lift of {lean}`w` cut off by $`\rho \circ \mu`. -/
private def cutoffLift (μ : M → F) (ρ : F → ℝ) (w : F) (x : M) : TangentSpace I x :=
  ρ (μ x) • gradientLift I μ w x

/-- The differential of {lean}`μ` along the cut-off gradient lift is $`\rho(\mu x) w`. -/
private theorem mvfderiv_cutoffLift {ρ : F → ℝ} (hρU : tsupport ρ ⊆ U)
    (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x) (w : F) (x : M) :
    mvfderiv I μ x (cutoffLift μ ρ w x) = ρ (μ x) • w := by
  by_cases hx : μ x ∈ U
  · rw [cutoffLift, map_smul, mvfderiv_gradientLift (hreg x hx)]
  have hρ0 : ρ (μ x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρU h)
  rw [cutoffLift, hρ0, zero_smul, zero_smul, map_zero]

/-- An isometry preserving {lean}`μ` preserves the cut-off gradient lift. -/
private theorem mfderiv_cutoffLift {ρ : F → ℝ} (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ)
    {f : M → M} (hf : MDifferentiable I I f)
    (hinner : ∀ x (v w : TangentSpace I x),
      inner ℝ (mfderiv I I f x v) (mfderiv I I f x w) = inner ℝ v w)
    (hμf : μ ∘ f = μ) (w : F) (x : M) :
    mfderiv I I f x (cutoffLift μ ρ w x) = cutoffLift μ ρ w (f x) := by
  have hρf : ρ (μ (f x)) = ρ (μ x) := by rw [← comp_apply (f := μ), hμf]
  rw [cutoffLift, cutoffLift, map_smul, hρf, mfderiv_gradientLift (hf x) (hinner x) hμf
    (hμ.mdifferentiableAt (by simp))]

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F]

/-- The cut-off gradient lift is smooth when $`\rho \circ \mu` is supported over regular values. -/
private theorem contMDiff_cutoffLift (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) {ρ : F → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρU : tsupport ρ ⊆ U)
    (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x) (w : F) :
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, cutoffLift μ ρ w x⟩ : TangentBundle I M)) := by
  intro x
  by_cases hx : μ x ∈ U
  · exact (hρ.contMDiff.comp hμ).contMDiffAt.smul_section
      (contMDiffAt_gradientLift hμ (hreg x hx) w)
  -- Off `U`, the bump vanishes near `μ x`, so the field is the zero section near `x`.
  have hev : ∀ᶠ y in 𝓝 x, μ y ∉ tsupport ρ :=
    hμ.continuous.continuousAt.eventually_mem ((isClosed_tsupport ρ).isOpen_compl.mem_nhds
      fun h ↦ hx (hρU h))
  refine (contMDiffAt_zeroSection (IB := I) (F := E) (E := TangentSpace I)
    (x := x)).congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_)
  simp [cutoffLift, image_eq_zero_of_notMem_tsupport hy, zeroSection]

variable [T2Space M] [BoundarylessManifold I M]

/-- *Transport of levels along a segment of regular values.* Let $`\mu : M \to F` be a smooth proper
map from a boundaryless Riemannian manifold with a smooth metric, and let the segment $`[c_0, c_1]`
lie in an open set {lean}`U` of values over which every point is a regular point of {lean}`μ`. Then
there is a smooth flow $`\psi` on {lean}`M` which moves the levels over the segment along it at unit
speed: if $`\mu x = c_0 + a (c_1 - c_0)` and $`a, b \in [0, 1]`, then
$`\mu (\psi_{b - a} x) = c_0 + b (c_1 - c_0)`. In particular $`\psi_1` maps $`\mu^{-1}(c_0)`
bijectively onto $`\mu^{-1}(c_1)`. The flow commutes with every differentiable map $`f` preserving
{lean}`μ` whose differential preserves the inner product: $`f(\psi_t(x)) = \psi_t(f(x))`. -/
theorem exists_flow_apply_eq_add_smul (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) (hμp : IsProperMap μ)
    (hU : IsOpen U) (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x)
    (hseg : segment ℝ c₀ c₁ ⊆ U) :
    ∃ ψ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → μ x = c₀ + a • (c₁ - c₀) →
        μ (ψ (b - a) x) = c₀ + b • (c₁ - c₀)) ∧
      ∀ f : M → M, MDifferentiable I I f →
        (∀ x (v w : TangentSpace I x),
          inner ℝ (mfderiv I I f x v) (mfderiv I I f x w) = inner ℝ v w) →
        μ ∘ f = μ → ∀ t x, f (ψ t x) = ψ t (f x) := by
  have hK : IsCompact (segment ℝ c₀ c₁) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨ρ, hρ, -, hρ1, hρc, hρU⟩ := hK.exists_contDiff_cutoff hU hseg
  set w := c₁ - c₀
  set V := cutoffLift (I := I) μ ρ w
  have hV : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)) :=
    contMDiff_cutoffLift hμ hρ hρU hreg w
  have hV1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)) :=
    hV.of_le (by simp)
  -- `V` vanishes off the compact preimage of the support of `ρ`, so it is complete.
  have hcomplete : IsCompleteVectorField V :=
    isCompleteVectorField_of_isCompact_of_eq_zero_off hV1 (hμp.isCompact_preimage hρc)
      fun x hx ↦ by simp [V, cutoffLift, image_eq_zero_of_notMem_tsupport hx]
  set ψ := globalFlow V hV1 hcomplete
  refine ⟨ψ, contMDiff_globalFlow_uncurry hcomplete (n := ⊤) le_top hV, fun x a b ha hb hx ↦ ?_,
    fun f hf hinner hμf t x ↦ ?_⟩
  · -- Along the flow line of `x`, `μ` solves `y' = ρ(y) w`, as does `t ↦ c₀ + t w`.
    obtain ⟨C, hC⟩ := (hρ.smul (contDiff_const (c := w))).lipschitzWith_of_hasCompactSupport
      (hρc.smul_right (f' := fun _ ↦ w)) (by simp)
    have hy (s : ℝ) : HasDerivAt (fun s ↦ μ (ψ (s - a) x)) (ρ (μ (ψ (s - a) x)) • w) s := by
      have h := hasDerivAt_comp_curve (hμ.mdifferentiableAt (by simp))
        (isMIntegralCurve_globalFlow hV1 hcomplete x (s - a))
      rw [mvfderiv_cutoffLift (I := I) hρU hreg] at h
      exact h.comp_sub_const s a
    have hρ1' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ρ (c₀ + s • w) = 1 :=
      interior_subset (hρ1 (by rw [segment_eq_image']; exact ⟨s, hs, rfl⟩))
    exact apply_eq_add_smul_of_hasDerivAt hC hρ1' hy ha hb (by simpa [ψ] using hx)
  · -- An isometry preserving `μ` maps flow lines of `V` to flow lines of `V`.
    have hγ : IsMIntegralCurve (fun s ↦ f (ψ s x)) V := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn]
      exact (isMIntegralCurve_iff_isMIntegralCurveOn.1 (isMIntegralCurve_globalFlow hV1 hcomplete x)
        ).map_of_mfderiv_eq (fun s _ ↦ hf _) fun s _ ↦
          mfderiv_cutoffLift hμ hf hinner hμf w _
    have h := globalFlow_eq_of_isMIntegralCurve hV1 hcomplete hγ t
    simpa [ψ] using h.symm

end Riemannian

/-- *Equivariant transport of levels along a segment of regular values.* Let a compact group
{lean}`G` act smoothly on a σ-compact boundaryless manifold {lean}`M`, and let $`\mu : M \to F` be a
smooth proper {lean}`G`-invariant map. If the segment $`[c_0, c_1]` lies in an open set {lean}`U` of
values over which every point is a regular point of {lean}`μ`, there is a smooth
{lean}`G`-equivariant flow $`\psi` on {lean}`M`, $`\psi_t (g \cdot x) = g \cdot \psi_t x`, which
moves the levels over the segment along it at unit speed: if $`\mu x = c_0 + a (c_1 - c_0)` and
$`a, b \in [0, 1]`, then $`\mu (\psi_{b - a} x) = c_0 + b (c_1 - c_0)`. -/
theorem exists_equivariant_flow_apply_eq_add_smul [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [ChartedSpace H' G] [IsManifold J ∞ G] [MulAction G M] [ContMDiffSMul J I ∞ G M]
    (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) (hμp : IsProperMap μ) (hμG : ∀ (g : G) x, μ (g • x) = μ x)
    (hU : IsOpen U) (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x)
    (hseg : segment ℝ c₀ c₁ ⊆ U) :
    ∃ ψ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → μ x = c₀ + a • (c₁ - c₀) →
        μ (ψ (b - a) x) = c₀ + b • (c₁ - c₀)) ∧
      ∀ (g : G) t x, ψ t (g • x) = g • ψ t x := by
  -- Choose a smooth metric for which `G` acts by isometries.
  refine of_forall_riemannianBundle_inner_mfderiv (I := I) (M := M) J G fun hinner ↦ ?_
  obtain ⟨ψ, hψ, hlevel, hcomm⟩ := exists_flow_apply_eq_add_smul hμ hμp hU hreg hseg
  refine ⟨ψ, hψ, hlevel, fun g t x ↦ (hcomm (g • ·)
    ((ContMDiffSMul.contMDiff_const_smul (I := J) (I' := I) (M := M) (n := ∞) g).mdifferentiable
      (by simp)) (hinner g) (funext fun y ↦ hμG g y) t x).symm⟩

/-- *Equivariant identification of the levels over a segment of regular values.* Let a compact group
{lean}`G` act smoothly on a σ-compact boundaryless manifold {lean}`M`, let $`\mu : M \to F` be a
smooth proper {lean}`G`-invariant map, and let the segment $`[c_0, c_1]` lie in an open set
{lean}`U` of values over which every point is a regular point of {lean}`μ`. Let the levels $`L_0 =`
{lean}`{x // p₀ x}` and $`L_1 =` {lean}`{x // p₁ x}`, with $`p_i x \leftrightarrow \mu x = c_i`,
carry manifold structures for which their inclusions into {lean}`M` are smooth embeddings, and
actions of {lean}`G` for which the inclusions are equivariant.

Then there are a {lean}`G`-equivariant diffeomorphism $`e : L_0 \simeq L_1` and a smooth
{lean}`G`-equivariant homotopy $`\Phi : L_0 \times [0, 1] \to M` from the inclusion of $`L_0` to the
inclusion of $`L_1` composed with $`e`, along which {lean}`μ` moves linearly from {lean}`c₀` to
{lean}`c₁`: $`\mu (\Phi (z, t)) = c_0 + t (c_1 - c_0)`. Both come from the flow $`\psi` of
{name}`TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul`, as $`\Phi (z, t) = \psi_t z` and
$`e z = \psi_1 z`. -/
theorem exists_equivariant_diffeomorph_levels [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [ChartedSpace H' G] [IsManifold J ∞ G] [MulAction G M] [ContMDiffSMul J I ∞ G M]
    {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    {HL : Type*} [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    {p₀ p₁ : M → Prop} [ChartedSpace HL (Subtype p₀)] [ChartedSpace HL (Subtype p₁)]
    [MulAction G (Subtype p₀)] [MulAction G (Subtype p₁)]
    (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) (hμp : IsProperMap μ) (hμG : ∀ (g : G) x, μ (g • x) = μ x)
    (hU : IsOpen U) (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x)
    (hseg : segment ℝ c₀ c₁ ⊆ U) (hp₀ : ∀ x, p₀ x ↔ μ x = c₀) (hp₁ : ∀ x, p₁ x ↔ μ x = c₁)
    (h₀ : Manifold.IsSmoothEmbedding IL I ∞ (Subtype.val : Subtype p₀ → M))
    (h₁ : Manifold.IsSmoothEmbedding IL I ∞ (Subtype.val : Subtype p₁ → M))
    (hG₀ : ∀ (g : G) (z : Subtype p₀), ((g • z : Subtype p₀) : M) = g • (z : M))
    (hG₁ : ∀ (g : G) (z : Subtype p₁), ((g • z : Subtype p₁) : M) = g • (z : M)) :
    ∃ (e : Subtype p₀ ≃ₘ⟮IL, IL⟯ Subtype p₁) (Φ : Subtype p₀ × Icc (0 : ℝ) 1 → M),
      ContMDiff (IL.prod (𝓡∂ 1)) I ∞ Φ ∧ (∀ z, Φ (z, 0) = z) ∧ (∀ z, Φ (z, 1) = e z) ∧
      (∀ z t, μ (Φ (z, t)) = c₀ + (t : ℝ) • (c₁ - c₀)) ∧
      (∀ (g : G) z t, Φ (g • z, t) = g • Φ (z, t)) ∧ ∀ (g : G) z, e (g • z) = g • e z := by
  obtain ⟨ψ, hψ, hlevel, hcomm⟩ :=
    exists_equivariant_flow_apply_eq_add_smul J G hμ hμp hμG hU hreg hseg
  have hψt (t : ℝ) : ContMDiff I I ∞ (ψ t) := hψ.comp (contMDiff_const.prodMk contMDiff_id)
  -- Along the levels, `ψ_t` moves `L₀` at time `t ∈ [0, 1]`; in particular `ψ_1` carries `L₀`
  -- into `L₁`, and `ψ_(-1)` carries `L₁` back into `L₀`.
  have hmove (z : Subtype p₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      μ (ψ t z) = c₀ + t • (c₁ - c₀) := by
    simpa using hlevel z (a := 0) (b := t) (by simp) ht (by simpa using (hp₀ z).1 z.property)
  have hfwd (z : Subtype p₀) : p₁ (ψ 1 z) :=
    (hp₁ _).2 (by simpa using hmove z (t := 1) (by simp))
  have hbwd (z : Subtype p₁) : p₀ (ψ (-1) z) := by
    refine (hp₀ _).2 ?_
    simpa using hlevel z (a := 1) (b := 0) (by simp) (by simp) (by simpa using (hp₁ z).1 z.property)
  have hlev (x : M) : p₀ x ↔ p₁ (ψ.toDiffeomorph hψt 1 x) := by
    rw [Flow.coe_toDiffeomorph]
    refine ⟨fun hx ↦ hfwd ⟨x, hx⟩, fun hx ↦ ?_⟩
    have := hbwd ⟨ψ 1 x, hx⟩
    rwa [← ψ.map_add, neg_add_cancel, ψ.map_zero_apply] at this
  -- `e` is the time-one flow diffeomorphism restricted to the embedded levels.
  let e : Subtype p₀ ≃ₘ⟮IL, IL⟯ Subtype p₁ :=
    (ψ.toDiffeomorph hψt 1).subtypeOfIsSmoothEmbedding (s := {x | p₀ x}) (t := {x | p₁ x})
      h₀ h₁ hlev
  have he (z : Subtype p₀) : (e z : M) = ψ 1 z :=
    (Diffeomorph.subtypeOfIsSmoothEmbedding_apply_coe _ h₀ h₁ hlev z).trans
      (congrFun (Flow.coe_toDiffeomorph hψt 1) z)
  refine ⟨e, fun q ↦ ψ q.2 q.1, hψ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk
    (h₀.contMDiff.comp contMDiff_fst)), fun z ↦ by simp [Set.Icc.coe_zero, ψ.map_zero_apply],
    fun z ↦ by simp [Set.Icc.coe_one, he], fun z t ↦ hmove z t.property,
    fun g z t ↦ by simp only [hG₀, hcomm], fun g z ↦ Subtype.ext ?_⟩
  -- Both `e (g • z)` and `g • e z` lie over `ψ_1 (g • z) = g • ψ_1 z`.
  rw [hG₁, he, he, hG₀, hcomm]

end TauCeti.Manifold
