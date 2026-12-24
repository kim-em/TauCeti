/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Recentring
import scripts.DocRoles

set_option doc.verso true

/-!
# The class of a member of the input-exchange family

Graded commutativity of the pair-of-pants product is proved with the input-exchange family
$`K_c = \operatorname{exchangePerturbation}(H, c)`, $`0 \le c \le 1`, of perturbation data on the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, whose output end is the end at $`\infty`
recentred at $`c`. Its members are counted by their classes relative to caps of their asymptotic
orbits, and the boundary of a one-dimensional moduli space of the family is read class by class.
This file proves that the class of a member does not change along a path in such a moduli space,
along which the parameter $`c` moves too, and that at $`c = 0` it is the class of the pair of pants.

A member $`c` of the family is the pullback of the pair-of-pants datum along the diffeomorphism
$`\Phi_c` given by {name}`TauCeti.Floer.exchangeMap` applied to $`c` of $`S`, which is the identity
on the input ends beyond the height $`0` ({name}`TauCeti.Floer.exchangeMap_endChart`) and the
translation by $`c` on the output end beyond the height $`1`
({name}`TauCeti.Floer.exchangeMap_endChart_inf`). So for a map $`u` of $`S` whose loops converge
along the input ends and along the output end recentred at $`c`, the map $`u \circ \Phi_c` converges
along the three ends of $`S` to the same loops, and the class of $`u` relative to cap classes of
these loops is the class of the pair of pants $`u \circ \Phi_c`: the cap class glued from the input
caps along the seamed pair of pants of $`u \circ \Phi_c` ({name}`TauCeti.Floer.pairOfPantsHom`),
compared with the output cap. This is the class in the energy identity of the family, in the
namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CapClass") (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action)}`integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action`.

* *Continuous families.* Let $`c \mu \in [-1, 1]` and maps $`u \mu` of $`S`, $`\mu \in [0, 1]`, be
  continuous jointly in $`\mu` and the point, with loops along the input ends and along the output
  end recentred at $`c \mu` converging to fixed loops locally uniformly in $`\mu`. Then the maps
  $`u \mu \circ \Phi_{c \mu}` form a continuous family of maps of $`S` with fixed asymptotic loops
  along the three ends of $`S`, since $`(\mu, z) \mapsto \Phi_{c \mu}(z)` is continuous and
  preserves $`S`. The constancy of the class of a pair of pants along such families
  ({name}`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous`) then gives the
  same glued cap class for $`\mu = 0` and $`\mu = 1`
  ({forward}`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_comp_exchangeMap_eq_of_continuous`),
  and the same gluing maps of orbit cap classes, so the same class
  {name}`TauCeti.Floer.productClass` relative to any caps
  ({forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_pairOfPantsHom_comp_exchangeMap_eq_of_continuous`).
* *The end $`c = 0`.* Since $`\Phi_0` is the identity ({name}`TauCeti.Floer.exchangeMap_zero`), the
  class of the member $`0` is the class of $`u` as a pair of pants
  ({forward}`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom_comp_exchangeMap_zero`,
  {forward}`TauCeti.Floer.OrbitCapClass.pantsGlue_pairOfPantsHom_comp_exchangeMap_zero`), the class
  with which the pair-of-pants product counts it.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes of pairs of pants relative to caps of their asymptotic orbits.
-/

public section

open Filter Set Topology CategoryTheory AlgebraicTopology TauCeti.ThricePuncturedSphere
open scoped unitInterval

namespace TauCeti.Floer

section Family

variable {X : Type*} {u : I → ℝ × ℝ → X} {c : I → ℝ}

/-- The members $`u \mu \circ \Phi_{c \mu}` of a family of maps of $`S` read through the exchange
maps of a continuous family of parameters in $`[-1, 1]` are continuous jointly in $`\mu` and the
point of $`S`. -/
private theorem continuousOn_comp_exchangeMap_family [TopologicalSpace X] (hc : Continuous c)
    (hc₁ : ∀ μ, |c μ| ≤ 1)
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal)) :
    ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 (exchangeMap (c z.1) z.2))
      (univ ×ˢ thricePuncturedSphereReal) :=
  hU.comp (continuous_fst.prodMk ((contDiff_uncurry_exchangeMap (n := 0)).continuous.comp
      ((hc.comp continuous_fst).prodMk continuous_snd))).continuousOn
    fun z hz ↦ ⟨mem_univ _, (exchangeMap_mem_thricePuncturedSphereReal_iff (hc₁ z.1) z.2).2 hz.2⟩

/-- Along an input end, the members $`u \mu \circ \Phi_{c \mu}` converge locally uniformly in
{lean}`μ` wherever the maps {lean}`u μ` do: beyond the height $`0` they are the same maps. -/
private theorem tendsto_comp_exchangeMap_comp_endChart_family {q : Puncture} (hq : q ≠ .inf)
    {μ : I} {t : ℝ} {l : Filter X}
    (h : Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart q z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) l) :
    Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (exchangeMap (c z.1) (endChart q z.2)))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) l :=
  h.congr' <| (tendsto_snd.eventually (tendsto_fst.eventually (eventually_ge_atTop 0))).mono
    fun ⟨μ', s, t'⟩ hs ↦ by dsimp only; rw [exchangeMap_endChart (c μ') hq (s := s) hs t']

/-- Along the output end, the members $`u \mu \circ \Phi_{c \mu}` converge locally uniformly in
{lean}`μ` wherever the maps {lean}`u μ` converge along the output end recentred at {lean}`c μ`:
beyond the height $`1` the former are the latter. -/
private theorem tendsto_comp_exchangeMap_comp_endChart_inf_family {μ : I} {t : ℝ} {l : Filter X}
    (h : Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .inf z.2 + (c z.1, 0)))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) l) :
    Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (exchangeMap (c z.1) (endChart .inf z.2)))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) l :=
  h.congr' <| (tendsto_snd.eventually (tendsto_fst.eventually (eventually_le_atBot (-1)))).mono
    fun ⟨μ', s, t'⟩ hs ↦ by dsimp only; rw [exchangeMap_endChart_inf (c μ') (s := s) hs t']

end Family

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}

/-- *The class of a member of the input-exchange family is constant along continuous families.* Let
$`c \mu \in [-1, 1]` and maps $`u \mu` of the pair of pants, for $`\mu \in [0, 1]`, be continuous
jointly in $`\mu` and the point, with loops along the input ends $`0` and $`1` converging to
{lean}`γ₀` and {lean}`γ₁` and loops along the output end recentred at $`c \mu` converging to
{lean}`γ`, jointly with the angular coordinate and locally uniformly in $`\mu`, as along a path in a
moduli space of the input-exchange family with fixed asymptotic orbits. Then gluing cap classes of
{lean}`γ₀` and {lean}`γ₁` along the seamed pairs of pants of $`u 0 \circ \Phi_{c 0}` and of
$`u 1 \circ \Phi_{c 1}` gives the same cap class of {lean}`γ`. The continuity and convergence of
{lean}`u 0` and {lean}`u 1`, which follow from the joint hypotheses, are arguments because the
statement involves them. -/
theorem pantsGlue_pairOfPantsHom_comp_exchangeMap_eq_of_continuous {u : I → ℝ × ℝ → X}
    {c : I → ℝ} (hc : Continuous c) (hc₁ : ∀ μ, |c μ| ≤ 1)
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (Hγ₀ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ t)))
    (Hγ₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (Hγ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .inf z.2 + (c z.1, 0)))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)))
    (hu₀ : ContinuousOn (u 0) thricePuncturedSphereReal)
    (h₀γ₀ : ∀ t : I, Tendsto (u 0 ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₀γ₁ : ∀ t : I, Tendsto (u 0 ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₀γ : ∀ t : I, Tendsto (fun z ↦ u 0 (endChart .inf z + (c 0, 0))) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t)))
    (hu₁ : ContinuousOn (u 1) thricePuncturedSphereReal)
    (h₁γ₀ : ∀ t : I, Tendsto (u 1 ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁γ₁ : ∀ t : I, Tendsto (u 1 ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h₁γ : ∀ t : I, Tendsto (fun z ↦ u 1 (endChart .inf z + (c 1, 0))) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t)))
    (q₀ : SphericalCapClass ω ch γ₀) (q₁ : SphericalCapClass ω ch γ₁) :
    pantsGlue (pairOfPantsHom (continuousOn_comp_exchangeMap (hc₁ 0) hu₀)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₀γ₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₀γ₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₀γ t)))
        (transport (pairOfPantsSeam (continuousOn_comp_exchangeMap (hc₁ 0) hu₀) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₀γ₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₀γ t))) q₀)
        (transport (pairOfPantsSeam (continuousOn_comp_exchangeMap (hc₁ 0) hu₀) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₀γ₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₀γ t))) q₁) =
      pantsGlue (pairOfPantsHom (continuousOn_comp_exchangeMap (hc₁ 1) hu₁)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₁γ₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₁γ₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₁γ t)))
        (transport (pairOfPantsSeam (continuousOn_comp_exchangeMap (hc₁ 1) hu₁) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₁γ₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₁γ t))) q₀)
        (transport (pairOfPantsSeam (continuousOn_comp_exchangeMap (hc₁ 1) hu₁) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₁γ₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₁γ t))) q₁) :=
  -- The maps `u μ ∘ Φ_(c μ)` are a continuous family of pairs of pants with fixed asymptotic loops.
  pantsGlue_pairOfPantsHom_eq_of_continuous (u := fun μ ↦ u μ ∘ exchangeMap (c μ))
    (continuousOn_comp_exchangeMap_family hc hc₁ hU)
    (fun μ t ↦ tendsto_comp_exchangeMap_comp_endChart_family (by decide) (Hγ₀ μ t))
    (fun μ t ↦ tendsto_comp_exchangeMap_comp_endChart_family (by decide) (Hγ₁ μ t))
    (fun μ t ↦ tendsto_comp_exchangeMap_comp_endChart_inf_family (Hγ μ t)) _ _ _ _ _ _ _ _ q₀ q₁

/-- *The member $`0` of the input-exchange family is the pair of pants.* Since $`\Phi_0` is the
identity, gluing cap classes of {lean}`γ₀` and {lean}`γ₁` along the seamed pair of pants of
$`u \circ \Phi_0`, the class of {lean}`u` as the member $`0` of the input-exchange family, gives the
same cap class of {lean}`γ` as gluing them along the seamed pair of pants of {lean}`u`. -/
theorem pantsGlue_pairOfPantsHom_comp_exchangeMap_zero {u : ℝ × ℝ → X}
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₀ : SphericalCapClass ω ch γ₀) (q₁ : SphericalCapClass ω ch γ₁) :
    pantsGlue (pairOfPantsHom (continuousOn_comp_exchangeMap (c := 0) (by simp) hu)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf
            (by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using hγ t)))
        (transport (pairOfPantsSeam (continuousOn_comp_exchangeMap (c := 0) (by simp) hu)
          (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf
            (by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using hγ t))) q₀)
        (transport (pairOfPantsSeam (continuousOn_comp_exchangeMap (c := 0) (by simp) hu)
          (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf
            (by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using hγ t))) q₁) =
      pantsGlue (pairOfPantsHom hu hγ₀ hγ₁ hγ)
        (transport (pairOfPantsSeam hu (by decide) hγ₀ hγ) q₀)
        (transport (pairOfPantsSeam hu (by decide) hγ₁ hγ) q₁) :=
  pantsGlue_pairOfPantsHom_congr (by rw [exchangeMap_zero, Function.comp_id]) _ _ _ _ _ _ _ _
    q₀ q₁

end SphericalCapClass

namespace OrbitCapClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓘 : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {V₀ V₁ V : ℝ → (x : M) → TangentSpace 𝓘 x}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {x₀ : contractiblePeriodicSolutions V₀ 1} {x₁ : contractiblePeriodicSolutions V₁ 1}
  {x : contractiblePeriodicSolutions V 1}

/-- *The class of a member of the input-exchange family is constant along continuous families* with
fixed asymptotic orbits. Let $`c \mu \in [-1, 1]` and maps $`u \mu` of the pair of pants into a
manifold, for $`\mu \in [0, 1]`, be continuous jointly in $`\mu` and the point, with loops along the
input ends $`0` and $`1` converging to the orbits {lean}`x₀` and {lean}`x₁` and loops along the
output end recentred at $`c \mu` converging to the orbit {lean}`x`, jointly with the angular
coordinate and locally uniformly in $`\mu`, as along a path in a moduli space of the input-exchange
family. Then the gluing maps of orbit cap classes along the seamed pairs of pants of
$`u 0 \circ \Phi_{c 0}` and of $`u 1 \circ \Phi_{c 1}` agree, so {lean}`u 0` and {lean}`u 1` have
the same class $`\operatorname{productClass}(\operatorname{pantsGlue}(p_0, p_1, P), q_0, q_1, q)`
relative to any caps. -/
theorem pantsGlue_pairOfPantsHom_comp_exchangeMap_eq_of_continuous {u : I → ℝ × ℝ → M}
    {c : I → ℝ} (hc : Continuous c) (hc₁ : ∀ μ, |c μ| ≤ 1)
    (hU : ContinuousOn (fun z : I × ℝ × ℝ ↦ u z.1 z.2) (univ ×ˢ thricePuncturedSphereReal))
    (Hx₀ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .zero z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop x₀ t)))
    (Hx₁ : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .one z.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop x₁ t)))
    (Hx : ∀ μ (t : I), Tendsto (fun z : I × ℝ × ℝ ↦ u z.1 (endChart .inf z.2 + (c z.1, 0)))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop x t)))
    (hu₀ : ContinuousOn (u 0) thricePuncturedSphereReal)
    (h₀x₀ : ∀ t : I, Tendsto (u 0 ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₀ t)))
    (h₀x₁ : ∀ t : I, Tendsto (u 0 ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₁ t)))
    (h₀x : ∀ t : I, Tendsto (fun z ↦ u 0 (endChart .inf z + (c 0, 0))) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (orbitLoop x t)))
    (hu₁ : ContinuousOn (u 1) thricePuncturedSphereReal)
    (h₁x₀ : ∀ t : I, Tendsto (u 1 ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₀ t)))
    (h₁x₁ : ∀ t : I, Tendsto (u 1 ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₁ t)))
    (h₁x : ∀ t : I, Tendsto (fun z ↦ u 1 (endChart .inf z + (c 1, 0))) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (orbitLoop x t))) :
    pantsGlue (ω := ω) (c := ch)
        (pairOfPantsSeam (continuousOn_comp_exchangeMap (hc₁ 0) hu₀) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₀x₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₀x t)))
        (pairOfPantsSeam (continuousOn_comp_exchangeMap (hc₁ 0) hu₀) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₀x₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₀x t)))
        (pairOfPantsHom (continuousOn_comp_exchangeMap (hc₁ 0) hu₀)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₀x₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₀x₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₀x t))) =
      pantsGlue
        (pairOfPantsSeam (continuousOn_comp_exchangeMap (hc₁ 1) hu₁) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₁x₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₁x t)))
        (pairOfPantsSeam (continuousOn_comp_exchangeMap (hc₁ 1) hu₁) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₁x₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₁x t)))
        (pairOfPantsHom (continuousOn_comp_exchangeMap (hc₁ 1) hu₁)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₁x₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (h₁x₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (h₁x t))) := by
  funext q₀ q₁
  apply toSphericalCapClass.injective
  rw [toSphericalCapClass_pantsGlue, toSphericalCapClass_pantsGlue]
  exact SphericalCapClass.pantsGlue_pairOfPantsHom_comp_exchangeMap_eq_of_continuous hc hc₁ hU
    Hx₀ Hx₁ Hx hu₀ h₀x₀ h₀x₁ h₀x hu₁ h₁x₀ h₁x₁ h₁x _ _

/-- *The member $`0` of the input-exchange family is the pair of pants.* Since $`\Phi_0` is the
identity, the gluing map of orbit cap classes along the seamed pair of pants of $`u \circ \Phi_0` is
the gluing map along the seamed pair of pants of {lean}`u`, so {lean}`u` has the same class
$`\operatorname{productClass}(\operatorname{pantsGlue}(p_0, p_1, P), q_0, q_1, q)` as the member
$`0` of the input-exchange family and as a pair of pants. -/
theorem pantsGlue_pairOfPantsHom_comp_exchangeMap_zero {u : ℝ × ℝ → M}
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hx₀ : ∀ t : I, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₀ t)))
    (hx₁ : ∀ t : I, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x₁ t)))
    (hx : ∀ t : I, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t))) :
    pantsGlue (ω := ω) (c := ch)
        (pairOfPantsSeam (continuousOn_comp_exchangeMap (c := 0) (by simp) hu) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hx₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf
            (by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using hx t)))
        (pairOfPantsSeam (continuousOn_comp_exchangeMap (c := 0) (by simp) hu) (by decide)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hx₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf
            (by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using hx t)))
        (pairOfPantsHom (continuousOn_comp_exchangeMap (c := 0) (by simp) hu)
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hx₀ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hx₁ t))
          (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf
            (by simpa only [Prod.mk_zero_zero, add_zero, Function.comp_def] using hx t))) =
      pantsGlue (pairOfPantsSeam hu (by decide) hx₀ hx) (pairOfPantsSeam hu (by decide) hx₁ hx)
        (pairOfPantsHom hu hx₀ hx₁ hx) :=
  pantsGlue_pairOfPantsHom_congr (by rw [exchangeMap_zero, Function.comp_id]) _ _ _ _ _ _ _ _

end OrbitCapClass

end TauCeti.Floer
