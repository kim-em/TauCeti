/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps and convergence in discrete spaces

A continuous map into a discrete space is locally constant, and this file records three
consequences. Pointwise continuous families of equivalences into a discrete space have continuous
inverse evaluation, whatever the topology of their source
({forward}`TauCeti.continuous_equiv_symm_apply`). This supplies continuity of inverse permutation
evaluation in
{name (scope := "TauCeti.Topology.Algebra.Group.WreathProduct.Basic")}`TauCeti.WreathProduct.continuous_right_inv`
and inverse coset translation in
{name (scope := "TauCeti.Topology.Algebra.Group.Quotient.Basic")}`Subgroup.continuous_inv_smul_const`.
A continuous map lifts along any surjection onto a discrete space
({forward}`TauCeti.exists_continuous_lift`), and an injection into a discrete space reflects
continuity ({forward}`TauCeti.continuous_of_injective_comp`); these give surjectivity and the
descent of cocycle conditions for continuous cochains of discrete modules in
{module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact`. A family of
continuous maps indexed by a discrete space, read at a continuously varying index, is continuous
({forward}`TauCeti.continuous_uncurry_comp_of_discreteTopology`); this is how term realization on
the functional coding space of a language is continuous.

For explicit pullbacks of the discrete topology $`\bot`, an injective map pulls $`\bot` back to
$`\bot` ({forward}`TauCeti.induced_bot_of_injective`), and the neighbourhood filter at $`x` in
{forward_lean}`TopologicalSpace.induced g ⊥` is the principal filter of the fibre
{forward_lean}`g ⁻¹' {g x}` ({forward}`TauCeti.nhds_induced_bot`).

A family eventually contained in a subset and converging to one of its points witnesses
nondiscreteness when it is frequently unequal to that point
({forward}`Filter.Tendsto.not_isDiscrete`). This criterion uses only the target topology and applies
to ranges of homomorphisms whose nonidentity values accumulate at the identity. In the other
direction, a family converging to a point of a discrete subset and eventually contained in it is
eventually equal to its limit ({forward}`Filter.Tendsto.eventually_eq_of_isDiscrete`); for a map
continuous at a point and taking values near it in a discrete subgroup, such as a lattice, this says
the map is constant near the point. Similarly, a real family converging along a filter and
eventually in the lattice $`c \mathbb{Z}` is eventually constant
({forward}`Filter.Tendsto.exists_eventually_eq_mul_intCast`); this is how convergent integer-valued
charges stabilize. A real function continuous on a preconnected set and with values there in
$`a \mathbb{Z}`, $`a \ne 0`, is constant on it
({forward}`IsPreconnected.eq_of_forall_exists_eq_mul_intCast`).

For a map $`\mathcal{l}` into a discrete space continuous on a closed set $`s`, the set
$`\{x \mid x \in s \to \ell(x) = y\}`, of the points that are not points of $`s` with value other
than $`y`, is open ({forward}`ContinuousOn.isOpen_setOf_mem_imp_eq`). So it is an open neighbourhood
of {forward_lean}`ℓ ⁻¹' {y} ∩ s` that contains no other points of $`s`.
-/

public section

namespace TauCeti

/-- Inverse evaluation of a family of equivalences into a discrete space is continuous if every
forward evaluation is continuous, whatever the topology on the source of the equivalences. -/
theorem continuous_equiv_symm_apply {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [DiscreteTopology γ] {f : α → β ≃ γ}
    (hf : ∀ c, Continuous fun a => f a c) (b : γ) :
    Continuous fun a => (f a).symm b := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro c
  simpa only [Set.preimage, Set.mem_singleton_iff, Equiv.symm_apply_eq, eq_comm (a := b)] using
    (isOpen_discrete ({b} : Set γ)).preimage (hf c)

/-- *A continuous map lifts along any surjection onto a discrete space.* A continuous map into the
discrete {lean}`C` is locally constant, so composing it with any set-theoretic section of {lean}`p`
is continuous again. -/
theorem exists_continuous_lift {X B C : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace C] [DiscreteTopology C] {p : B → C} (hp : Function.Surjective p)
    {f : X → C} (hf : Continuous f) : ∃ e : X → B, Continuous e ∧ ∀ x, p (e x) = f x :=
  ⟨fun x => Function.surjInv hp (f x),
    (continuous_of_discreteTopology (f := Function.surjInv hp)).comp hf,
    fun x => Function.surjInv_eq hp (f x)⟩

/-- *An injective map into a discrete space reflects continuity.* Continuity into the discrete
{lean}`B` is local constancy, local constancy descends along an injection, and a locally constant
map is continuous. -/
theorem continuous_of_injective_comp {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [DiscreteTopology B] {f : A → B} (hf : Function.Injective f) {a : X → A}
    (h : Continuous fun x => f (a x)) : Continuous a :=
  (IsLocallyConstant.desc a f ((IsLocallyConstant.iff_continuous _).2 h) hf).continuous

/-- A family of continuous maps indexed by a discrete space, read at a continuously varying index,
is continuous: on a discrete index space, continuity in the index is automatic. -/
theorem continuous_uncurry_comp_of_discreteTopology {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [DiscreteTopology Z] {g : X → Z → Y}
    (hg : ∀ z, Continuous fun x => g x z) {a : X → Z} (ha : Continuous a) :
    Continuous fun x => g x (a x) :=
  ((continuous_prod_of_discrete_right (f := Function.uncurry g)).2 hg).comp
    (continuous_id.prodMk ha)

/-- An injective map pulls the discrete topology $`\bot` back to $`\bot`. -/
theorem induced_bot_of_injective {X Y : Type*} {e : X → Y} (he : Function.Injective e) :
    TopologicalSpace.induced e ⊥ = ⊥ := by
  let _ : TopologicalSpace Y := ⊥
  have := discreteTopology_bot Y
  let _ : TopologicalSpace X := TopologicalSpace.induced e ⊥
  exact (Topology.IsEmbedding.discreteTopology ⟨⟨rfl⟩, he⟩).eq_bot

/-- In the topology induced from the discrete topology $`\bot` along $`g : X \to Y`, the
neighbourhood filter of {lean}`x` is the principal filter of the fibre {lean}`g ⁻¹' {g x}`. -/
theorem nhds_induced_bot {X Y : Type*} (g : X → Y) (x : X) :
    @nhds X (TopologicalSpace.induced g ⊥) x = Filter.principal (g ⁻¹' {g x}) := by
  let _ : TopologicalSpace Y := ⊥
  have := discreteTopology_bot Y
  rw [nhds_induced, nhds_discrete]
  exact Filter.comap_pure

end TauCeti

open Topology

namespace Filter

/-- A family converging to a point {lean}`a` of a discrete subset {lean}`s`, and eventually
contained in {lean}`s`, is eventually equal to {lean}`a`. -/
theorem Tendsto.eventually_eq_of_isDiscrete {X Y : Type*} [TopologicalSpace Y] {f : X → Y}
    {l : Filter X} {a : Y} {s : Set Y} (hf : Tendsto f l (𝓝 a)) (ha : a ∈ s)
    (hs : ∀ᶠ x in l, f x ∈ s) (hD : IsDiscrete s) : ∀ᶠ x in l, f x = a := by
  have heq := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf hs
  rwa [nhdsWithin_of_mem_discrete hD ha, tendsto_pure] at heq

/-- A subset containing the limit of an eventually contained family is nondiscrete if the family
is frequently different from the limit. -/
theorem Tendsto.not_isDiscrete {X Y : Type*} [TopologicalSpace Y] {f : X → Y} {l : Filter X}
    {a : Y} {s : Set Y} (hf : Tendsto f l (𝓝 a)) (ha : a ∈ s)
    (hs : ∀ᶠ x in l, f x ∈ s) (hne : ∃ᶠ x in l, f x ≠ a) : ¬ IsDiscrete s := fun hD ↦
  hne ((hf.eventually_eq_of_isDiscrete ha hs hD).mono fun _ h hne ↦ hne h)

/-- A real family that converges along {lean}`l` and eventually lies in the lattice $`c \mathbb{Z}`
is eventually equal to one fixed multiple of {lean}`c`. -/
theorem Tendsto.exists_eventually_eq_mul_intCast {X : Type*} {f : X → ℝ} {l : Filter X}
    {c L : ℝ} (hf : Tendsto f l (𝓝 L)) (h : ∀ᶠ x in l, ∃ n : ℤ, f x = c * n) :
    ∃ n₀ : ℤ, ∀ᶠ x in l, f x = c * n₀ := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨0, eventually_bot⟩
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, h.mono fun x ⟨n, hn⟩ ↦ by rw [hn, zero_mul, zero_mul]⟩
  replace hc : 0 < |c| := abs_pos.2 hc
  -- Two multiples of `c` within `|c| / 2` of the limit are equal.
  have hev := h.and (hf.eventually (Metric.ball_mem_nhds _ (half_pos hc)))
  obtain ⟨x₀, ⟨n₀, hn₀⟩, hx₀⟩ := hev.exists
  refine ⟨n₀, hev.mono fun x ⟨⟨n, hn⟩, hx⟩ ↦ ?_⟩
  have hd : |c * (n - n₀)| < |c| := by
    have := (dist_triangle_right (f x) (f x₀) L).trans_lt
      (add_lt_add (Metric.mem_ball.1 hx) (Metric.mem_ball.1 hx₀))
    rwa [Real.dist_eq, hn, hn₀, ← mul_sub, add_halves] at this
  rw [abs_mul] at hd
  have h1 : |((n - n₀ : ℤ) : ℝ)| < 1 := by
    push_cast
    exact (mul_lt_iff_lt_one_right hc).1 hd
  have h2 : |n - n₀| < 1 := by exact_mod_cast h1
  rw [hn, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)]

/-- A real family converging along {lean}`l` to {lean}`c * (m : ℝ)`, $`c \ne 0`, is eventually
indexed by {lean}`m`: if eventually some integer $`n` with $`P(x, n)` has $`f(x) = c n`, then
eventually $`P(x, m)`. -/
theorem Tendsto.eventually_of_exists_eq_mul_intCast {X : Type*} {f : X → ℝ} {l : Filter X}
    {P : X → ℤ → Prop} {c : ℝ} {m : ℤ} (hc : c ≠ 0) (hf : Tendsto f l (𝓝 (c * m)))
    (h : ∀ᶠ x in l, ∃ n : ℤ, P x n ∧ f x = c * n) : ∀ᶠ x in l, P x m := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  -- The family is eventually one multiple `c n₀`, and its limit forces `n₀ = m`.
  obtain ⟨n₀, hn₀⟩ := hf.exists_eventually_eq_mul_intCast (h.mono fun _ ⟨n, _, hn⟩ ↦ ⟨n, hn⟩)
  have hm : c * m = c * n₀ :=
    tendsto_nhds_unique hf (tendsto_const_nhds.congr' (hn₀.mono fun _ h ↦ h.symm))
  filter_upwards [h, hn₀] with x ⟨n, hPn, hfn⟩ hfx
  rwa [← Int.cast_inj.1 (mul_left_cancel₀ hc (hfn.symm.trans (hfx.trans hm.symm)))]

end Filter

/-- A real function, continuous on a preconnected set {lean}`S` and with values there in the lattice
$`a \mathbb{Z}` for some $`a \ne 0`, is constant on {lean}`S`. -/
theorem IsPreconnected.eq_of_forall_exists_eq_mul_intCast {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S) {a : ℝ} (ha : a ≠ 0)
    (hint : ∀ t ∈ S, ∃ n : ℤ, f t = a * n) {t s : X} (ht : t ∈ S) (hs : s ∈ S) : f t = f s := by
  have h := hS.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
    (hf.div_const a) (fun x hx ↦ ?_) ht hs
  · exact (div_left_inj₀ ha).1 h
  · obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, ?_⟩
    dsimp only
    rw [hn, mul_div_cancel_left₀ _ ha]

namespace ContinuousOn

/-- Let {lean}`ℓ` be a map into a discrete space, continuous on a closed set {lean}`s`. The points
$`x` with $`x \in s \to \mathcal{l} x = y`, that is, all points except the points of {lean}`s` with
value other than {lean}`y`, form an open set. -/
theorem isOpen_setOf_mem_imp_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {s : Set X} {ℓ : X → Y} (hℓ : ContinuousOn ℓ s) (hs : IsClosed s)
    (y : Y) : IsOpen {x | x ∈ s → ℓ x = y} := by
  convert (hℓ.preimage_isClosed_of_isClosed hs (isClosed_discrete {y}ᶜ)).isOpen_compl using 1
  ext x
  simp [imp_iff_not_or]

end ContinuousOn
