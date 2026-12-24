/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Topology.Path.Extend.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Connecting orbits of a real flow

Time translation on the points of a set $`S` defines {forward}`Flow.orbitRelOn`, with no separation
assumption on the phase space; reversing time does not change it
({forward}`Flow.orbitRelOn_reverse`). For the connecting set $`S = W^u(p) \cap W^s(q)` it is
{forward}`Flow.connectingOrbitSetoid`, whose quotient represents unparametrized connecting orbits;
unions of connecting sets, such as the trajectories between two critical submanifolds of a
Morse–Bott function, are handled the same way.

A periodic orbit with a forward or backward limit is constant. A nonconstant orbit with either
limit is therefore injectively parametrized by time. In particular, an orbit connecting distinct
backward and forward limits has the freeness needed to divide parametrized Morse trajectories by
time translation when constructing their moduli spaces.

The argument uses only continuity of the flow and uniqueness of limits, so it also applies to
connecting trajectories in other dynamical systems. The trajectory-space interpretation follows
M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer, 2014, Chapter 2.

A point $`y` whose trajectory tends to $`p` in backward time and to $`q` in forward time traces a
path from $`p` to $`q`, {forward}`Flow.connectingPath`: the trajectory $`t \mapsto \varphi t y`,
read along the logit $`s \mapsto \log (s / (1 - s))`, which reparametrises the open unit interval by
the real line, and completed by its limits at the two ends. Its homotopy class is what parallel
transport in a local coefficient system needs, for instance for Morse boundaries with twisted
coefficients. Reversing time reverses this path
({forward}`Flow.connectingPath_eq_symm_of_eq_reverse`), which is how transport along the
trajectories of $`-f` compares with transport along those of $`f`. Before its end the path stays in
the unstable set of its start, and after its start in the stable set of its end
({forward}`Flow.connectingPath_mem_unstableSet`, {forward}`Flow.connectingPath_mem_stableSet`), when
these sets contain the endpoints. A continuous map intertwining two flows carries connecting paths
to connecting paths ({forward}`Flow.connectingPath_map`), for instance the projections of a product
flow onto its factors, and the path traced by a fixed point is constant
({forward}`Flow.connectingPath_eq_refl`).
-/

public section

open Filter Set Topology

namespace Flow

section OrbitRelation

variable {E : Type*} [TopologicalSpace E] {φ : _root_.Flow ℝ E} {S : Set E}

/-- Time translation on the points of a set {lean}`S`, obtained by restricting the ambient orbit
relation. The topology on its quotient is the quotient of the subspace topology of {lean}`S`. For
the connecting set $`S = W^u(p) \cap W^s(q)` its classes are the unparametrized orbits from $`p` to
$`q`. -/
def orbitRelOn (φ : _root_.Flow ℝ E) (S : Set E) : Setoid ↥S :=
  (@AddAction.orbitRel ℝ E _ φ.toAddAction).comap Subtype.val

/-- Two points of {lean}`S` are related exactly when one is a time translate of the other. -/
@[simp]
theorem orbitRelOn_apply (x y : ↥S) : orbitRelOn φ S x y ↔ ∃ t : ℝ, φ t y.val = x.val :=
  Iff.rfl

/-- The reversed flow has the same orbits, so the same orbit relation on {lean}`S`. -/
@[simp]
theorem orbitRelOn_reverse (φ : _root_.Flow ℝ E) (S : Set E) :
    orbitRelOn φ.reverse S = orbitRelOn φ S := by
  ext x y
  simp only [orbitRelOn_apply, ← Flow.mem_orbit_iff, orbit_reverse]

/-- Time translation on connecting points: the orbit relation on $`W^u(p) \cap W^s(q)`. Its quotient
represents unparametrized orbits from {lean}`p` to {lean}`q`, with the quotient of the connecting
set's subspace topology. -/
abbrev connectingOrbitSetoid (φ : _root_.Flow ℝ E) (p q : E) :
    Setoid ↥(unstableSet φ p ∩ stableSet φ q) :=
  orbitRelOn φ (unstableSet φ p ∩ stableSet φ q)

end OrbitRelation

variable {α : Type*} [TopologicalSpace α] [T1Space α]
  {φ : _root_.Flow ℝ α} {p q x : α}

/-- An orbit connecting distinct backward and forward limits has a free time parameter. -/
theorem orbit_injective_of_ne_of_mem_unstableSet_inter_stableSet
    (hpq : p ≠ q) (hx : x ∈ unstableSet φ p ∩ stableSet φ q) :
    Function.Injective (fun t : ℝ => φ t x) := by
  by_cases hxq : x = q
  · apply orbit_injective_of_mem_unstableSet_of_ne hx.1
    intro hxp
    exact hpq (hxp.symm.trans hxq)
  · exact orbit_injective_of_mem_stableSet_of_ne hx.2 hxq

section ConnectingPath

variable {α : Type*} [TopologicalSpace α] {φ : _root_.Flow ℝ α} {p q y : α}

/-- *The path traced by a connecting trajectory.* If the trajectory of {lean}`y` tends to {lean}`p`
in backward time and to {lean}`q` in forward time, then it traces a path from {lean}`p` to
{lean}`q`: at $`s \in (0, 1)` it passes through $`\varphi (\log (s / (1 - s))) y`
({forward}`Flow.connectingPath_apply_of_mem_Ioo`), and its ends are the two limits. -/
noncomputable def connectingPath (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) : Path p q :=
  Path.ofTendstoAtBotAtTop (φ.continuous continuous_id continuous_const) (mem_unstableSet.1 hp)
    (mem_stableSet.1 hq)

/-- On the interior of the unit interval, the path traced by a connecting trajectory is the
trajectory at time $`\log (s / (1 - s))`. -/
@[simp]
theorem connectingPath_apply_of_mem_Ioo (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q)
    {s : unitInterval} (hs : s ∈ Ioo (0 : unitInterval) 1) :
    connectingPath hp hq s = φ (Real.log (s / (1 - s))) y := by
  simp only [connectingPath, Path.ofTendstoAtBotAtTop_apply_of_mem_Ioo _ _ _ hs, id_eq]

/-- The path traced by a connecting trajectory passes through the point {lean}`y` defining it, at
the middle of the unit interval. -/
theorem connectingPath_apply_half (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) :
    connectingPath hp hq ⟨1 / 2, by norm_num, by norm_num⟩ = y := by
  rw [connectingPath_apply_of_mem_Ioo hp hq
    (by constructor <;> (rw [← Subtype.coe_lt_coe]; norm_num))]
  norm_num

/-- Before its end, the path traced by a connecting trajectory from {lean}`p` lies in the unstable
set of {lean}`p`, provided {lean}`p` itself does. -/
theorem connectingPath_mem_unstableSet (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q)
    (hpp : p ∈ unstableSet φ p) {s : unitInterval} (hs : (s : ℝ) < 1) :
    connectingPath hp hq s ∈ unstableSet φ p := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rwa [Path.source]
  · rw [connectingPath_apply_of_mem_Ioo hp hq ⟨unitInterval.pos_iff_ne_zero.2 hs0, hs⟩,
      apply_mem_unstableSet_iff]
    exact hp

/-- After its start, the path traced by a connecting trajectory to {lean}`q` lies in the stable set
of {lean}`q`, provided {lean}`q` itself does. -/
theorem connectingPath_mem_stableSet (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q)
    (hqq : q ∈ stableSet φ q) {s : unitInterval} (hs : 0 < (s : ℝ)) :
    connectingPath hp hq s ∈ stableSet φ q := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rwa [Path.target]
  · rw [connectingPath_apply_of_mem_Ioo hp hq ⟨hs, unitInterval.lt_one_iff_ne_one.2 hs1⟩,
      apply_mem_stableSet_iff]
    exact hq

/-- *Reversing the flow reverses the connecting path.* If {lean}`ψ` is the time reversal of
{lean}`φ`, a point {lean}`y` whose {lean}`φ`-trajectory runs from {lean}`p` to {lean}`q` has a
{lean}`ψ`-trajectory running from {lean}`q` to {lean}`p`, and the path it traces for {lean}`ψ` is
the reverse of the path it traces for {lean}`φ`: the logit reparametrization
$`s \mapsto \log (s / (1 - s))` changes sign under $`s \mapsto 1 - s`. -/
theorem connectingPath_eq_symm_of_eq_reverse {ψ : _root_.Flow ℝ α} (h : ψ = φ.reverse)
    (hp : y ∈ unstableSet φ p) (hq : y ∈ stableSet φ q) (hq' : y ∈ unstableSet ψ q)
    (hp' : y ∈ stableSet ψ p) :
    connectingPath hq' hp' = (connectingPath hp hq).symm := by
  subst h
  ext s
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    with rfl | rfl | hs
  · simp
  · simp
  have hs' : unitInterval.symm s ∈ Ioo (0 : unitInterval) 1 :=
    ⟨unitInterval.pos_iff_ne_zero.2 (mt unitInterval.symm_eq_zero.1 hs.2.ne),
      unitInterval.lt_one_iff_ne_one.2 (mt unitInterval.symm_eq_one.1 hs.1.ne')⟩
  rw [connectingPath_apply_of_mem_Ioo _ _ hs, Path.symm_apply, Function.comp_apply,
    connectingPath_apply_of_mem_Ioo _ _ hs', _root_.Flow.reverse_apply, unitInterval.coe_symm_eq,
    sub_sub_cancel, ← Real.log_inv, inv_div]

/-- *A semiconjugacy carries connecting paths to connecting paths.* If a continuous map {lean}`π`
intertwines {lean}`φ` with a flow {lean}`ψ`, so that {lean}`∀ t x, π (φ t x) = ψ t (π x)`, then the
image under {lean}`π` of the path traced by a connecting trajectory of {lean}`φ` through {lean}`y`
is the path traced by the trajectory of {lean}`ψ` through {lean}`π y`. -/
theorem connectingPath_map {β : Type*} [TopologicalSpace β] {ψ : _root_.Flow ℝ β} {π : α → β}
    (hπ : Continuous π) (hφψ : ∀ t x, π (φ t x) = ψ t (π x)) (hp : y ∈ unstableSet φ p)
    (hq : y ∈ stableSet φ q) (hp' : π y ∈ unstableSet ψ (π p))
    (hq' : π y ∈ stableSet ψ (π q)) :
    (connectingPath hp hq).map hπ = connectingPath hp' hq' := by
  ext s
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (x := s) ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    with rfl | rfl | hs
  · simp
  · simp
  rw [Path.map_coe, Function.comp_apply, connectingPath_apply_of_mem_Ioo _ _ hs,
    connectingPath_apply_of_mem_Ioo _ _ hs, hφψ]

/-- *The path traced by a fixed point is constant.* If {lean}`y` is fixed by the flow, the path
traced by its trajectory, from {lean}`y` to {lean}`y`, is the constant path. -/
theorem connectingPath_eq_refl (hy : ∀ t, φ t y = y) (hp : y ∈ unstableSet φ y)
    (hq : y ∈ stableSet φ y) : connectingPath hp hq = Path.refl y :=
  Path.ofTendstoAtBotAtTop_eq_refl _ _ _ hy

end ConnectingPath

end Flow

end
