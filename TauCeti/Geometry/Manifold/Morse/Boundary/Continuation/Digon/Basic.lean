/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transition
public import TauCeti.Geometry.Manifold.Morse.Boundary.DigonHomotopy
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Basic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# Digon trajectories through the transition maps of the slab

Let $`f_0` and $`f_1` be Morse functions on a compact boundaryless manifold $`M`, with
pseudo-gradients $`X_0` and $`X_1` adapted to them. The mod-two digon homotopy of a family
$`V(\lambda)` of fields on $`M \times \mathbb{R}` ({name}`TauCeti.morseDigonHomotopy`) counts the
_digon trajectories_: the pairs of a parameter $`\lambda \in [0, 1]` and a trajectory of
$`V(\lambda)` from $`(p, 0)` to $`(q, 1)`, recorded by $`\lambda` and the point of the trajectory on
the middle level $`t = 1 / 2` ({name}`TauCeti.morseDigonSlice`). This file describes these
trajectories through the transition maps of the slab, as was done for a single continuation field in
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Transition`.

*Families of continuation fields.* A family $`V` is a _family of continuation fields_ from $`X_0` to
$`X_1` at rate $`C` ({forward}`TauCeti.IsContinuationFamily`) when, for every parameter
$`\lambda \in [0, 1]`, the time component of $`V(\lambda)` in the open slab is $`C t (1 - t^2)`, and
its space component is $`X_0` near $`t = 0` and $`X_1` near $`t = 1`, on neighbourhoods of the two
ends that do not depend on $`\lambda`. Each $`V(\lambda)` is then a continuation field
({forward}`TauCeti.IsContinuationFamily.isContinuationField`). The constant family at a continuation
field is a family of continuation fields ({forward}`TauCeti.isContinuationFamily_const_iff`), and
two continuation fields $`V_0` and $`V_1` with the same ends and the same rate are joined by the
family $`(1 - \lambda) \cdot V_0 + \lambda \cdot V_1`
({forward}`TauCeti.IsContinuationField.isContinuationFamily_one_sub_smul_add_smul`), the digon with
edges $`V_0` and $`V_1`.

*Digon trajectories through the transition maps.* Write $`\varphi^\lambda_{s, t}` for the
time-dependent flow of the space component of $`V(\lambda)` along the base trajectory
{forward_lean}`β = TauCeti.intervalBaseOrbit C` ({name}`TauCeti.continuationSpaceField`), and
$`\sigma` for the time with $`\beta \sigma = 1 / 2`. Since the windows near the ends of the slab are
uniform in $`\lambda`, the description of continuation trajectories by the transition maps
({name}`TauCeti.IsContinuationField.morseContinuationSlice_eq_preimage`) applies with the same times
$`a` and $`b` to all parameters at once: for every sufficiently negative $`a` and every sufficiently
positive $`b`, the digon slice from $`p` to $`q` consists of the pairs $`(\lambda, x)` with
$`\lambda \in [0, 1]`, $`\varphi^\lambda_{\sigma, a}(x) \in W^u_{X_0}(p)` and
$`\varphi^\lambda_{\sigma, b}(x) \in W^s_{X_1}(q)`
({forward}`TauCeti.IsContinuationFamily.eventually_morseDigonSlice_eq`). So the map
$`(\lambda, x) \mapsto (\lambda, \varphi^\lambda_{\sigma, a}(x))` is a bijection from the digon
slice onto the set {forward}`TauCeti.morseDigonTransitionSlice` of pairs $`(\lambda, y)` with
$`\lambda \in [0, 1]` and $`y \in W^u_{X_0}(p) \cap (\varphi^\lambda_{a, b})^{-1} (W^s_{X_1}(q))`
({forward}`TauCeti.IsContinuationFamily.eventually_bijOn_morseDigonSlice`): the digon trajectories
are the points of the intersections of the unstable manifolds of $`X_0` with the preimages of the
stable manifolds of $`X_1` under the one-parameter family of transition diffeomorphisms
$`\varphi^\lambda_{a, b}` of $`M`.

*The digon identity.* Consequently the mod-two digon homotopy of $`V` is the degree-one map of these
intersections
({forward}`TauCeti.IsContinuationFamily.eventually_morseDegreeOneMap_morseDigonSlice_eq`), and the
digon identity $`\partial_1 \circ K + K \circ \partial_0 = F^0 + F^1` of
{name}`TauCeti.morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff` holds exactly when,
between critical points $`p` of $`f_0` and $`q` of $`f_1` of the same index, the configurations of
these intersections broken at the source and at the target, together with the points of
$`W^u_{X_0}(p) \cap (\varphi^0_{a, b})^{-1} (W^s_{X_1}(q))` and of
$`W^u_{X_0}(p) \cap (\varphi^1_{a, b})^{-1} (W^s_{X_1}(q))` on the two edges, are evenly many in
total
({forward (full := TauCeti.IsContinuationFamily.eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff)}`IsContinuationFamily.eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff`).
This criterion is a statement about a one-parameter family of diffeomorphisms of $`M` and the stable
and unstable manifolds of two pseudo-gradients, in which the trajectory spaces of the slab no longer
appear.

*Transversality and finiteness.* The intersections through the transition maps are the parametrized
intersections of the family $`\lambda \mapsto \varphi^\lambda_{a, b}`
({forward}`TauCeti.morseDigonTransitionSlice_eq_parametrizedPairSlice`). The family of continuation
fields is *transverse* ({forward}`TauCeti.IsTransverseContinuationFamily`) when, for all
sufficiently negative $`a` and sufficiently positive $`b`, this family of transition maps is a
Morse–Smale family of pairs ({name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`).
This is a condition on the whole family, not on each continuation $`V(\lambda)` separately. For a
transverse family whose transition maps are continuous jointly in the parameter and the point, and
differentiable at the digon trajectories, the digon trajectories between critical points whose
indices rise by at least one are finitely many
({forward}`TauCeti.IsContinuationFamily.finite_morseDigonSlice`), which is the finiteness hypothesis
of the digon identity above. When the family $`V` is jointly $`C^1` in the parameter and the point,
its transition maps are jointly $`C^1`
({name}`TauCeti.contMDiff_uncurry_timeDependentFlowOf_continuationSpaceField`), so this finiteness
holds for every transverse family of this kind
({forward}`TauCeti.IsContinuationFamily.finite_morseDigonSlice_of_contMDiff`).

## Main declarations

* {forward}`TauCeti.IsContinuationFamily`: families of continuation fields with uniform end windows.
* {forward}`TauCeti.IsContinuationField.isContinuationFamily_one_sub_smul_add_smul`: the family
  joining two continuation fields.
* {forward}`TauCeti.morseDigonTransitionSlice`: the parametrized intersections
  $`W^u_{X_0}(p) \cap (\varphi^\lambda_{a, b})^{-1} (W^s_{X_1}(q))`, $`\lambda \in [0, 1]`.
* {forward}`TauCeti.IsContinuationFamily.eventually_bijOn_morseDigonSlice`: the digon trajectories
  correspond to the points of these intersections.
* {forward (full := TauCeti.IsContinuationFamily.eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff)}`eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff`,
  in the namespace {forward}`TauCeti.IsContinuationFamily`: the digon identity in terms of these
  intersections.
* {forward}`TauCeti.IsTransverseContinuationFamily`: the transversality condition for a family of
  continuation fields.
* {forward}`TauCeti.IsContinuationFamily.finite_morseDigonSlice`: for a transverse family, the rigid
  digon trajectories are finitely many.
* {forward}`TauCeti.IsContinuationFamily.finite_morseDigonSlice_of_contMDiff`: the same for a
  transverse family which is jointly $`C^1` in the parameter and the point, with no hypothesis on
  its transition maps.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations give chain homotopic
  continuation maps, through the trajectories of a one-parameter family of time-dependent
  pseudo-gradients).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C : ℝ}

/-! ### Families of continuation fields -/

/-- A *family of continuation fields* from {lean}`X₀` to {lean}`X₁` at rate {lean}`C`: a family
$`V(\lambda)` of vector fields on $`M \times \mathbb{R}` such that, for every parameter
$`\lambda \in [0, 1]`, the time component of $`V(\lambda)` in the open slab $`0 < t < 1` is
$`C t (1 - t^2)`, and its space component is {lean}`X₀` near $`t = 0` and {lean}`X₁` near $`t = 1`,
on neighbourhoods of the two ends of the slab that do not depend on $`\lambda`. Each field
$`V(\lambda)` with $`\lambda \in [0, 1]` is a continuation field
({forward}`TauCeti.IsContinuationFamily.isContinuationField`); only these parameters are read. -/
structure IsContinuationFamily (X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x) (C : ℝ)
    (V : ℝ → (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z) : Prop where
  /-- In the open slab, the time component of every field of the family is $`C t (1 - t^2)`. -/
  snd_eq : ∀ l ∈ Icc (0 : ℝ) 1, ∀ z : M × ℝ, z.2 ∈ Ioo 0 1 →
    (V l z : E × ℝ).2 = C * z.2 * (1 - z.2 ^ 2)
  /-- Near $`t = 0`, uniformly in the parameter, the space component is {lean}`X₀`. -/
  eventually_fst_eq_left : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l ∈ Icc (0 : ℝ) 1, ∀ x,
    (V l (x, t) : E × ℝ).1 = X₀ x
  /-- Near $`t = 1`, uniformly in the parameter, the space component is {lean}`X₁`. -/
  eventually_fst_eq_right : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ l ∈ Icc (0 : ℝ) 1, ∀ x,
    (V l (x, t) : E × ℝ).1 = X₁ x

/-- *The fields of a family of continuation fields are continuation fields*, for the parameters
in $`[0, 1]`. -/
theorem IsContinuationFamily.isContinuationField
    {V : ℝ → (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
    (hV : IsContinuationFamily X₀ X₁ C V) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsContinuationField X₀ X₁ C (V l) where
  snd_eq := hV.snd_eq l hl
  eventually_fst_eq_left := hV.eventually_fst_eq_left.mono fun _ h ↦ h l hl
  eventually_fst_eq_right := hV.eventually_fst_eq_right.mono fun _ h ↦ h l hl

/-- *The constant family.* The constant family at a field {lean}`V` is a family of continuation
fields from {lean}`X₀` to {lean}`X₁` exactly when {lean}`V` is a continuation field from {lean}`X₀`
to {lean}`X₁`. -/
@[simp]
theorem isContinuationFamily_const_iff {V : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z} :
    IsContinuationFamily X₀ X₁ C (fun _ ↦ V) ↔ IsContinuationField X₀ X₁ C V :=
  ⟨fun h ↦ h.isContinuationField (left_mem_Icc.2 zero_le_one), fun h ↦
    { snd_eq := fun _ _ ↦ h.snd_eq
      eventually_fst_eq_left := h.eventually_fst_eq_left.mono fun _ h _ _ ↦ h
      eventually_fst_eq_right := h.eventually_fst_eq_right.mono fun _ h _ _ ↦ h }⟩

/-- The space component of $`(1 - \lambda) \cdot v + \lambda \cdot w`, for tangent vectors {lean}`v`
and {lean}`w` of $`M \times \mathbb{R}`. -/
private theorem fst_one_sub_smul_add_smul {z : M × ℝ}
    (v w : TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z) (l : ℝ) :
    ((1 - l) • v + l • w : E × ℝ).1 = (1 - l) • (v : E × ℝ).1 + l • (w : E × ℝ).1 :=
  -- The operations of the tangent space are those of `E × ℝ`.
  rfl

/-- *The family joining two continuations.* Two continuation fields {lean}`V₀` and {lean}`V₁` from
{lean}`X₀` to {lean}`X₁` at the same rate {lean}`C` are joined by the family
$`(1 - \lambda) \cdot V_0 + \lambda \cdot V_1` of continuation fields, with {lean}`V₀` at
$`\lambda = 0` and {lean}`V₁` at $`\lambda = 1`. -/
theorem IsContinuationField.isContinuationFamily_one_sub_smul_add_smul
    {V₀ V₁ : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
    (h₀ : IsContinuationField X₀ X₁ C V₀) (h₁ : IsContinuationField X₀ X₁ C V₁) :
    IsContinuationFamily X₀ X₁ C fun l z ↦ (1 - l) • V₀ z + l • V₁ z where
  snd_eq l _ z hz := by
    have h₀' : (V₀ z : E × ℝ).2 = C * z.2 * (1 - z.2 ^ 2) := h₀.snd_eq z hz
    have h₁' : (V₁ z : E × ℝ).2 = C * z.2 * (1 - z.2 ^ 2) := h₁.snd_eq z hz
    -- The operations of the tangent space are those of `E × ℝ`.
    calc ((1 - l) • V₀ z + l • V₁ z : E × ℝ).2 =
          (1 - l) * (V₀ z : E × ℝ).2 + l * (V₁ z : E × ℝ).2 := rfl
      _ = C * z.2 * (1 - z.2 ^ 2) := by rw [h₀', h₁']; ring
  eventually_fst_eq_left := by
    filter_upwards [h₀.eventually_fst_eq_left, h₁.eventually_fst_eq_left] with t ht₀ ht₁ l _ x
    rw [fst_one_sub_smul_add_smul, ht₀ x, ht₁ x]
    exact Convex.combo_self (sub_add_cancel 1 l) _
  eventually_fst_eq_right := by
    filter_upwards [h₀.eventually_fst_eq_right, h₁.eventually_fst_eq_right] with t ht₀ ht₁ l _ x
    rw [fst_one_sub_smul_add_smul, ht₀ x, ht₁ x]
    exact Convex.combo_self (sub_add_cancel 1 l) _

namespace IsContinuationFamily

variable {V : ℝ → (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  (hV : IsContinuationFamily X₀ X₁ C V) (hC : 0 < C)

include hV hC

/-- For $`C > 0`, the space components of a family of continuation fields along the base trajectory
are all {lean}`X₀` before a common time. -/
theorem exists_forall_lt_continuationSpaceField_eq :
    ∃ a₀, ∀ s < a₀, ∀ l ∈ Icc (0 : ℝ) 1, continuationSpaceField C (V l) s = X₀ := by
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.1
    ((tendsto_intervalBaseOrbit_atBot_nhdsGT hC).eventually hV.eventually_fst_eq_left)
  exact ⟨a₀, fun s hs l hl ↦ funext fun x ↦ by
    rw [continuationSpaceField_apply]
    exact ha₀ s hs.le l hl x⟩

/-- For $`C > 0`, the space components of a family of continuation fields along the base trajectory
are all {lean}`X₁` after a common time. -/
theorem exists_forall_gt_continuationSpaceField_eq :
    ∃ b₀, ∀ s > b₀, ∀ l ∈ Icc (0 : ℝ) 1, continuationSpaceField C (V l) s = X₁ := by
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1
    ((tendsto_intervalBaseOrbit_atTop_nhdsLT hC).eventually hV.eventually_fst_eq_right)
  exact ⟨b₀, fun s hs l hl ↦ funext fun x ↦ by
    rw [continuationSpaceField_apply]
    exact hb₀ s hs.le l hl x⟩

end IsContinuationFamily

/-! ### Digon trajectories through the transition maps -/

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {V : ℝ → (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}

variable (C V) in
/-- *The digon trajectories through the transition maps* from time {lean}`a` to time {lean}`b`,
between {lean}`p` and {lean}`q`: the pairs $`(\lambda, y)` with $`\lambda \in [0, 1]`, $`y` in the
unstable manifold of {lean}`p` for {lean}`X₀`, and $`\varphi^\lambda_{a, b}(y)` in the stable
manifold of {lean}`q` for {lean}`X₁`, where $`\varphi^\lambda` is the time-dependent flow of the
space component of $`V(\lambda)` along the base trajectory ({name}`TauCeti.continuationSpaceField`).
For a family of continuation fields, a very negative {lean}`a` and a very positive {lean}`b`, they
correspond to the digon trajectories from {lean}`p` to {lean}`q`
({forward}`TauCeti.IsContinuationFamily.eventually_bijOn_morseDigonSlice`). -/
def morseDigonTransitionSlice (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (a b : ℝ) (p q : M) : Set (ℝ × M) :=
  {y | y.1 ∈ Icc 0 1 ∧ y.2 ∈ hX₀.flow.unstableSet p ∧
    timeDependentFlowOf (continuationSpaceField C (V y.1)) a b y.2 ∈ hX₁.flow.stableSet q}

/-- Membership in the digon trajectories through the transition maps. -/
@[simp]
theorem mem_morseDigonTransitionSlice {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {a b : ℝ} {p q : M} {y : ℝ × M} :
    y ∈ morseDigonTransitionSlice C V hX₀ hX₁ a b p q ↔
      y.1 ∈ Icc 0 1 ∧ y.2 ∈ hX₀.flow.unstableSet p ∧
        timeDependentFlowOf (continuationSpaceField C (V y.1)) a b y.2 ∈ hX₁.flow.stableSet q :=
  Iff.rfl

/-- The digon trajectories through the transition maps from time {lean}`a` to time {lean}`b` are the
parametrized intersections of the family of transition maps
$`\lambda \mapsto \varphi^\lambda_{a, b}`. -/
theorem morseDigonTransitionSlice_eq_parametrizedPairSlice {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {a b : ℝ} {p q : M} :
    morseDigonTransitionSlice C V hX₀ hX₁ a b p q =
      hX₀.parametrizedPairSlice hX₁
        (fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b) p q := by
  ext
  rw [mem_morseDigonTransitionSlice, IsAdaptedPseudoGradient.mem_parametrizedPairSlice]

variable (C V) in
/-- *The transversality condition for a family of continuation fields* $`V(\lambda)`,
$`\lambda \in [0, 1]`, from the pseudo-gradient {lean}`X₀` to the pseudo-gradient {lean}`X₁`. Let
$`\varphi^\lambda_{s, t}` be the time-dependent flow of the space component of $`V(\lambda)` along
the base trajectory {lean}`TauCeti.intervalBaseOrbit C` ({name}`TauCeti.continuationSpaceField`).
The family is transverse when, for all sufficiently negative times $`a` and sufficiently positive
times $`b`, the family of transition maps $`\lambda \mapsto \varphi^\lambda_{a, b}` is a Morse–Smale
family of pairs ({name}`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`): at every
digon trajectory $`(\lambda, y)` through the transition maps from $`p` to $`q`, the derivative of
$`(\lambda, y) \mapsto \varphi^\lambda_{a, b}(y)` carries $`\mathbb{R} \times T_y W^u_{X_0}(p)` onto
a subspace which, together with the tangent space of $`W^s_{X_1}(q)`, spans the tangent space of
{lean}`M`. Each single continuation $`V(\lambda)` need not be transverse. -/
def IsTransverseContinuationFamily (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) : Prop :=
  ∀ᶠ a in atBot, ∀ᶠ b in atTop, hX₀.IsParametrizedMorseSmalePair hX₁
    fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b

/-- The unfolding of {name}`TauCeti.IsTransverseContinuationFamily`. -/
theorem isTransverseContinuationFamily_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} :
    IsTransverseContinuationFamily C V hX₀ hX₁ ↔ ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      hX₀.IsParametrizedMorseSmalePair hX₁
        fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b :=
  Iff.rfl

namespace IsContinuationFamily

variable (hV : IsContinuationFamily X₀ X₁ C V) (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hC : 0 < C)
  (hVs : ∀ l ∈ Icc (0 : ℝ) 1, ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent 1
    fun z ↦ (⟨z, V l z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))

include hVs in
/-- For the parameters in $`[0, 1]`, the time-dependent flows of the space components compose. -/
private theorem flow_trans {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (r s t : ℝ) (x : M) :
    timeDependentFlowOf (continuationSpaceField C (V l)) s t
        (timeDependentFlowOf (continuationSpaceField C (V l)) r s x) =
      timeDependentFlowOf (continuationSpaceField C (V l)) r t x :=
  TauCeti.timeDependentFlowOf_trans
    (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
      (contMDiff_continuationSpaceField (C := C) (hVs l hl)))
    (contMDiff_continuationSpaceField (C := C) (hVs l hl)) r s t x

include hV hX₀ hX₁ hC hVs in
/-- *The digon slices through the transition maps of the slab.* Let {lean}`V` be a family of $`C^1`
continuation fields from {lean}`X₀` to {lean}`X₁` at rate $`C > 0`, let $`\varphi^\lambda` be the
time-dependent flow of the space component of $`V(\lambda)` along the base trajectory $`\beta`, and
let {lean}`σ` be the time at which $`\beta \sigma = 1 / 2`. Then for every sufficiently negative
time $`a` and every sufficiently positive time $`b`, the digon slice from $`p` to $`q` consists of
the pairs $`(\lambda, x)` with $`\lambda \in [0, 1]`, $`\varphi^\lambda_{\sigma, a}(x)` in the
unstable manifold of $`p` for {lean}`X₀` and $`\varphi^\lambda_{\sigma, b}(x)` in the stable
manifold of $`q` for {lean}`X₁`, for all $`p` and $`q` at once. -/
theorem eventually_morseDigonSlice_eq {σ : ℝ} (hσ : intervalBaseOrbit C σ = 1 / 2) :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop, ∀ p q : M, morseDigonSlice V p q =
      {y | y.1 ∈ Icc 0 1 ∧
        timeDependentFlowOf (continuationSpaceField C (V y.1)) σ a y.2 ∈
          hX₀.flow.unstableSet p ∧
        timeDependentFlowOf (continuationSpaceField C (V y.1)) σ b y.2 ∈
          hX₁.flow.stableSet q} := by
  obtain ⟨a₀, ha₀⟩ := hV.exists_forall_lt_continuationSpaceField_eq hC
  obtain ⟨b₀, hb₀⟩ := hV.exists_forall_gt_continuationSpaceField_eq hC
  filter_upwards [eventually_lt_atBot a₀] with a ha
  filter_upwards [eventually_gt_atTop b₀] with b hb
  intro p q
  ext y
  rw [mem_morseDigonSlice, Set.mem_ofPred_eq]
  refine and_congr_right fun hl ↦ ?_
  rw [(hV.isContinuationField hl).morseContinuationSlice_eq_preimage hX₀ hX₁ hC (hVs _ hl) hσ
    (fun s hs ↦ ha₀ s hs _ hl) (fun s hs ↦ hb₀ s hs _ hl) ha hb]
  rfl

include hV hX₀ hX₁ hC hVs in
/-- *The digon trajectories are the points of the intersections through the transition maps.* Let
{lean}`V` be a family of $`C^1` continuation fields from {lean}`X₀` to {lean}`X₁` at rate $`C > 0`,
let $`\varphi^\lambda` be the time-dependent flow of the space component of $`V(\lambda)` along the
base trajectory $`\beta`, and let {lean}`σ` be the time at which $`\beta \sigma = 1 / 2`. Then for
every sufficiently negative time $`a` and every sufficiently positive time $`b`, the map
$`(\lambda, x) \mapsto (\lambda, \varphi^\lambda_{\sigma, a}(x))` is a bijection from the digon
slice from $`p` to $`q` onto the pairs $`(\lambda, y)` with $`\lambda \in [0, 1]` and
$`y \in W^u_{X_0}(p) \cap (\varphi^\lambda_{a, b})^{-1} (W^s_{X_1}(q))`, for all $`p` and $`q` at
once. -/
theorem eventually_bijOn_morseDigonSlice {σ : ℝ} (hσ : intervalBaseOrbit C σ = 1 / 2) :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop, ∀ p q : M,
      BijOn (fun y : ℝ × M ↦
          (y.1, timeDependentFlowOf (continuationSpaceField C (V y.1)) σ a y.2))
        (morseDigonSlice V p q) (morseDigonTransitionSlice C V hX₀ hX₁ a b p q) := by
  filter_upwards [hV.eventually_morseDigonSlice_eq hX₀ hX₁ hC hVs hσ] with a ha
  filter_upwards [ha] with b hb p q
  rw [hb p q]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, x⟩ ⟨hl, hp, hq⟩
    exact ⟨hl, hp, by rwa [flow_trans hVs hl]⟩
  · rintro ⟨l, x⟩ ⟨hl, -⟩ ⟨l', x'⟩ - h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    -- Flowing back from `a` to `σ` recovers the point on the middle level.
    have h' := congrArg (timeDependentFlowOf (continuationSpaceField C (V l)) a σ) h
    simp only [flow_trans hVs hl, timeDependentFlowOf_self] at h'
    rw [h']
  · rintro ⟨l, y⟩ ⟨hl, hp, hq⟩
    refine ⟨(l, timeDependentFlowOf (continuationSpaceField C (V l)) a σ y), ⟨hl, ?_, ?_⟩, ?_⟩
    · rwa [flow_trans hVs hl, timeDependentFlowOf_self]
    · rwa [flow_trans hVs hl]
    · simp [flow_trans hVs hl, timeDependentFlowOf_self]

include hV hX₀ hX₁ hC hVs in
/-- *The digon homotopy through the transition maps.* Let {lean}`V` be a family of $`C^1`
continuation fields from {lean}`X₀` to {lean}`X₁` at rate $`C > 0`, between pseudo-gradients adapted
to Morse functions {lean}`f₀` and {lean}`f₁`. For every sufficiently negative time $`a` and every
sufficiently positive time $`b`, the mod-two digon homotopy of {lean}`V` is the degree-one map of
the intersections $`W^u_{X_0}(p) \cap (\varphi^\lambda_{a, b})^{-1} (W^s_{X_1}(q))`,
$`\lambda \in [0, 1]`. -/
theorem eventually_morseDegreeOneMap_morseDigonSlice_eq (hf₁ : IsMorse 𝓘(ℝ, E) f₁) :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop, morseDegreeOneMap f₀ hf₁ (morseDigonSlice V) =
      morseDegreeOneMap f₀ hf₁ (morseDigonTransitionSlice C V hX₀ hX₁ a b) := by
  obtain ⟨σ, hσ⟩ := exists_intervalBaseOrbit_eq hC.ne' (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  filter_upwards [hV.eventually_bijOn_morseDigonSlice hX₀ hX₁ hC hVs hσ] with a ha
  filter_upwards [ha] with b hb
  exact morseDegreeOneMap_congr_ncard hf₁ fun p q _ ↦ (hb p q).ncard_eq

variable {hX₀ hX₁} (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)

include hV hC hVs h₀ hf₀ h₁ in
/-- *The digon identity through the transition maps.* Let {lean}`V` be a family of $`C^1`
continuation fields from {lean}`X₀` to {lean}`X₁` at rate $`C > 0`, between Morse–Smale
pseudo-gradients adapted to Morse functions {lean}`f₀` and {lean}`f₁`, whose digon slices between
critical points with indices differing by one are finite. For every sufficiently negative time $`a`
and every sufficiently positive time $`b`, the mod-two digon homotopy $`K` of {lean}`V` satisfies
$`\partial_1 \circ K + K \circ \partial_0 = F^0 + F^1`, for the continuation maps $`F^0` and $`F^1`
along {lean}`V 0` and {lean}`V 1`, exactly when, between any critical point $`p` of {lean}`f₀` and
any critical point $`q` of {lean}`f₁` of the same index, the configurations of the intersections
$`W^u_{X_0}(\cdot) \cap (\varphi^\lambda_{a, b})^{-1} (W^s_{X_1}(\cdot))` broken at the source and
at the target, together with the points of
$`W^u_{X_0}(p) \cap (\varphi^0_{a, b})^{-1} (W^s_{X_1}(q))` and of
$`W^u_{X_0}(p) \cap (\varphi^1_{a, b})^{-1} (W^s_{X_1}(q))`, are evenly many in total. -/
theorem eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff
    (hfin : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 →
        (morseDigonSlice V p q).Finite) :
    ∀ᶠ a in atBot, ∀ᶠ b in atTop,
      (h₁.morseBoundary hf₁ ∘ₗ morseDegreeOneMap f₀ hf₁ (morseDigonSlice V) +
          morseDegreeOneMap f₀ hf₁ (morseDigonSlice V) ∘ₗ h₀.morseBoundary hf₀ =
        morseContinuationMap f₀ hf₁ (V 0) + morseContinuationMap f₀ hf₁ (V 1) ↔
      ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁),
        manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q →
          Even ((morseSourceBrokenDegreeOneSet f₁
              (morseDigonTransitionSlice C V hX₀ hX₁ a b) hX₀ p q).ncard +
            (morseTargetBrokenDegreeOneSet f₀
              (morseDigonTransitionSlice C V hX₀ hX₁ a b) hX₁ p q).ncard +
            (hX₀.flow.unstableSet p ∩ timeDependentFlowOf (continuationSpaceField C (V 0)) a b ⁻¹'
              hX₁.flow.stableSet q).ncard +
            (hX₀.flow.unstableSet p ∩ timeDependentFlowOf (continuationSpaceField C (V 1)) a b ⁻¹'
              hX₁.flow.stableSet q).ncard)) := by
  obtain ⟨σ, hσ⟩ := exists_intervalBaseOrbit_eq hC.ne' (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.2 zero_le_one
  filter_upwards [hV.eventually_bijOn_morseDigonSlice hX₀ hX₁ hC hVs hσ,
    (hV.isContinuationField h0).eventually_ncard_morseContinuationSlice_eq hX₀ hX₁ hC (hVs 0 h0),
    (hV.isContinuationField h1).eventually_ncard_morseContinuationSlice_eq hX₀ hX₁ hC (hVs 1 h1)]
    with a hg h₀' h₁'
  filter_upwards [hg, h₀', h₁'] with b hg h₀' h₁'
  rw [morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff h₀ hf₀ h₁ hf₁ hfin]
  simp only [← ncard_morseSourceBrokenDegreeOneSet_congr hX₀ hg,
    ← ncard_morseTargetBrokenDegreeOneSet_congr hX₁ hg, h₀', h₁']

include hV hC hVs h₀ hf₀ h₁ hf₁ in
/-- *Rigid digon trajectories are finitely many.* Let {lean}`V` be a family of $`C^1` continuation
fields from {lean}`X₀` to {lean}`X₁` at rate $`C > 0`, between Morse–Smale pseudo-gradients adapted
to Morse functions {lean}`f₀` and {lean}`f₁`. Suppose that the family is transverse, and that for
all sufficiently negative $`a` and sufficiently positive $`b` the transition maps
$`(\lambda, y) \mapsto \varphi^\lambda_{a, b}(y)` are continuous jointly in $`\lambda` and the
point, and differentiable at the digon trajectories through them from {lean}`p` to {lean}`q`. Then
between critical points {lean}`p` of {lean}`f₀` and {lean}`q` of {lean}`f₁` with
$`\operatorname{ind}(q) \ge \operatorname{ind}(p) + 1` there are finitely many digon trajectories.
These are the finiteness hypotheses of
{name}`eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff`, so the
coefficients of the mod-two digon homotopy count finite sets. -/
theorem finite_morseDigonSlice (htr : IsTransverseContinuationFamily C V hX₀ hX₁) {p q : M}
    (hΦ : ∀ᶠ a in atBot, ∀ᶠ b in atTop, Continuous
        (Function.uncurry fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b) ∧
        ∀ z ∈ morseDigonTransitionSlice C V hX₀ hX₁ a b p q,
          MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
            (Function.uncurry fun l ↦ timeDependentFlowOf (continuationSpaceField C (V l)) a b) z)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    (morseDigonSlice V p q).Finite := by
  obtain ⟨σ, hσ⟩ := exists_intervalBaseOrbit_eq hC.ne' (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  -- Choose times `a` and `b` at which the digon trajectories are the parametrized intersections of
  -- a transverse and differentiable family of transition maps.
  obtain ⟨a, ha⟩ :=
    ((hV.eventually_bijOn_morseDigonSlice hX₀ hX₁ hC hVs hσ).and (htr.and hΦ)).exists
  obtain ⟨b, hbij, htrb, hΦb⟩ := (ha.1.and (ha.2.1.and ha.2.2)).exists
  refine Finite.of_finite_image ?_ (hbij p q).injOn
  rw [(hbij p q).image_eq, morseDigonTransitionSlice_eq_parametrizedPairSlice]
  exact htrb.finite_parametrizedPairSlice h₀ h₁ hf₀ hf₁ hΦb.1
    (fun z hz ↦ hΦb.2 z (by rwa [morseDigonTransitionSlice_eq_parametrizedPairSlice])) hind

include hV hC h₀ hf₀ h₁ hf₁ in
/-- *Rigid digon trajectories of a smooth transverse family are finitely many.* Let {lean}`V` be a
family of continuation fields from {lean}`X₀` to {lean}`X₁` at rate $`C > 0`, between Morse–Smale
pseudo-gradients adapted to Morse functions {lean}`f₀` and {lean}`f₁`, and suppose that the family
is jointly $`C^1` in the parameter and the point, and transverse. Then between critical points
{lean}`p` of {lean}`f₀` and {lean}`q` of {lean}`f₁` with
$`\operatorname{ind}(q) \ge \operatorname{ind}(p) + 1` there are finitely many digon trajectories.
-/
theorem finite_morseDigonSlice_of_contMDiff
    (hVj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ))) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent 1
      fun w : ℝ × (M × ℝ) ↦ (⟨w.2, V w.1 w.2⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)))
    (htr : IsTransverseContinuationFamily C V hX₀ hX₁) {p q : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    (morseDigonSlice V p q).Finite := by
  -- The transition maps are jointly `C¹`, hence continuous and differentiable everywhere.
  have hΦ (a b : ℝ) := contMDiff_uncurry_timeDependentFlowOf_continuationSpaceField (C := C)
    (n := 1) le_rfl (hVj.of_le (by simp)) a b
  exact hV.finite_morseDigonSlice hC (fun l _ ↦ hVj.apply_param l) h₀ hf₀ h₁ hf₁ htr
    (Eventually.of_forall fun a ↦ Eventually.of_forall fun b ↦
      ⟨(hΦ a b).continuous, fun _ _ ↦ (hΦ a b).mdifferentiableAt one_ne_zero⟩) hind

end IsContinuationFamily

end TauCeti
