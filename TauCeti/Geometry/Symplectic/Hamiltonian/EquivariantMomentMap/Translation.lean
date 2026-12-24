/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Translation
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Topology.Connected.TypeTags
import TauCeti.Algebra.GroupAction.TypeTags
import scripts.DocRoles

set_option doc.verso true

/-!
# The translation action of a symplectic vector space and the Heisenberg cocycle

A finite-dimensional real symplectic vector space $`(V, \omega)` acts on itself by translations, as
the Lie group {forward_lean}`Multiplicative V` acting by $`g \cdot x = \operatorname{toAdd}(g) + x`.
Its Lie algebra is $`V` itself ({name}`tangentSpaceCastModel`), and the fundamental vector field of
$`\xi` is the constant field $`\xi`
({name}`TauCeti.InfinitesimalAction.fundamental_multiplicative`). Every translation preserves the
constant form $`\omega`
({forward}`TauCeti.SymplecticForm.mpullback_smul_multiplicative_constSmooth`), and

$`\mu(x)(\xi) = \omega(\xi, x)`

is a moment map of the action
({forward}`TauCeti.SymplecticForm.isMomentMap_fundamental_translationMomentMap`).

This moment map is not equivariant. Since $`V` is commutative, the coadjoint action is trivial, and
the equivariance defect $`\theta(g) = \mu(g \cdot x) - \operatorname{Ad}^*_g \mu(x)` of $`\mu` is
the covector $`\theta(g)(\xi) = \omega(\xi, \operatorname{toAdd}(g))`, independent of $`x`
({forward}`TauCeti.SymplecticForm.momentDefect_translationMomentMap`). Every other moment map of the
action, a constant shift of $`\mu` on the connected space $`V`, has the same defect
({forward}`TauCeti.SymplecticForm.momentDefect_eq_translationMomentMap_of_isMomentMap`).

Separately, the Lie-algebra cocycle of the action is the *Heisenberg cocycle*
$`c(\xi, \eta) = \omega(\xi, \eta)`
({forward}`TauCeti.SymplecticForm.momentCocycle_fundamental_multiplicative`), the cocycle of the
central extension of the abelian Lie algebra $`V` by $`\mathbb{R}` that defines the Heisenberg Lie
algebra. By {name}`TauCeti.SmoothTwoForm.IsMomentMap.mvfderiv_momentDefect_one`, it is the
derivative at the identity of the defect $`\theta`.

Since the defect $`\theta(g)(\xi) = \omega(\xi, \operatorname{toAdd}(g))` is nonzero as soon as $`V`
is nonzero, the translation action then has no coadjoint-equivariant moment map
({forward}`TauCeti.SymplecticForm.not_isEquivariantMomentMap_multiplicative`). For the commutative
group $`V` this says that no moment map is invariant: the translation action of a nonzero symplectic
vector space carries no Hamiltonian torus data
({forward}`TauCeti.SymplecticForm.not_hamiltonianTorusData_multiplicative`), although it preserves
$`\omega` and has moment maps. So for a noncompact commutative group the equivariance condition in
the definition of a Hamiltonian action does not follow from the moment equation. The moment map
$`\mu` is equivariant for the affine action $`\nu \mapsto \nu + \theta(g)` instead
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Affine")}`TauCeti.SmoothTwoForm.IsMomentMap.apply_smul_affineCoadjointAction`).

The same holds for the translations along a linear subspace $`W \le V`, the action of
{forward_lean}`Multiplicative W` by $`g \cdot x = \operatorname{toAdd}(g) + x`. Its fundamental
vector fields are the constant fields $`\xi \in W`
({name}`TauCeti.InfinitesimalAction.fundamental_multiplicative_submodule`), it preserves $`\omega`,
and $`\mu(x)(\xi) = \omega(\xi, x)` for $`\xi \in W` is a moment map. Its cocycle is the restriction
$`c(\xi, \eta) = \omega(\xi, \eta)` of the Heisenberg cocycle to $`W`
({forward}`TauCeti.SymplecticForm.momentCocycle_fundamental_multiplicative_submodule`), which
vanishes exactly when $`W` is isotropic. Since the group {forward_lean}`Multiplicative W` is
connected, a moment map is equivariant exactly when its cocycle vanishes. So the translation action
along $`W` has a coadjoint-equivariant moment map if and only if $`\omega` vanishes on $`W`
({forward}`TauCeti.SymplecticForm.exists_isEquivariantMomentMap_multiplicative_submodule_iff`), for
instance along a Lagrangian subspace, and then it carries Hamiltonian torus data
({forward}`TauCeti.SymplecticForm.hamiltonianTorusData_submodule_translationMomentMap_iff`). In
particular the translations along any line are Hamiltonian
({forward}`TauCeti.SymplecticForm.hamiltonianTorusData_span_singleton_translationMomentMap`): on
$`\mathbb{R}^2` with $`\omega = dx \land dy`, the translations along $`\mathbb{R} \partial_x` have
an equivariant moment map, whereas those of the whole plane have none, since
$`\omega(\partial_x, \partial_y) = 1`.

## Main results

* {forward}`TauCeti.SymplecticForm.isMomentMap_fundamental_translationMomentMap`:
  $`\mu(x)(\xi) = \omega(\xi, x)` is a moment map of the translation action.
* {forward}`TauCeti.SymplecticForm.momentDefect_eq_translationMomentMap_of_isMomentMap`: every
  moment map of the translation action has defect
  $`\theta(g)(\xi) = \omega(\xi, \operatorname{toAdd}(g))`.
* {forward}`TauCeti.SymplecticForm.momentCocycle_fundamental_multiplicative`: the Heisenberg
  cocycle.
* {forward}`TauCeti.SymplecticForm.not_isEquivariantMomentMap_multiplicative`,
  {forward}`TauCeti.SymplecticForm.not_hamiltonianTorusData_multiplicative`: the translation action
  of a nonzero symplectic vector space has no equivariant moment map.
* {forward}`TauCeti.SymplecticForm.momentCocycle_fundamental_multiplicative_submodule_eq_zero_iff`:
  the cocycle of the translations along a subspace vanishes exactly when the subspace is isotropic.
* {forward}`TauCeti.SymplecticForm.isEquivariantMomentMap_multiplicative_submodule_iff`,
  {forward}`TauCeti.SymplecticForm.exists_isEquivariantMomentMap_multiplicative_submodule_iff`: the
  translations along a subspace have an equivariant moment map exactly when it is isotropic.
* {forward}`TauCeti.SymplecticForm.hamiltonianTorusData_submodule_translationMomentMap_iff`,
  {forward}`TauCeti.SymplecticForm.hamiltonianTorusData_span_singleton_translationMomentMap`:
  translations along a subspace carry Hamiltonian torus data exactly when it is isotropic, as a line
  is.

## References

* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26 (translations of a symplectic vector space and the Heisenberg group).
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  §12.3 (the nonequivariance cocycle of the momentum map of phase-space translations).
* Ana Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, §22.4 (translations along a Lagrangian subspace).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- *The translation group preserves a constant symplectic form.* Each {lean}`g : Multiplicative V`
acts on {lean}`V` by the translation {lean}`fun x : V ↦ (Multiplicative.toAdd g : V) + x`, which
pulls the constant two-form {lean}`ω` back to itself. -/
theorem mpullback_smul_multiplicative_constSmooth (g : Multiplicative V) :
    SmoothForm.mpullback (fun x : V ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, V)) g) ω.constSmooth = ω.constSmooth := by
  simp only [← toAdd_vadd, vadd_eq_add]
  exact ω.mpullback_const_add_constSmooth g.toAdd

/-- *The moment map of the translation action.* On a finite-dimensional symplectic vector space
$`(V, \omega)`, $`\mu(x)(\xi) = \omega(\xi, x)` is a moment map of the action of
{lean}`Multiplicative V` by translations. -/
theorem isMomentMap_fundamental_translationMomentMap :
    ω.constSmooth.IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, V) (Multiplicative V) 𝓘(ℝ, V) V)
      (ω.translationMomentMap
        (tangentSpaceCastModel 𝓘(ℝ, V) (1 : Multiplicative V)).toLinearMap) := by
  rw [InfinitesimalAction.fundamental_multiplicative]
  exact ω.isMomentMap_translationMomentMap _

/-- *The Heisenberg cocycle.* For the action of {lean}`Multiplicative V` by translations on
$`(V, \omega)`, the cocycle of every map $`\mu : V \to \mathfrak{g}^*` is
$`c(\xi, \eta) = \omega(\xi, \eta)`. -/
theorem momentCocycle_fundamental_multiplicative
    (μ : V → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative V))) (x : V)
    (ξ η : GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative V)) :
    ω.constSmooth.momentCocycle
        (InfinitesimalAction.fundamental 𝓘(ℝ, V) (Multiplicative V) 𝓘(ℝ, V) V) μ x ξ η =
      (TrivialLieModule.equiv ℝ _ ℝ).symm
        (ω (tangentSpaceCastModel 𝓘(ℝ, V) (1 : Multiplicative V) ξ)
          (tangentSpaceCastModel 𝓘(ℝ, V) (1 : Multiplicative V) η)) := by
  rw [InfinitesimalAction.fundamental_multiplicative, momentCocycle_translation,
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]

/-- *The equivariance defect of the translation moment map.* For the action of
{lean}`Multiplicative V` by translations on $`(V, \omega)`, the coadjoint action is trivial and the
moment map $`\mu(x)(\xi) = \omega(\xi, x)` is linear in {lean}`x`, so its defect
$`\theta(g) = \mu(g \cdot x) - \operatorname{Ad}^*_g \mu(x)` is $`\mu(\operatorname{toAdd}(g))`,
that is $`\theta(g)(\xi) = \omega(\xi, \operatorname{toAdd}(g))`, at every point {lean}`x`. -/
theorem momentDefect_translationMomentMap (g : Multiplicative V) (x : V) :
    momentDefect
        (ω.translationMomentMap
          (tangentSpaceCastModel 𝓘(ℝ, V) (1 : Multiplicative V)).toLinearMap) g x =
      ω.translationMomentMap
        (tangentSpaceCastModel 𝓘(ℝ, V) (1 : Multiplicative V)).toLinearMap g.toAdd := by
  ext ξ
  simp only [momentDefect_def, Lie.coadjointRepresentation_eq_one, one_apply_eq_self,
    LinearMap.sub_apply, translationMomentMap_apply, ← toAdd_vadd, vadd_eq_add, map_add,
    add_sub_cancel_right]

/-- *Every moment map of the translation action has the Heisenberg defect.* Any moment map {lean}`μ`
of the action of {lean}`Multiplicative V` by translations on $`(V, \omega)` has the equivariance
defect $`\theta(g)(\xi) = \omega(\xi, \operatorname{toAdd}(g))` at every point, because on the
connected space {lean}`V` it differs from $`x \mapsto \omega(\cdot, x)` by a constant, which is
coadjoint-invariant. -/
theorem momentDefect_eq_translationMomentMap_of_isMomentMap
    {μ : V → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative V))}
    (h : ω.constSmooth.IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, V) (Multiplicative V) 𝓘(ℝ, V) V) μ)
    (g : Multiplicative V) (x : V) :
    momentDefect μ g x =
      ω.translationMomentMap
        (tangentSpaceCastModel 𝓘(ℝ, V) (1 : Multiplicative V)).toLinearMap g.toAdd := by
  obtain ⟨ν, rfl⟩ :=
    (ω.isMomentMap_fundamental_translationMomentMap.isMomentMap_iff_exists_eq_add).1 h
  rw [momentDefect_add_const, Lie.coadjointRepresentation_eq_one, one_apply_eq_self, sub_self,
    add_zero, momentDefect_translationMomentMap]

/-- *The translation action has no equivariant moment map.* On a nonzero finite-dimensional
symplectic vector space $`(V, \omega)`, no moment map of the action of {lean}`Multiplicative V` by
translations is coadjoint-equivariant, since every moment map has the nonzero defect
$`\theta(g)(\xi) = \omega(\xi, \operatorname{toAdd}(g))`. -/
theorem not_isEquivariantMomentMap_multiplicative [Nontrivial V]
    (μ : V → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative V))) :
    ¬ω.constSmooth.IsEquivariantMomentMap μ := by
  intro h
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : V)
  obtain ⟨η, hη⟩ := ω.exists_apply_eq_one hξ
  -- An equivariant moment map has zero defect, but its defect at `η` pairs with `ξ` to
  -- `ω(ξ, η) = 1`.
  have hθ := (momentDefect_eq_zero_iff.2 (h.apply_smul (.ofAdd η) 0)).symm.trans
    (ω.momentDefect_eq_translationMomentMap_of_isMomentMap h.toIsMomentMap (.ofAdd η) 0)
  have hξη := congr($hθ ((tangentSpaceCastModel 𝓘(ℝ, V) (1 : Multiplicative V)).symm ξ))
  rw [LinearMap.zero_apply, translationMomentMap_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply,
    toAdd_ofAdd] at hξη
  exact zero_ne_one (hξη.trans hη)

/-- *The translation action is not a Hamiltonian torus action.* The commutative Lie group
{lean}`Multiplicative V` acts on a nonzero finite-dimensional symplectic vector space $`(V, \omega)`
by translations, preserving {lean}`ω` and with moment maps, but none of its moment maps is
invariant. -/
theorem not_hamiltonianTorusData_multiplicative [Nontrivial V]
    (μ : V → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, V) (Multiplicative V))) :
    ¬ω.constSmooth.HamiltonianTorusData μ :=
  fun h ↦ ω.not_isEquivariantMomentMap_multiplicative μ h.toIsEquivariantMomentMap

/-! ### Translations along a subspace -/

section Submodule

variable (W : Submodule ℝ V)

/-- *Translations along a subspace preserve a constant symplectic form.* Each
{lean}`g : Multiplicative W` acts on {lean}`V` by the translation
$`x \mapsto \operatorname{toAdd}(g) + x`, which pulls the constant two-form {lean}`ω` back to
itself. -/
theorem mpullback_smul_multiplicative_submodule_constSmooth (g : Multiplicative W) :
    SmoothForm.mpullback (fun x : V ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, W)) g) ω.constSmooth = ω.constSmooth := by
  simp only [Submodule.multiplicative_smul_eq_add]
  exact ω.mpullback_const_add_constSmooth (g.toAdd : V)

/-- *The moment map of the translation action along a subspace.* On a finite-dimensional symplectic
vector space $`(V, \omega)`, $`\mu(x)(\xi) = \omega(\xi, x)`, for $`\xi` in the subspace {lean}`W`,
is a moment map of the action of {lean}`Multiplicative W` by translations. -/
theorem isMomentMap_fundamental_submodule_translationMomentMap :
    ω.constSmooth.IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, W) (Multiplicative W) 𝓘(ℝ, V) V)
      (ω.translationMomentMap
        (W.subtype ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, W) (1 : Multiplicative W)).toLinearMap)) := by
  rw [InfinitesimalAction.fundamental_multiplicative_submodule]
  exact ω.isMomentMap_translationMomentMap _

/-- *The Heisenberg cocycle along a subspace.* For the action of {lean}`Multiplicative W` by
translations on $`(V, \omega)`, the cocycle of every map $`\mu : V \to \mathfrak{g}^*` is
$`c(\xi, \eta) = \omega(\xi, \eta)`, for {lean}`ξ` and {lean}`η` read in $`W \le V`. -/
theorem momentCocycle_fundamental_multiplicative_submodule
    (μ : V → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, W) (Multiplicative W))) (x : V)
    (ξ η : GroupLieAlgebra 𝓘(ℝ, W) (Multiplicative W)) :
    ω.constSmooth.momentCocycle
        (InfinitesimalAction.fundamental 𝓘(ℝ, W) (Multiplicative W) 𝓘(ℝ, V) V) μ x ξ η =
      (TrivialLieModule.equiv ℝ _ ℝ).symm
        (ω (tangentSpaceCastModel 𝓘(ℝ, W) (1 : Multiplicative W) ξ : V)
          (tangentSpaceCastModel 𝓘(ℝ, W) (1 : Multiplicative W) η : V)) := by
  rw [InfinitesimalAction.fundamental_multiplicative_submodule, momentCocycle_translation]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv]

/-- *The Heisenberg cocycle vanishes exactly along isotropic subspaces.* For the action of
{lean}`Multiplicative W` by translations on $`(V, \omega)` and any map
$`\mu : V \to \mathfrak{g}^*`, the cocycle of {lean}`μ` at a point {lean}`x` vanishes if and only if
{lean}`ω` vanishes on {lean}`W`. -/
theorem momentCocycle_fundamental_multiplicative_submodule_eq_zero_iff
    (μ : V → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, W) (Multiplicative W))) (x : V) :
    ω.constSmooth.momentCocycle
        (InfinitesimalAction.fundamental 𝓘(ℝ, W) (Multiplicative W) 𝓘(ℝ, V) V) μ x = 0 ↔
      ω.IsIsotropic W := by
  rw [isIsotropic_iff]
  refine ⟨fun h v hv w hw ↦ ?_, fun h ↦ DFunLike.ext _ _ fun ξ ↦ LinearMap.ext fun η ↦ ?_⟩
  · -- Evaluate the cocycle at the Lie algebra elements `v` and `w`.
    have hvw := congr($h ((tangentSpaceCastModel 𝓘(ℝ, W) (1 : Multiplicative W)).symm ⟨v, hv⟩)
      ((tangentSpaceCastModel 𝓘(ℝ, W) (1 : Multiplicative W)).symm ⟨w, hw⟩))
    -- `0` is applied as a two-cochain; `twoCochain_val_apply` exposes it as a bilinear map.
    rw [momentCocycle_fundamental_multiplicative_submodule,
      ← LieModule.Cohomology.twoCochain_val_apply] at hvw
    simpa using hvw
  · rw [momentCocycle_fundamental_multiplicative_submodule,
      h _ (Submodule.coe_mem _) _ (Submodule.coe_mem _)]
    simp [← LieModule.Cohomology.twoCochain_val_apply]

/-- *Translations along a subspace have equivariant moment maps exactly along isotropic subspaces.*
A moment map {lean}`μ` of the action of {lean}`Multiplicative W` by translations on a
finite-dimensional symplectic vector space $`(V, \omega)` is coadjoint-equivariant if and only if
{lean}`ω` vanishes on {lean}`W`. -/
theorem isEquivariantMomentMap_multiplicative_submodule_iff
    {μ : V → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, W) (Multiplicative W))}
    (h : ω.constSmooth.IsMomentMap
      (InfinitesimalAction.fundamental 𝓘(ℝ, W) (Multiplicative W) 𝓘(ℝ, V) V) μ) :
    ω.constSmooth.IsEquivariantMomentMap μ ↔ ω.IsIsotropic W := by
  -- The group `Multiplicative W` is connected, so equivariance is the vanishing of the cocycle.
  rw [h.isEquivariantMomentMap_iff_forall_momentCocycle_eq_zero
    (ω.mpullback_smul_multiplicative_submodule_constSmooth W)]
  exact ⟨fun hc ↦ (ω.momentCocycle_fundamental_multiplicative_submodule_eq_zero_iff W μ 0).1 (hc 0),
    fun hW x ↦ (ω.momentCocycle_fundamental_multiplicative_submodule_eq_zero_iff W μ x).2 hW⟩

/-- *The translation action along a subspace has an equivariant moment map exactly when the subspace
is isotropic.* The action of {lean}`Multiplicative W` by translations on a finite-dimensional
symplectic vector space $`(V, \omega)` has a coadjoint-equivariant moment map if and only if
{lean}`ω` vanishes on {lean}`W`, for instance when {lean}`W` is Lagrangian. For the whole space,
translated by the group {lean}`Multiplicative V` itself, the negative statement is
{name}`TauCeti.SymplecticForm.not_isEquivariantMomentMap_multiplicative`. -/
theorem exists_isEquivariantMomentMap_multiplicative_submodule_iff :
    (∃ μ : V → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, W) (Multiplicative W)),
      ω.constSmooth.IsEquivariantMomentMap μ) ↔ ω.IsIsotropic W := by
  refine ⟨fun ⟨μ, hμ⟩ ↦
    (ω.isEquivariantMomentMap_multiplicative_submodule_iff W hμ.toIsMomentMap).1 hμ,
    fun hW ↦ ⟨_, (ω.isEquivariantMomentMap_multiplicative_submodule_iff W
      (ω.isMomentMap_fundamental_submodule_translationMomentMap W)).2 hW⟩⟩

/-- *Hamiltonian torus data for translations along an isotropic subspace.* The action of the
commutative Lie group {lean}`Multiplicative W` by translations on $`(V, \omega)`, with the moment
map $`\mu(x)(\xi) = \omega(\xi, x)`, carries Hamiltonian torus data if and only if {lean}`ω`
vanishes on the subspace {lean}`W`. -/
theorem hamiltonianTorusData_submodule_translationMomentMap_iff :
    ω.constSmooth.HamiltonianTorusData
        (ω.translationMomentMap
          (W.subtype ∘ₗ (tangentSpaceCastModel 𝓘(ℝ, W) (1 : Multiplicative W)).toLinearMap)) ↔
      ω.IsIsotropic W := by
  rw [← ω.isEquivariantMomentMap_multiplicative_submodule_iff W
    (ω.isMomentMap_fundamental_submodule_translationMomentMap W)]
  exact ⟨fun h ↦ h.toIsEquivariantMomentMap,
    fun h ↦ ⟨h, ω.mpullback_smul_multiplicative_submodule_constSmooth W⟩⟩

/-- *Translations along a line are Hamiltonian.* For every vector {lean}`v` of a finite-dimensional
symplectic vector space $`(V, \omega)`, the action of {lean}`Multiplicative (ℝ ∙ v)` by translations
along the line through {lean}`v` carries Hamiltonian torus data, with the moment map
$`\mu(x)(\xi) = \omega(\xi, x)`, although the translation action of the whole nonzero space has no
equivariant moment map. -/
theorem hamiltonianTorusData_span_singleton_translationMomentMap (v : V) :
    ω.constSmooth.HamiltonianTorusData
      (ω.translationMomentMap ((ℝ ∙ v).subtype ∘ₗ
        (tangentSpaceCastModel 𝓘(ℝ, ℝ ∙ v) (1 : Multiplicative (ℝ ∙ v))).toLinearMap)) :=
  (ω.hamiltonianTorusData_submodule_translationMomentMap_iff _).2
    (isIsotropic_span_iff.2 (by simp))

end Submodule

end TauCeti.SymplecticForm
