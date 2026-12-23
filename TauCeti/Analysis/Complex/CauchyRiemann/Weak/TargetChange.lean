/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
public import TauCeti.Analysis.Calculus.VectorField
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Sobolev.Local.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak Cauchy–Riemann equation under changes of the target

The weak equation {name}`TauCeti.IsWeakCauchyRiemannOn` with arguments $`p, U, J, \eta, u`, that is
$`\partial_s u + J(z, u) \partial_t u = \eta(z, u)` weakly on $`U \subseteq \mathbb{C}`, is
invariant under nonlinear $`C^1` changes of coordinates in the target, provided $`J` and $`\eta` are
transported along. If $`\psi` is $`C^1` on an open set containing $`u '' U`, the weak chain rule
gives $`\psi \circ u` the weak derivative $`d\psi(u) \circ D`, and applying $`d\psi(u)` to
$`D 1 + J D I = \eta` gives the equation for $`\psi \circ u` with any field $`J'` intertwined with
$`J` by $`d\psi(u)` and the term $`d\psi(u)\, \eta`. No invertibility of $`\psi` is needed for this
direction. For a $`C^1` diffeomorphism $`\Psi` between open sets the transported field is
$`\Psi_* J = d\Psi \circ J \circ d\Psi^{-1}` and the equation is equivalent before and after the
change. The domain-dependent form, for $`z \mapsto \Phi(z, u z)`, picks up the partial derivative of
$`\Phi` in $`z` as an extra inhomogeneous term; this is the form used by graph constructions and by
the reduction of elliptic bootstrapping to coordinates.

Since the predicate takes the weak derivative on $`\operatorname{interior}(U)` and the $`L^p` bounds
on compact subsets of $`U`, every statement applies verbatim to half-discs.

## Main results

* {forward}`TauCeti.IsWeakCauchyRiemannOn.contDiffOn_comp_of_intertwine`: composition with a $`C^1`
  map intertwining $`J` with a field $`J'`.
* {forward}`TauCeti.isWeakCauchyRiemannOn_iff_openPartialHomeomorph_comp`: invariance under $`C^1`
  diffeomorphisms of the target. The field $`\Psi_* J` is {name}`OpenPartialHomeomorph.pullbackEnd`
  along $`\Psi^{-1}` and the term $`\Psi_* \eta` is Mathlib's {name}`VectorField.pullback` along
  $`\Psi^{-1}`.
* {forward}`ContinuousLinearEquiv.isWeakCauchyRiemannOn_iff_comp`: invariance under continuous
  linear equivalences $`A` of the target, which transport $`J` to $`A \circ J \circ A^{-1}`.
* {forward}`TauCeti.IsWeakCauchyRiemannOn.contDiffOn_comp_graph_of_intertwine`: domain-dependent
  changes of target coordinates $`z \mapsto \Phi(z, u z)`.
* {forward}`TauCeti.IsWeakCauchyRiemannOn.conj_comp`: complex conjugation transports the standard
  structure $`i` to $`-i`; together with {name}`TauCeti.not_isWeakCauchyRiemannOn_conj` this shows
  that the transport of $`J` cannot be dropped.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 and Appendix B.4.
-/

public noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate Topology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {p : ENNReal} {U : Set ℂ}
  {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
  {J' : ℂ → W → W →L[ℝ] W} {η' : ℂ → W → W}

namespace TauCeti

/-! ### Composition with $`C^1` maps -/

/-- *Transport along a $`C^1` map of the target.* Let {lean}`u` be a weak solution on {lean}`U` and
let {lean}`ψ` be $`C^1` on an open set {lean}`O` containing $`u '' U`. If a field {lean}`J'` and a
term {lean}`η'` on {lean}`W` satisfy, for almost every $`z` in the interior of {lean}`U`,
$`J'(z, \psi(u(z))) \circ d\psi(u(z)) = d\psi(u(z)) \circ J(z, u(z))` and
$`\eta'(z, \psi(u(z))) = d\psi(u(z))(\eta(z, u(z)))`, then $`\psi \circ u` is a weak solution for
{lean}`J'` and {lean}`η'`. The weak derivative of $`\psi \circ u` is $`d\psi(u) \circ D` by the weak
chain rule, and the equation is $`d\psi(u)` applied to $`D 1 + J D I = \eta`. No invertibility of
{lean}`ψ` is needed. -/
theorem IsWeakCauchyRiemannOn.contDiffOn_comp_of_intertwine [CompleteSpace W] {ψ : V → W}
    {O : Set V} (h : IsWeakCauchyRiemannOn p U J η u) (hO : IsOpen O)
    (hψ : ContDiffOn ℝ 1 ψ O) (huO : MapsTo u U O)
    (hJ : ∀ᵐ z ∂volume.restrict (interior U),
      (J' z (ψ (u z))).comp (fderiv ℝ ψ (u z)) = (fderiv ℝ ψ (u z)).comp (J z (u z)))
    (hη : ∀ᵐ z ∂volume.restrict (interior U),
      η' z (ψ (u z)) = fderiv ℝ ψ (u z) (η z (u z))) :
    IsWeakCauchyRiemannOn p U J' η' (fun z => ψ (u z)) := by
  have hc := h.continuousOn
  obtain ⟨-, -, D, hD, -, hae⟩ := isWeakCauchyRiemannOn_iff.1 h
  have hDψ : HasWeakFDerivOn volume (Opens.interior U) (fun z => ψ (u z))
      fun z => (fderiv ℝ ψ (u z)).comp (D z) :=
    hD.contDiffOn_comp (hc.mono interior_subset) hO hψ (huO.mono_left interior_subset)
  refine isWeakCauchyRiemannOn_iff_forall_hasWeakFDerivOn.2
    ⟨hψ.continuousOn.comp hc huO,
      (h.memWkpLoc_one).contDiffOn_comp hc hO hψ huO, fun D' hD' => ?_⟩
  filter_upwards [hae, hJ, hη, hD'.ae_eq hDψ] with z hz hJz hηz hDz
  have hJz' := congrArg (fun L : V →L[ℝ] W => L (D z I)) hJz
  simp only [ContinuousLinearMap.comp_apply] at hJz'
  rw [hDz, hηz, ← hz, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hJz']

/-! ### Diffeomorphisms of the target -/

section Diffeomorphism

variable {Ψ : OpenPartialHomeomorph V W}

/-- *Invariance under $`C^1` diffeomorphisms of the target, forward direction.* If {lean}`Ψ` is a
$`C^1` open partial homeomorphism with $`C^1` inverse whose source contains $`u '' U`, and {lean}`u`
is a weak solution for {lean}`J` and {lean}`η`, then $`\Psi \circ u` is a weak solution for
$`\Psi_* J` and $`\Psi_* \eta`. The transported field $`\Psi_* J = d\Psi \circ J \circ d\Psi^{-1}`
is the pullback {lean}`fun z => Ψ.symm.pullbackEnd (J z)` along the inverse, and the transported
term $`\Psi_* \eta = d\Psi\, \eta` is Mathlib's vector field pullback
{lean}`fun z => VectorField.pullback ℝ Ψ.symm (η z)` along the inverse. Wherever $`J(z, u(z))`
squares to $`-1`, so does $`\Psi_* J` at $`(z, \Psi(u(z)))`
({name}`OpenPartialHomeomorph.pullbackEnd_apply_pullbackEnd_apply`). -/
theorem IsWeakCauchyRiemannOn.openPartialHomeomorph_comp [CompleteSpace W]
    (h : IsWeakCauchyRiemannOn p U J η u) (hΨ : ContDiffOn ℝ 1 Ψ Ψ.source)
    (hΨs : ContDiffOn ℝ 1 Ψ.symm Ψ.target) (huΨ : MapsTo u U Ψ.source) :
    IsWeakCauchyRiemannOn p U (fun z => Ψ.symm.pullbackEnd (J z))
      (fun z => VectorField.pullback ℝ Ψ.symm (η z)) (fun z => Ψ (u z)) := by
  refine h.contDiffOn_comp_of_intertwine Ψ.open_source hΨ huΨ ?_ ?_ <;>
    refine (ae_restrict_iff' measurableSet_interior).2 (Filter.Eventually.of_forall fun z hz => ?_)
  all_goals
    have hx := huΨ (interior_subset hz)
    have hd := (hΨ.differentiableOn one_ne_zero).differentiableAt (Ψ.open_source.mem_nhds hx)
    have hds := (hΨs.differentiableOn one_ne_zero).differentiableAt
      (Ψ.open_target.mem_nhds (Ψ.map_source hx))
  · exact Ψ.symm_pullbackEnd_comp_fderiv (J z) hx hd hds
  · exact Ψ.vectorFieldPullback_symm_apply (η z) hx hd hds

/-- *Invariance under $`C^1` diffeomorphisms of the target.* For a $`C^1` open partial homeomorphism
{lean}`Ψ` with $`C^1` inverse whose source contains $`u '' U`, {lean}`u` is a weak solution for
{lean}`J` and {lean}`η` exactly when $`\Psi \circ u` is a weak solution for $`\Psi_* J` and
$`\Psi_* \eta`. The reverse direction is the forward one for {lean}`Ψ.symm`, since
{lean}`Ψ.symm ∘ Ψ ∘ u = u` on {lean}`U`. -/
theorem isWeakCauchyRiemannOn_iff_openPartialHomeomorph_comp [CompleteSpace V] [CompleteSpace W]
    (hΨ : ContDiffOn ℝ 1 Ψ Ψ.source) (hΨs : ContDiffOn ℝ 1 Ψ.symm Ψ.target)
    (huΨ : MapsTo u U Ψ.source) :
    IsWeakCauchyRiemannOn p U J η u ↔
      IsWeakCauchyRiemannOn p U (fun z => Ψ.symm.pullbackEnd (J z))
        (fun z => VectorField.pullback ℝ Ψ.symm (η z)) (fun z => Ψ (u z)) := by
  refine ⟨fun h => h.openPartialHomeomorph_comp hΨ hΨs huΨ, fun h => ?_⟩
  have hvΨ : MapsTo (fun z => Ψ (u z)) U Ψ.target := fun z hz => Ψ.map_source (huΨ hz)
  refine (h.contDiffOn_comp_of_intertwine (J' := J) (η' := η) Ψ.open_target hΨs hvΨ ?_
    ?_).congr fun z hz => Ψ.left_inv (huΨ hz) <;>
    refine (ae_restrict_iff' measurableSet_interior).2 (Filter.Eventually.of_forall fun z hz => ?_)
  all_goals
    have hx := huΨ (interior_subset hz)
    have hd := (hΨ.differentiableOn one_ne_zero).differentiableAt (Ψ.open_source.mem_nhds hx)
    have hds := (hΨs.differentiableOn one_ne_zero).differentiableAt
      (Ψ.open_target.mem_nhds (Ψ.map_source hx))
  · exact (Ψ.symm.fderiv_comp_pullbackEnd (J z) (Ψ.map_source hx) hds
      (by rwa [Ψ.symm_symm, Ψ.left_inv hx])).symm
  · exact (VectorField.fderiv_pullback Ψ.symm (η z) (Ψ (u z))
      (Ψ.symm.isInvertible_fderiv (Ψ.map_source hx) hds
        (by rwa [Ψ.symm_symm, Ψ.left_inv hx]))).symm

end Diffeomorphism

/-! ### Linear changes of the target -/

/-- *Invariance under linear changes of the target.* For a continuous linear equivalence
{lean}`A : V ≃L[ℝ] W`, {lean}`u` is a weak solution for {lean}`J` and {lean}`η` exactly when
$`A \circ u` is a weak solution for $`A \circ J \circ A^{-1}` and $`A \circ \eta \circ A^{-1}`. Each
side makes its codomain complete, hence both. -/
theorem _root_.ContinuousLinearEquiv.isWeakCauchyRiemannOn_iff_comp (A : V ≃L[ℝ] W) :
    IsWeakCauchyRiemannOn p U J η u ↔ IsWeakCauchyRiemannOn p U
      (fun z y => (A : V →L[ℝ] W).comp ((J z (A.symm y)).comp (A.symm : W →L[ℝ] V)))
      (fun z y => A (η z (A.symm y))) (fun z => A (u z)) := by
  have hcomplete : CompleteSpace V ↔ CompleteSpace W :=
    completeSpace_congr (e := A.toEquiv) A.isUniformEmbedding
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hcomplete.1 h.completeSpace
    refine h.contDiffOn_comp_of_intertwine isOpen_univ A.contDiff.contDiffOn (mapsTo_univ _ _)
      (Filter.Eventually.of_forall fun z => ContinuousLinearMap.ext fun v => ?_)
      (Filter.Eventually.of_forall fun z => ?_) <;> simp [A.fderiv]
  · have := hcomplete.2 h.completeSpace
    refine (h.contDiffOn_comp_of_intertwine (J' := J) (η' := η) isOpen_univ
      A.symm.contDiff.contDiffOn (mapsTo_univ _ _)
      (Filter.Eventually.of_forall fun z => ContinuousLinearMap.ext fun v => ?_)
      (Filter.Eventually.of_forall fun z => ?_)).congr fun z _ => A.symm_apply_apply (u z) <;>
    simp [A.symm.fderiv]

/-! ### Domain-dependent changes of target coordinates -/

/-- *Domain-dependent change of target coordinates.* Let {lean}`u` be a weak solution on {lean}`U`
and let $`\Phi : \mathbb{C} \times V \to W` be $`C^1` on an open set containing the graph of
{lean}`u` over {lean}`U`. Write $`\partial_x\Phi = d\Phi(z, u(z)) \circ \operatorname{inr}` and
$`\partial_z\Phi = d\Phi(z, u(z)) \circ \operatorname{inl}` for the partial derivatives along the
graph. If, for almost every $`z` in the interior of {lean}`U`,
$`J'(z, \Phi(z, u(z))) \circ \partial_x\Phi = \partial_x\Phi \circ J(z, u(z))` and
$`\eta'(z, \Phi(z, u(z))) = \partial_x\Phi(\eta(z, u(z))) + \partial_z\Phi(1) + J'(z, \Phi(z, u(z)))(\partial_z\Phi(I))`,
then $`z \mapsto \Phi(z, u z)` is a weak solution for {lean}`J'` and {lean}`η'`. The extra terms
come from the derivative of {lean}`Φ` in the domain variable. -/
theorem IsWeakCauchyRiemannOn.contDiffOn_comp_graph_of_intertwine [CompleteSpace W]
    {Φ : ℂ × V → W} {O : Set (ℂ × V)} (h : IsWeakCauchyRiemannOn p U J η u) (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ 1 Φ O) (huO : ∀ z ∈ U, (z, u z) ∈ O)
    (hJ : ∀ᵐ z ∂volume.restrict (interior U),
      (J' z (Φ (z, u z))).comp ((fderiv ℝ Φ (z, u z)).comp (ContinuousLinearMap.inr ℝ ℂ V)) =
        ((fderiv ℝ Φ (z, u z)).comp (ContinuousLinearMap.inr ℝ ℂ V)).comp (J z (u z)))
    (hη : ∀ᵐ z ∂volume.restrict (interior U),
      η' z (Φ (z, u z)) = fderiv ℝ Φ (z, u z) (0, η z (u z)) + fderiv ℝ Φ (z, u z) (1, 0) +
        J' z (Φ (z, u z)) (fderiv ℝ Φ (z, u z) (I, 0))) :
    IsWeakCauchyRiemannOn p U J' η' (fun z => Φ (z, u z)) := by
  have hc := h.continuousOn
  obtain ⟨-, -, D, hD, -, hae⟩ := isWeakCauchyRiemannOn_iff.1 h
  have hDΦ := hD.contDiffOn_comp_graph (hc.mono interior_subset) hO hΦ
    fun z hz => huO z (interior_subset hz)
  refine isWeakCauchyRiemannOn_iff_forall_hasWeakFDerivOn.2
    ⟨hΦ.continuousOn.comp (continuousOn_id.prodMk hc) huO,
      (h.memWkpLoc_one).contDiffOn_comp_graph hc hO hΦ huO, fun D' hD' => ?_⟩
  filter_upwards [hae, hJ, hη, hD'.ae_eq hDΦ] with z hz hJz hηz hDz
  have hJz' := congrArg (fun L : V →L[ℝ] W => L (D z I)) hJz
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hJz'
  have hsplit : ∀ w : ℂ, fderiv ℝ Φ (z, u z) (w, D z w) =
      fderiv ℝ Φ (z, u z) (w, 0) + fderiv ℝ Φ (z, u z) (0, D z w) := fun w => by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hpair : ((0 : ℂ), D z 1 + J z (u z) (D z I)) =
      ((0 : ℂ), D z 1) + (0, J z (u z) (D z I)) := by
    rw [Prod.mk_add_mk, add_zero]
  rw [hDz, hηz, ← hz]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  rw [hsplit, hsplit, map_add, hJz', hpair, map_add]
  abel

/-! ### Checks -/

section Checks

/-- *Conjugation reverses the standard structure.* If $`u : \mathbb{C} \to \mathbb{C}` solves the
homogeneous equation for $`J = i`, then {lean}`conj ∘ u` solves the homogeneous equation for
$`J = -i`: the derivative of conjugation intertwines $`i` with $`-i`. Since conjugation itself does
not solve the equation for $`i` ({name}`TauCeti.not_isWeakCauchyRiemannOn_conj`), the transport of
$`J` in {name}`TauCeti.IsWeakCauchyRiemannOn.contDiffOn_comp_of_intertwine` cannot be dropped. -/
theorem IsWeakCauchyRiemannOn.conj_comp {u : ℂ → ℂ}
    (h : IsWeakCauchyRiemannOn p U (fun _ _ => I • ContinuousLinearMap.id ℝ ℂ) (fun _ _ => 0) u) :
    IsWeakCauchyRiemannOn p U (fun _ _ => (-I) • ContinuousLinearMap.id ℝ ℂ) (fun _ _ => 0)
      (fun z => conj (u z)) :=
  h.contDiffOn_comp_of_intertwine isOpen_univ conjCLE.contDiff.contDiffOn (mapsTo_univ _ _)
    (Filter.Eventually.of_forall fun z => ContinuousLinearMap.ext fun v => by
      simp)
    (Filter.Eventually.of_forall fun z => by simp)

-- Conjugation solves the homogeneous equation for `-i` but not for `i`, on any nonempty open set.
example {Ω : Opens ℂ} (hΩ : (Ω : Set ℂ).Nonempty) :
    IsWeakCauchyRiemannOn p Ω (fun _ _ => (-I) • ContinuousLinearMap.id ℝ ℂ) (fun _ _ => 0)
        (fun z => conj z) ∧
      ¬IsWeakCauchyRiemannOn p Ω (fun _ _ => I • ContinuousLinearMap.id ℝ ℂ) (fun _ _ => 0)
        conj :=
  ⟨(isWeakCauchyRiemannOn_id (p := p) (Ω := Ω)).conj_comp, not_isWeakCauchyRiemannOn_conj hΩ⟩

-- A holomorphic change of target, here `exp`, keeps the homogeneous equation for `i`: its
-- derivative is multiplication by `exp (u z)`, which commutes with `i`.
example {u : ℂ → ℂ}
    (h : IsWeakCauchyRiemannOn p U (fun _ _ => I • ContinuousLinearMap.id ℝ ℂ) (fun _ _ => 0) u) :
    IsWeakCauchyRiemannOn p U (fun _ _ => I • ContinuousLinearMap.id ℝ ℂ) (fun _ _ => 0)
      (fun z => exp (u z)) := by
  have hd (x : ℂ) : fderiv ℝ exp x = exp x • (1 : ℂ →L[ℝ] ℂ) :=
    (hasDerivAt_exp x).complexToReal_fderiv.fderiv
  refine h.contDiffOn_comp_of_intertwine isOpen_univ
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn (mapsTo_univ _ _)
    (Filter.Eventually.of_forall fun z => ContinuousLinearMap.ext fun v => ?_)
    (Filter.Eventually.of_forall fun z => by simp [hd])
  simp [hd, mul_left_comm]

end Checks

end TauCeti
