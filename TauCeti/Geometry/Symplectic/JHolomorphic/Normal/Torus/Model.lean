/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ClosedCurve
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.FlatLine
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal model structure on the normal line of a torus

Let $`C = \mathbb{C} / L` be an embedded square-zero pseudoholomorphic torus in an almost complex
four-manifold, $`L` a lattice. Its normal line has degree zero, hence is flat, and we write it as
the flat line of a unitary character $`\psi : L \to S^1`: the orbit space $`N` of
$`\mathbb{C} \times \mathbb{C}` under $`\gamma +_v (z, w) = (z + \gamma, \psi(\gamma) w)`
({forward_lean}`TauCeti.FlatLine ψ`). Over the cover $`\mathbb{C}` of $`C`, in the frame of the
normal line given by the second coordinate, the real normal Cauchy–Riemann operator of $`C` reads
$`D s = \bar\partial s + \nu s + \mu \bar{s}`, and the almost complex structure $`J_N` of its linear
normal model on $`\mathbb{C} \times \mathbb{C}` is ({name}`TauCeti.normalModelStructure`,
{name}`TauCeti.smoothNormalModelStructure`)

$`J_N(z, w)(\xi, \eta) = (i \xi, i \eta + 2 i c \bar{\xi})`,  $`c = \nu(z) w + \mu(z) \bar{w}`.

The coefficients of an operator on sections of $`N` are equivariant for the deck transformations:
$`\nu (z + \gamma) = \nu z` and $`\mu (z + \gamma) = \psi(\gamma)^2 \mu z` for every
$`\gamma \in L`, since a section $`s` of $`N` reads $`s (z + \gamma) = \psi \gamma s z` on the cover
and $`\overline{\psi(\gamma)} = \psi(\gamma)^{-1}`. Under these conditions the differential
$`(\xi, \eta) \mapsto (\xi, \psi \gamma \eta)` of each deck transformation commutes with $`J_N`, so
$`J_N` descends to a smooth almost complex structure on the total space $`N`
({forward}`TauCeti.FlatLine.smoothNormalModelStructure`), the unique one for which the orbit
projection $`\mathbb{C} \times \mathbb{C} \to N` is pseudoholomorphic
({forward}`TauCeti.FlatLine.eq_smoothNormalModelStructure_iff`). For $`\nu = \mu = 0` it is the
complex structure of the flat line ({forward}`TauCeti.FlatLine.smoothNormalModelStructure_zero`). In
general it is not integrable, and $`N` with $`J_N` is the almost complex four-manifold in which
Taubes's limits of Seiberg–Witten solutions concentrating along $`C` live.

* *The projection to the torus is pseudoholomorphic*
  ({forward}`TauCeti.FlatLine.isPseudoholomorphic_proj_smoothNormalModelStructure`), for the complex
  structure of $`\mathbb{C} / L`: on the cover it is the projection $`(z, w) \mapsto z`, which is
  pseudoholomorphic for $`J_N`, followed by the holomorphic quotient map
  $`\mathbb{C} \to \mathbb{C} / L`.
* *No compact nonconstant vertical curves.* A closed connected $`J_N`-curve in $`N` lying over a
  single point of the torus is constant
  ({forward}`TauCeti.FlatLine.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure_of_proj_eq`).
  Such a curve lies in one fibre $`[\{z_0\} \times \mathbb{C}]`, so it lifts, through the fibre
  coordinate over the lift $`z_0` ({name}`TauCeti.FlatLine.fiberCoord`), to a smooth $`J_N`-curve in
  $`\mathbb{C} \times \mathbb{C}`; there a closed $`J_N`-curve is constant
  ({name}`TauCeti.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure`).

So every nonconstant compact connected $`J_N`-curve in the normal line of the torus has
nonconstant projection to $`C`.

## Main definitions

* {forward}`TauCeti.FlatLine.smoothNormalModelStructure`: the structure $`J_N` on the flat line.

## Main results

* {forward}`TauCeti.FlatLine.smoothNormalModelStructure_apply_mfderiv_mk`,
  {forward}`TauCeti.FlatLine.isPseudoholomorphic_mk_smoothNormalModelStructure`,
  {forward}`TauCeti.FlatLine.eq_smoothNormalModelStructure_iff`: the orbit projection is
  pseudoholomorphic, and this characterizes the structure.
* {forward}`TauCeti.FlatLine.isPseudoholomorphicAt_mk_comp_iff`: a differentiable map into
  $`\mathbb{C} \times \mathbb{C}` is a $`J_N`-curve exactly when its composite with the orbit
  projection is one.
* {forward}`TauCeti.FlatLine.smoothNormalModelStructure_zero`: for vanishing coefficients it is the
  complex structure of the flat line.
* {forward}`TauCeti.FlatLine.isPseudoholomorphic_proj_smoothNormalModelStructure`: the projection to
  the torus is pseudoholomorphic.
* {forward}`TauCeti.FlatLine.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure_of_proj_eq`:
  closed curves over a point of the torus are constant.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and the normal bundles of their covers).
-/

public section

noncomputable section

open Complex ComplexConjugate Function Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace FlatLine

open SmoothAlmostComplexStructure

variable {L : Submodule ℤ ℂ} {ψ : AddChar L Circle} {ν μ : ℂ → ℂ}

/-- The differential $`(\xi, \eta) \mapsto (\xi, \psi \gamma \eta)` of a deck transformation
commutes with $`J_N` when the coefficients are equivariant: $`\nu (z + \gamma) = \nu z` and
$`\mu (z + \gamma) = \psi(\gamma)^2 \mu z`. -/
private theorem holonomyCLM_normalModelStructure (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
    (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z) (γ : FlatLineLattice ψ) (p v : ℂ × ℂ) :
    holonomyCLM γ (normalModelStructure ν μ p v) =
      normalModelStructure ν μ (γ +ᵥ p) (holonomyCLM γ v) := by
  have ha : (ψ (FlatLineLattice.toLattice ψ γ) : ℂ) * conj (ψ (FlatLineLattice.toLattice ψ γ) : ℂ)
      = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, ofReal_one]
  simp only [holonomyCLM_apply, normalModelStructure_apply, FlatLineLattice.vadd_def, hνL, hμL,
    map_mul, Prod.mk.injEq, true_and]
  linear_combination (-2 * I * μ p.1 * conj p.2 * conj v.1 *
    (ψ (FlatLineLattice.toLattice ψ γ) : ℂ)) * ha

variable [DiscreteTopology L]

/-- The orbit projection $`\mathbb{C} \times \mathbb{C} \to N` is a smooth local diffeomorphism of
the real manifolds. -/
private theorem isLocalDiffeomorph_mk :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) :=
  isLocalDiffeomorph_addQuotientMk

/-- $`J_N` respects the identifications of the orbit projection, since the deck transformations
commute with it. -/
private theorem mfderiv_mk_smoothNormalModelStructure_eq (hν : ContDiff ℝ ∞ ν)
    (hμ : ContDiff ℝ ∞ μ) (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
    (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z) ⦃x x' : ℂ × ℂ⦄
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) (v' : TangentSpace 𝓘(ℝ, ℂ × ℂ) x')
    (hxx' : (Quotient.mk _ x : FlatLine ψ) = Quotient.mk _ x')
    (hvv' : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) x v =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) x' v') :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) x
        (TauCeti.smoothNormalModelStructure hν hμ x v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) x'
        (TauCeti.smoothNormalModelStructure hν hμ x' v') := by
  refine mfderiv_apply_eq_of_eqvGen isLocalDiffeomorph_mk _
    (R := fun y y' ↦ ∃ γ : FlatLineLattice ψ, γ +ᵥ y = y')
    (fun y y' ⟨γ, hγ⟩ ↦ ⟨(γ +ᵥ ·), hγ,
      (contMDiff_const_vadd (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) γ).mdifferentiableAt (by simp),
      funext fun _ ↦ Quotient.sound ⟨γ, rfl⟩, fun w ↦ ?_⟩) ?_ v v' hvv'
  · rw [mfderiv_vadd]
    simp only [smoothNormalModelStructure_toEndomorphism]
    exact holonomyCLM_normalModelStructure hνL hμL γ y w
  · obtain ⟨γ, hγ⟩ := Quotient.eq.1 hxx'
    exact (Relation.EqvGen.rel _ _ ⟨γ, hγ⟩).symm

/-- *The normal model structure on the flat line.* For smooth coefficients {lean}`ν` and {lean}`μ`
with $`\nu (z + \gamma) = \nu z` and $`\mu (z + \gamma) = \psi(\gamma)^2 \mu z` for every lattice
vector $`\gamma`, the almost complex structure
$`J_N(z, w)(\xi, \eta) = (i \xi, i \eta + 2 i c \bar{\xi})`, $`c = \nu(z) w + \mu(z) \bar{w}`, of
the normal model on $`\mathbb{C} \times \mathbb{C}` ({name}`TauCeti.smoothNormalModelStructure`)
descended to the flat line of holonomy {lean}`ψ`. It is the structure for which the orbit projection
$`\mathbb{C} \times \mathbb{C} \to N` is pseudoholomorphic
({forward}`TauCeti.FlatLine.eq_smoothNormalModelStructure_iff`). -/
def smoothNormalModelStructure (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ)
    (hνL : ∀ (γ : L) z, ν (z + γ) = ν z) (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z) :
    SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × ℂ) (FlatLine ψ) :=
  descend isLocalDiffeomorph_mk Quotient.mk_surjective (TauCeti.smoothNormalModelStructure hν hμ)
    (mfderiv_mk_smoothNormalModelStructure_eq hν hμ hνL hμL)

variable (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ) (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
  (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z)

/-- The differential of the orbit projection carries $`J_N` on $`\mathbb{C} \times \mathbb{C}` to
the normal model structure of the flat line. -/
@[simp]
theorem smoothNormalModelStructure_apply_mfderiv_mk (p v : ℂ × ℂ) :
    smoothNormalModelStructure hν hμ hνL hμL (Quotient.mk _ p)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
          (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p
        (normalModelStructure ν μ p v) := by
  refine (descend_apply_mfderiv isLocalDiffeomorph_mk Quotient.mk_surjective _ _ p v).trans ?_
  rw [smoothNormalModelStructure_apply]

/-- *The orbit projection is pseudoholomorphic* from $`J_N` on $`\mathbb{C} \times \mathbb{C}` to
the normal model structure of the flat line. -/
theorem isPseudoholomorphic_mk_smoothNormalModelStructure :
    IsPseudoholomorphic (TauCeti.smoothNormalModelStructure hν hμ)
      (smoothNormalModelStructure hν hμ hνL hμL)
      (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) :=
  isPseudoholomorphic_descend _ _ _ _

/-- *Curves in $`\mathbb{C} \times \mathbb{C}` through the orbit projection.* A map {lean}`v` into
$`\mathbb{C} \times \mathbb{C}`, differentiable at {lean}`x`, is pseudoholomorphic at {lean}`x` for
$`J_N` on $`\mathbb{C} \times \mathbb{C}` exactly when its composite with the orbit projection is
pseudoholomorphic at {lean}`x` for the normal model structure of the flat line: the orbit projection
is a pseudoholomorphic local diffeomorphism. -/
theorem isPseudoholomorphicAt_mk_comp_iff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}
    {v : M → ℂ × ℂ} {x : M} (hv : MDifferentiableAt I 𝓘(ℝ, ℂ × ℂ) v x) :
    IsPseudoholomorphicAt j (smoothNormalModelStructure hν hμ hνL hμL)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ)) ∘ v) x ↔
      IsPseudoholomorphicAt j (TauCeti.smoothNormalModelStructure hν hμ) v x :=
  have hmk :=
    (isPseudoholomorphic_mk_smoothNormalModelStructure hν hμ hνL hμL).isPseudoholomorphicAt (v x)
  ⟨fun h ↦ h.of_comp hmk (isLocalDiffeomorph_mk.isInvertible_mfderiv (by simp) _).injective hv,
    hmk.comp⟩

/-- The normal model structure is the only almost complex structure on the flat line for which the
orbit projection is pseudoholomorphic from $`J_N` on $`\mathbb{C} \times \mathbb{C}`. -/
theorem eq_smoothNormalModelStructure_iff
    (K : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × ℂ) (FlatLine ψ)) :
    K = smoothNormalModelStructure hν hμ hνL hμL ↔
      IsPseudoholomorphic (TauCeti.smoothNormalModelStructure hν hμ) K
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) :=
  eq_descend_iff_isPseudoholomorphic _ _ _ _ K

/-- *Vanishing coefficients give the complex structure of the flat line*: for $`\nu = \mu = 0` the
normal model structure is multiplication by $`i` in the holomorphic charts of the flat line. -/
theorem smoothNormalModelStructure_zero :
    smoothNormalModelStructure (ν := 0) (μ := 0) (ψ := ψ) contDiff_const contDiff_const
        (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) =
      ofComplexManifold (ℂ × ℂ) (FlatLine ψ) := by
  refine ((eq_smoothNormalModelStructure_iff _ _ _ _ _).2 ?_).symm
  -- On `ℂ × ℂ`, `J_N` with vanishing coefficients is multiplication by `i`, and the orbit
  -- projection is holomorphic.
  have h : TauCeti.smoothNormalModelStructure (ν := 0) (μ := 0) contDiff_const contDiff_const =
      ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) := by
    rw [ofComplexManifold_self_eq_constSmooth]
    refine SmoothAlmostComplexStructure.ext fun p (ξ : ℂ × ℂ) ↦ ?_
    rw [smoothNormalModelStructure_apply, normalModelStructure_apply,
      AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.ofComplexModule_apply]
    refine Prod.ext ?_ ?_ <;> simp
  rw [h, isPseudoholomorphic_ofComplexManifold_iff]
  exact (isLocalDiffeomorph_addQuotientMk (G := FlatLineLattice ψ) (I := 𝓘(ℂ, ℂ × ℂ))
    (n := ⊤)).contMDiff.mdifferentiable (by simp)

/-- *The projection to the torus is pseudoholomorphic*, from the normal model structure of the
flat line to the complex structure of $`\mathbb{C} / L`. -/
theorem isPseudoholomorphic_proj_smoothNormalModelStructure :
    IsPseudoholomorphic (smoothNormalModelStructure hν hμ hνL hμL)
      (ofComplexManifold ℂ (AddAction.orbitRel.Quotient L ℂ)) proj := by
  refine isPseudoholomorphic_iff.2 fun y ↦ ?_
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
  rw [← (isLocalDiffeomorph_mk p).isPseudoholomorphicAt_comp_iff
    ((isPseudoholomorphic_mk_smoothNormalModelStructure hν hμ hνL hμL).isPseudoholomorphicAt p)]
  -- On the cover, the projection is `(z, w) ↦ z` followed by the holomorphic map `ℂ → ℂ / L`.
  have hfst : IsPseudoholomorphicAt (TauCeti.smoothNormalModelStructure hν hμ)
      (ofComplexManifold ℂ ℂ) Prod.fst p := by
    -- `ofComplexManifold ℂ ℂ` is the constant structure of multiplication by `I`.
    have h : ofComplexManifold ℂ ℂ = SmoothAlmostComplexStructure.const
        (LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap)
        (AlmostComplexStructure.ofComplexModule ℂ).apply_apply :=
      ofComplexManifold_self_eq_constSmooth.trans <| SmoothAlmostComplexStructure.ext fun z w ↦
        (AlmostComplexStructure.constSmooth_apply _ z w).trans
          (const_apply (LinearMap.toContinuousLinearMap _) _ z w).symm
    rw [h]
    exact (isPseudoholomorphic_fst_smoothNormalModelStructure hν hμ).isPseudoholomorphicAt p
  have hmk : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ)
      (ofComplexManifold ℂ (AddAction.orbitRel.Quotient L ℂ))
      (Quotient.mk (AddAction.orbitRel L ℂ)) p.1 :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      ((isLocalDiffeomorph_addQuotientMk (G := L) (I := 𝓘(ℂ)) (n := ⊤)).contMDiff.mdifferentiable
        (by simp) p.1)
  have hcomp : proj ∘ Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ)) =
      Quotient.mk (AddAction.orbitRel L ℂ) ∘ Prod.fst :=
    funext proj_mk
  rw [hcomp]
  exact hmk.comp hfst

/-! ### Closed curves over a point of the torus -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*}
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C] [BoundarylessManifold I' C]
  [T2Space C] [CompactSpace C] [PreconnectedSpace C]
  {j : SmoothAlmostComplexStructure I' C} {o : Manifold.Orientation I' C (Fin 2)}

/-- *No compact nonconstant vertical curves in the normal line of a torus.* Let {lean}`u` be a
smooth map from a closed connected surface, oriented so that the frames $`(e, j e)` are positive, to
the flat line, pseudoholomorphic for the normal model structure. If its projection to the torus is
constant, then {lean}`u` is constant: {lean}`u` lies in one normal fibre, and lifts there to a
closed $`J_N`-curve in $`\mathbb{C} \times \mathbb{C}`, which is constant. -/
theorem apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure_of_proj_eq
    {u : C → FlatLine ψ} (hu : ContMDiff I' 𝓘(ℝ, ℂ × ℂ) ∞ u)
    (ho : ∀ c (e : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), e 1 = j c (e 0) →
      e.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j (smoothNormalModelStructure hν hμ hνL hμL) u c)
    (hproj : ∀ c c', proj (u c) = proj (u c')) (c c' : C) :
    u c = u c' := by
  obtain ⟨z₀, hz₀⟩ := Quotient.mk_surjective (proj (u c))
  have hb (c'' : C) : proj (u c'') = Quotient.mk _ z₀ := (hproj c'' c).trans hz₀.symm
  -- The lift of `u` to the fibre `{z₀} × ℂ` of `ℂ × ℂ`.
  set v : C → ℂ × ℂ := fun c'' ↦ (z₀, fiberCoord z₀ (u c''))
  have hqv (c'' : C) : Quotient.mk _ (v c'') = u c'' := mk_fiberCoord (hb c'')
  have hv : ContMDiff I' 𝓘(ℝ, ℂ × ℂ) ∞ v := fun c'' ↦
    contMDiffAt_const.prodMk_space
      (contMDiffAt_fiberCoord (z := fun _ ↦ z₀) (hu c'') continuousAt_const (.of_forall hb))
  -- The lift is a `J_N`-curve, since the orbit projection is a pseudoholomorphic immersion.
  have hvhol (c'' : C) : IsPseudoholomorphicAt j (TauCeti.smoothNormalModelStructure hν hμ) v c'' :=
    (isPseudoholomorphicAt_mk_comp_iff hν hμ hνL hμL ((hv c'').mdifferentiableAt (by simp))).1
      (by simpa only [comp_def, hqv] using hhol c'')
  rw [← hqv c, ← hqv c',
    TauCeti.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure hν hμ hv ho hvhol c c']

end FlatLine

end TauCeti
