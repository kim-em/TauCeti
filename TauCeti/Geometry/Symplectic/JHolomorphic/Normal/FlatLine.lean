/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FlatLine
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Connection
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Symplectic.Manifold.Quotient
public import TauCeti.Geometry.Symplectic.Prod.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Geometry.Symplectic.Manifold.Kahler.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The coupling form of a flat normal line over a torus

Let $`L \subseteq \mathbb{C}` be a full lattice and $`\psi : L \to S^1` a unitary character. The
flat line $`N` of holonomy $`\psi` over the torus $`C = \mathbb{C} / L`
({forward_lean}`TauCeti.FlatLine ψ`) is the orbit space of $`\mathbb{C} \times \mathbb{C}` under
$`\omega +_{\mathrm{v}} (z, v) = (z + \omega, \psi(\omega) v)`, a complex manifold of dimension two.
It is the model of the normal bundle of an embedded square-zero torus in Taubes's analysis of
pseudoholomorphic curves in symplectic four-manifolds, and when $`\psi` has infinite order its only
compact holomorphic curves lie on the zero section
({name}`TauCeti.FlatLine.exists_eq_mk_zero_of_mdifferentiable`).

Taubes normalizes the symplectic form near such a torus to the *coupling form*

$`\omega_N = \pi^* \omega_C + d\left(\frac{|v|^2}{2} (d\theta + A)\right)`

of a flat unitary connection $`d + i A` on the normal line, where $`\omega_C` is an area form on the
torus and $`v = |v| e^{i\theta}` is the fibre coordinate ({name}`TauCeti.normalCouplingForm`,
Sternberg's minimal coupling form). On the cover $`\mathbb{C} \times \mathbb{C}` the holonomy of the
flat line is carried by the deck transformations, and the connection is the trivial connection $`d`,
so $`A = 0`. With the area form
$`\omega_{\mathbb{C}}(u, w) = \operatorname{Im}(\operatorname{conj}(u, w))` of $`\mathbb{C}` on the
base, the coupling form of the cover is then the constant form

$`\omega_{\mathbb{C}} \oplus \omega_{\mathbb{C}}`,
$`((u_1, u_2), (w_1, w_2)) \mapsto \operatorname{Im}(\operatorname{conj}(u_1) w_1) + \operatorname{Im}(\operatorname{conj}(u_2) w_2)`

({forward}`TauCeti.FlatLine.eval₂_couplingForm_mfderiv_mk_eq_normalCouplingForm`). A deck
transformation fixes the base direction and multiplies the fibre direction by the unit complex
number $`\psi \omega`, which preserves $`\omega_{\mathbb{C}}`
({forward}`TauCeti.FlatLine.mpullback_vadd_constSmooth`). So the form descends to the flat line:
*the coupling form of the flat line* {forward_lean (ns := TauCeti.FlatLine)}`couplingForm ψ` is
the unique two-form on $`N` pulling back to $`\omega_{\mathbb{C}} \oplus \omega_{\mathbb{C}}`
along the orbit projection
({forward}`TauCeti.FlatLine.eq_couplingForm_iff`). It is

* symplectic ({forward}`TauCeti.FlatLine.isSymplectic_couplingForm`);
* Kähler for the complex structure of $`N` ({forward}`TauCeti.FlatLine.isKahler_couplingForm`),
  because the orbit projection is a holomorphic local diffeomorphism, along which a form is Kähler
  exactly when its pullback is
  ({name}`IsLocalDiffeomorph.isKahler_mpullback_ofComplexManifold_iff`), and
  $`\omega_{\mathbb{C}} \oplus \omega_{\mathbb{C}}` is compatible with multiplication by $`i`;
* in particular compatible with that complex structure
  ({forward}`TauCeti.FlatLine.compatible_couplingForm`).

So $`(N, \omega_N)` with its complex structure is a Kähler surface: the integrable compatible
structure near the torus that the normal model provides. The base carries the area form of
$`\mathbb{C}`.

## Main definitions

* {forward_lean (ns := TauCeti.FlatLine)}`couplingForm ψ`: the coupling form of the flat line of
  holonomy $`\psi`.

## Main results

* {forward}`TauCeti.FlatLine.mpullback_mk_couplingForm`,
  {forward}`TauCeti.FlatLine.eq_couplingForm_iff`: it is the unique two-form whose pullback to
  $`\mathbb{C} \times \mathbb{C}` is $`\omega_{\mathbb{C}} \oplus \omega_{\mathbb{C}}`.
* {forward}`TauCeti.FlatLine.eval₂_couplingForm_mfderiv_mk_eq_normalCouplingForm`: that pullback is
  the coupling form $`\pi^* \omega_{\mathbb{C}} + d\left(\frac{|v|^2}{2} d\theta\right)` of the
  trivial connection.
* {forward}`TauCeti.FlatLine.isSymplectic_couplingForm`,
  {forward}`TauCeti.FlatLine.compatible_couplingForm`,
  {forward}`TauCeti.FlatLine.isKahler_couplingForm`: it is a Kähler form for the complex structure
  of the flat line.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and the flat model of their normal bundles).
* S. Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
-/

public noncomputable section

open Complex Function
open scoped Manifold ContDiff

namespace TauCeti

namespace FlatLine

open SmoothAlmostComplexStructure

variable {L : Submodule ℤ ℂ} {ψ : AddChar L Circle}

/-- The real-linear map of $`\mathbb{C} \times \mathbb{C}` that fixes the base direction and
multiplies the fibre direction by the holonomy {lean}`ψ γ` of a lattice vector {lean}`γ`. -/
def holonomyCLM (γ : FlatLineLattice ψ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    ((ContinuousLinearMap.mul ℝ ℂ (ψ (FlatLineLattice.toLattice ψ γ))).comp
      (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- The holonomy map of {lean}`γ` fixes the base direction and multiplies the fibre direction by
{lean}`ψ γ`. -/
@[simp]
theorem holonomyCLM_apply (γ : FlatLineLattice ψ) (v : ℂ × ℂ) :
    holonomyCLM γ v = (v.1, ψ (FlatLineLattice.toLattice ψ γ) * v.2) := by
  simp [holonomyCLM]

/-- The differential of the action of a lattice vector {lean}`γ` on $`\mathbb{C} \times \mathbb{C}`
fixes the base direction and multiplies the fibre direction by the holonomy {lean}`ψ γ`. -/
theorem mfderiv_vadd (γ : FlatLineLattice ψ) (p : ℂ × ℂ) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (γ +ᵥ · : ℂ × ℂ → ℂ × ℂ) p = holonomyCLM γ := by
  -- The action is this real-linear map followed by a translation.
  have h : (γ +ᵥ · : ℂ × ℂ → ℂ × ℂ) =
      fun q ↦ holonomyCLM γ q + (((FlatLineLattice.toLattice ψ γ : L) : ℂ), 0) := by
    funext q
    simp
  rw [h]
  exact (ContinuousLinearMap.hasFDerivAt _ |>.add_const _).hasMFDerivAt.mfderiv

/-- *The holonomy preserves the flat form.* Each lattice vector acts on
$`\mathbb{C} \times \mathbb{C}` by a symplectomorphism of
$`\omega_{\mathbb{C}} \oplus \omega_{\mathbb{C}}`: its differential fixes the base direction and
multiplies the fibre direction by the unit complex number {lean}`ψ γ`, which preserves the area form
of $`\mathbb{C}`. -/
theorem mpullback_vadd_constSmooth (γ : FlatLineLattice ψ) :
    SmoothForm.mpullback (γ +ᵥ ·) (contMDiff_const_vadd γ)
        (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth =
      (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth := by
  have key (v w : ℂ × ℂ) :
      stdComplexSymplecticForm.prod stdComplexSymplecticForm (holonomyCLM γ v) (holonomyCLM γ w) =
        stdComplexSymplecticForm.prod stdComplexSymplecticForm v w := by
    simp only [holonomyCLM_apply, SymplecticForm.prod_apply, stdComplexSymplecticForm_mul_mul,
      Circle.norm_coe, one_pow, one_mul]
  refine SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, mfderiv_vadd]
  exact (SymplecticForm.constSmooth_apply _ _ _ _).trans
    ((key v w).trans (SymplecticForm.constSmooth_apply _ _ _ _).symm)

variable [DiscreteTopology L]

variable (ψ) in
/-- *The coupling form of the flat line* of holonomy {lean}`ψ`: the descent to the flat line of the
constant form $`\omega_{\mathbb{C}} \oplus \omega_{\mathbb{C}}` on $`\mathbb{C} \times \mathbb{C}`,
$`((u_1, u_2), (w_1, w_2)) \mapsto \operatorname{Im}(\operatorname{conj}(u_1) w_1) + \operatorname{Im}(\operatorname{conj}(u_2) w_2)`,
which the holonomy preserves. It is the coupling form
$`\pi^* \omega_{\mathbb{C}} + d\left(\frac{|v|^2}{2} d\theta\right)` of the flat connection, read on
the cover ({forward}`TauCeti.FlatLine.eval₂_couplingForm_mfderiv_mk_eq_normalCouplingForm`), and a
Kähler form for the complex structure of the flat line
({forward}`TauCeti.FlatLine.isKahler_couplingForm`). -/
def couplingForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (FlatLine ψ) :=
  SmoothForm.addDescend (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth
    mpullback_vadd_constSmooth

/-- The coupling form pulls back to $`\omega_{\mathbb{C}} \oplus \omega_{\mathbb{C}}` along the
orbit projection $`\mathbb{C} \times \mathbb{C} \to N`. -/
@[simp]
theorem mpullback_mk_couplingForm :
    SmoothForm.mpullback (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ)))
        isLocalDiffeomorph_addQuotientMk.contMDiff (couplingForm ψ) =
      (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth :=
  SmoothForm.mpullback_addQuotientMk_addDescend

/-- The coupling form is the unique two-form on the flat line whose pullback to
$`\mathbb{C} \times \mathbb{C}` is $`\omega_{\mathbb{C}} \oplus \omega_{\mathbb{C}}`. -/
theorem eq_couplingForm_iff {σ : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (FlatLine ψ)} :
    σ = couplingForm ψ ↔
      SmoothForm.mpullback (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ)))
          isLocalDiffeomorph_addQuotientMk.contMDiff σ =
        (stdComplexSymplecticForm.prod stdComplexSymplecticForm).constSmooth :=
  SmoothForm.eq_addDescend_iff

/-- The coupling form in the coordinates of the cover: on the images of tangent vectors {lean}`u`
and {lean}`w` at a point of $`\mathbb{C} \times \mathbb{C}`, it is
$`\omega_{\mathbb{C}}(u_1, w_1) + \omega_{\mathbb{C}}(u_2, w_2)`. -/
theorem eval₂_couplingForm_mfderiv_mk (p u w : ℂ × ℂ) :
    (couplingForm ψ).eval₂ (Quotient.mk _ p)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
          (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p u)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
          (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p w) =
      stdComplexSymplecticForm u.1 w.1 + stdComplexSymplecticForm u.2 w.2 := by
  have h := SmoothForm.eval₂_mpullback _ isLocalDiffeomorph_addQuotientMk.contMDiff
    (couplingForm ψ) p u w
  rw [mpullback_mk_couplingForm] at h
  rw [← h, SymplecticForm.constSmooth_apply, SymplecticForm.prod_apply]

/-- *The coupling form is Taubes's coupling form of the flat connection.* On the cover
$`\mathbb{C} \times \mathbb{C}`, where the holonomy is carried by the deck transformations and the
connection is trivial, the coupling form of the flat line is the coupling form
$`\pi^* \omega_0 + d\left(\frac{|v|^2}{2} d\theta\right)` ({lean}`TauCeti.normalCouplingForm ω₀ 0`)
of a base form {lean}`ω₀` equal to the area form of $`\mathbb{C}`. -/
theorem eval₂_couplingForm_mfderiv_mk_eq_normalCouplingForm {ω₀ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ}
    (hω₀ : ∀ z v v', ω₀ z ![v, v'] = stdComplexSymplecticForm v v') (p u w : ℂ × ℂ) :
    (couplingForm ψ).eval₂ (Quotient.mk _ p)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
          (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p u)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
          (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p w) =
      normalCouplingForm ω₀ 0 p ![u, w] := by
  rw [eval₂_couplingForm_mfderiv_mk, normalCouplingForm_apply_eq_normalCovariantDeriv (A := 0)
    (differentiableAt_const 0), hω₀]
  simp [normalCovariantDeriv_def, Pi.zero_def, ContinuousAlternatingMap.extDeriv_const]

/-- *The coupling form of the flat line is symplectic.* -/
theorem isSymplectic_couplingForm : (couplingForm ψ).IsSymplectic :=
  SmoothTwoForm.isSymplectic_addDescend_iff.2 (SymplecticForm.isSymplectic_constSmooth _)

/-- *The flat line is a Kähler surface*: its coupling form is closed and compatible with its
complex structure, which is integrable. -/
theorem isKahler_couplingForm :
    (couplingForm ψ).IsKahler (ofComplexManifold (ℂ × ℂ) (FlatLine ψ)) := by
  -- Being Kähler is checked upstairs along the holomorphic orbit projection, against `ω_ℂ ⊕ ω_ℂ`.
  rw [← isLocalDiffeomorph_addQuotientMk.isKahler_mpullback_ofComplexManifold_iff
      Quotient.mk_surjective
      ((isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, ℂ × ℂ)) (n := ⊤)).contMDiff.mdifferentiable
        (by simp)),
    mpullback_mk_couplingForm, ofComplexManifold_self_eq_constSmooth,
    SymplecticForm.isKahler_constSmooth_iff]
  -- On `ℂ × ℂ`, multiplication by `i` is the product of the structures of the factors.
  have h : AlmostComplexStructure.ofComplexModule (ℂ × ℂ) =
      (AlmostComplexStructure.ofComplexModule ℂ).prod (AlmostComplexStructure.ofComplexModule ℂ) :=
    AlmostComplexStructure.ext fun p ↦ by simp [Prod.smul_def]
  rw [h]
  exact SymplecticForm.prod_compatible stdComplexSymplecticForm_compatible
    stdComplexSymplecticForm_compatible

/-- *The coupling form is compatible with the complex structure of the flat line*: it is
invariant under multiplication by $`i` on the tangent spaces and positive on every complex line. -/
theorem compatible_couplingForm :
    (couplingForm ψ).Compatible (ofComplexManifold (ℂ × ℂ) (FlatLine ψ)) :=
  isKahler_couplingForm.compatible

end FlatLine

end TauCeti
