/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Unitary
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Connected
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm-path-connectedness of $`\operatorname{GL}(H)` and invertible Hilbert-space operators

This file combines the continuous-functional-calculus polar homotopy for units
({module}`TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Connected`) with
Putnam–Wintner unitary Borel logarithms
({module}`TauCeti.Analysis.InnerProductSpace.BorelCalculus.Unitary`) to establish
norm-path-connectedness of the general linear group
{lean}`fun (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] => (H →L[ℂ] H)ˣ` and
rectangular invertible operator spaces (the subtype of invertible continuous
$`\mathbb{C}`-linear maps $`A` from $`E` to $`F`) over $`\mathbb{C}`, with no separability or
finite-dimensionality assumptions.

## Main declarations

* {forward}`Units.borelPolarPathToOne`: the explicit polar-linear path
  $`t \mapsto \exp(i t \operatorname{borelArg}(\operatorname{polarUnitary}(g))) \circ ((1 - t) \cdot 1 + t \cdot |g|)`
  from $`1` to $`g` in the group of units of the continuous $`\mathbb{C}`-linear maps from $`H` to
  $`H`.
* {forward}`Units.instPathConnectedSpaceContinuousLinearMap`,
  {forward}`ContinuousLinearMap.isPathConnected_isUnit`: norm-path-connectedness of
  {lean}`fun (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] => (H →L[ℂ] H)ˣ` and
  {lean}`fun (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] =>
    {T : H →L[ℂ] H | IsUnit T}`
  in arbitrary Hilbert dimension.
* {forward}`ContinuousLinearMap.IsInvertible.borelPolarPath`,
  {forward}`ContinuousLinearMap.IsInvertible.joinedIn`,
  {forward}`ContinuousLinearMap.isPreconnected_isInvertible`,
  {forward}`ContinuousLinearMap.isPathConnected_isInvertible_iff`: explicit norm-continuous paths
  between any two invertible bounded operators $`S, T \colon E \to F` from a complex Hilbert space
  $`E` to a complex seminormed space $`F`, showing that
  {lean}`fun (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] => {A : E →L[ℂ] F | A.IsInvertible}`
  is preconnected and is path-connected if and only if
  {lean}`fun (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] => Nonempty (E ≃L[ℂ] F)`.

## References

* C. R. Putnam, A. Wintner, _The Orthogonal Group in Hilbert Space_,
  Amer. J. Math. *74* (1952), 52–78.
* R. G. Douglas, _Banach Algebra Techniques in Operator Theory_, 2nd ed., Springer (1998),
  Corollary 4.30.
-/

public section

noncomputable section

open scoped InnerProduct unitInterval

section Complex

section Endo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Units

/-- The explicit Putnam–Wintner polar-linear path from $`1` to {lean}`g` in {lean}`(H →L[ℂ] H)ˣ`,
given by
$`t \mapsto \exp(i t \operatorname{borelArg}(\operatorname{polarUnitary}(g))) \circ ((1 - t) \cdot 1 + t \cdot |g|)`.
-/
def borelPolarPathToOne (g : (H →L[ℂ] H)ˣ) : Path 1 g :=
  g.polarPathToOne (Unitary.borelPathToOne g.polarUnitary)

/-- Evaluating {lean}`g.borelPolarPathToOne` at {lean}`t` in {lean}`H →L[ℂ] H` gives the product of
the unitary Borel exponential path and the straight-line modulus interpolation. -/
@[simp]
theorem val_borelPolarPathToOne_apply (g : (H →L[ℂ] H)ˣ) (t : I) :
    (g.borelPolarPathToOne t : H →L[ℂ] H) =
      NormedSpace.exp (Complex.I • ((t : ℝ) • (Unitary.borelArg g.polarUnitary : H →L[ℂ] H))) *
        ((1 - (t : ℝ)) • (1 : H →L[ℂ] H) + (t : ℝ) • (g : H →L[ℂ] H).modulus) := by
  simp [borelPolarPathToOne, (g : H →L[ℂ] H).modulus_eq_sqrt, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def]

/-- *Norm-path-connectedness of $`\operatorname{GL}(H)`.* For every complex Hilbert space {lean}`H`
(without any separability or finite-dimensionality assumption), the group of invertible bounded
operators {lean}`(H →L[ℂ] H)ˣ` is path-connected in the operator norm topology. -/
instance instPathConnectedSpaceContinuousLinearMap : PathConnectedSpace (H →L[ℂ] H)ˣ :=
  pathConnectedSpace_of_unitary

end Units

namespace ContinuousLinearMap

/-- The set {lean}`{T : H →L[ℂ] H | IsUnit T}` of invertible bounded endomorphisms on a complex
Hilbert space {lean}`H` is path-connected in the operator norm topology. -/
theorem isPathConnected_isUnit : IsPathConnected {T : H →L[ℂ] H | IsUnit T} :=
  Units.isPathConnected_isUnit_of_unitary

end ContinuousLinearMap

end Endo

section Rectangular

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeminormedAddCommGroup F] [NormedSpace ℂ F]

namespace ContinuousLinearMap

/-- Explicit operator-norm continuous path in {lean}`{A : E →L[ℂ] F // A.IsInvertible}` joining any
two invertible bounded operators $`S, T \colon E \to F` from a complex Hilbert space {lean}`E` to a
complex seminormed space {lean}`F`, obtained by transporting {name}`Units.borelPolarPathToOne` for
{lean}`hS.transitionUnit hT : (E →L[ℂ] E)ˣ` along left composition with {lean}`S`. -/
def IsInvertible.borelPolarPath {S T : E →L[ℂ] F}
    (hS : S.IsInvertible) (hT : T.IsInvertible) :
    Path (⟨S, hS⟩ : {A : E →L[ℂ] F // A.IsInvertible}) ⟨T, hT⟩ :=
  ((hS.transitionUnit hT).borelPolarPathToOne.map
      (Continuous.subtype_mk (continuous_const.clm_comp Units.continuous_val) _ :
        Continuous fun g : (E →L[ℂ] E)ˣ ↦
          (⟨S ∘L (g : E →L[ℂ] E), hS.comp (isInvertible_iff_isUnit.2 g.isUnit)⟩ :
            {A : E →L[ℂ] F // A.IsInvertible}))).cast
    (Subtype.ext <| by simp [one_def])
    (Subtype.ext <| by simp [← comp_assoc, hS.self_comp_inverse])

/-- Evaluating {lean}`hS.borelPolarPath hT` at {lean}`t` gives {lean}`S` composed with
{name (full := Units.borelPolarPathToOne)}`borelPolarPathToOne` for {lean}`hS.transitionUnit hT`. -/
@[simp]
theorem IsInvertible.coe_borelPolarPath_apply {S T : E →L[ℂ] F}
    (hS : S.IsInvertible) (hT : T.IsInvertible) (t : I) :
    (hS.borelPolarPath hT t : E →L[ℂ] F) =
      S ∘L ((hS.transitionUnit hT).borelPolarPathToOne t : E →L[ℂ] E) :=
  (rfl)

/-- Any two invertible bounded operators $`S, T \colon E \to F` from a complex Hilbert space
{lean}`E` to a complex seminormed space {lean}`F` are joined by an operator-norm continuous path
within {lean}`{A : E →L[ℂ] F | A.IsInvertible}`. -/
theorem IsInvertible.joinedIn {S T : E →L[ℂ] F}
    (hS : S.IsInvertible) (hT : T.IsInvertible) :
    JoinedIn {A : E →L[ℂ] F | A.IsInvertible} S T :=
  (joinedIn_iff_joined hS hT).2 ⟨hS.borelPolarPath hT⟩

/-- For a complex Hilbert space {lean}`E` and a complex seminormed space {lean}`F`, the set
{lean}`{A : E →L[ℂ] F | A.IsInvertible}` of invertible bounded operators is preconnected in the
operator norm topology (it is either empty or path-connected). -/
theorem isPreconnected_isInvertible : IsPreconnected {A : E →L[ℂ] F | A.IsInvertible} := by
  rcases Set.eq_empty_or_nonempty {A : E →L[ℂ] F | A.IsInvertible} with h | h
  · exact h ▸ isPreconnected_empty
  · exact (isPathConnected_iff.2 ⟨h, fun _ hS _ hT ↦ hS.joinedIn hT⟩).isConnected.isPreconnected

/-- The subtype {lean}`{A : E →L[ℂ] F // A.IsInvertible}` of invertible bounded operators from a
complex Hilbert space {lean}`E` to a complex seminormed space {lean}`F` is preconnected in the
operator norm topology.
-/
instance instPreconnectedSpaceSubtypeIsInvertible :
    PreconnectedSpace {A : E →L[ℂ] F // A.IsInvertible} :=
  isPreconnected_iff_preconnectedSpace.1 isPreconnected_isInvertible

/-- When {lean}`E` and {lean}`F` are continuously linearly equivalent (with {lean}`E` a complex
Hilbert space), the space {lean}`{A : E →L[ℂ] F // A.IsInvertible}` of invertible bounded operators
is norm-path-connected. -/
instance instPathConnectedSpaceSubtypeIsInvertible [h : Nonempty (E ≃L[ℂ] F)] :
    PathConnectedSpace {A : E →L[ℂ] F // A.IsInvertible} where
  nonempty := let ⟨e⟩ := h; ⟨⟨e, isInvertible_equiv⟩⟩
  joined S T := ⟨S.property.borelPolarPath T.property⟩

/-- For a complex Hilbert space {lean}`E` and a complex seminormed space {lean}`F`,
{lean}`{A : E →L[ℂ] F | A.IsInvertible}` is path-connected if and only if {lean}`E` and {lean}`F`
are continuously linearly equivalent. -/
theorem isPathConnected_isInvertible_iff :
    IsPathConnected {A : E →L[ℂ] F | A.IsInvertible} ↔ Nonempty (E ≃L[ℂ] F) :=
  ⟨fun ⟨_, ⟨e, _⟩, _⟩ ↦ ⟨e⟩, fun ⟨e⟩ ↦
    isPathConnected_iff.2 ⟨⟨e, isInvertible_equiv⟩, fun _ hS _ hT ↦ hS.joinedIn hT⟩⟩

end ContinuousLinearMap

end Rectangular

end Complex
