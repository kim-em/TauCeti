/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.AnalyticFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# The commutator of two lifts of translations

Let $`\varphi : V \to X(\mathbb{C})` be a family of complex points of a scheme $`X`, analytic
everywhere and periodic under a full lattice $`L`, and let $`\theta` be theta coordinates of type
$`D` along $`\varphi`, without common zero, for sections $`s(i)` of a line bundle $`M`. Let $`g` and
$`g'` be endomorphisms of $`X` that move the point $`\varphi z` to $`\varphi (z + a)` and to
$`\varphi (z + b)`, for instance the translations by the images of $`a` and $`b` on a group scheme
with a uniformization, and let $`\Phi` and $`\Psi` be lifts of $`g` and $`g'` to the sections of
$`M`.

The theta evaluation carries $`\Phi` and $`\Psi` to multiples of the twisted translations $`T_a` and
$`T_b`
({name}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_thetaEval_eq_smul_twistedTranslate`),
and these commute up to the phase $`\exp(2\pi i E(b, a))`, for the Riemann form $`E` of $`D`
({name}`TauCeti.AppellHumbertData.twistedTranslate_twistedTranslate_eq_smul_swap`). So the theta
evaluations of $`\Phi \circ \Psi` and $`\Psi \circ \Phi` differ by this phase, and by no other
scalar. On a reduced scheme, along a family with dense image,
$`\Phi \circ \Psi = c \cdot \Psi \circ \Phi` exactly for the scalars $`c` of the base ring with this
image in $`\mathbb{C}`: this is the _Weil pairing_ of $`a` and $`b`, computed through the Riemann
form.

The form $`E` is {name}`TauCeti.AppellHumbertData.riemannForm`, with
$`E (u, v) = \operatorname{Im} (B (v, u) - B (u, v)) / (2\pi)` for the form $`B` of $`D`, for which
$`T_u T_v = \exp(2\pi i E(v, u)) T_v T_u`. So the phase is
$`\exp(i \operatorname{Im}(B(a, b) - B(b, a)))`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_comp_eq_smul_thetaEval_comp`:
  the theta evaluation of $`\Phi(\Psi(t))` is $`\exp(2\pi i E(b, a))` times that of
  $`\Psi(\Phi(t))`, for every section $`t`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.forall_thetaEval_comp_eq_smul_iff`: for a
  complex number $`c`, the theta evaluations of $`\Phi(\Psi(s(i)))` are $`c` times those of
  $`\Psi(\Phi(s(i)))` for all $`i` if and only if $`c = \exp(2\pi i E(b, a))`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.comp_eq_smul_comp`: on a reduced scheme
  over a ring $`k`, for a family of points over $`k` with dense image,
  $`\Phi(\Psi(t)) = c \cdot \Psi(\Phi(t))` for every section $`t` and every $`c : k` whose image in
  $`\mathbb{C}` is $`\exp(2\pi i E(b, a))`.
* {forward}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.forall_comp_eq_smul_comp_iff`: in that
  situation, for $`c : k`, $`\Phi(\Psi(s(i))) = c \cdot \Psi(\Phi(s(i)))` for all $`i` if and only
  if the image of $`c` in $`\mathbb{C}` is $`\exp(2\pi i E(b, a))`.

## References

* D. Mumford, _Abelian Varieties_, §23, for the commutator pairing of the lifts of translations
  to the sections of a line bundle.
* Compare the source's lemma on the commutator of lifts and the Weil pairing (the file
  Lib/Shimura/ArcExtension, in the folder grh of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), cited for
  the commutator of two lifts of translations.
-/

public section

open CategoryTheory AlgebraicGeometry Real

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

variable {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {M : X.Modules} [SheafOfModules.isInvertible X M] {ι : Type*}
  {s : ι → Γ(M, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}
  {g g' : X ⟶ X} {Φ Ψ : Γ(M, ⊤) → Γ(M, ⊤)} {a b : V}

section Evaluation

variable {f : X ⟶ Spec (.of k)} {φ : V → Points (R := ℂ) f}

/-- *The commutator of two lifts of translations, on theta evaluations.* Let {lean}`L` be a full
lattice in a finite-dimensional space {lean}`V`, {lean}`φ` a family of complex points, analytic
everywhere and periodic under {lean}`L`, and {lean}`θ` theta coordinates of type {lean}`D` along
{lean}`φ`, without common zero, for sections of a line bundle {lean}`M`. Let {lean}`Φ` and {lean}`Ψ`
be lifts to the sections of {lean}`M` of endomorphisms that map the point $`\varphi z` to
$`\varphi (z + a)` and to $`\varphi (z + b)`. Then the theta evaluation of {lean}`Φ (Ψ t)` is
$`\exp(2\pi i E(b, a))` times the theta evaluation of {lean}`Ψ (Φ t)`, for the Riemann form $`E` of
{lean}`D` and every section {lean}`t`. -/
theorem thetaEval_comp_eq_smul_thetaEval_comp (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hΦ : g.IsSectionLift M M Φ) (hΨ : g'.IsSectionLift M M Ψ)
    (hg : ∀ z, (φ z).val ≫ g = (φ (z + a)).val) (hg' : ∀ z, (φ z).val ≫ g' = (φ (z + b)).val)
    (t : Γ(M, ⊤)) :
    h.thetaEval (Φ (Ψ t)) =
      (Circle.exp (2 * π * D.riemannForm b a) : ℂ) • h.thetaEval (Ψ (Φ t)) := by
  obtain ⟨-, c, -, hc⟩ := exists_thetaEval_eq_smul_twistedTranslate hφ hL h hθ hΦ hg
  obtain ⟨-, c', -, hc'⟩ := exists_thetaEval_eq_smul_twistedTranslate hφ hL h hθ hΨ hg'
  simp only [hc, hc', map_smul, D.twistedTranslate_twistedTranslate_eq_smul_swap a b, smul_smul]
  congr 1
  ring

/-- *The Weil pairing of two lifts of translations, on theta evaluations.* In the situation of
{name}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_comp_eq_smul_thetaEval_comp`, the
phase $`\exp(2\pi i E(b, a))` is the only complex number {lean}`c` such that the theta evaluations
of the sections $`\Phi(\Psi(s(i)))` are {lean}`c` times those of the sections $`\Psi(\Phi(s(i)))`.
-/
theorem forall_thetaEval_comp_eq_smul_iff (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hΦ : g.IsSectionLift M M Φ) (hΨ : g'.IsSectionLift M M Ψ)
    (hg : ∀ z, (φ z).val ≫ g = (φ (z + a)).val) (hg' : ∀ z, (φ z).val ≫ g' = (φ (z + b)).val)
    (c : ℂ) :
    (∀ i, h.thetaEval (Φ (Ψ (s i))) = c • h.thetaEval (Ψ (Φ (s i)))) ↔
      c = Circle.exp (2 * π * D.riemannForm b a) := by
  have key := thetaEval_comp_eq_smul_thetaEval_comp hφ hL h hθ hΦ hΨ hg hg'
  refine ⟨fun hc ↦ ?_, fun hc i ↦ hc ▸ key (s i)⟩
  -- the theta evaluation of `Ψ (Φ (s i))` at `0` is a nonzero multiple of `θ (0 + b + a) i`
  obtain ⟨u, hu0, hu⟩ := exists_thetaEval_apply_eq_mul hΦ h h (· + a) hg
  obtain ⟨v, hv0, hv⟩ := exists_thetaEval_apply_eq_mul hΨ h h (· + b) hg'
  obtain ⟨i, hi⟩ := hθ (0 + b + a)
  have hne : h.thetaEval (Ψ (Φ (s i))) 0 ≠ 0 := by
    rw [hv, hu, thetaEval_section]
    exact mul_ne_zero (hv0 0) (mul_ne_zero (hu0 _) hi)
  exact mul_right_cancel₀ hne (congrFun ((hc i).symm.trans (key (s i))) 0)

end Evaluation

section Sections

variable [X.Over (Spec (.of k))] {φ : V → Points (R := ℂ) (X ↘ Spec (.of k))} [IsReduced X]

/-- *The commutator of two lifts of translations.* Let {lean}`X` be a reduced scheme over a ring
{lean}`k` and {lean}`φ` a family of complex points of {lean}`X` over {lean}`k` with dense image,
analytic everywhere and periodic under a full lattice {lean}`L` in a finite-dimensional space, with
theta coordinates of type {lean}`D`, without common zero, for sections of a line bundle {lean}`M`.
Let {lean}`Φ` and {lean}`Ψ` be lifts to the sections of {lean}`M` of endomorphisms that map the
point $`\varphi z` to $`\varphi (z + a)` and to $`\varphi (z + b)`. If the image in $`\mathbb{C}` of
$`c : k` is the phase $`\exp(2\pi i E(b, a))`, for the Riemann form $`E` of {lean}`D`, then
{lean}`Φ (Ψ t) = c • Ψ (Φ t)` for every section {lean}`t`. -/
theorem comp_eq_smul_comp (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hΦ : g.IsSectionLift M M Φ) (hΨ : g'.IsSectionLift M M Ψ)
    (hg : ∀ z, (φ z).val ≫ g = (φ (z + a)).val) (hg' : ∀ z, (φ z).val ≫ g' = (φ (z + b)).val)
    {c : k} (hc : algebraMap k ℂ c = Circle.exp (2 * π * D.riemannForm b a)) (t : Γ(M, ⊤)) :
    Φ (Ψ t) = c • Ψ (Φ t) := by
  refine h.thetaEval_injective hd ?_
  rw [thetaEval_comp_eq_smul_thetaEval_comp hφ hL h hθ hΦ hΨ hg hg', ← hc]
  exact funext fun z ↦ (h.thetaEval_base_smul (φ z).property c _).symm

/-- *The Weil pairing of two lifts of translations.* In the situation of
{name}`TauCeti.AlgebraicGeometry.HasThetaCoordinates.comp_eq_smul_comp`, an element {lean}`c` of
{lean}`k` satisfies $`\Phi(\Psi(s(i))) = c \cdot \Psi(\Phi(s(i)))` on all coordinate sections
$`s(i)` if and only if its image in $`\mathbb{C}` is the phase $`\exp(2\pi i E(b, a))`, for the
Riemann form $`E` of {lean}`D`. -/
theorem forall_comp_eq_smul_comp_iff (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hΦ : g.IsSectionLift M M Φ) (hΨ : g'.IsSectionLift M M Ψ)
    (hg : ∀ z, (φ z).val ≫ g = (φ (z + a)).val) (hg' : ∀ z, (φ z).val ≫ g' = (φ (z + b)).val)
    (c : k) :
    (∀ i, Φ (Ψ (s i)) = c • Ψ (Φ (s i))) ↔
      algebraMap k ℂ c = Circle.exp (2 * π * D.riemannForm b a) := by
  refine ⟨fun hc ↦ ?_, fun hc i ↦ comp_eq_smul_comp hφ hL h hθ hd hΦ hΨ hg hg' hc (s i)⟩
  refine (forall_thetaEval_comp_eq_smul_iff hφ hL h hθ hΦ hΨ hg hg' _).1 fun i ↦ ?_
  rw [hc i]
  exact funext fun z ↦ h.thetaEval_base_smul (φ z).property c _

end Sections

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
