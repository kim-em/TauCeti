/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.SignTwisted
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Algebra.Order.Ring.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted kernels of the normal operator of a torus on its double covers

Let $`C = \mathbb{C} / \Lambda` be an embedded pseudoholomorphic torus in a symplectic
four-manifold. In a $`\Lambda`-periodic unitary frame of its normal line, the normal Cauchy–Riemann
operator of $`C` reads $`D v = \bar{\partial} v + \nu v + \mu \operatorname{conj} v` with
$`\Lambda`-periodic coefficients $`\nu` and $`\mu`. Its real-differentiable solutions
$`v : \mathbb{C} \to \mathbb{C}` form the real subspace
{forward_lean}`TauCeti.cauchyRiemannKernel ν μ`. In Taubes's count of pseudoholomorphic curves, a
square-zero torus is labelled by its normal operator twisted by each of its four real flat sign
lines $`\chi : \Lambda \to \operatorname{ZMod} 2`: the operator $`D` acting on the maps twisted by
$`\chi` ({name}`TauCeti.signTwisted`), with $`v (z + \omega) = (-1)^{\chi} \omega v z`. Its double
covers carry the multiply covered tori.

Translations by $`\Lambda` preserve the solutions
({forward}`TauCeti.translate_mem_cauchyRiemannKernel`) and their $`C^1` elements
({forward}`TauCeti.contDiffCauchyRiemannKernel`,
{forward}`TauCeti.translate_mem_contDiffCauchyRiemannKernel`), so the splitting of twisted maps on
double covers of {module}`TauCeti.Algebra.Module.SignTwisted` applies to them. For a nonzero sign
character $`\iota`, defining the double cover $`\mathbb{C} / \ker \iota` of $`C`, and every sign
character $`\chi`:

* the solutions on the double cover twisted by the restriction of $`\chi` are the sums of solutions
  on $`C` twisted by $`\chi` and by $`\chi + \iota`
  ({forward}`TauCeti.signTwisted_domRestrict_ker_inf_cauchyRiemannKernel_eq_sup`); together with
  {name}`TauCeti.disjoint_signTwisted_add` this sum is direct, so the kernel of the twisted operator
  of the double cover is the direct sum of the kernels of two twisted operators of $`C`;
* hence the twisted operator of the double cover has no kernel exactly when the operators of $`C`
  twisted by $`\chi` and by $`\chi + \iota` have none
  ({forward}`TauCeti.signTwisted_domRestrict_ker_inf_cauchyRiemannKernel_eq_bot_iff`);
* the untwisted operator on the four-fold cover cut out by $`\iota` and a second sign character
  $`\kappa` not vanishing on $`\ker \iota`, which is $`\mathbb{C} / 2\Lambda` for a lattice, has no
  kernel exactly when none of the four twisted operators of $`C` has
  ({forward}`TauCeti.signTwisted_zero_domRestrict_ker_domRestrict_ker_inf_cauchyRiemannKernel_eq_bot_iff`).

So for the sign characters of a double cover of $`C` that are restrictions of sign characters of
$`C`, whether the twisted operators have kernels is decided by the twisted operators of $`C`. The
kernels here are those of $`D` on real-differentiable maps of the plane; the Fredholm realizations,
the determinant lines and their orientations, which give the labels themselves, are separate.

Every other sign character $`\varphi` of $`\ker \iota` has $`\varphi (\omega_0 + \omega_0) = 1` for
$`\iota \omega_0 = 1`
({name (scope := "TauCeti.GroupTheory.Index.DomRestrict")}`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`),
and the translation by $`\omega_0` squares to $`-1` on the solutions twisted by $`\varphi`
({name}`TauCeti.signTwistedTranslate_mul_self`). So these solutions carry a complex structure and
form a real space of even dimension
({forward}`TauCeti.even_finrank_signTwisted_domRestrict_ker_inf_cauchyRiemannKernel`; an
infinite-dimensional space has {name}`Module.finrank` zero). The Fredholm realizations of these
twists have kernels of even dimension on the double cover, and on every finite cover
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FiniteCover")}`TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map`).

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
-/

public section

open ComplexConjugate

namespace TauCeti

/-- The *solutions of the normal Cauchy–Riemann equation*
$`D v = \bar{\partial} v + \nu v + \mu \operatorname{conj} v = 0`: the real-differentiable maps
$`v : \mathbb{C} \to \mathbb{C}` on the plane with
$`\bar{\partial} v + \nu v + \mu \operatorname{conj} v = 0`, for arbitrary coefficients {lean}`ν`
and {lean}`μ`. It is a real subspace, since $`D` is real linear. For $`\Lambda`-periodic {lean}`ν`
and {lean}`μ`, its intersection with the real subspace {name}`TauCeti.signTwisted` of maps twisted
by $`\chi` along the inclusion of $`\Lambda` in $`\mathbb{C}` is the kernel of the normal
operator of the torus $`\mathbb{C} / \Lambda` twisted by $`\chi`. -/
def cauchyRiemannKernel (ν μ : ℂ → ℂ) : Submodule ℝ (ℂ → ℂ) where
  carrier := {v | Differentiable ℝ v ∧
    ∀ z, conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0}
  add_mem' {v w} hv hw := ⟨hv.1.add hw.1, fun z ↦ by
    rw [conjWirtingerDeriv_add (hv.1 z) (hw.1 z), add_apply, Pi.add_apply,
      map_add]
    linear_combination hv.2 z + hw.2 z⟩
  zero_mem' := ⟨differentiable_const 0, fun z ↦ by
    simp [Pi.zero_def]⟩
  smul_mem' c v hv := ⟨hv.1.const_smul c, fun z ↦ by
    have hcv : c • v = (c : ℂ) • v := funext fun _ ↦ (Complex.coe_smul _ _).symm
    rw [hcv, conjWirtingerDeriv_const_smul, smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    linear_combination (c : ℂ) * hv.2 z⟩

variable {ν μ : ℂ → ℂ} {v : ℂ → ℂ}

@[simp]
theorem mem_cauchyRiemannKernel : v ∈ cauchyRiemannKernel ν μ ↔ Differentiable ℝ v ∧
    ∀ z, conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0 :=
  Iff.rfl

/-- *Translation invariance.* If the coefficients {lean}`ν` and {lean}`μ` are invariant under the
translation by {lean}`ω`, then so is the kernel of $`D`. -/
theorem translate_mem_cauchyRiemannKernel {ω : ℂ} (hν : ∀ z, ν (z + ω) = ν z)
    (hμ : ∀ z, μ (z + ω) = μ z) (hv : v ∈ cauchyRiemannKernel ν μ) :
    (fun z ↦ v (z + ω)) ∈ cauchyRiemannKernel ν μ := by
  refine ⟨hv.1.comp (differentiable_id.add_const ω), fun z ↦ ?_⟩
  rw [conjWirtingerDeriv_comp_add_right, ← hν z, ← hμ z]
  exact hv.2 (z + ω)

/-- The *$`C^1` solutions of the normal Cauchy–Riemann equation*
$`\bar{\partial} v + \nu v + \mu \operatorname{conj} v = 0` on the plane: the continuously
differentiable elements of {lean}`TauCeti.cauchyRiemannKernel ν μ`. Lifts of sections of the trivial
line over a torus $`\mathbb{C} / \Lambda` in the kernel of a Fredholm realization of the operator
are exactly its $`\Lambda`-periodic elements
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator")}`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`).
-/
def contDiffCauchyRiemannKernel (ν μ : ℂ → ℂ) : Submodule ℝ (ℂ → ℂ) where
  carrier := {v | v ∈ cauchyRiemannKernel ν μ ∧ ContDiff ℝ 1 v}
  add_mem' hv hw := ⟨add_mem hv.1 hw.1, hv.2.add hw.2⟩
  zero_mem' := ⟨zero_mem _, contDiff_zero_fun⟩
  smul_mem' c _ hv := ⟨Submodule.smul_mem _ c hv.1, hv.2.const_smul c⟩

@[simp]
theorem mem_contDiffCauchyRiemannKernel :
    v ∈ contDiffCauchyRiemannKernel ν μ ↔ v ∈ cauchyRiemannKernel ν μ ∧ ContDiff ℝ 1 v :=
  Iff.rfl

/-- *Translation invariance.* If the coefficients {lean}`ν` and {lean}`μ` are invariant under the
translation by {lean}`a`, then so are the $`C^1` solutions of $`D`. -/
theorem translate_mem_contDiffCauchyRiemannKernel {a : ℂ} (hν : ∀ z, ν (z + a) = ν z)
    (hμ : ∀ z, μ (z + a) = μ z) (hv : v ∈ contDiffCauchyRiemannKernel ν μ) :
    (fun z ↦ v (z + a)) ∈ contDiffCauchyRiemannKernel ν μ :=
  ⟨translate_mem_cauchyRiemannKernel hν hμ hv.1, hv.2.comp (contDiff_id.add contDiff_const)⟩

/-- The $`C^1` solutions of an operator whose coefficients are lifted from $`\mathbb{C} / \Lambda`
are invariant under the translations by {lean}`Λ`. -/
theorem translate_mem_contDiffCauchyRiemannKernel_quotientMk {Λ : AddSubgroup ℂ}
    (ν μ : ℂ ⧸ Λ → ℂ) (g : Λ) {v : ℂ → ℂ}
    (hv : v ∈ contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) :
    (fun z ↦ v (z + Λ.subtype g)) ∈
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) :=
  translate_mem_contDiffCauchyRiemannKernel
    (fun z ↦ by rw [AddSubgroup.coe_subtype, QuotientAddGroup.mk_add_of_mem z g.property])
    (fun z ↦ by rw [AddSubgroup.coe_subtype, QuotientAddGroup.mk_add_of_mem z g.property]) hv

variable {Λ : AddSubgroup ℂ} {ι χ κ : Λ →+ ZMod 2}

/-- *Twisted solutions on a double cover.* For {lean}`Λ`-periodic coefficients and a sign character
{lean}`ι`, the solutions of $`D v = 0` twisted along $`\ker \iota` by the restriction of {lean}`χ`
are the sums of solutions twisted by {lean}`χ` and by $`\chi + \iota` along {lean}`Λ`. -/
theorem signTwisted_domRestrict_ker_inf_cauchyRiemannKernel_eq_sup
    (hν : ∀ ω ∈ Λ, ∀ z, ν (z + ω) = ν z) (hμ : ∀ ω ∈ Λ, ∀ z, μ (z + ω) = μ z) :
    signTwisted ℝ (Λ.subtype.domRestrict ι.ker) (χ.domRestrict ι.ker) ⊓ cauchyRiemannKernel ν μ =
      signTwisted ℝ Λ.subtype χ ⊓ cauchyRiemannKernel ν μ ⊔
        signTwisted ℝ Λ.subtype (χ + ι) ⊓ cauchyRiemannKernel ν μ :=
  signTwisted_domRestrict_ker_inf_eq_sup fun ω _ ↦
    translate_mem_cauchyRiemannKernel (hν ω ω.property) (hμ ω ω.property)

/-- *Nondegeneracy on a double cover.* For {lean}`Λ`-periodic coefficients and a sign character
{lean}`ι`, the operator $`D` twisted along $`\ker \iota` by the restriction of {lean}`χ` has no
nonzero solution exactly when $`D` twisted by {lean}`χ` and $`D` twisted by $`\chi + \iota` have
none. -/
theorem signTwisted_domRestrict_ker_inf_cauchyRiemannKernel_eq_bot_iff
    (hν : ∀ ω ∈ Λ, ∀ z, ν (z + ω) = ν z) (hμ : ∀ ω ∈ Λ, ∀ z, μ (z + ω) = μ z) :
    signTwisted ℝ (Λ.subtype.domRestrict ι.ker) (χ.domRestrict ι.ker) ⊓
        cauchyRiemannKernel ν μ = ⊥ ↔
      signTwisted ℝ Λ.subtype χ ⊓ cauchyRiemannKernel ν μ = ⊥ ∧
        signTwisted ℝ Λ.subtype (χ + ι) ⊓ cauchyRiemannKernel ν μ = ⊥ :=
  signTwisted_domRestrict_ker_inf_eq_bot_iff fun ω _ ↦
    translate_mem_cauchyRiemannKernel (hν ω ω.property) (hμ ω ω.property)

/-- *Nondegeneracy on the four-fold cover.* For {lean}`Λ`-periodic coefficients and sign characters
{lean}`ι` and {lean}`κ`, the operator $`D` on the cover cut out by the kernel of the restriction of
{lean}`κ` to $`\ker \iota` has no nonzero periodic solution exactly when none of the four operators
of the torus twisted by $`0`, {lean}`ι`, {lean}`κ` and $`\kappa + \iota` has a nonzero solution.
When $`\iota \ne 0` and {lean}`κ` does not vanish on $`\ker \iota`, for a lattice {lean}`Λ` of rank
two, these are its four sign characters and the cover is $`\mathbb{C} / 2\Lambda`. -/
theorem signTwisted_zero_domRestrict_ker_domRestrict_ker_inf_cauchyRiemannKernel_eq_bot_iff
    (hν : ∀ ω ∈ Λ, ∀ z, ν (z + ω) = ν z) (hμ : ∀ ω ∈ Λ, ∀ z, μ (z + ω) = μ z) :
    signTwisted ℝ ((Λ.subtype.domRestrict ι.ker).domRestrict (κ.domRestrict ι.ker).ker) 0 ⊓
        cauchyRiemannKernel ν μ = ⊥ ↔
      signTwisted ℝ Λ.subtype 0 ⊓ cauchyRiemannKernel ν μ = ⊥ ∧
        signTwisted ℝ Λ.subtype ι ⊓ cauchyRiemannKernel ν μ = ⊥ ∧
          signTwisted ℝ Λ.subtype κ ⊓ cauchyRiemannKernel ν μ = ⊥ ∧
            signTwisted ℝ Λ.subtype (κ + ι) ⊓ cauchyRiemannKernel ν μ = ⊥ :=
  signTwisted_zero_domRestrict_ker_domRestrict_ker_inf_eq_bot_iff fun ω _ ↦
    translate_mem_cauchyRiemannKernel (hν ω ω.property) (hμ ω ω.property)

/-- *Even dimension for sign characters of a double cover not pulled back from the torus.* For
{lean}`Λ`-periodic coefficients, a sign character {lean}`ι` of {lean}`Λ` and a sign character
{lean}`φ` of $`\ker \iota` that is not the restriction of a sign character of {lean}`Λ`, the
solutions of $`D v = 0` twisted along $`\ker \iota` by {lean}`φ` form a real space of even
dimension: the translation by any $`\omega_0 \in \Lambda` with $`\iota \omega_0 = 1` is a complex
structure on it ({name}`TauCeti.signTwistedTranslate_mul_self`). (An infinite-dimensional space has
{name}`Module.finrank` zero.) -/
theorem even_finrank_signTwisted_domRestrict_ker_inf_cauchyRiemannKernel {φ : ι.ker →+ ZMod 2}
    (hν : ∀ ω ∈ Λ, ∀ z, ν (z + ω) = ν z) (hμ : ∀ ω ∈ Λ, ∀ z, μ (z + ω) = μ z)
    (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict ι.ker ≠ φ) :
    Even (Module.finrank ℝ
      ↥(signTwisted ℝ (Λ.subtype.domRestrict ι.ker) φ ⊓ cauchyRiemannKernel ν μ)) :=
  even_finrank_signTwisted_domRestrict_ker_inf not_isSquare_neg_one
    (fun ω _ ↦ translate_mem_cauchyRiemannKernel (hν ω ω.property) (hμ ω ω.property)) hφ

end TauCeti
