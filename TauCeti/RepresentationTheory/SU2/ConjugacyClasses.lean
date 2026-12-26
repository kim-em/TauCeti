/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.TorusConjugacy
import scripts.DocRoles

set_option doc.verso true

/-!
# The conjugacy classes of $`\operatorname{SU}(2)` are classified by the trace

Two elements of $`\operatorname{SU}(2)` are conjugate exactly when they have the same trace
({forward}`TauCeti.SU2.isConj_iff_trace_eq`), and the traces that occur are exactly the real numbers
of absolute value at most $`2`. So the conjugacy classes of $`\operatorname{SU}(2)` are parametrised
by an angle $`\theta \in [0, \pi]`, through
$`\theta \mapsto \operatorname{diag}(e^{i\theta}, e^{-i\theta})`, whose trace is $`2 \cos \theta`.

This assembles two halves that are already available. Every element of $`\operatorname{SU}(2)` is
conjugate into the maximal torus $`T` ({name}`TauCeti.SU2.exists_conj_mem_torus`), and each
conjugacy class meets $`T` in exactly one Weyl orbit $`\{z, z^{-1}\}`
({name}`TauCeti.SU2.isConj_torusHom_iff` of
{module}`TauCeti.RepresentationTheory.SU2.TorusConjugacy`); here
$`z + z^{-1} = tr(\operatorname{diag}(z, z^{-1}))` is the invariant that separates those orbits.
Cutting each orbit down to a single representative makes $`[0, \pi]` a set of representatives for
the conjugacy classes: every element of $`\operatorname{SU}(2)` is conjugate to
$`\operatorname{diag}(e^{i\theta}, e^{-i\theta})` for exactly one $`\theta` in it
({forward}`TauCeti.SU2.exists_isConj_torusExp_mem_Icc` and
{forward}`TauCeti.SU2.eq_of_mem_Icc_of_isConj_torusExp`). Note that the angle has to be read modulo
$`2\pi` for this to be the Weyl action alone: $`\theta \mapsto -\theta` by itself does not move
$`\theta = 5` into $`[0, \pi]`. This is the Weyl chamber that the Weyl integration formula for
$`\operatorname{SU}(2)` integrates over.

The immediate use is for class functions. A conjugation-invariant function on
$`\operatorname{SU}(2)` factors through the trace
({forward}`TauCeti.SU2.eq_of_conjInvariant_of_trace_eq`), and two of them that agree on the chamber
$`[0, \pi]` are equal ({forward}`TauCeti.SU2.eq_of_conjInvariant_of_eqOn_torusExp_Icc`). The latter
sharpens {name}`TauCeti.SU2.eq_of_conjInvariant_of_eqOn_torus`, which reduces a class function to
the whole torus but does not say how much of the torus is needed. The consequence for characters is
drawn in {module -checked}`TauCeti.RepresentationTheory.SU2.Character`.

## Main results

* {forward}`TauCeti.SU2.isConj_iff_trace_eq`: two elements of $`\operatorname{SU}(2)` are conjugate
  if and only if they have the same trace.
* {forward}`TauCeti.SU2.isConj_torusExp_iff_cos_eq`: on the maximal torus that criterion reads as
  the equality of the cosines of the angles, the cosine being the invariant of the Weyl action on
  angles read modulo $`2\pi`.
* {forward}`TauCeti.SU2.norm_trace_le_two` and
  {forward}`TauCeti.SU2.exists_trace_torusExp_eq_ofReal`: together with
  {name}`TauCeti.SU2.isSelfAdjoint_trace`, the traces of elements of $`\operatorname{SU}(2)` are
  exactly the real numbers of absolute value at most $`2`.
* {forward}`TauCeti.SU2.exists_isConj_torusExp_mem_Icc` and
  {forward}`TauCeti.SU2.eq_of_mem_Icc_of_isConj_torusExp`: every element of $`\operatorname{SU}(2)`
  is conjugate to $`\operatorname{diag}(e^{i\theta}, e^{-i\theta})` for exactly one
  $`\theta \in [0, \pi]`, so the Weyl chamber $`[0, \pi]` is a set of representatives for the
  conjugacy classes.
* {forward}`TauCeti.SU2.conjugacyAngle` gives the angle of the representative in the Weyl chamber,
  and {forward}`TauCeti.SU2.conjugacyAngle_eq_iff_isConj` classifies conjugacy by equality of these
  angles.
* {forward}`TauCeti.SU2.eq_of_conjInvariant_of_trace_eq`,
  {forward}`TauCeti.SU2.exists_mem_Icc_eq_torusExp_of_conjInvariant` and
  {forward}`TauCeti.SU2.eq_of_conjInvariant_of_eqOn_torusExp_Icc`: a class function on
  $`\operatorname{SU}(2)` is a function of the trace, is computed at every element by its value at
  an angle of the Weyl chamber, and is determined by its values there.

## References

* D. Bump, _Lie Groups_, 2nd ed., Springer GTM 225 (2013), Chapter 18.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter I.
-/

public section

namespace TauCeti

namespace SU2

/-! ### The traces that occur -/

/-- *The trace of an element of $`\operatorname{SU}(2)` has absolute value at most $`2`*: it is
$`2 \cos \theta` for the angle of any torus element it is conjugate to. -/
theorem norm_trace_le_two (g : SU2) : ‖Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 := by
  obtain ⟨θ, hθ⟩ := exists_isConj_torusExp g
  rw [trace_eq_of_isConj hθ, trace_torusExp]
  simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  linarith [Real.abs_cos_le_one θ]

/-- *Every real number of absolute value at most $`2` is the trace of an element of
$`\operatorname{SU}(2)`*, realized on the maximal torus by the angle
$`\operatorname{arccos}(t / 2)`, which lies in the Weyl chamber $`[0, \pi]`. With
{forward}`TauCeti.SU2.isConj_iff_trace_eq` and {name}`TauCeti.SU2.isSelfAdjoint_trace` this
identifies the set of conjugacy classes of $`\operatorname{SU}(2)` with the interval $`[-2, 2]`, and
it inverts $`\theta \mapsto 2 \cos \theta` on the chamber. -/
theorem exists_trace_torusExp_eq_ofReal {t : ℝ} (ht : |t| ≤ 2) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Matrix.trace ((torusExp θ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (t : ℂ) := by
  obtain ⟨hlb, hub⟩ := abs_le.mp ht
  refine ⟨Real.arccos (t / 2), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  rw [trace_torusExp, Real.cos_arccos (by linarith) (by linarith)]
  push_cast
  ring

/-! ### The trace as a complete conjugacy invariant -/

/-- *The conjugacy classes of $`\operatorname{SU}(2)` are classified by the trace:* two elements of
$`\operatorname{SU}(2)` are conjugate if and only if they have the same trace. Conjugation always
preserves the trace ({name}`TauCeti.SU2.trace_eq_of_isConj`); the content is the converse, which
conjugates both elements into the maximal torus ({name}`TauCeti.SU2.exists_isConj_torusHom`) and
separates the Weyl orbits there by the invariant $`z + z^{-1} = tr(\operatorname{diag}(z, z^{-1}))`
({name}`TauCeti.SU2.eq_or_eq_inv_of_trace_torusMatrix_eq` and
{name}`TauCeti.SU2.isConj_torusHom_iff`). -/
theorem isConj_iff_trace_eq {g h : SU2} :
    IsConj g h ↔ Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨trace_eq_of_isConj, fun htr => ?_⟩
  obtain ⟨z, hz⟩ := exists_isConj_torusHom g
  obtain ⟨w, hw⟩ := exists_isConj_torusHom h
  have hg := trace_eq_of_isConj hz
  have hh := trace_eq_of_isConj hw
  rw [coe_torusHom] at hg hh
  refine hz.trans (IsConj.trans (isConj_torusHom_iff.mpr ?_) hw.symm)
  exact eq_or_eq_inv_of_trace_torusMatrix_eq (by rw [← hg, ← hh]; exact htr.symm)

/-! ### Conjugacy on the maximal torus -/

/-- Two torus elements are conjugate in $`\operatorname{SU}(2)` exactly when their angles have the
same cosine: the Weyl group acts on the angle by negation, and, on angles read modulo $`2\pi`, the
cosine is precisely the invariant of that action — equal cosines say exactly that
$`\varphi \equiv \pm\theta \pmod{2\pi}`, which negation alone on $`\mathbb{R}` does not. This is
{name}`TauCeti.SU2.isConj_iff_trace_eq` in the angle parametrisation of the maximal torus, with the
trace evaluated by {name}`TauCeti.SU2.trace_torusExp`. -/
theorem isConj_torusExp_iff_cos_eq {θ φ : ℝ} :
    IsConj (torusExp θ) (torusExp φ) ↔ Real.cos φ = Real.cos θ := by
  rw [isConj_iff_trace_eq, trace_torusExp, trace_torusExp]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact_mod_cast (mul_left_cancel₀ (a := (2 : ℂ)) (by norm_num) h).symm

/-! ### The Weyl chamber $`[0, \pi]` as a set of representatives -/

/-- Every element of $`\operatorname{SU}(2)` is conjugate to
$`\operatorname{diag}(e^{i\theta}, e^{-i\theta})` for some angle $`\theta` in the Weyl chamber
$`[0, \pi]`: the angle produced by torus conjugacy is folded into the chamber by
$`\arccos \circ \cos`, which changes it only by the Weyl reflection $`\theta \mapsto -\theta` and a
whole number of full turns. -/
theorem exists_isConj_torusExp_mem_Icc (g : SU2) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, IsConj g (torusExp θ) := by
  obtain ⟨φ, hφ⟩ := exists_isConj_torusExp g
  refine ⟨Real.arccos (Real.cos φ), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  exact hφ.trans (isConj_torusExp_iff_cos_eq.mpr
    (Real.cos_arccos (Real.neg_one_le_cos φ) (Real.cos_le_one φ)))

/-- The Weyl chamber $`[0, \pi]` contains *at most* one angle from each conjugacy class: distinct
angles there give non-conjugate torus elements, because the cosine is injective on $`[0, \pi]`. With
{name}`TauCeti.SU2.exists_isConj_torusExp_mem_Icc` this says that each conjugacy class of
$`\operatorname{SU}(2)` contains $`\operatorname{diag}(e^{i\theta}, e^{-i\theta})` for exactly one
$`\theta \in [0, \pi]`; equivalently, $`[0, \pi]` is a strict fundamental domain for the Weyl
reflection $`\theta \mapsto -\theta` acting on the angles read modulo $`2\pi`. -/
theorem eq_of_mem_Icc_of_isConj_torusExp {θ φ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hφ : φ ∈ Set.Icc (0 : ℝ) Real.pi) (h : IsConj (torusExp θ) (torusExp φ)) : θ = φ :=
  Real.injOn_cos hθ hφ (isConj_torusExp_iff_cos_eq.mp h).symm

/-- The angle in $`[0, \pi]` of the conjugacy class of an element of $`\operatorname{SU}(2)`. -/
noncomputable def conjugacyAngle (g : SU2) : ℝ :=
  Real.arccos ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2)

/-- The angle is the inverse cosine of half the trace. -/
theorem conjugacyAngle_def (g : SU2) :
    conjugacyAngle g = Real.arccos ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) :=
  (rfl)

/-- The conjugacy angle belongs to the closed Weyl chamber. -/
theorem conjugacyAngle_mem_Icc (g : SU2) : conjugacyAngle g ∈ Set.Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- The angle is continuous as a function of the group element. -/
@[fun_prop]
theorem continuous_conjugacyAngle : Continuous conjugacyAngle := by
  have ht : Continuous fun g : SU2 ↦ Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    Continuous.matrix_trace continuous_subtypeVal
  exact Real.continuous_arccos.comp ((Complex.continuous_re.comp ht).div_const 2)

/-- Conjugate elements have the same angle. -/
theorem conjugacyAngle_eq_of_isConj {g h : SU2} (hgh : IsConj g h) :
    conjugacyAngle g = conjugacyAngle h := by
  simp only [conjugacyAngle_def, trace_eq_of_isConj hgh]

/-- In the Weyl chamber, the angle of the diagonal representative is its parameter. -/
@[simp]
theorem conjugacyAngle_torusExp {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    conjugacyAngle (torusExp θ) = θ := by
  rw [conjugacyAngle_def, trace_torusExp]
  simpa [Complex.mul_re, Complex.cos_ofReal_re] using Real.arccos_cos hθ.1 hθ.2

/-- A group element is conjugate to the diagonal representative at its angle. -/
theorem isConj_torusExp_conjugacyAngle (g : SU2) : IsConj g (torusExp (conjugacyAngle g)) := by
  obtain ⟨θ, hθ, hg⟩ := exists_isConj_torusExp_mem_Icc g
  rwa [conjugacyAngle_eq_of_isConj hg, conjugacyAngle_torusExp hθ]

/-- The angle is a complete conjugacy invariant. -/
theorem conjugacyAngle_eq_iff_isConj {g h : SU2} :
    conjugacyAngle g = conjugacyAngle h ↔ IsConj g h := by
  refine ⟨fun he ↦ (isConj_torusExp_conjugacyAngle g).trans ?_, conjugacyAngle_eq_of_isConj⟩
  rw [he]
  exact (isConj_torusExp_conjugacyAngle h).symm

/-! ### Class functions are functions of the trace -/

/-- *A class function on $`\operatorname{SU}(2)` factors through the trace:* a conjugation-invariant
function takes the same value at any two elements of the same trace. -/
theorem eq_of_conjInvariant_of_trace_eq {α : Type*} {f : SU2 → α}
    (hf : ∀ u g : SU2, f (u * g * u⁻¹) = f g) {g h : SU2}
    (htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.trace (h : Matrix (Fin 2) (Fin 2) ℂ)) : f g = f h := by
  obtain ⟨u, hu⟩ := isConj_iff.mp (isConj_iff_trace_eq.mpr htr)
  rw [← hu, hf]

/-- *A class function on $`\operatorname{SU}(2)` is computed on the Weyl chamber:* a
conjugation-invariant function takes at any element the value it takes at
$`\operatorname{diag}(e^{i\theta}, e^{-i\theta})` for some angle $`\theta \in [0, \pi]`, that
element being conjugate to it ({name}`TauCeti.SU2.exists_isConj_torusExp_mem_Icc`). -/
theorem exists_mem_Icc_eq_torusExp_of_conjInvariant {α : Type*} {f : SU2 → α}
    (hf : ∀ u g : SU2, f (u * g * u⁻¹) = f g) (g : SU2) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, f g = f (torusExp θ) := by
  obtain ⟨θ, hθ, hconj⟩ := exists_isConj_torusExp_mem_Icc g
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  exact ⟨θ, hθ, by rw [← hu, hf]⟩

/-- *A class function on $`\operatorname{SU}(2)` is determined by its values on the Weyl chamber:*
two conjugation-invariant functions that agree at $`\operatorname{diag}(e^{i\theta}, e^{-i\theta})`
for every $`\theta \in [0, \pi]` are equal. This sharpens
{name}`TauCeti.SU2.eq_of_conjInvariant_of_eqOn_torus`, which asks for agreement on the whole maximal
torus, to the Weyl chamber, which by {name}`TauCeti.SU2.exists_isConj_torusExp_mem_Icc` already
meets every conjugacy class. -/
theorem eq_of_conjInvariant_of_eqOn_torusExp_Icc {α : Type*} {f₁ f₂ : SU2 → α}
    (h₁ : ∀ u g : SU2, f₁ (u * g * u⁻¹) = f₁ g) (h₂ : ∀ u g : SU2, f₂ (u * g * u⁻¹) = f₂ g)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, f₁ (torusExp θ) = f₂ (torusExp θ)) : f₁ = f₂ := by
  funext g
  obtain ⟨θ, hθ, hconj⟩ := exists_isConj_torusExp_mem_Icc g
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  rw [← h₁ u g, ← h₂ u g, hu, h θ hθ]

end SU2

end TauCeti
