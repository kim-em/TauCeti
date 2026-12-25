/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Conjugate
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.Fricke.CharacterSpace
public import TauCeti.NumberTheory.ModularForms.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight-zero automorphy with nebentypus

A Maass form of level $`N` and nebentypus $`\chi` is, before any analytic condition, a function
$`f : \mathbb{H} \to \mathbb{C}` with

  $`f(\gamma \cdot z) = \chi(d_{\gamma}) \cdot f(z)` for every $`\gamma \in \Gamma_0(N)`,

where $`d_{\gamma}` is the lower-right entry of $`\gamma`, read modulo $`N`, and $`\chi` is a
Dirichlet character modulo $`N` (zero on non-units, so $`\chi (p) = 0` for $`p \mid N` wherever a
formula needs it). This is the weight-$`0` case of the nebentypus relation of holomorphic modular
forms: at weight $`0` the slash by an element of $`\operatorname{SL}(2, \mathbb{Z})` has no
automorphy factor, so the relation is plain composition. This file names the relation
{forward_lean (ns := TauCeti.MaassForms.IsAutomorphic)}`IsAutomorphic N χ`, as membership in Tau
Ceti's plain-function character space {forward_lean}`TauCeti.functionCharSpace 0 χ` at the unit
homomorphism {forward_lean}`MulChar.equivToUnitHom χ`, and proves its algebraic properties.
Nothing analytic is assumed: no smoothness, no growth, no integrability.

The properties are the stability of the relation under the symmetries that later act on Maass
forms, together with the parity constraint:

* *The parity lemma.* $`-I \in \Gamma_0(N)` acts trivially on $`\mathbb{H}` but has lower-right
  entry $`-1`, so an automorphic $`f` satisfies $`f = \chi(-1) f`. A nonzero automorphic function
  therefore forces $`\chi` to be even, and for odd $`\chi` the only automorphic function is $`0`.
  This is the weight-$`0` case of {name}`TauCeti.char_neg_one_of_mem_functionCharSpace`.
* *The reflection* $`(\iota(f))(z) = f(-\operatorname{conj}(z))`, through {name}`UpperHalfPlane.J`.
  Conjugation by $`J = \operatorname{diag}(-1, 1)` preserves $`\Gamma_0(N)` and the lower-right
  entry, so $`\iota` preserves the relation with the same $`\chi`. (Mathlib's slash by $`J` also
  conjugates the values, $`f \mid_{k} J = \operatorname{conj} \circ \iota(f)`, which is why $`\iota`
  is composition with $`J` here and not the slash.)
* *The Fricke involution* $`z \mapsto -1 / (N z)`, through {name}`TauCeti.frickeGL`. It normalizes
  $`\Gamma_0(N)` and inverts the diamond label, so composition with it carries $`\chi` to
  $`\chi^{-1}`, the complex conjugate character ({name}`MulChar.star_apply'`).
* *Dilation* $`z \mapsto d z`, through {name}`TauCeti.scaleGL`. For $`d \cdot M \mid N` it carries
  an automorphic function of level $`M` and nebentypus $`\chi'` to one of level $`N` and nebentypus
  $`\operatorname{changeLevel}(\chi')`.

The last two are composition, not the weight-$`0` slash: Mathlib's slash by a matrix of determinant
$`D > 0` carries the factor $`D^{-1}` at weight $`0`, which plays no role for a relation that is
linear in $`f`. The general-weight transports on
{forward_lean (ns := TauCeti.MaassForms.IsAutomorphic)}`functionCharSpace` are
{name}`TauCeti.slash_frickeGL_mem_functionCharSpace` and
{name}`TauCeti.slash_scaleGL_mem_functionCharSpace_of_dvd`.

## Main definitions

* {forward_lean}`TauCeti.MaassForms.IsAutomorphic N χ f`: weight-$`0` automorphy for $`\Gamma_0(N)`
  with nebentypus $`\chi`.
* {forward_lean}`TauCeti.MaassForms.reflection f`: the reflected function
  $`z \mapsto f(-\operatorname{conj}(z))`.

## Main results

* {forward}`TauCeti.MaassForms.isAutomorphic_iff`: the relation entrywise,
  $`f(\gamma \cdot z) = \chi(\gamma(1, 1)) \cdot f(z)` for $`\gamma \in \Gamma_0(N)`.
* {forward}`TauCeti.MaassForms.IsAutomorphic.apply_smul_smul_of_mul_eq`: transport of the relation
  through a conjugation $`g \gamma = \gamma' g` in $`\operatorname{GL}(2, \mathbb{R})` with
  $`\gamma' \in \Gamma_0(N)`.
* {forward}`TauCeti.MaassForms.isAutomorphic_one_iff`,
  {forward}`TauCeti.MaassForms.isAutomorphic_const`: at trivial character the relation is
  $`\Gamma_0(N)`-invariance, and constants are automorphic.
* {forward}`TauCeti.MaassForms.isAutomorphic_const_iff`: a nonzero constant is automorphic exactly
  for the trivial character.
* {forward}`TauCeti.MaassForms.IsAutomorphic.apply_intCast_vadd`: automorphic functions have period
  $`1`.
* {forward}`TauCeti.MaassForms.IsAutomorphic.apply_smul_of_mem_Gamma1`: automorphic functions are
  invariant under $`\Gamma_1(N)`.
* {forward}`TauCeti.MaassForms.IsAutomorphic.even`,
  {forward}`TauCeti.MaassForms.IsAutomorphic.eq_zero_of_odd`: the parity lemma.
* {forward}`TauCeti.MaassForms.isAutomorphic_reflection_iff`: $`\iota` preserves the relation.
* {forward}`TauCeti.MaassForms.IsAutomorphic.comp_frickeGL_smul`,
  {forward}`TauCeti.MaassForms.isAutomorphic_comp_frickeGL_smul_iff`: the Fricke involution
  exchanges $`\chi` and $`\chi^{-1}`.
* {forward}`TauCeti.MaassForms.IsAutomorphic.comp_scaleGL_smul`: dilation raises the level, and its
  case $`d = 1`, {forward}`TauCeti.MaassForms.IsAutomorphic.changeLevel`.

## References

* H. Iwaniec, _Topics in Classical Automorphic Forms_, Graduate Studies in Mathematics *17*,
  AMS, 1997, Chapter 2 (automorphic functions with a multiplier system on $`\Gamma_0(N)`).
* A. R. Booker, M. Lee and A. Strömbergsson, *Twist-minimal trace formulas and the Selberg
  eigenvalue conjecture*, J. London Math. Soc. *102* (2020), arXiv:1803.06016, §1.1 (Maass
  forms of level $`N` with character, the reflection and the dilation $`f(d \cdot)`).
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ModularGroup

open scoped MatrixGroups ModularForm

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f g : ℍ → ℂ}

/-! ### The automorphy relation -/

/-- *Weight-zero automorphy with nebentypus.* {lean}`IsAutomorphic N χ f` says that
$`f(\gamma \cdot z) = \chi(d_{\gamma}) \cdot f(z)` for every $`\gamma \in \Gamma_0(N)`, where
$`d_{\gamma}` is the lower-right entry of $`\gamma` modulo {lean}`N` ({forward}`isAutomorphic_iff`).
It is membership in the plain-function character space {lean}`functionCharSpace 0` at the unit
homomorphism of {lean}`χ`, so no analytic condition is imposed. -/
def IsAutomorphic (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop :=
  f ∈ functionCharSpace 0 (MulChar.equivToUnitHom χ)

/-- {name}`IsAutomorphic` is membership in the weight-$`0` character space, by definition. -/
theorem isAutomorphic_iff_mem_functionCharSpace :
    IsAutomorphic N χ f ↔ f ∈ functionCharSpace 0 (MulChar.equivToUnitHom χ) :=
  Iff.rfl

/-- *The automorphy relation, entrywise*: {lean}`f` is automorphic for $`\Gamma_0(N)` with
nebentypus {lean}`χ` exactly when $`f(\gamma \cdot z) = \chi(\gamma(1, 1)) \cdot f(z)` for every
$`\gamma \in \Gamma_0(N)` and every $`z \in \mathbb{H}`. -/
theorem isAutomorphic_iff :
    IsAutomorphic N χ f ↔
      ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z := by
  -- at weight `0` the slash by `γ ∈ SL(2, ℤ)` is composition with `γ`, with no automorphy factor
  have hslash (γ : SL(2, ℤ)) (z : ℍ) : (f ∣[(0 : ℤ)] mapGL ℝ γ) z = f (γ • z) := by
    have h := ModularForm.SL_slash_apply (f := f) (k := 0) γ z
    rwa [neg_zero, zpow_zero, mul_one] at h
  -- the unit homomorphism of `χ` at the diamond label of `γ` is `χ` at its lower-right entry
  have hχ (γ : ↥(Gamma0 N)) : ((MulChar.equivToUnitHom χ ((Gamma0Map N).toHomUnits γ) : ℂˣ) : ℂ) =
      χ ((γ : SL(2, ℤ)) 1 1) := by
    simp [Gamma0Map_apply]
  refine (mem_functionCharSpace_iff _ _ _).trans ⟨fun h γ hγ z ↦ ?_, fun h γ ↦ funext fun z ↦ ?_⟩
  · have := congr_fun (h ⟨γ, hγ⟩) z
    rwa [hslash, Pi.smul_apply, smul_eq_mul, hχ] at this
  · rw [hslash, Pi.smul_apply, smul_eq_mul, hχ]
    exact h γ γ.property z

/-- *The automorphy relation at one matrix*: for $`\gamma \in \Gamma_0(N)`,
{lean}`f (γ • z) = χ (γ 1 1) * f z`. -/
theorem IsAutomorphic.apply_smul (hf : IsAutomorphic N χ f) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (z : ℍ) : f (γ • z) = χ (γ 1 1) * f z :=
  isAutomorphic_iff.mp hf γ hγ z

/-- *Transport of the automorphy relation through a conjugation*: if $`g \gamma = \gamma' g` in
$`\operatorname{GL}(2, \mathbb{R})` with $`\gamma' \in \Gamma_0(N)`, then
{lean}`f (g • γ • z) = χ (γ' 1 1) * f (g • z)`. -/
theorem IsAutomorphic.apply_smul_smul_of_mul_eq (hf : IsAutomorphic N χ f)
    {g : GL (Fin 2) ℝ} {γ γ' : SL(2, ℤ)} (hg : g * mapGL ℝ γ = mapGL ℝ γ' * g)
    (hγ' : γ' ∈ Gamma0 N) (z : ℍ) :
    f (g • γ • z) = χ (γ' 1 1) * f (g • z) := by
  rw [← mapGL_smul (R := ℤ) γ, ← mul_smul, hg, mul_smul, mapGL_smul, hf.apply_smul hγ']

/-- The zero function is automorphic for every level and nebentypus. -/
theorem isAutomorphic_zero : IsAutomorphic N χ 0 :=
  Submodule.zero_mem _

/-- Automorphic functions with the same level and nebentypus are closed under addition. -/
theorem IsAutomorphic.add (hf : IsAutomorphic N χ f) (hg : IsAutomorphic N χ g) :
    IsAutomorphic N χ (f + g) :=
  Submodule.add_mem _ hf hg

/-- Automorphic functions are closed under complex scalars. -/
theorem IsAutomorphic.const_smul (hf : IsAutomorphic N χ f) (c : ℂ) :
    IsAutomorphic N χ (c • f) :=
  Submodule.smul_mem _ c hf

/-- Automorphic functions have period $`1`: the translation $`T^n` lies in $`\Gamma_0(N)` with
lower-right entry $`1`. -/
theorem IsAutomorphic.apply_intCast_vadd (hf : IsAutomorphic N χ f) (n : ℤ) (z : ℍ) :
    f ((n : ℝ) +ᵥ z) = f z := by
  rw [← modular_T_zpow_smul, hf.apply_smul (Gamma1_le_Gamma0 N (T_zpow_mem_Gamma1 N n)),
    coe_T_zpow]
  simp

/-- *Automorphic functions are $`\Gamma_1(N)`-invariant*: the lower-right entry of an element of
$`\Gamma_1(N)` is $`1` modulo {lean}`N`, where every Dirichlet character takes the value $`1`. -/
theorem IsAutomorphic.apply_smul_of_mem_Gamma1 (hf : IsAutomorphic N χ f) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) (z : ℍ) : f (γ • z) = f z := by
  rw [hf.apply_smul (Gamma1_le_Gamma0 N hγ), ((Gamma1_mem N γ).mp hγ).2.1, map_one, one_mul]

/-! ### Trivial character -/

/-- *Trivial character.* With trivial nebentypus, automorphy is invariance under $`\Gamma_0(N)`. -/
theorem isAutomorphic_one_iff :
    IsAutomorphic N 1 f ↔ ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ z : ℍ, f (γ • z) = f z := by
  refine isAutomorphic_iff.trans (forall₂_congr fun γ hγ ↦ forall_congr' fun z ↦ ?_)
  rw [MulChar.one_apply (isUnit_intCast_apply_one_one_of_mem_Gamma0 hγ), one_mul]

/-- Constants are automorphic with trivial nebentypus. -/
theorem isAutomorphic_const (c : ℂ) : IsAutomorphic N 1 (fun _ ↦ c) :=
  isAutomorphic_one_iff.mpr fun _ _ _ ↦ rfl

/-- *Automorphic constants.* A constant function is automorphic for $`\Gamma_0(N)` with nebentypus
{lean}`χ` exactly when it is zero or {lean}`χ` is trivial: every unit modulo {lean}`N` is the
lower-right entry of a matrix in $`\Gamma_0(N)`, so a nonzero constant forces {lean}`χ` to be $`1`
on every unit. -/
theorem isAutomorphic_const_iff (c : ℂ) :
    IsAutomorphic N χ (fun _ ↦ c) ↔ c = 0 ∨ χ = 1 := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hc ↦ MulChar.ext fun u ↦ ?_, ?_⟩
  · obtain ⟨γ, rfl⟩ := Gamma0Map_toHomUnits_surjective u
    have hγ := h.apply_smul γ.property UpperHalfPlane.I
    rw [MulChar.one_apply_coe, MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    exact (mul_eq_right₀ hc).mp hγ.symm
  · rintro (rfl | rfl)
    · exact isAutomorphic_iff.mpr fun _ _ _ ↦ (mul_zero _).symm
    · exact isAutomorphic_const c

/-! ### The parity lemma -/

/-- On an automorphic function, {lean}`χ (-1)` acts trivially: $`-I \in \Gamma_0(N)` fixes every
point of $`\mathbb{H}` and has lower-right entry $`-1`. -/
theorem IsAutomorphic.char_neg_one_smul (hf : IsAutomorphic N χ f) : χ (-1) • f = f := by
  simpa using char_neg_one_smul_of_mem_functionCharSpace hf

/-- *The parity lemma.* A nonzero automorphic function forces the nebentypus to be even. -/
theorem IsAutomorphic.even (hf : IsAutomorphic N χ f) (hf0 : f ≠ 0) : χ.Even := by
  simpa [DirichletCharacter.Even] using char_neg_one_of_mem_functionCharSpace hf hf0

/-- *The parity lemma.* For an odd nebentypus the only automorphic function is $`0`. -/
theorem IsAutomorphic.eq_zero_of_odd (hf : IsAutomorphic N χ f) (hχ : χ.Odd) : f = 0 :=
  not_not.mp fun hf0 ↦ DirichletCharacter.Even.not_odd χ (hf.even hf0) hχ

/-! ### The reflection $`z \mapsto -\operatorname{conj}(z)` -/

/-- *The reflection* $`(\iota(f))(z) = f(-\operatorname{conj}(z))`, composition with the
orientation-reversing involution {name}`UpperHalfPlane.J`. It is plain composition, without the
complex conjugation of values that Mathlib's slash by {name}`J` carries. -/
noncomputable def reflection {α : Type*} (f : ℍ → α) : ℍ → α :=
  fun z ↦ f (J • z)

@[simp]
theorem reflection_apply {α : Type*} (f : ℍ → α) (z : ℍ) : reflection f z = f (J • z) :=
  (rfl)

/-- The reflection is an involution. -/
@[simp]
theorem reflection_reflection {α : Type*} (f : ℍ → α) : reflection (reflection f) = f := by
  funext z
  rw [reflection_apply, reflection_apply, J_smul_J_smul]

/-- The reflection is an involution, in the form {name}`Function.Involutive` consumes. -/
theorem reflection_involutive {α : Type*} : Function.Involutive (reflection (α := α)) :=
  reflection_reflection

/-- *The reflection preserves automorphy*, with the same nebentypus: conjugation by
$`J = \operatorname{diag}(-1, 1)` preserves $`\Gamma_0(N)` and the lower-right entry
({name}`conjJ`). -/
theorem IsAutomorphic.reflection (hf : IsAutomorphic N χ f) :
    IsAutomorphic N χ (reflection f) := by
  refine isAutomorphic_iff.mpr fun γ hγ z ↦ ?_
  rw [reflection_apply, reflection_apply,
    hf.apply_smul_smul_of_mul_eq (J_mul_mapGL γ) (conjJ_mem_Gamma0 hγ)]
  simp

/-- A function is automorphic exactly when its reflection is. -/
@[simp]
theorem isAutomorphic_reflection_iff : IsAutomorphic N χ (reflection f) ↔ IsAutomorphic N χ f :=
  ⟨fun h ↦ reflection_reflection f ▸ h.reflection, IsAutomorphic.reflection⟩

/-! ### The Fricke involution -/

/-- *The Fricke involution conjugates the nebentypus*: if {lean}`f` is automorphic for
$`\Gamma_0(N)` with nebentypus {lean}`χ`, then $`z \mapsto f (-1 / (N z))` is automorphic with
nebentypus $`\chi^{-1}`, the complex conjugate character. -/
theorem IsAutomorphic.comp_frickeGL_smul [NeZero N] (hf : IsAutomorphic N χ f) :
    IsAutomorphic N χ⁻¹ (fun z ↦ f (frickeGL ℝ N • z)) := by
  have hχ : MulChar.equivToUnitHom χ⁻¹ = (MulChar.equivToUnitHom χ)⁻¹ := by
    simpa using map_inv MulChar.mulEquivToUnitHom χ
  -- at weight `0` the slash by `W` is composition with `W` divided by `det W = N`
  have hW : (fun z ↦ f (frickeGL ℝ N • z)) = (N : ℂ) • (f ∣[(0 : ℤ)] frickeGL ℝ N) := by
    funext z
    rw [Pi.smul_apply, ModularForm.slash_apply_of_det_pos 0 val_det_frickeGL_pos,
      val_det_frickeGL, smul_eq_mul]
    simp [mul_left_comm (N : ℂ), NeZero.ne N]
  rw [isAutomorphic_iff_mem_functionCharSpace, hχ, hW]
  exact Submodule.smul_mem _ _ (slash_frickeGL_mem_functionCharSpace hf)

/-- *The Fricke involution exchanges {lean}`χ` and $`\chi^{-1}`*: $`z \mapsto f (-1 / (N z))` is
automorphic with nebentypus $`\chi^{-1}` exactly when {lean}`f` is automorphic with nebentypus
{lean}`χ`. -/
theorem isAutomorphic_comp_frickeGL_smul_iff [NeZero N] :
    IsAutomorphic N χ⁻¹ (fun z ↦ f (frickeGL ℝ N • z)) ↔ IsAutomorphic N χ f := by
  refine ⟨fun h ↦ ?_, IsAutomorphic.comp_frickeGL_smul⟩
  simpa only [inv_inv, frickeGL_smul_frickeGL_smul] using h.comp_frickeGL_smul

/-! ### Dilation -/

/-- *Dilation raises the level.* If {lean}`f` is automorphic for $`\Gamma_0(M)` with nebentypus
{lean}`χ`, and $`d \cdot M \mid N`, then $`z \mapsto f(d z)` is automorphic for $`\Gamma_0(N)` with
nebentypus {lean}`χ` changed to level {lean}`N`. -/
theorem IsAutomorphic.comp_scaleGL_smul {M d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ M}
    (hdvd : d * M ∣ N) (hf : IsAutomorphic M χ f) :
    IsAutomorphic N (DirichletCharacter.changeLevel ((Dvd.intro_left d rfl).trans hdvd) χ)
      (fun z ↦ f (scaleGL d • z)) := by
  rw [isAutomorphic_iff_mem_functionCharSpace, ← smul_slash_scaleGL_eq,
    ← MulChar.toUnitHom_eq, DirichletCharacter.changeLevel_toUnitHom, MulChar.toUnitHom_eq]
  exact Submodule.smul_mem _ _ (slash_scaleGL_mem_functionCharSpace_of_dvd hdvd hf)

/-- *Level raising*: an automorphic function for $`\Gamma_0(M)` with nebentypus {lean}`χ` is
automorphic for $`\Gamma_0(N)` with nebentypus {lean}`χ` changed to level {lean}`N`, for every
multiple {lean}`N` of {lean}`M`. -/
theorem IsAutomorphic.changeLevel {M : ℕ} {χ : DirichletCharacter ℂ M}
    (hf : IsAutomorphic M χ f) (h : M ∣ N) :
    IsAutomorphic N (DirichletCharacter.changeLevel h χ) f := by
  simpa only [scaleGL_one, one_smul] using
    IsAutomorphic.comp_scaleGL_smul (d := 1) (by simpa using h) hf

end TauCeti.MaassForms
