/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.NumberTheory.MaassForms.Laplacian
public import TauCeti.NumberTheory.MaassForms.Petersson
import scripts.DocRoles

set_option doc.verso true

/-!
# Maass forms and Maass cusp forms of level $`N` with nebentypus

A *Maass form* of weight $`0`, level $`N`, nebentypus $`\chi` and Laplace eigenvalue $`\lambda` is a
function $`f : \mathbb{H} \to \mathbb{C}` that is

* smooth on $`\mathbb{H}` ({name}`TauCeti.UpperHalfPlane.IsSmoothOnUpperHalfPlane`),
* automorphic: $`f(\gamma z) = \chi(d_\gamma) f(z)` for every $`\gamma \in \Gamma_0(N)`
  ({name}`TauCeti.MaassForms.IsAutomorphic`),
* an eigenfunction of the nonnegative hyperbolic Laplacian
  $`\Delta = -y^2 (\partial_x^2 + \partial_y^2)`, $`\Delta f = \lambda f`
  ({name}`TauCeti.UpperHalfPlane.hyperbolicLaplacian`), and
* square-integrable on $`\Gamma_0(N) \backslash \mathbb{H}`
  ({name}`TauCeti.MaassForms.IsSquareIntegrable`).

It is a *Maass cusp form* if moreover every cusp integral $`\int_0^N f(\sigma(x + iy))\, dx`
vanishes ({name}`TauCeti.MaassForms.IsCuspidal`), which for an automorphic function is the vanishing
of the constant term at every regular cusp. These are the objects whose spectral parameters, Hecke
eigenvalues and $`L`-functions the theory of Maass forms studies; this file defines the two
predicates, the complex vector spaces $`M(N, \chi, \lambda)` and $`S(N, \chi, \lambda)` they cut
out, and their first structural properties.

* *Linear structure.* Both predicates are closed under addition and complex scalars, so they define
  submodules of $`\mathbb{H} \to \mathbb{C}`. Smoothness supplies the continuity under which cusp
  integrals and square-integrability are additive, and the $`C^2` regularity under which $`\Delta`
  is linear.
* *The parity lemma.* $`-I \in \Gamma_0(N)` acts trivially on $`\mathbb{H}`, so for odd $`\chi`
  every automorphic function is $`0`: $`M(N, \chi, \lambda) = 0` unless $`\chi (-1) = 1`.
* *Raising the level.* For $`M \mid N` with $`N` positive, a Maass (cusp) form of level $`M` and
  nebentypus $`\chi` is one of level $`N` and nebentypus $`\chi` changed to level $`N`:
  $`S(M, \chi, \lambda) \le S(N, \chi, \lambda)` inside $`\mathbb{H} \to \mathbb{C}`. This is the
  inclusion through which oldforms arise.
* *Constants.* At trivial character a constant is a Maass form with eigenvalue $`0`, and a
  nonzero constant is not a cusp form; a nonzero Maass form has exactly one eigenvalue.

## Main definitions

* {forward}`TauCeti.MaassForms.IsMaassForm` N χ λ f: $`f` is a Maass form of level $`N`, nebentypus
  $`\chi` and eigenvalue $`\lambda`.
* {forward}`TauCeti.MaassForms.IsMaassCuspForm` N χ λ f: $`f` is moreover cuspidal.
* {forward}`TauCeti.MaassForms.maassFormSpace` N χ λ, {forward}`TauCeti.MaassForms.maassCuspSpace` N
  χ λ: the submodules $`M(N, \chi, \lambda)` and $`S(N, \chi, \lambda)` of
  $`\mathbb{H} \to \mathbb{C}`.

## Main results

* {forward}`TauCeti.MaassForms.IsMaassForm.add`,
  {forward}`TauCeti.MaassForms.IsMaassForm.const_smul` and their cuspidal counterparts: closure
  under the linear operations.
* {forward}`TauCeti.MaassForms.maassFormSpace_eq_bot_of_odd`,
  {forward}`TauCeti.MaassForms.maassCuspSpace_eq_bot_of_odd`: the parity lemma.
* {forward}`TauCeti.MaassForms.maassFormSpace_le_maassFormSpace_changeLevel`,
  {forward}`TauCeti.MaassForms.maassCuspSpace_le_maassCuspSpace_changeLevel`: raising the level.
* {forward}`TauCeti.MaassForms.isMaassForm_const`,
  {forward}`TauCeti.MaassForms.not_isMaassCuspForm_const`: a constant lies in $`M(N, 1, 0)`, and a
  nonzero one not in $`S(N, 1, 0)`.
* {forward}`TauCeti.MaassForms.IsMaassForm.eigenvalue_eq`: a nonzero Maass form determines its
  eigenvalue.

## References

* H. Iwaniec, _Spectral Methods of Automorphic Forms_, 2nd ed., Graduate Studies in Mathematics
  *53*, AMS, 2002, §§3.1–3.2 (automorphic forms as eigenfunctions of the Laplacian, cusp forms).
* A. R. Booker, M. Lee and A. Strömbergsson, *Twist-minimal trace formulas and the Selberg
  eigenvalue conjecture*, J. London Math. Soc. *102* (2020), arXiv:1803.06016, §1.1 (Maass
  forms of level $`N` with character).
-/

public section

open UpperHalfPlane CongruenceSubgroup
open TauCeti.UpperHalfPlane

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {lam μ : ℝ} {f g : ℍ → ℂ}

/-! ### Maass forms -/

/-- *A Maass form* of weight $`0` for $`\Gamma_0(N)` with nebentypus {lean}`χ` and Laplace
eigenvalue {lean}`lam`: a smooth function on $`\mathbb{H}`, automorphic for $`\Gamma_0(N)` with
nebentypus {lean}`χ`, satisfying $`\Delta(f) = \operatorname{lam}(f)` for the nonnegative hyperbolic
Laplacian $`\Delta = -y^2 (\partial_x^2 + \partial_y^2)`, and square-integrable on
$`\Gamma_0(N) \backslash \mathbb{H}`. -/
structure IsMaassForm (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℝ) (f : ℍ → ℂ) : Prop where
  /-- A Maass form is smooth on $`\mathbb{H}`. -/
  isSmooth : IsSmoothOnUpperHalfPlane f
  /-- A Maass form is automorphic for $`\Gamma_0(N)` with nebentypus {lean}`χ`. -/
  isAutomorphic : IsAutomorphic N χ f
  /-- A Maass form is an eigenfunction of the hyperbolic Laplacian with eigenvalue {lean}`lam`. -/
  hyperbolicLaplacian_eq : ∀ z, hyperbolicLaplacian f z = lam * f z
  /-- A Maass form is square-integrable on $`\Gamma_0(N) \backslash \mathbb{H}`. -/
  isSquareIntegrable : IsSquareIntegrable N f

theorem isMaassForm_iff :
    IsMaassForm N χ lam f ↔ IsSmoothOnUpperHalfPlane f ∧ IsAutomorphic N χ f ∧
      (∀ z, hyperbolicLaplacian f z = lam * f z) ∧ IsSquareIntegrable N f :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A Maass form is continuous. -/
theorem IsMaassForm.continuous (hf : IsMaassForm N χ lam f) : Continuous f :=
  hf.isSmooth.continuous

/-- The eigenvalue equation $`\Delta(f) = \operatorname{lam}(f)` of a Maass form, as an equation of
functions. -/
theorem IsMaassForm.hyperbolicLaplacian_eq_smul (hf : IsMaassForm N χ lam f) :
    hyperbolicLaplacian f = (lam : ℂ) • f :=
  funext hf.hyperbolicLaplacian_eq

/-- The zero function is a Maass form for every level, nebentypus and eigenvalue. -/
theorem isMaassForm_zero : IsMaassForm N χ lam 0 where
  isSmooth := Pi.zero_def (M := fun _ : ℍ ↦ ℂ) ▸ isSmoothOnUpperHalfPlane_const 0
  isAutomorphic := isAutomorphic_zero
  hyperbolicLaplacian_eq z := by
    rw [Pi.zero_def, hyperbolicLaplacian_const, Pi.zero_apply, mul_zero]
  isSquareIntegrable := isSquareIntegrable_zero

/-- Maass forms with the same level, nebentypus and eigenvalue are closed under addition. -/
theorem IsMaassForm.add (hf : IsMaassForm N χ lam f) (hg : IsMaassForm N χ lam g) :
    IsMaassForm N χ lam (f + g) where
  isSmooth := hf.isSmooth.add hg.isSmooth
  isAutomorphic := hf.isAutomorphic.add hg.isAutomorphic
  hyperbolicLaplacian_eq z := by
    rw [hyperbolicLaplacian_add (hf.isSmooth.contDiffAt 2 z) (hg.isSmooth.contDiffAt 2 z),
      hf.hyperbolicLaplacian_eq, hg.hyperbolicLaplacian_eq, Pi.add_apply, mul_add]
  isSquareIntegrable := hf.isSquareIntegrable.add hg.isSquareIntegrable hf.isAutomorphic
    hf.continuous.aestronglyMeasurable hg.continuous.aestronglyMeasurable

/-- Maass forms are closed under complex scalars. -/
theorem IsMaassForm.const_smul (hf : IsMaassForm N χ lam f) (c : ℂ) :
    IsMaassForm N χ lam (c • f) where
  isSmooth := hf.isSmooth.const_smul c
  isAutomorphic := hf.isAutomorphic.const_smul c
  hyperbolicLaplacian_eq z := by
    rw [hyperbolicLaplacian_const_smul c (hf.isSmooth.contDiffAt 2 z), hf.hyperbolicLaplacian_eq,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]
  isSquareIntegrable := hf.isSquareIntegrable.const_smul c

/-- *Constants are Maass forms* of eigenvalue $`0` with trivial nebentypus, at every positive
level. -/
theorem isMaassForm_const [NeZero N] (c : ℂ) : IsMaassForm N 1 0 (fun _ ↦ c) where
  isSmooth := isSmoothOnUpperHalfPlane_const c
  isAutomorphic := isAutomorphic_const c
  hyperbolicLaplacian_eq z := by
    rw [hyperbolicLaplacian_const, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
  isSquareIntegrable := isSquareIntegrable_const c

/-- *A nonzero Maass form has a unique eigenvalue*: if $`f \ne 0` is a Maass form with eigenvalues
{lean}`lam` and {lean}`μ`, possibly at different levels and nebentypen, then {lean}`lam = μ`, since
$`(\operatorname{lam} - \mu) f = \Delta f - \Delta f = 0`. -/
theorem IsMaassForm.eigenvalue_eq {N' : ℕ} {χ' : DirichletCharacter ℂ N'}
    (hf : IsMaassForm N χ lam f) (hf' : IsMaassForm N' χ' μ f) (hf0 : f ≠ 0) : lam = μ := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hf0
  have h := hf.hyperbolicLaplacian_eq z
  rw [hf'.hyperbolicLaplacian_eq z] at h
  exact_mod_cast (mul_right_cancel₀ hz h).symm

/-- *The parity lemma for Maass forms.* For an odd nebentypus the only Maass form is $`0`. -/
theorem IsMaassForm.eq_zero_of_odd (hf : IsMaassForm N χ lam f) (hχ : χ.Odd) : f = 0 :=
  hf.isAutomorphic.eq_zero_of_odd hχ

/-- *Raising the level of a Maass form*: a Maass form of level {lean}`M` and nebentypus {lean}`χ` is
a Maass form of level {lean}`N` and nebentypus {lean}`χ` changed to level {lean}`N`, for every
positive multiple {lean}`N` of {lean}`M`. -/
theorem IsMaassForm.changeLevel [NeZero N] {M : ℕ} {χ : DirichletCharacter ℂ M}
    (hf : IsMaassForm M χ lam f) (h : M ∣ N) :
    IsMaassForm N (DirichletCharacter.changeLevel h χ) lam f where
  isSmooth := hf.isSmooth
  isAutomorphic := hf.isAutomorphic.changeLevel h
  hyperbolicLaplacian_eq := hf.hyperbolicLaplacian_eq
  isSquareIntegrable := hf.isSquareIntegrable.of_dvd hf.isAutomorphic h

/-! ### Maass cusp forms -/

/-- *A Maass cusp form* of weight $`0` for $`\Gamma_0(N)` with nebentypus {lean}`χ` and Laplace
eigenvalue {lean}`lam`: a Maass form all of whose cusp integrals $`\int_0^N f(\sigma(x + iy))\, dx`
vanish, that is, whose constant term vanishes at every regular cusp
({name}`isCuspidal_iff_constantTerm_eq_zero`). -/
structure IsMaassCuspForm (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℝ) (f : ℍ → ℂ) : Prop
    extends IsMaassForm N χ lam f where
  /-- A Maass cusp form is cuspidal. -/
  isCuspidal : IsCuspidal N f

theorem isMaassCuspForm_iff :
    IsMaassCuspForm N χ lam f ↔ IsMaassForm N χ lam f ∧ IsCuspidal N f :=
  ⟨fun h ↦ ⟨h.toIsMaassForm, h.isCuspidal⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The zero function is a Maass cusp form for every level, nebentypus and eigenvalue. -/
theorem isMaassCuspForm_zero : IsMaassCuspForm N χ lam 0 :=
  ⟨isMaassForm_zero, isCuspidal_zero⟩

/-- Maass cusp forms with the same level, nebentypus and eigenvalue are closed under addition. -/
theorem IsMaassCuspForm.add (hf : IsMaassCuspForm N χ lam f) (hg : IsMaassCuspForm N χ lam g) :
    IsMaassCuspForm N χ lam (f + g) :=
  ⟨hf.toIsMaassForm.add hg.toIsMaassForm,
    hf.isCuspidal.add hg.isCuspidal hf.toIsMaassForm.continuous hg.toIsMaassForm.continuous⟩

/-- Maass cusp forms are closed under complex scalars. -/
theorem IsMaassCuspForm.const_smul (hf : IsMaassCuspForm N χ lam f) (c : ℂ) :
    IsMaassCuspForm N χ lam (c • f) :=
  ⟨hf.toIsMaassForm.const_smul c, hf.isCuspidal.const_smul c⟩

/-- *A nonzero constant is not a Maass cusp form* at positive level: its cusp integrals are
$`N c \ne 0`. -/
theorem not_isMaassCuspForm_const [NeZero N] {c : ℂ} (hc : c ≠ 0) :
    ¬IsMaassCuspForm N χ lam (fun _ ↦ c) :=
  fun h ↦ not_isCuspidal_const hc h.isCuspidal

/-- *Raising the level of a Maass cusp form*: a Maass cusp form of level {lean}`M` and nebentypus
{lean}`χ` is a Maass cusp form of level {lean}`N` and nebentypus {lean}`χ` changed to level
{lean}`N`, for every positive multiple {lean}`N` of {lean}`M`. -/
theorem IsMaassCuspForm.changeLevel [NeZero N] {M : ℕ} {χ : DirichletCharacter ℂ M}
    (hf : IsMaassCuspForm M χ lam f) (h : M ∣ N) :
    IsMaassCuspForm N (DirichletCharacter.changeLevel h χ) lam f :=
  ⟨hf.toIsMaassForm.changeLevel h, hf.isCuspidal.of_dvd hf.isAutomorphic h⟩

/-! ### The spaces $`M(N, \chi, \lambda)` and $`S(N, \chi, \lambda)` -/

variable (N χ lam) in
/-- *The space $`M(N, \chi, \lambda)` of Maass forms* of weight $`0` for $`\Gamma_0(N)` with
nebentypus {lean}`χ` and Laplace eigenvalue {lean}`lam`, as a complex subspace of the functions on
$`\mathbb{H}`. -/
def maassFormSpace : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsMaassForm N χ lam f}
  add_mem' := IsMaassForm.add
  zero_mem' := isMaassForm_zero
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_maassFormSpace : f ∈ maassFormSpace N χ lam ↔ IsMaassForm N χ lam f :=
  Iff.rfl

variable (N χ lam) in
/-- *The space $`S(N, \chi, \lambda)` of Maass cusp forms* of weight $`0` for $`\Gamma_0(N)` with
nebentypus {lean}`χ` and Laplace eigenvalue {lean}`lam`, as a complex subspace of the functions on
$`\mathbb{H}`. -/
def maassCuspSpace : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsMaassCuspForm N χ lam f}
  add_mem' := IsMaassCuspForm.add
  zero_mem' := isMaassCuspForm_zero
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_maassCuspSpace : f ∈ maassCuspSpace N χ lam ↔ IsMaassCuspForm N χ lam f :=
  Iff.rfl

variable (N χ lam) in
/-- Maass cusp forms are Maass forms: $`S(N, \chi, \lambda) \le M(N, \chi, \lambda)`. -/
theorem maassCuspSpace_le_maassFormSpace : maassCuspSpace N χ lam ≤ maassFormSpace N χ lam :=
  fun _ hf ↦ hf.toIsMaassForm

variable (lam) in
/-- *The parity lemma*: for an odd nebentypus, $`M(N, \chi, \lambda) = 0`. -/
theorem maassFormSpace_eq_bot_of_odd (hχ : χ.Odd) : maassFormSpace N χ lam = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hf ↦ hf.eq_zero_of_odd hχ

variable (lam) in
/-- *The parity lemma*: for an odd nebentypus, $`S(N, \chi, \lambda) = 0`. -/
theorem maassCuspSpace_eq_bot_of_odd (hχ : χ.Odd) : maassCuspSpace N χ lam = ⊥ :=
  le_bot_iff.mp <| (maassCuspSpace_le_maassFormSpace N χ lam).trans
    (maassFormSpace_eq_bot_of_odd lam hχ).le

variable (lam) in
/-- *Raising the level*: $`M(M, \chi, \lambda) \le M(N, \chi, \lambda)` inside
$`\mathbb{H} \to \mathbb{C}` for every positive multiple {lean}`N` of {lean}`M`, with {lean}`χ`
changed to level {lean}`N`. -/
theorem maassFormSpace_le_maassFormSpace_changeLevel [NeZero N] {M : ℕ}
    (χ : DirichletCharacter ℂ M) (h : M ∣ N) :
    maassFormSpace M χ lam ≤ maassFormSpace N (DirichletCharacter.changeLevel h χ) lam :=
  fun _ hf ↦ IsMaassForm.changeLevel hf h

variable (lam) in
/-- *Raising the level*: $`S(M, \chi, \lambda) \le S(N, \chi, \lambda)` inside
$`\mathbb{H} \to \mathbb{C}` for every positive multiple {lean}`N` of {lean}`M`, with {lean}`χ`
changed to level {lean}`N`. -/
theorem maassCuspSpace_le_maassCuspSpace_changeLevel [NeZero N] {M : ℕ}
    (χ : DirichletCharacter ℂ M) (h : M ∣ N) :
    maassCuspSpace M χ lam ≤ maassCuspSpace N (DirichletCharacter.changeLevel h χ) lam :=
  fun _ hf ↦ IsMaassCuspForm.changeLevel hf h

end TauCeti.MaassForms
