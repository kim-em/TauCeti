/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Domain monotonicity of the Dirichlet eigenvalues on intervals, and the empty domain

Shrinking a domain raises its Dirichlet eigenvalues: for open $`U \subseteq \Omega` with $`U`
nonempty, $`\lambda_k(\Omega) \le \lambda_k(U)`
({name}`TauCeti.PDE.dirichletEigenvalue_laplacian_le_of_domain_le`), and the first Dirichlet
eigenvalue of $`\Omega` is at most that of $`U`
({name (scope := "TauCeti.Analysis.PDE.Spectrum.DomainMonotonicity")}`TauCeti.PDE.firstDirichletEigenvalue_le_of_domain_le`).
This file checks the statement on the intervals $`(0, \pi / 2) \subseteq (0, \pi)`, where both sides
are explicit, and shows, for the first eigenvalue, that the nonemptiness of $`U` cannot be dropped,
because of the empty domain.

* *Two intervals.* By the min–max eigenvalues of an interval
  ({name}`TauCeti.PDE.dirichletEigenvalue_laplacian_intervalDomain`), the $`k`-th Dirichlet
  eigenvalue of $`-\Delta` is $`(k + 1)^2` on $`(0, \pi)` and $`4 (k + 1)^2` on $`(0, \pi / 2)`.
  Halving the interval multiplies every eigenvalue by $`4`, and in particular the first eigenvalues
  are $`1 \le 4`.
* *The empty domain.* On $`\Omega = \emptyset` the space $`L^2(\emptyset)` is zero: there is no
  Dirichlet eigenvalue, every orthonormal basis of $`L^2(\emptyset)` is the empty family, the
  solution operator is $`0` ({name}`TauCeti.PDE.dirichletSolutionOperator_eq_zero_of_eq_empty`), and
  its reciprocal norm, the first Dirichlet eigenvalue, takes the value $`0`
  ({name}`TauCeti.PDE.firstDirichletEigenvalue_eq_zero_of_eq_empty`). So a statement asserting a
  positive first Dirichlet eigenvalue on every bounded open set is false, and so is domain
  monotonicity of the first eigenvalue
  ({name (scope := "TauCeti.Analysis.PDE.Spectrum.DomainMonotonicity")}`TauCeti.PDE.firstDirichletEigenvalue_le_of_domain_le`)
  for $`U = \emptyset \subseteq (0, \pi)`: the first Dirichlet eigenvalue of $`(0, \pi)` is
  $`1 > 0`.

## Main declarations

* {forward}`TauCeti.Examples.DirichletDomainMonotonicity.dirichletEigenvalue_intervalDomain_zero_pi`
  and
  {forward}`TauCeti.Examples.DirichletDomainMonotonicity.dirichletEigenvalue_intervalDomain_zero_pi_div_two`:
  the eigenvalues $`(k + 1)^2` and $`4 (k + 1)^2`.
* {forward}`TauCeti.Examples.DirichletDomainMonotonicity.firstDirichletEigenvalue_intervalDomain_zero_pi_le`:
  the first eigenvalues $`1 \le 4`.
* {forward}`TauCeti.Examples.DirichletDomainMonotonicity.not_isDirichletEigenvalue_bot`,
  {forward}`TauCeti.Examples.DirichletDomainMonotonicity.isEmpty_of_hilbertBasis_bot` and
  {forward}`TauCeti.Examples.DirichletDomainMonotonicity.not_forall_pos_firstDirichletEigenvalue`:
  the empty domain has no Dirichlet eigenvalue and an empty eigenbasis, and its first Dirichlet
  eigenvalue is not positive.
* {forward}`TauCeti.Examples.DirichletDomainMonotonicity.firstDirichletEigenvalue_bot_lt`: domain
  monotonicity of the first eigenvalue fails for $`\emptyset \subseteq (0, \pi)`.

## References

* L. C. Evans, _Partial Differential Equations_, Section 6.5.1.
* R. Courant and D. Hilbert, _Methods of Mathematical Physics_, Vol. I, Chapter VI, §2.
-/

public section

namespace TauCeti.Examples.DirichletDomainMonotonicity

open Bornology MeasureTheory PDE Real TopologicalSpace

/-! ### The intervals $`(0, \pi / 2) \subseteq (0, \pi)` -/

/-- The {lean}`k`-th Dirichlet eigenvalue of $`-\Delta` on $`(0, \pi)`, counted from $`k = 0`, is
$`(k + 1)^2`. -/
theorem dirichletEigenvalue_intervalDomain_zero_pi (k : ℕ) :
    dirichletEigenvalue volume (intervalDomain 0 π) (fun _ ↦ 1) 0 0 k = ((k : ℝ) + 1) ^ 2 := by
  rw [dirichletEigenvalue_laplacian_intervalDomain pi_pos.le, sub_zero,
    mul_div_cancel_right₀ _ pi_ne_zero]

/-- The {lean}`k`-th Dirichlet eigenvalue of $`-\Delta` on $`(0, \pi / 2)`, counted from $`k = 0`,
is $`4 (k + 1)^2`: halving $`(0, \pi)` multiplies every Dirichlet eigenvalue by $`4`. -/
theorem dirichletEigenvalue_intervalDomain_zero_pi_div_two (k : ℕ) :
    dirichletEigenvalue volume (intervalDomain 0 (π / 2)) (fun _ ↦ 1) 0 0 k =
      4 * ((k : ℝ) + 1) ^ 2 := by
  rw [dirichletEigenvalue_laplacian_intervalDomain (by positivity), sub_zero]
  field_simp
  ring

/-- *Domain monotonicity on $`(0, \pi / 2) \subseteq (0, \pi)`.* The first Dirichlet eigenvalues of
$`-\Delta` are $`1` on $`(0, \pi)` and $`4` on $`(0, \pi / 2)`, so the smaller interval has the
larger one, as
{name (scope := "TauCeti.Analysis.PDE.Spectrum.DomainMonotonicity")}`TauCeti.PDE.firstDirichletEigenvalue_le_of_domain_le`
requires. -/
theorem firstDirichletEigenvalue_intervalDomain_zero_pi_le
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
        (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hcoeff' : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
        (volume.restrict (intervalDomain 0 (π / 2) : Set (EuclideanSpace ℝ (Fin 1)))))
    (hcoercive' : IsCoercive (energyFormH1L0 hcoeff')) :
    firstDirichletEigenvalue hcoeff hcoercive = 1 ∧
      firstDirichletEigenvalue hcoeff' hcoercive' = 4 ∧
      firstDirichletEigenvalue hcoeff hcoercive ≤ firstDirichletEigenvalue hcoeff' hcoercive' := by
  have h₁ : firstDirichletEigenvalue hcoeff hcoercive = 1 := by
    rw [firstDirichletEigenvalue_laplacian_intervalDomain pi_pos, sub_zero, div_self pi_ne_zero,
      one_pow]
  have h₂ : firstDirichletEigenvalue hcoeff' hcoercive' = 4 := by
    rw [firstDirichletEigenvalue_laplacian_intervalDomain (by positivity), sub_zero]
    field_simp
    norm_num
  exact ⟨h₁, h₂, by rw [h₁, h₂]; norm_num⟩

/-! ### The empty domain -/

section Empty

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- The empty domain has no Dirichlet eigenvalue: the only element of $`H^1_0(\emptyset)` is $`0`.
-/
theorem not_isDirichletEigenvalue_bot (kappa : ℝ) :
    ¬ IsDirichletEigenvalue mu ⊥ a b c kappa := fun h ↦ by
  simpa using nonempty_of_isDirichletEigenvalue h

omit [Fintype ι] [mu.IsAddHaarMeasure] in
/-- On the empty domain every orthonormal basis of $`L^2(\emptyset)` is the empty family, since
$`L^2(\emptyset)` is the zero space. In particular the Dirichlet eigenbasis of
{name}`TauCeti.PDE.exists_hilbertBasis_forall_isDirichletEigenvalue` is empty there. -/
theorem isEmpty_of_hilbertBasis_bot {κ : Type*}
    (B : HilbertBasis κ ℝ
      (Lp ℝ 2 (mu.restrict ((⊥ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))))) :
    IsEmpty κ :=
  B.subsingleton_iff_isEmpty.1 (subsingleton_Lp_restrict_of_measure_eq_zero (by simp))

end Empty

/-- *Not every bounded open set has a positive first Dirichlet eigenvalue.* The empty subset of the
line is bounded and $`-\Delta` is coercive on it, but its first Dirichlet eigenvalue is $`0`. So the
nonemptiness hypothesis of {name}`TauCeti.PDE.firstDirichletEigenvalue_pos` is needed. -/
theorem not_forall_pos_firstDirichletEigenvalue :
    ¬ ∀ (Omega : Opens (EuclideanSpace ℝ (Fin 1))),
      IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))) →
      ∀ (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
          ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 1)))))
        (hcoercive : IsCoercive (energyFormH1L0 hcoeff)),
        0 < firstDirichletEigenvalue hcoeff hcoercive := by
  intro h
  have hbot :
      IsBounded ((⊥ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))) := by
    simp
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded (n := 0) hbot
  have hpos := h ⊥ hbot hcoeff hcoercive
  rw [firstDirichletEigenvalue_eq_zero_of_eq_empty hcoeff hcoercive Opens.coe_bot] at hpos
  exact hpos.false

/-- *Domain monotonicity needs a nonempty subdomain.* For $`\emptyset \subseteq (0, \pi)` the first
Dirichlet eigenvalue of $`-\Delta` on the smaller domain is $`0`, below the eigenvalue $`1` of
$`(0, \pi)`. So the hypothesis that $`U` is nonempty in
{name (scope := "TauCeti.Analysis.PDE.Spectrum.DomainMonotonicity")}`TauCeti.PDE.firstDirichletEigenvalue_le_of_domain_le`
cannot be dropped. -/
theorem firstDirichletEigenvalue_bot_lt
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
        (volume.restrict
          ((⊥ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hcoeff' : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
        (volume.restrict (intervalDomain 0 π : Set (EuclideanSpace ℝ (Fin 1)))))
    (hcoercive' : IsCoercive (energyFormH1L0 hcoeff')) :
    firstDirichletEigenvalue hcoeff hcoercive < firstDirichletEigenvalue hcoeff' hcoercive' := by
  rw [firstDirichletEigenvalue_eq_zero_of_eq_empty hcoeff hcoercive Opens.coe_bot,
    firstDirichletEigenvalue_laplacian_intervalDomain pi_pos, sub_zero, div_self pi_ne_zero]
  norm_num

end TauCeti.Examples.DirichletDomainMonotonicity
