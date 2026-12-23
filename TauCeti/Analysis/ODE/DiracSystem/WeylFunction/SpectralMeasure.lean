/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.Holomorphic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.SpectralMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral measures of a Dirac system

A family $`m(t)` of functions on the upper half-plane $`\mathbb{C}_+` has the *spectral measure*
$`\mu` ({name}`TauCeti.IsSpectralMeasureOf`) when $`\mu` is Poisson-finite and, for some $`\beta`,
$`\operatorname{Im}(m(t, z)) \to \beta \operatorname{Im} z + P[\mu](z)` as $`t \to \infty` at every
$`z \in \mathbb{C}_+`. It is unique ({name}`TauCeti.IsSpectralMeasureOf.unique`), and it exists when
$`m(t)` tends pointwise on $`\mathbb{C}_+` to a holomorphic $`F` with $`\operatorname{Im} F \ge 0`
({name}`TauCeti.exists_isSpectralMeasureOf_of_tendsto`).

For a potential $`q` locally integrable on $`[0, \infty)`, the Weyl approximants
$`-\tilde{E}(t, \cdot) / E(t, \cdot)` tend to the Weyl function $`m`
({name}`TauCeti.tendsto_neg_div_diracWeylFunction`) and $`E(t, \cdot) / \tilde{E}(t, \cdot)` to the
Dirichlet Weyl function $`-1 / m` ({name}`TauCeti.tendsto_div_neg_inv_diracWeylFunction`), both
holomorphic on $`\mathbb{C}_+` with positive imaginary part. Their spectral measures are the
*Neumann spectral measure* $`\mu_q` ({forward}`TauCeti.diracSpectralMeasure`) and the *Dirichlet
spectral measure* $`\tilde{\mu}_q` ({forward}`TauCeti.diracDirichletSpectralMeasure`), so that
$`\operatorname{Im} m = \beta \operatorname{Im} + P[\mu_q]` and
$`\operatorname{Im}(-1 / m) = \tilde{\beta} \operatorname{Im} + P[\tilde{\mu}_q]` on $`\mathbb{C}_+`
with $`\beta, \tilde{\beta} \ge 0` ({forward}`TauCeti.exists_im_diracWeylFunction_eq`,
{forward}`TauCeti.exists_im_neg_inv_diracWeylFunction_eq`).

Changing the sign of the potential exchanges the two: $`E_{-q} = i \tilde{E}_q` and
$`\tilde{E}_{-q} = -i E_q`, so the Weyl function of $`-q` is $`-1 / m_q`
({name}`TauCeti.diracWeylFunction_neg_potential`) and $`\mu_{-q} = \tilde{\mu}_q`,
$`\tilde{\mu}_{-q} = \mu_q` ({forward}`TauCeti.diracSpectralMeasure_neg_potential`,
{forward}`TauCeti.diracDirichletSpectralMeasure_neg_potential`). For the zero potential $`m = i`,
and both spectral measures are Lebesgue measure
({forward}`TauCeti.diracSpectralMeasure_zero_potential`,
{forward}`TauCeti.diracDirichletSpectralMeasure_zero_potential`).

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, _On pointwise convergence of the non-linear Fourier transform_, arXiv:2210.12286
  (2022).
* R. Romanov, _Canonical systems and de Branges spaces_, arXiv:1408.6022, §8.
-/

public section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-! ### The Neumann and Dirichlet spectral measures of a Dirac system -/

variable {q : ℝ → ℂ}

/-- The *Neumann spectral measure* $`\mu_q` of the Dirac system with potential {lean}`q`: the
spectral measure of the Weyl approximants $`-\tilde{E}(t, \cdot) / E(t, \cdot)`. It is well defined
for {lean}`q` locally integrable on $`[0, \infty)`
({forward}`TauCeti.isSpectralMeasureOf_diracSpectralMeasure`).
-/
noncomputable def diracSpectralMeasure (q : ℝ → ℂ) : Measure ℝ :=
  Classical.epsilon (IsSpectralMeasureOf
    fun t z ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)

/-- The *Dirichlet spectral measure* $`\tilde{\mu}_q` of the Dirac system with potential {lean}`q`:
the spectral measure of the approximants $`E(t, \cdot) / \tilde{E}(t, \cdot)` of the Dirichlet Weyl
function $`-1 / m`. It is well defined for {lean}`q` locally integrable on $`[0, \infty)`
({forward}`TauCeti.isSpectralMeasureOf_diracDirichletSpectralMeasure`). -/
noncomputable def diracDirichletSpectralMeasure (q : ℝ → ℂ) : Measure ℝ :=
  Classical.epsilon (IsSpectralMeasureOf
    fun t z ↦ diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z)

/-- *The Neumann spectral measure exists*: $`\mu_q` is the spectral measure of the Weyl
approximants $`-\tilde{E}(t, \cdot) / E(t, \cdot)`. -/
theorem isSpectralMeasureOf_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) :
    IsSpectralMeasureOf (fun t z ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)
      (diracSpectralMeasure q) :=
  Classical.epsilon_spec (exists_isSpectralMeasureOf_of_tendsto
    (differentiableOn_diracWeylFunction hq) (fun _ hz ↦ (im_diracWeylFunction_pos hq hz).le)
    fun _ hz ↦ tendsto_neg_div_diracWeylFunction hq hz)

/-- *The Dirichlet spectral measure exists*: $`\tilde{\mu}_q` is the spectral measure of the
approximants $`E(t, \cdot) / \tilde{E}(t, \cdot)`. -/
theorem isSpectralMeasureOf_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) :
    IsSpectralMeasureOf (fun t z ↦ diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z)
      (diracDirichletSpectralMeasure q) :=
  Classical.epsilon_spec (exists_isSpectralMeasureOf_of_tendsto
    (differentiableOn_neg_inv_diracWeylFunction hq)
    (fun _ hz ↦ (im_neg_inv_diracWeylFunction_pos hq hz).le)
    fun _ hz ↦ tendsto_div_neg_inv_diracWeylFunction hq hz)

/-- $`\mu_q` is the only spectral measure of the Weyl approximants
$`-\tilde{E}(t, \cdot) / E(t, \cdot)`. -/
theorem isSpectralMeasureOf_iff_eq_diracSpectralMeasure
    (hq : LocallyIntegrableOn q (Ici 0)) {μ : Measure ℝ} :
    IsSpectralMeasureOf (fun t z ↦ -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z)
      μ ↔ μ = diracSpectralMeasure q :=
  ⟨fun h ↦ h.unique (isSpectralMeasureOf_diracSpectralMeasure hq),
    fun h ↦ h ▸ isSpectralMeasureOf_diracSpectralMeasure hq⟩

/-- $`\tilde{\mu}_q` is the only spectral measure of the approximants
$`E(t, \cdot) / \tilde{E}(t, \cdot)`. -/
theorem isSpectralMeasureOf_iff_eq_diracDirichletSpectralMeasure
    (hq : LocallyIntegrableOn q (Ici 0)) {μ : Measure ℝ} :
    IsSpectralMeasureOf (fun t z ↦ diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z)
      μ ↔ μ = diracDirichletSpectralMeasure q :=
  ⟨fun h ↦ h.unique (isSpectralMeasureOf_diracDirichletSpectralMeasure hq),
    fun h ↦ h ▸ isSpectralMeasureOf_diracDirichletSpectralMeasure hq⟩

/-- The Neumann spectral measure is Poisson-finite. -/
theorem isPoissonFinite_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) :
    IsPoissonFinite (diracSpectralMeasure q) :=
  (isSpectralMeasureOf_diracSpectralMeasure hq).isPoissonFinite

/-- The Dirichlet spectral measure is Poisson-finite. -/
theorem isPoissonFinite_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) :
    IsPoissonFinite (diracDirichletSpectralMeasure q) :=
  (isSpectralMeasureOf_diracDirichletSpectralMeasure hq).isPoissonFinite

/-- *The Neumann spectral measure represents $`\operatorname{Im} m`.* On the upper half-plane,
$`\operatorname{Im} m(z) = \beta \operatorname{Im} z + P[\mu_q](z)` for some $`\beta \ge 0`. -/
theorem exists_im_diracWeylFunction_eq (hq : LocallyIntegrableOn q (Ici 0)) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ z ∈ upperHalfPlaneSet,
      (diracWeylFunction q z).im =
        β * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure q) z :=
  (isSpectralMeasureOf_diracSpectralMeasure hq).exists_im_eq
    (fun _ hz ↦ (im_diracWeylFunction_pos hq hz).le)
    fun _ hz ↦ tendsto_neg_div_diracWeylFunction hq hz

/-- *The Dirichlet spectral measure represents $`\operatorname{Im} (-1 / m)`.* On the upper
half-plane, $`\operatorname{Im}(-1 / m(z)) = \beta \operatorname{Im} z + P[\tilde{\mu}_q](z)` for
some $`\beta \ge 0`. -/
theorem exists_im_neg_inv_diracWeylFunction_eq (hq : LocallyIntegrableOn q (Ici 0)) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ z ∈ upperHalfPlaneSet,
      (-(diracWeylFunction q z)⁻¹).im =
        β * z.im + upperHalfPlanePoissonIntegral (diracDirichletSpectralMeasure q) z :=
  (isSpectralMeasureOf_diracDirichletSpectralMeasure hq).exists_im_eq
    (fun _ hz ↦ (im_neg_inv_diracWeylFunction_pos hq hz).le)
    fun _ hz ↦ tendsto_div_neg_inv_diracWeylFunction hq hz

/-- A Poisson-finite measure {lean}`μ` with
$`\operatorname{Im} m = \beta \operatorname{Im} + P[\mu]` on the upper half-plane is the Neumann
spectral measure. -/
theorem eq_diracSpectralMeasure_of_im_eq (hq : LocallyIntegrableOn q (Ici 0)) {μ : Measure ℝ}
    (hμ : IsPoissonFinite μ) {β : ℝ}
    (h : ∀ z ∈ upperHalfPlaneSet,
      (diracWeylFunction q z).im = β * z.im + upperHalfPlanePoissonIntegral μ z) :
    μ = diracSpectralMeasure q :=
  (isSpectralMeasureOf_iff_eq_diracSpectralMeasure hq).1 <|
    .of_tendsto_of_im_eq hμ (fun _ hz ↦ tendsto_neg_div_diracWeylFunction hq hz) h

/-- A Poisson-finite measure {lean}`μ` with
$`\operatorname{Im} (-1 / m) = \beta \operatorname{Im} + P[\mu]` on the upper half-plane is the
Dirichlet spectral measure. -/
theorem eq_diracDirichletSpectralMeasure_of_im_eq (hq : LocallyIntegrableOn q (Ici 0))
    {μ : Measure ℝ} (hμ : IsPoissonFinite μ) {β : ℝ}
    (h : ∀ z ∈ upperHalfPlaneSet,
      (-(diracWeylFunction q z)⁻¹).im = β * z.im + upperHalfPlanePoissonIntegral μ z) :
    μ = diracDirichletSpectralMeasure q :=
  (isSpectralMeasureOf_iff_eq_diracDirichletSpectralMeasure hq).1 <|
    .of_tendsto_of_im_eq hμ (fun _ hz ↦ tendsto_div_neg_inv_diracWeylFunction hq hz) h

/-! ### The sign of the potential -/

/-- *The sign of the potential exchanges the spectral measures*: $`\mu_{-q} = \tilde{\mu}_q`. -/
theorem diracSpectralMeasure_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) :
    diracSpectralMeasure (-q) = diracDirichletSpectralMeasure q := by
  obtain ⟨β, -, hβ⟩ := exists_im_neg_inv_diracWeylFunction_eq hq
  refine (eq_diracSpectralMeasure_of_im_eq hq.neg
    (isPoissonFinite_diracDirichletSpectralMeasure hq) (β := β) fun z hz ↦ ?_).symm
  rw [diracWeylFunction_neg_potential hq hz, hβ z hz]

/-- *The sign of the potential exchanges the spectral measures*: $`\tilde{\mu}_{-q} = \mu_q`. -/
theorem diracDirichletSpectralMeasure_neg_potential (hq : LocallyIntegrableOn q (Ici 0)) :
    diracDirichletSpectralMeasure (-q) = diracSpectralMeasure q := by
  have h := diracSpectralMeasure_neg_potential hq.neg
  rwa [neg_neg, eq_comm] at h

/-! ### The free case -/

/-- *The free case, Neumann.* For the zero potential, $`\mu_0` is Lebesgue measure. -/
@[simp]
theorem diracSpectralMeasure_zero_potential : diracSpectralMeasure 0 = volume := by
  refine (eq_diracSpectralMeasure_of_im_eq (q := 0) locallyIntegrableOn_zero
    isPoissonFinite_volume (β := 0) fun z hz ↦ ?_).symm
  rw [diracWeylFunction_zero_potential hz, upperHalfPlanePoissonIntegral_volume hz]
  simp

/-- *The free case, Dirichlet.* For the zero potential, $`\tilde{\mu}_0` is Lebesgue measure. -/
@[simp]
theorem diracDirichletSpectralMeasure_zero_potential :
    diracDirichletSpectralMeasure 0 = volume := by
  have h := diracSpectralMeasure_neg_potential (q := 0) locallyIntegrableOn_zero
  rwa [neg_zero, diracSpectralMeasure_zero_potential, eq_comm] at h

end TauCeti
