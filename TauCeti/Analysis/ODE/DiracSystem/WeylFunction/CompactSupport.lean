/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction
public import TauCeti.Analysis.ODE.DiracSystem.Scattering
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl function of a compactly supported potential

Let $`q` be locally integrable on $`[0, \infty)` and let $`E`, $`\tilde{E}` be the Hermite–Biehler
functions of the Dirac system ({name}`TauCeti.diracHermiteBiehler`,
{name}`TauCeti.diracHermiteBiehlerDirichlet`), with Weyl function $`m`
({name}`TauCeti.diracWeylFunction`).

In terms of the scattering functions $`a`, $`b` ({name}`TauCeti.diracScatteringA`,
{name}`TauCeti.diracScatteringB`), $`E(t, z) = e^{-itz} (a + b)` and
$`\tilde{E}(t, z) = -i e^{-itz} (a - b)`, so
$`-\tilde{E}(t, z) / E(t, z) = i (a(t, z) - b(t, z)) / (a(t, z) + b(t, z))`
({forward}`TauCeti.neg_div_diracHermiteBiehler_eq`). If $`q = 0` almost everywhere on $`(T, t]`, the
scattering matrix does not change between $`T` and $`t`
({name}`TauCeti.diracScatteringMatrix_eq_of_ae_eq_zero`), so neither does $`-\tilde{E}/E`
({forward}`TauCeti.neg_div_diracHermiteBiehler_eq_of_ae_eq_zero`). Since
$`-\tilde{E}(t, z) / E(t, z) \to m(z)` ({name}`TauCeti.tendsto_neg_div_diracWeylFunction`), a
potential vanishing almost everywhere on $`(T, \infty)`, $`T \ge 0`, has
$`m = -\tilde{E}(T, \cdot) / E(T, \cdot)` on the upper half-plane
({forward}`TauCeti.diracWeylFunction_eq_of_ae_eq_zero`).

## References

* R. Romanov, _Canonical systems and de Branges spaces_, arXiv:1408.6022, §8, Theorem 15.
-/

public section

open MeasureTheory Set Complex Filter Topology

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ} {z : ℂ}

/-- $`-\tilde{E}(t, z) / E(t, z) = i (a(t, z) - b(t, z)) / (a(t, z) + b(t, z))` in terms of the
scattering functions. -/
theorem neg_div_diracHermiteBiehler_eq (hq : IntegrableOn q (uIcc 0 t)) (z : ℂ) :
    -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z =
      I * (diracScatteringA q t z - diracScatteringB q t z) /
        (diracScatteringA q t z + diracScatteringB q t z) := by
  rw [diracHermiteBiehler_eq_exp_mul_diracScatteringA_add hq,
    diracHermiteBiehlerDirichlet_eq_neg_I_mul_exp_mul_diracScatteringA_sub hq,
    show -(-I * exp (-I * (t * z)) * (diracScatteringA q t z - diracScatteringB q t z)) =
      exp (-I * (t * z)) * (I * (diracScatteringA q t z - diracScatteringB q t z)) by ring,
    mul_div_mul_left _ _ (exp_ne_zero _)]

/-- *Locality after the support.* If {lean}`q` is integrable on $`[0, t]` and vanishes almost
everywhere on $`(T, t]` for some $`T \in [0, t]`, then
$`-\tilde{E}(t, z) / E(t, z) = -\tilde{E}(T, z) / E(T, z)`.
-/
theorem neg_div_diracHermiteBiehler_eq_of_ae_eq_zero (hq : IntegrableOn q (Icc 0 t)) {T : ℝ}
    (hT : T ∈ Icc 0 t) (h : ∀ᵐ u, u ∈ Ioc T t → q u = 0) (z : ℂ) :
    -diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z =
      -diracHermiteBiehlerDirichlet q T z / diracHermiteBiehler q T z := by
  have hqT : IntegrableOn q (uIcc 0 T) :=
    uIcc_of_le hT.1 ▸ hq.mono_set (Icc_subset_Icc_right hT.2)
  have hG := diracScatteringMatrix_eq_of_ae_eq_zero hq hT h z
  rw [neg_div_diracHermiteBiehler_eq (uIcc_of_le (hT.1.trans hT.2) ▸ hq),
    neg_div_diracHermiteBiehler_eq hqT, diracScatteringA_def, diracScatteringB_def,
    diracScatteringA_def, diracScatteringB_def, hG]

/-- *The Weyl function of a compactly supported potential.* If {lean}`q` is locally integrable on
$`[0, \infty)` and vanishes almost everywhere on $`(T, \infty)` for some $`T \ge 0`, then
$`m(z) = -\tilde{E}(T, z) / E(T, z)` on the upper half-plane. -/
theorem diracWeylFunction_eq_of_ae_eq_zero (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) (hz : 0 < z.im) :
    diracWeylFunction q z = -diracHermiteBiehlerDirichlet q T z / diracHermiteBiehler q T z := by
  refine tendsto_nhds_unique (tendsto_neg_div_diracWeylFunction hq hz)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop T] with t ht
  refine (neg_div_diracHermiteBiehler_eq_of_ae_eq_zero
    (hq.integrableOn_Icc_of_Ici t) ⟨hT, ht⟩ ?_ z).symm
  filter_upwards [h] with u hu hmem using hu hmem.1

end TauCeti
