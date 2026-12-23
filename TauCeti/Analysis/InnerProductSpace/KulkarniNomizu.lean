/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu
import scripts.DocRoles

set_option doc.verso true

/-!
# Contracting a Kulkarni–Nomizu product with the inner product

On a finite-dimensional real inner product space $`W` of dimension $`n`, contracting the first and
fourth arguments of the Kulkarni–Nomizu product $`h \odot g` of a bilinear form $`h` with the inner
product $`g` gives

$`\sum_i (h \odot g)(e_i, y, z, e_i) = (n - 2)\, h(y, z) + (\operatorname{tr}_g h)\, g(y, z)`

for every orthonormal basis $`(e_i)`. This is the Ricci-type contraction of $`h \odot g`; it is the
identity that determines the Schouten tensor of a Riemannian metric as the unique bilinear form $`P`
with $`\operatorname{Ric} = (n - 2) P + (\operatorname{tr}_g P)\, g`, and that makes the Weyl tensor
trace-free.

Taking the trace once more shows that in dimension at least $`3` the map $`h \mapsto h \odot g` is
injective ({forward}`LinearMap.BilinForm.kulkarniNomizu_innerₗ_eq_zero_iff`): a bilinear form whose
Kulkarni–Nomizu product with the inner product vanishes is zero. In dimension $`2` this fails, since
there $`(h \odot g)` only sees the trace of $`h`.

## References

* A. L. Besse, _Einstein Manifolds_, Springer (1987), Section 1.G.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- In an orthonormal basis, contracting the first and fourth arguments of the Kulkarni–Nomizu
product of {lean}`h` with the inner product gives $`(n - 2) h + (\operatorname{tr} h) g`. -/
theorem sum_kulkarniNomizu_innerₗ {ι : Type*} [Fintype ι] (h : BilinForm ℝ W)
    (b : OrthonormalBasis ι ℝ W) (y z : W) :
    ∑ j, kulkarniNomizu h (innerₗ W) (b j) y z (b j) =
      ((Module.finrank ℝ W : ℝ) - 2) * h y z + LinearMap.BilinMap.metricTrace h * inner ℝ y z := by
  have hleft : ∑ j, h (b j) z * inner ℝ y (b j) = h y z := by
    conv_rhs => rw [← b.sum_repr' y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, real_inner_comm y]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hright : ∑ j, h y (b j) * inner ℝ (b j) z = h y z := by
    conv_rhs => rw [← b.sum_repr' z]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdim : ∑ j, inner ℝ (b j) (b j) = (Module.finrank ℝ W : ℝ) := by
    simpa using (LinearMap.BilinMap.metricTrace_eq_sum (innerₗ W) b).symm
  simp only [kulkarniNomizu_apply, innerₗ_apply_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hleft, hright, hdim,
    ← LinearMap.BilinMap.metricTrace_eq_sum h b]
  ring

/-- *In dimension at least $`3`, the Kulkarni–Nomizu product with the inner product is
injective*: $`h \odot g = 0` only for $`h = 0`. -/
@[simp]
theorem kulkarniNomizu_innerₗ_eq_zero_iff (hW : 3 ≤ Module.finrank ℝ W) {h : BilinForm ℝ W} :
    kulkarniNomizu h (innerₗ W) = 0 ↔ h = 0 := by
  refine ⟨fun H ↦ ?_, fun H ↦ by simp [H]⟩
  have hW' : (3 : ℝ) ≤ Module.finrank ℝ W := by exact_mod_cast hW
  have hc :
      ((Module.finrank ℝ W : ℝ) - 2) • h + LinearMap.BilinMap.metricTrace h • innerₗ W = 0 := by
    ext y z
    simpa [H] using (sum_kulkarniNomizu_innerₗ h (stdOrthonormalBasis ℝ W) y z).symm
  have htr : LinearMap.BilinMap.metricTrace h = 0 := by
    have := congrArg LinearMap.BilinMap.metricTrace hc
    simp only [map_add, map_smul, LinearMap.BilinMap.metricTrace_inner, smul_eq_mul,
      map_zero] at this
    nlinarith
  rw [htr, zero_smul, add_zero, smul_eq_zero] at hc
  exact hc.resolve_left (by linarith)

end LinearMap.BilinForm
