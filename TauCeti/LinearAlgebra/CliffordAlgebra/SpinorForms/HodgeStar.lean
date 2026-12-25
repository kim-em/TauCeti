/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.SpinorForms.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Dual
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.HodgeStar
-- Private: existence of a full spinor module forces even dimension.
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Hodge duality and chiralities on spinor endomorphisms and spinor tensors

Let $`V` be an oriented real inner product space of dimension $`n` with $`Q(v) = -\|v\|^2`, and let
$`\rho : C\ell(\mathbb{C} \otimes V, Q_{\mathbb{C}}) \to \operatorname{End}_{\mathbb{C}} S`, a
$`\mathbb{C}`-algebra isomorphism, be a full spinor representation. Because the existence of $`\rho`
already forces $`n` to be even ({name}`CliffordAlgebra.even_finrank_of_algEquiv_end`), no separate
parity assumption on $`n` is needed.

Under {name}`AlgEquiv.cliffordFormsEquivEnd`, left multiplication by spinor chirality
$`\rho(\operatorname{complexVolume}(Q, o))` corresponds to $`i^{n / 2 + k (k - 1)}` times the
complex Hodge star {name}`Orientation.complexHodgeStar` on
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge_{\mathbb{R}}^k V`; equivalently, the complex Hodge star
acts on spinor tensors $`S \otimes_{\mathbb{C}} \operatorname{Dual}(\mathbb{C}, S)` by
$`(-i)^{n / 2 + k (k - 1)}` times $`\Gamma_S \otimes \operatorname{Id}` on the first spinor factor
alone. When $`4 \mid n` and $`k` is the middle degree $`k + k = n`, the scalar factor is $`1`, so
the complex Hodge star acts directly as $`\Gamma_S \otimes \operatorname{Id}` (as used for the
signature operator).

By contrast, exterior parity the grade involution of the exterior algebra acts on
$`S \otimes_{\mathbb{C}} \operatorname{Dual}(\mathbb{C}, S)` by $`\Gamma_S \otimes \Gamma_S^T`
({name}`AlgEquiv.cliffordFormsEquivTensor_involute`), using the induced dual parity $`\Gamma_S^T`.
On $`\operatorname{Dual}(\mathbb{C}, S)` viewed as the reverse-dual Clifford module
({name}`AlgHom.cliffordReverseDual`), chirality is instead
$`\Gamma_{S^*} = (-1)^{n / 2} \Gamma_S^T`, so the tensor chirality $`\Gamma_S \otimes \Gamma_{S^*}`
differs from exterior parity by the sign $`(-1)^{n / 2}`
({forward}`AlgEquiv.map_cliffordReverseDual_complexVolume_cliffordFormsEquivTensor`).

## Main results

* {forward}`AlgEquiv.mul_complexVolume_cliffordFormsEquivEnd` and
  {forward}`AlgEquiv.cliffordFormsEquivEnd_complexHodgeStar`: comparison between left multiplication
  by spinor chirality and the complex Hodge star on $`\operatorname{End} \mathbb{C} S`.
* {forward}`AlgEquiv.cliffordFormsEquivTensor_complexHodgeStar`: on
  $`S \otimes_{\mathbb{C}} \operatorname{Dual}(\mathbb{C}, S)`, the complex Hodge star is
  $`(-i)^{n / 2 + k (k - 1)}` times $`\Gamma_S \otimes \operatorname{Id}`.
* {forward}`AlgEquiv.cliffordFormsEquivEnd_complexHodgeStar_of_four_dvd` and
  {forward}`AlgEquiv.cliffordFormsEquivTensor_complexHodgeStar_of_four_dvd`: in dimension divisible
  by $`4` and middle degree $`k + k = \operatorname{finrank}(\mathbb{R}, V)`, the complex Hodge star
  acts with sign $`+1` by left chirality $`\Gamma_S` (respectively
  $`\Gamma_S \otimes \operatorname{Id}`).
* {forward}`AlgEquiv.map_cliffordReverseDual_complexVolume_cliffordFormsEquivTensor`: the tensor
  chirality $`\Gamma_S \otimes \Gamma_{S^*}` using the reverse-dual Clifford action equals
  $`(-1)^{n / 2}` times exterior parity on
  $`S \otimes_{\mathbb{C}} \operatorname{Dual}(\mathbb{C}, S)`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §5 and Chapter II, §6.
* L. Nicolaescu, _Lectures on the Geometry of Manifolds_, §2.2.4.
-/

public section

noncomputable section

open scoped TensorProduct
open CliffordAlgebra Module

namespace AlgEquiv

private theorem neg_I_pow_mul_I_pow (m : ℕ) : (-Complex.I) ^ m * Complex.I ^ m = 1 := by
  rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]

variable {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup S] [Module ℂ S]
  {n : ℕ} [Fact (Module.finrank ℝ V = n)] {Q : QuadraticForm ℝ V}

private theorem even_of_algEquiv_end
    (ρ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ S) : Even n := by
  have h := even_finrank_of_algEquiv_end (Q.baseChange ℂ) ρ
  rwa [Module.finrank_baseChange, Fact.out (p := finrank ℝ V = n)] at h

/-- *Left multiplication by spinor chirality is the signed complex Hodge star*: for $`k + l = n`
and {lean}`x` in {lean}`ℂ ⊗[ℝ] ⋀[ℝ]^k V`, multiplying {lean}`ρ.cliffordFormsEquivEnd` on the left by
{lean}`ρ (complexVolume Q o)` multiplies the complex Hodge star by $`i^{n / 2 + k (k - 1)}`. -/
theorem mul_complexVolume_cliffordFormsEquivEnd
    (ρ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ S)
    (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    {k l : ℕ} (hkl : k + l = finrank ℝ V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    ρ (complexVolume Q o) * ρ.cliffordFormsEquivEnd ((⋀[ℝ]^k V).subtype.baseChange ℂ x) =
      Complex.I ^ (n / 2 + k * (k - 1)) •
        ρ.cliffordFormsEquivEnd ((⋀[ℝ]^l V).subtype.baseChange ℂ (o.complexHodgeStar hkl x)) := by
  obtain ⟨_, _⟩ : Even n := even_of_algEquiv_end ρ
  rw [← ρ.cliffordFormsEquivEnd_action,
    baseChangeExteriorAction_complexVolume_of_eq_two_mul o hQ (by omega : n = 2 * (n / 2)) hkl,
    map_smul]

/-- *The complex Hodge star on spinor endomorphisms*: for $`k + l = n`,
{name}`Orientation.complexHodgeStar` acts under {name}`cliffordFormsEquivEnd` by
$`(-i)^{n / 2 + k (k - 1)}` times left multiplication by spinor chirality
{lean}`ρ (complexVolume Q o)`. -/
theorem cliffordFormsEquivEnd_complexHodgeStar
    (ρ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ S)
    (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    {k l : ℕ} (hkl : k + l = finrank ℝ V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    ρ.cliffordFormsEquivEnd ((⋀[ℝ]^l V).subtype.baseChange ℂ (o.complexHodgeStar hkl x)) =
      (-Complex.I) ^ (n / 2 + k * (k - 1)) •
        (ρ (complexVolume Q o) * ρ.cliffordFormsEquivEnd ((⋀[ℝ]^k V).subtype.baseChange ℂ x)) := by
  rw [ρ.mul_complexVolume_cliffordFormsEquivEnd o hQ hkl, smul_smul, neg_I_pow_mul_I_pow, one_smul]

/-- *Middle-degree Hodge star in dimension divisible by $`4`*: when $`4 \mid n` and $`k + k = n`,
the complex Hodge star on {lean}`ℂ ⊗[ℝ] ⋀[ℝ]^k V` corresponds with sign $`+1` to left multiplication
by spinor chirality {lean}`ρ (complexVolume Q o)` (including $`n = 0`, $`k = 0`). -/
theorem cliffordFormsEquivEnd_complexHodgeStar_of_four_dvd
    (ρ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ S)
    (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hn : 4 ∣ n)
    {k : ℕ} (hk : k + k = finrank ℝ V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    ρ.cliffordFormsEquivEnd ((⋀[ℝ]^k V).subtype.baseChange ℂ (o.complexHodgeStar hk x)) =
      ρ (complexVolume Q o) * ρ.cliffordFormsEquivEnd ((⋀[ℝ]^k V).subtype.baseChange ℂ x) := by
  obtain ⟨m, hm⟩ := hn
  have hkm : k = 2 * m := by
    have := Fact.out (p := finrank ℝ V = n)
    omega
  have hexp : n / 2 + k * (k - 1) = 4 * m ^ 2 := by
    rw [hm, hkm]
    rcases m with _ | m
    · simp
    · have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have hdiv : 4 * (m + 1) / 2 = 2 * (m + 1) := by omega
      rw [hsub, hdiv]
      ring
  have hI4 : (-Complex.I) ^ 4 = 1 := by
    rw [neg_pow, Complex.I_pow_four]
    norm_num
  rw [ρ.cliffordFormsEquivEnd_complexHodgeStar o hQ hk, hexp, pow_mul, hI4, one_pow, one_smul]

section Tensor

variable [FiniteDimensional ℂ S]

/-- *Spinor chirality on the first tensor factor is the signed complex Hodge star*: for
$`k + l = n`, applying $`\Gamma_S \otimes \operatorname{Id}` on {lean}`S ⊗[ℂ] Dual ℂ S` multiplies
the complex Hodge star by $`i^{n / 2 + k (k - 1)}`. -/
theorem map_complexVolume_id_cliffordFormsEquivTensor
    (ρ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ S)
    (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    {k l : ℕ} (hkl : k + l = finrank ℝ V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    TensorProduct.map (ρ (complexVolume Q o)) LinearMap.id
        (ρ.cliffordFormsEquivTensor ((⋀[ℝ]^k V).subtype.baseChange ℂ x)) =
      Complex.I ^ (n / 2 + k * (k - 1)) •
        ρ.cliffordFormsEquivTensor
          ((⋀[ℝ]^l V).subtype.baseChange ℂ (o.complexHodgeStar hkl x)) := by
  obtain ⟨_, _⟩ : Even n := even_of_algEquiv_end ρ
  rw [← ρ.cliffordFormsEquivTensor_action,
    baseChangeExteriorAction_complexVolume_of_eq_two_mul o hQ (by omega : n = 2 * (n / 2)) hkl,
    map_smul]

/-- *The complex Hodge star on spinor tensors*: for $`k + l = n`,
{name}`Orientation.complexHodgeStar` acts on {lean}`S ⊗[ℂ] Dual ℂ S` by $`(-i)^{n / 2 + k (k - 1)}`
times $`\Gamma_S \otimes \operatorname{Id}` on the first spinor factor, leaving the dual factor
untouched. -/
theorem cliffordFormsEquivTensor_complexHodgeStar
    (ρ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ S)
    (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    {k l : ℕ} (hkl : k + l = finrank ℝ V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    ρ.cliffordFormsEquivTensor ((⋀[ℝ]^l V).subtype.baseChange ℂ (o.complexHodgeStar hkl x)) =
      (-Complex.I) ^ (n / 2 + k * (k - 1)) •
        TensorProduct.map (ρ (complexVolume Q o)) LinearMap.id
          (ρ.cliffordFormsEquivTensor ((⋀[ℝ]^k V).subtype.baseChange ℂ x)) := by
  rw [ρ.map_complexVolume_id_cliffordFormsEquivTensor o hQ hkl, smul_smul, neg_I_pow_mul_I_pow,
    one_smul]

/-- *Middle-degree Hodge star on spinor tensors in dimension divisible by $`4`*: when $`4 \mid n`
and $`k + k = n`, the complex Hodge star on {lean}`ℂ ⊗[ℝ] ⋀[ℝ]^k V` corresponds on
{lean}`S ⊗[ℂ] Dual ℂ S` to $`\Gamma_S \otimes \operatorname{Id}` without any sign. -/
theorem cliffordFormsEquivTensor_complexHodgeStar_of_four_dvd
    (ρ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ S)
    (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hn : 4 ∣ n)
    {k : ℕ} (hk : k + k = finrank ℝ V) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    ρ.cliffordFormsEquivTensor ((⋀[ℝ]^k V).subtype.baseChange ℂ (o.complexHodgeStar hk x)) =
      TensorProduct.map (ρ (complexVolume Q o)) LinearMap.id
        (ρ.cliffordFormsEquivTensor ((⋀[ℝ]^k V).subtype.baseChange ℂ x)) := by
  have h := ρ.cliffordFormsEquivEnd_complexHodgeStar_of_four_dvd o hQ hn hk x
  exact (ρ.cliffordFormsEquivTensor_eq_map_iff ρ (ρ (complexVolume Q o)) LinearMap.id
    ((⋀[ℝ]^k V).subtype.baseChange ℂ x)
    ((⋀[ℝ]^k V).subtype.baseChange ℂ (o.complexHodgeStar hk x))).mpr
    (by simpa [Module.End.mul_eq_comp] using h)

/-- *Reverse-dual chirality versus exterior parity on {lean}`S ⊗[ℂ] Dual ℂ S`*: acting by spinor
chirality $`\Gamma_S` on {lean}`S` and by the reverse-dual chirality $`\Gamma_{S^*}`
({name}`AlgHom.cliffordReverseDual`) on {lean}`Dual ℂ S` differs from exterior parity (the grade
involution of the exterior algebra, which acts by $`\Gamma_S \otimes \Gamma_S^T`) by the factor
$`(-1)^{n / 2}`. -/
theorem map_cliffordReverseDual_complexVolume_cliffordFormsEquivTensor
    (ρ : CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] Module.End ℂ S)
    (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (x : ℂ ⊗[ℝ] ExteriorAlgebra ℝ V) :
    TensorProduct.map (ρ (complexVolume Q o))
        (ρ.toAlgHom.cliffordReverseDual (complexVolume Q o))
        (ρ.cliffordFormsEquivTensor x) =
      (-1 : ℂ) ^ (n / 2) •
        ρ.cliffordFormsEquivTensor (involute.toLinearMap.baseChange ℂ x) := by
  rw [AlgHom.cliffordReverseDual_complexVolume, AlgEquiv.toAlgHom_apply,
    TensorProduct.map_smul_right, LinearMap.smul_apply,
    ρ.cliffordFormsEquivTensor_involute o hQ]

end Tensor

end AlgEquiv
