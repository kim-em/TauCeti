/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Tensor.Basic
public import TauCeti.Algebra.Homology.SquareZero.Graded
import scripts.DocRoles

set_option doc.verso true

/-!
# Graded commutativity homotopies of supported kernel products

Let $`\star` and $`\star'` be products of completed combinations given by supported product kernels
({name}`TauCeti.NovikovModule.kernelProduct`): $`a \star b` with a kernel $`n(p_1, p_2, p_0)` on
$`S_1 \times S_2`, and $`b \star' a` with a kernel $`n'(p_2, p_1, p_0)` on $`S_2 \times S_1`, so
that the inputs of the second product are exchanged. Given degree functions $`d_1` and $`d_2` on the
input generators, the graded commutator $`a \star b - (-1)^{i j} b \star' a` of homogeneous $`a` and
$`b` of degrees $`i` and $`j` is a kernel map out of the completed tensor product. Its kernel is
$`n(p_1, p_2, \cdot) - (-1)^{d_1 p_1 d_2 p_2} n'(p_2, p_1, \cdot)`: on the tensor product
$`a \otimes b`, the kernel map of the Koszul-signed exchanged kernel
$`(-1)^{d_1 p_1 d_2 p_2} n'(p_2, p_1, \cdot)` is $`(-1)^{i j} b \star' a`
({forward (full := TauCeti.NovikovModule.kernelMap_tensor_eq_negOnePow_smul_kernelProduct)}`NovikovModule.kernelMap_tensor_eq_negOnePow_smul_kernelProduct`).

For the pair-of-pants product in Floer theory, $`n'` counts the pairs of pants whose two input
ends are exchanged, and a one-parameter family of domains rotating one labelling of the inputs
into the other has as its boundary the two products, with the orientation sign $`(-1)^{i j}`
of the exchange, and the breakings of a Floer cylinder at one of the three ends. Counting the
boundary of its one-dimensional moduli spaces gives the kernel identity

$`n(p_1, p_2, p_0) - (-1)^{d_1 p_1 d_2 p_2} n'(p_2, p_1, p_0) = (k \delta_0 + D k)((p_1, p_2), p_0)`

for the kernel $`k` counting rigid elements of the family, the output differential $`\delta_0` and
the differential $`D` of the tensor product. This file turns that identity into the chain homotopy

$`a \star b - (-1)^{i j} b \star' a = \delta_0 (K (a \otimes b)) + K (D (a \otimes b))`

for the kernel map $`K` of $`k`, for arbitrary homogeneous completed combinations
({forward (full := TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct)}`NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct`).
When $`D` is the Koszul tensor differential $`\delta_1 \otimes 1 + (-1)^{d_1} \otimes \delta_2`, the
second term is $`K (\delta_1 a \otimes b) + (-1)^i K (a \otimes \delta_2 b)`
({forward (full := TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential)}`NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential`),
so for cycles $`a` and $`b` the graded commutator is the coboundary $`\delta_0 (K (a \otimes b))`
({forward (full := TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_kernelMap_eq_zero)}`NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_kernelMap_eq_zero`),
which lies in the degree of the output when $`K` lowers degree by one relative to the product
({forward (full := TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_mem_coboundaries)}`NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_mem_coboundaries`).
Hence, once both products satisfy the Leibniz rule, the products they induce on degree-wise
cohomology ({name}`LinearMap.cohomologyProduct`) agree up to the sign of the exchange,
$`[a] \star [b] = (-1)^{i j} [b] \star' [a]`
({forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_eq_negOnePowCast_smul_cohomologyProduct)}`NovikovModule.cohomologyProduct_kernelProduct_eq_negOnePowCast_smul_cohomologyProduct`).
The kernel identity and the potential bounds of the kernels remain hypotheses here: they are the
geometric input from the compactified moduli spaces.

On finite unions of torsors with invariant kernels, the products, the homotopy and the differentials
are given by matrices of Novikov series relative to reference generators
({name (full := TauCeti.NovikovModule.novikovProductOfMatrix)}`NovikovModule.novikovProductOfMatrix`,
{name (full := TauCeti.NovikovModule.novikovMapOfMatrix)}`NovikovModule.novikovMapOfMatrix`). For
matrices $`Q`, $`Q'`, $`K`, $`D_1`, $`D_2`, $`D_0` the kernel homotopy becomes the identity

$`Q_{ijl} - (-1)^{d_1(r_1(i)) d_2(r_2(j))} Q'_{jil} =`
$`\sum_k K_{ijk} (D_0)_{kl} + \sum_k (D_1)_{ik} K_{kjl} + (-1)^{d_1(r_1(i))} \sum_k (D_2)_{jk} K_{ikl}`

between finite sums of Novikov series, and it gives the homotopy
$`a \star b - (-1)^{i j} b \star' a = D_0 (K (a, b)) + K (D_1 a, b) + (-1)^i K (a, D_2 b)`, where
$`K` is now the product of the matrix $`K`
({forward (full := TauCeti.NovikovModule.novikovProductOfMatrix_sub_negOnePowCast_smul_novikovProductOfMatrix)}`NovikovModule.novikovProductOfMatrix_sub_negOnePowCast_smul_novikovProductOfMatrix`),
provided degrees change by even amounts within each orbit, so that the signs only depend on the
orbits. This is the form in which counts indexed by classes of a period group enter.

## Main results

* {forward (full := TauCeti.NovikovModule.kernelMap_tensor_eq_negOnePow_smul_kernelProduct)}`NovikovModule.kernelMap_tensor_eq_negOnePow_smul_kernelProduct`:
  the exchanged product as a kernel map out of the tensor product, with the Koszul sign.
* {forward (full := TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct)}`NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct`:
  a kernel homotopy for the graded commutator gives a homotopy between the product and the exchanged
  product.
* {forward (full := TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential)}`NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential`:
  the same homotopy with the tensor differential expanded by the Leibniz rule.
* {forward (full := TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_kernelMap_eq_zero)}`NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_of_kernelMap_eq_zero`:
  on cycles the graded commutator is a coboundary.
* {forward (full := TauCeti.NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_mem_coboundaries)}`NovikovModule.kernelProduct_sub_negOnePow_smul_kernelProduct_mem_coboundaries`:
  the same coboundary, in the degree of the output.
* {forward (full := TauCeti.NovikovModule.cohomologyProduct_kernelProduct_eq_negOnePowCast_smul_cohomologyProduct)}`NovikovModule.cohomologyProduct_kernelProduct_eq_negOnePowCast_smul_cohomologyProduct`:
  the induced products on cohomology are graded commutative.
* {forward (full := TauCeti.NovikovModule.novikovProductOfMatrix_sub_negOnePowCast_smul_novikovProductOfMatrix)}`NovikovModule.novikovProductOfMatrix_sub_negOnePowCast_smul_novikovProductOfMatrix`:
  the homotopy for matrices of Novikov series, from the homotopy identity between matrices.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

noncomputable section

namespace TauCeti

namespace NovikovModule

variable {R S₁ S₂ S₀ : Type*} [CommRing R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}
  {d₁ : S₁ → ℤ} {d₂ : S₂ → ℤ} {C₁ C₂ : ℝ}
  {n : S₁ → S₂ → S₀ → R} {n' : S₂ → S₁ → S₀ → R}
  (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C₁)
  (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)
  (hn' : ∀ p₂ p₁ p₀, n' p₂ p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₂ p₂ + F₁ p₁ + C₂)
  (hfin' : ∀ p₂ p₁, n' p₂ p₁ ∈ NovikovModule R F₀)
  {i j : ℤ} {a : NovikovModule R F₁} {b : NovikovModule R F₂}

/-- *The exchanged product with the Koszul sign.* For a product kernel {lean}`n'` on
$`S_2 \times S_1`, the kernel map of the Koszul-signed exchanged kernel
$`(-1)^{d_1 p_1 d_2 p_2} n'(p_2, p_1, \cdot)` on $`S_1 \times S_2` sends the tensor product of
{lean}`a` of degree {lean}`i` and {lean}`b` of degree {lean}`j` to $`(-1)^{i j} b \star' a`. The
potential bound of the exchanged kernel may have any constant. -/
theorem kernelMap_tensor_eq_negOnePow_smul_kernelProduct {C : ℝ}
    (hN : ∀ (q : S₁ × S₂) p₀, ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀ ≠ 0 →
      F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C)
    (hNfin : ∀ q : S₁ × S₂,
      (fun p₀ => ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀) ∈ NovikovModule R F₀)
    (ha : a ∈ gradeBy R F₁ d₁ i) (hb : b ∈ gradeBy R F₂ d₂ j) :
    kernelMap hN hNfin (tensor a b) = ((i * j).negOnePow : R) • kernelProduct hn' hfin' b a := by
  ext p₀
  rw [kernelMap_apply_val, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    kernelProduct_apply_val, mul_finsum' _ _ (finite_support_mul_kernel hn' b a p₀),
    ← finsum_comp_equiv (Equiv.prodComm S₁ S₂)]
  refine finsum_congr fun q => ?_
  simp only [tensor_apply_val, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  -- Only pairs of support generators contribute, and their degrees are `i` and `j`.
  by_cases h₁ : a.val q.1 = 0
  · simp [h₁]
  by_cases h₂ : b.val q.2 = 0
  · simp [h₂]
  rw [mem_gradeBy_iff.1 ha q.1 h₁, mem_gradeBy_iff.1 hb q.2 h₂]
  ring

variable {Ck C₀ : ℝ} {k : S₁ × S₂ → S₀ → R} {δ₀ : S₀ → S₀ → R}
  (hk : ∀ (q : S₁ × S₂) p₀, k q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + Ck)
  (hkfin : ∀ q, k q ∈ NovikovModule R F₀)
  (hδ₀ : ∀ p p₀, δ₀ p p₀ ≠ 0 → F₀ p₀ ≤ F₀ p + C₀) (hδ₀fin : ∀ p, δ₀ p ∈ NovikovModule R F₀)

include hn hfin in
/-- *Graded commutativity up to homotopy.* Let {lean}`n` and {lean}`n'` be the product kernels of
$`a \star b` and of the exchanged product $`b \star' a`, let {lean}`δ₀` be a kernel on the output
generators, and let {lean}`D` be a kernel on the tensor product. If a kernel {lean}`k` from the
tensor product to the output is a kernel homotopy,

$`n(p_1, p_2, p_0) - (-1)^{d_1 p_1 d_2 p_2} n'(p_2, p_1, p_0) = (k \delta_0 + D k)((p_1, p_2), p_0)`,

then its kernel map $`K` is a homotopy between the two products: for {lean}`a` of degree {lean}`i`
and {lean}`b` of degree {lean}`j`,
$`a \star b - (-1)^{i j} b \star' a = \delta_0 (K (a \otimes b)) + K (D (a \otimes b))`. -/
theorem kernelProduct_sub_negOnePow_smul_kernelProduct
    {D : S₁ × S₂ → S₁ × S₂ → R} {CD : ℝ}
    (hD : ∀ q q', D q q' ≠ 0 → F₁ q'.1 + F₂ q'.2 ≤ F₁ q.1 + F₂ q.2 + CD)
    (hDfin : ∀ q, D q ∈ NovikovModule R fun q' : S₁ × S₂ => F₁ q'.1 + F₂ q'.2)
    (hcomm : ∀ (q : S₁ × S₂) p₀,
      n q.1 q.2 p₀ - ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀ =
        kernelComp k δ₀ q p₀ + kernelComp D k q p₀)
    (ha : a ∈ gradeBy R F₁ d₁ i) (hb : b ∈ gradeBy R F₂ d₂ j) :
    kernelProduct hn hfin a b - ((i * j).negOnePow : R) • kernelProduct hn' hfin' b a =
      kernelMap hδ₀ hδ₀fin (kernelMap hk hkfin (tensor a b)) +
        kernelMap hk hkfin (kernelMap hD hDfin (tensor a b)) := by
  -- Potential bounds and completed outputs of the product kernel and of the exchanged kernel,
  -- read as one-input kernels on the tensor product.
  have hN (q : S₁ × S₂) (p₀ : S₀) (h : n q.1 q.2 p₀ ≠ 0) : F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C₁ :=
    hn q.1 q.2 p₀ h
  have hN' (q : S₁ × S₂) (p₀ : S₀) (h : ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀ ≠ 0) :
      F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C₂ := by
    linarith [hn' q.2 q.1 p₀ (right_ne_zero_of_mul h)]
  have hN'fin (q : S₁ × S₂) :
      (fun p₀ => ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀) ∈ NovikovModule R F₀ :=
    Submodule.smul_mem _ _ (hfin' q.2 q.1)
  rw [kernelProduct_eq_kernelMap_tensor hn hfin hN (fun q => hfin q.1 q.2),
    ← kernelMap_tensor_eq_negOnePow_smul_kernelProduct hn' hfin' hN' hN'fin ha hb]
  exact kernelMap_sub_kernelMap hN _ hN' hN'fin hk hkfin hD hDfin hδ₀ hδ₀fin hcomm _

variable [DecidableEq S₁] [DecidableEq S₂] {δ₁ : S₁ → S₁ → R} {δ₂ : S₂ → S₂ → R} {E₁ E₂ : ℝ}
  (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + E₁) (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + E₂) (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)

include hn hfin in
/-- *Graded commutativity up to homotopy, with the Koszul signs.* Let {lean}`δ₁`, {lean}`δ₂` be
kernels on the input generators and let $`D = \delta_1 \otimes 1 + (-1)^{d_1} \otimes \delta_2` be
the tensor differential. If a kernel {lean}`k` is a kernel homotopy,

$`n(p_1, p_2, p_0) - (-1)^{d_1 p_1 d_2 p_2} n'(p_2, p_1, p_0) = (k \delta_0 + D k)((p_1, p_2), p_0)`,

then for {lean}`a` of degree {lean}`i` and {lean}`b` of degree {lean}`j` its kernel map $`K`
satisfies

$`a \star b - (-1)^{i j} b \star' a = \delta_0 (K (a \otimes b)) + K (\delta_1 a \otimes b) + (-1)^i K (a \otimes \delta_2 b)`.
-/
theorem kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential
    (hcomm : ∀ (q : S₁ × S₂) p₀,
      n q.1 q.2 p₀ - ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀ =
        kernelComp k δ₀ q p₀ + kernelComp (tensorDifferential d₁ δ₁ δ₂) k q p₀)
    (ha : a ∈ gradeBy R F₁ d₁ i) (hb : b ∈ gradeBy R F₂ d₂ j) :
    kernelProduct hn hfin a b - ((i * j).negOnePow : R) • kernelProduct hn' hfin' b a =
      kernelMap hδ₀ hδ₀fin (kernelMap hk hkfin (tensor a b)) +
        kernelMap hk hkfin (tensor (kernelMap hδ₁ hδ₁fin a) b) +
        (i.negOnePow : R) • kernelMap hk hkfin (tensor a (kernelMap hδ₂ hδ₂fin b)) := by
  have hD (p q : S₁ × S₂) (h : tensorDifferential d₁ δ₁ δ₂ p q ≠ 0) :=
    potential_le_of_tensorDifferential_ne_zero hδ₁ hδ₂ h
  have hDfin := tensorDifferential_mem (d₁ := d₁) hδ₁fin hδ₂fin
  rw [kernelProduct_sub_negOnePow_smul_kernelProduct hn hfin hn' hfin' hk hkfin hδ₀ hδ₀fin hD
      hDfin hcomm ha hb,
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD hDfin ha]
  simp only [map_add, map_smul, add_assoc]

include hn hfin in
/-- *Graded commutativity on cycles.* Under the kernel homotopy of
{name}`kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential`, if $`\delta_1 a = 0`
and $`\delta_2 b = 0`, then the graded commutator $`a \star b - (-1)^{i j} b \star' a` is the
coboundary $`\delta_0 (K (a \otimes b))`. -/
theorem kernelProduct_sub_negOnePow_smul_kernelProduct_of_kernelMap_eq_zero
    (hcomm : ∀ (q : S₁ × S₂) p₀,
      n q.1 q.2 p₀ - ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀ =
        kernelComp k δ₀ q p₀ + kernelComp (tensorDifferential d₁ δ₁ δ₂) k q p₀)
    (ha : a ∈ gradeBy R F₁ d₁ i) (hb : b ∈ gradeBy R F₂ d₂ j)
    (hδa : kernelMap hδ₁ hδ₁fin a = 0) (hδb : kernelMap hδ₂ hδ₂fin b = 0) :
    kernelProduct hn hfin a b - ((i * j).negOnePow : R) • kernelProduct hn' hfin' b a =
      kernelMap hδ₀ hδ₀fin (kernelMap hk hkfin (tensor a b)) := by
  rw [kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential hn hfin hn' hfin' hk
      hkfin hδ₀ hδ₀fin hδ₁ hδ₁fin hδ₂ hδ₂fin hcomm ha hb, hδa, hδb]
  simp

section Cohomology

variable {d₀ : S₀ → ℤ}

include hn hfin hk hkfin in
/-- *Graded commutativity on cocycles.* Under the kernel homotopy of
{name}`kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential`, if the homotopy kernel
{lean}`k` shifts degree by $`\varepsilon - 1`, then for cocycles {lean}`a` and {lean}`b` of degrees
{lean}`i` and {lean}`j` the graded commutator $`a \star b - (-1)^{i j} b \star' a` is a coboundary
of degree $`i + j + \varepsilon`. -/
theorem kernelProduct_sub_negOnePow_smul_kernelProduct_mem_coboundaries {ε : ℤ}
    (hkd : ∀ q p₀, k q p₀ ≠ 0 → d₀ p₀ = d₁ q.1 + d₂ q.2 + (ε - 1))
    (hcomm : ∀ (q : S₁ × S₂) p₀,
      n q.1 q.2 p₀ - ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀ =
        kernelComp k δ₀ q p₀ + kernelComp (tensorDifferential d₁ δ₁ δ₂) k q p₀)
    (ha : a ∈ (kernelMap hδ₁ hδ₁fin).cocycles (gradeBy R F₁ d₁) i)
    (hb : b ∈ (kernelMap hδ₂ hδ₂fin).cocycles (gradeBy R F₂ d₂) j) :
    kernelProduct hn hfin a b - ((i * j).negOnePow : R) • kernelProduct hn' hfin' b a ∈
      (kernelMap hδ₀ hδ₀fin).coboundaries (gradeBy R F₀ d₀) (i + j + ε) := by
  rw [LinearMap.mem_cocycles_iff] at ha hb
  rw [kernelProduct_sub_negOnePow_smul_kernelProduct_of_kernelMap_eq_zero hn hfin hn' hfin' hk
      hkfin hδ₀ hδ₀fin hδ₁ hδ₁fin hδ₂ hδ₂fin hcomm ha.2 hb.2 ha.1 hb.1]
  refine LinearMap.mem_coboundaries_iff.2 ⟨_, ?_, rfl⟩
  have he : i + j + (ε - 1) = i + j + ε - 1 := by ring
  exact he ▸ kernelMap_mem_gradeBy hk hkfin hkd (tensor_mem_gradeBy ha.2 hb.2)

variable {ε ε' : ℤ}
  {hndeg : ∀ {i j : ℤ} {a : NovikovModule R F₁} {b : NovikovModule R F₂},
    a ∈ gradeBy R F₁ d₁ i → b ∈ gradeBy R F₂ d₂ j →
      kernelProduct hn hfin a b ∈ gradeBy R F₀ d₀ (i + j + ε)}
  {hnL : ∀ {i : ℤ} {a : NovikovModule R F₁}, a ∈ gradeBy R F₁ d₁ i → ∀ b,
    kernelMap hδ₀ hδ₀fin (kernelProduct hn hfin a b) =
      kernelProduct hn hfin (kernelMap hδ₁ hδ₁fin a) b +
        negOnePowCast R i • kernelProduct hn hfin a (kernelMap hδ₂ hδ₂fin b)}
  {hn'deg : ∀ {i j : ℤ} {a : NovikovModule R F₂} {b : NovikovModule R F₁},
    a ∈ gradeBy R F₂ d₂ i → b ∈ gradeBy R F₁ d₁ j →
      kernelProduct hn' hfin' a b ∈ gradeBy R F₀ d₀ (i + j + ε')}
  {hn'L : ∀ {i : ℤ} {a : NovikovModule R F₂}, a ∈ gradeBy R F₂ d₂ i → ∀ b,
    kernelMap hδ₀ hδ₀fin (kernelProduct hn' hfin' a b) =
      kernelProduct hn' hfin' (kernelMap hδ₂ hδ₂fin a) b +
        negOnePowCast R i • kernelProduct hn' hfin' a (kernelMap hδ₁ hδ₁fin b)}

include hk hkfin in
/-- *Graded commutativity on cohomology.* Let the product $`\star` and the exchanged product
$`\star'` obey the Leibniz rule and shift degrees by {lean}`ε` and {lean}`ε'`, so that they induce
products on degree-wise cohomology. Under the kernel homotopy of
{name}`kernelProduct_sub_negOnePow_smul_kernelProduct_of_tensorDifferential`, with the homotopy
kernel {lean}`k` shifting degree by $`\varepsilon - 1`, the induced products satisfy
$`[a] \star [b] = (-1)^{i j} [b] \star' [a]` for classes of degrees {lean}`i` and {lean}`j`. -/
theorem cohomologyProduct_kernelProduct_eq_negOnePowCast_smul_cohomologyProduct
    (hkd : ∀ q p₀, k q p₀ ≠ 0 → d₀ p₀ = d₁ q.1 + d₂ q.2 + (ε - 1))
    (hcomm : ∀ (q : S₁ × S₂) p₀,
      n q.1 q.2 p₀ - ((d₁ q.1 * d₂ q.2).negOnePow : R) * n' q.2 q.1 p₀ =
        kernelComp k δ₀ q p₀ + kernelComp (tensorDifferential d₁ δ₁ δ₂) k q p₀)
    {i₀ : ℤ} (h₀ : i + j + ε = i₀) (h₀' : j + i + ε' = i₀)
    (x : (kernelMap hδ₁ hδ₁fin).cohomology (gradeBy R F₁ d₁) i)
    (y : (kernelMap hδ₂ hδ₂fin).cohomology (gradeBy R F₂ d₂) j) :
    LinearMap.cohomologyProduct (kernelProduct hn hfin) hndeg hnL h₀ x y =
      negOnePowCast R (i * j) •
        LinearMap.cohomologyProduct (kernelProduct hn' hfin') hn'deg hn'L h₀' y x := by
  refine LinearMap.cohomologyProduct_eq_negOnePowCast_smul_cohomologyProduct h₀ h₀'
    (fun ha hb => ?_) x y
  subst h₀
  rw [negOnePowCast_eq_intCast]
  exact kernelProduct_sub_negOnePow_smul_kernelProduct_mem_coboundaries hn hfin hn' hfin' hk hkfin
    hδ₀ hδ₀fin hδ₁ hδ₁fin hδ₂ hδ₂fin hkd hcomm ha hb

end Cohomology

section Matrix

variable {R H ι₁ ι₂ ι₀ : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ}
  {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*} {P₀ : ι₀ → Type*}
  [∀ i, AddTorsor H (P₁ i)] [∀ j, AddTorsor H (P₂ j)] [∀ k, AddTorsor H (P₀ k)]
  {F₁ : (Σ i, P₁ i) → ℝ} {F₂ : (Σ j, P₂ j) → ℝ} {F₀ : (Σ k, P₀ k) → ℝ}
  (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
  (hF₂ : ∀ j h (p : P₂ j), F₂ ⟨j, h +ᵥ p⟩ = F₂ ⟨j, p⟩ - N h)
  (hF₀ : ∀ k h (p : P₀ k), F₀ ⟨k, h +ᵥ p⟩ = F₀ ⟨k, p⟩ - N h)
  (r₁ : ∀ i, P₁ i) (r₂ : ∀ j, P₂ j) (r₀ : ∀ k, P₀ k)
  [Fintype ι₁] [Fintype ι₂] [Fintype ι₀]

/-- *Graded commutativity up to homotopy for matrices of Novikov series.* Let {lean}`Q` and
{lean}`Q'` be the matrices of a product and of the product with exchanged inputs, {lean}`K` the
matrix of a two-input operation, and {lean}`D₁`, {lean}`D₂`, {lean}`D₀` the matrices of maps on the
two inputs and the output, relative to reference generators. Grade the inputs by {lean}`d₁` and
{lean}`d₂`, with even changes of degree within each orbit. If the matrices obey the homotopy
identity

$`Q_{ijl} - (-1)^{d_1(r_1(i)) d_2(r_2(j))} Q'_{jil} =`
$`\sum_k K_{ijk} (D_0)_{kl} + \sum_k (D_1)_{ik} K_{kjl} + (-1)^{d_1(r_1(i))} \sum_k (D_2)_{jk} K_{ikl}`,

which in Floer theory is the count of the ends of the one-dimensional moduli spaces of the
input-exchange family between reference generators, class by class, then for completed
combinations {lean}`a` of degree {lean}`e` and {lean}`b` of degree {lean}`f`,
$`a \star b - (-1)^{e f} b \star' a = D_0 (K (a, b)) + K (D_1 a, b) + (-1)^e K (a, D_2 b)`. -/
theorem novikovProductOfMatrix_sub_negOnePowCast_smul_novikovProductOfMatrix
    (Q : ι₁ → ι₂ → ι₀ → NovikovSeries R H N) (Q' : ι₂ → ι₁ → ι₀ → NovikovSeries R H N)
    (K : ι₁ → ι₂ → ι₀ → NovikovSeries R H N) (D₁ : Matrix ι₁ ι₁ (NovikovSeries R H N))
    (D₂ : Matrix ι₂ ι₂ (NovikovSeries R H N)) (D₀ : Matrix ι₀ ι₀ (NovikovSeries R H N))
    {d₁ : (Σ i, P₁ i) → ℤ} {d₂ : (Σ j, P₂ j) → ℤ}
    (hd₁ : ∀ i (h : H) (p : P₁ i), Even (d₁ ⟨i, h +ᵥ p⟩ - d₁ ⟨i, p⟩))
    (hd₂ : ∀ j (h : H) (p : P₂ j), Even (d₂ ⟨j, h +ᵥ p⟩ - d₂ ⟨j, p⟩))
    (hcomm : ∀ i j l, Q i j l - negOnePowCast R (d₁ ⟨i, r₁ i⟩ * d₂ ⟨j, r₂ j⟩) • Q' j i l =
      ∑ k, K i j k * D₀ k l + ∑ k, D₁ i k * K k j l +
        negOnePowCast R (d₁ ⟨i, r₁ i⟩) • ∑ k, D₂ j k * K i k l)
    {e f : ℤ} {a : NovikovModule R F₁} {b : NovikovModule R F₂} (ha : a ∈ gradeBy R F₁ d₁ e)
    (hb : b ∈ gradeBy R F₂ d₂ f) :
    novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q a b -
        negOnePowCast R (e * f) • novikovProductOfMatrix hF₂ hF₁ hF₀ r₂ r₁ r₀ Q' b a =
      novikovMapOfMatrix hF₀ hF₀ r₀ r₀ D₀ (novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ K a b) +
        novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ K (novikovMapOfMatrix hF₁ hF₁ r₁ r₁ D₁ a) b +
        negOnePowCast R e • novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ K a
          (novikovMapOfMatrix hF₂ hF₂ r₂ r₂ D₂ b) := by
  refine (coordinates hF₀ r₀).injective (funext fun l => ?_)
  rw [map_sub, map_add, map_add, map_smul, map_smul, Pi.sub_apply, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, coordinates_novikovProductOfMatrix,
    coordinates_novikovProductOfMatrix, coordinates_novikovMapOfMatrix_novikovProductOfMatrix,
    coordinates_novikovProductOfMatrix_novikovMapOfMatrix_left,
    coordinates_novikovProductOfMatrix_novikovMapOfMatrix_right, Finset.sum_comm (γ := ι₂)]
  set x := coordinates hF₁ r₁ a
  set y := coordinates hF₂ r₂ b
  have hs := negOnePowCast_smul_coordinates_of_mem_gradeBy hF₁ r₁ hd₁ ha
  -- On a pair of nonzero coordinates, the sign of the reference degrees is the sign `(-1)^(e f)`.
  have hxy (i : ι₁) (j : ι₂) : negOnePowCast R (d₁ ⟨i, r₁ i⟩ * d₂ ⟨j, r₂ j⟩) • (x i * y j) =
      negOnePowCast R (e * f) • (x i * y j) := by
    by_cases hx : x i = 0
    · simp [hx]
    by_cases hy : y j = 0
    · simp [hy]
    have h₁ := even_sub_of_coordinates_ne_zero hF₁ r₁ hd₁ ha hx
    have h₂ := even_sub_of_coordinates_ne_zero hF₂ r₂ hd₂ hb hy
    have he : Even (d₁ ⟨i, r₁ i⟩ * d₂ ⟨j, r₂ j⟩ - e * f) := by
      rw [show d₁ ⟨i, r₁ i⟩ * d₂ ⟨j, r₂ j⟩ - e * f =
        (d₁ ⟨i, r₁ i⟩ - e) * d₂ ⟨j, r₂ j⟩ + e * (d₂ ⟨j, r₂ j⟩ - f) by ring]
      exact (h₁.mul_right _).add (h₂.mul_left _)
    rw [← sub_add_cancel (d₁ ⟨i, r₁ i⟩ * d₂ ⟨j, r₂ j⟩) (e * f), negOnePowCast_add,
      negOnePowCast_even he, one_mul]
  -- Termwise, this is the homotopy identity, with the signs of the orbits replaced by the signs
  -- of the degrees on nonzero coordinates.
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have k₁ : x i * y j * (negOnePowCast R (d₁ ⟨i, r₁ i⟩ * d₂ ⟨j, r₂ j⟩) • Q' j i l) =
      negOnePowCast R (e * f) • (y j * x i * Q' j i l) := by
    rw [mul_smul_comm, ← smul_mul_assoc, hxy, smul_mul_assoc, mul_comm (x i) (y j)]
  have k₂ : x i * y j * (negOnePowCast R (d₁ ⟨i, r₁ i⟩) • ∑ k, D₂ j k * K i k l) =
      negOnePowCast R e • (x i * y j * ∑ k, D₂ j k * K i k l) := by
    rw [mul_smul_comm, mul_assoc, ← smul_mul_assoc, hs, smul_mul_assoc, ← mul_assoc]
  rw [eq_add_of_sub_eq (hcomm i j l), mul_add, mul_add, mul_add, k₁, k₂]
  abel

end Matrix

end NovikovModule

end TauCeti
