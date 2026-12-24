/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Bundle.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.Algebra.Module.GradedModule.Trivial
import Mathlib.Algebra.Module.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bott complex of a Morse function and of its product with a manifold

Let $`f` be a Morse function on $`M` with finitely many critical points $`\iota`, of indices
$`\lambda_C`, and let $`c(C, D)` be the signed count of its trajectories from $`C` to $`D`, nonzero
only when $`\lambda_C = \lambda_D + 1` and satisfying $`\sum_E c_{CE} c_{ED} = 0`. This file
specializes the algebraic Bott complex {name}`TauCeti.BottChainData` to two Morse–Bott functions
built from $`f`.

*Products.* For an $`n`-dimensional manifold $`N` whose chains form a module, also written $`N`,
with boundary $`\partial_N`, the function $`f \circ pr_1` on $`M \times N` is Morse–Bott with
critical components $`\{C\} \times N` of negative-normal rank $`\lambda_C` and dimension $`n`. The
trajectories from $`\{C\} \times N` to $`\{D\} \times N` are the products of those from $`C` to $`D`
with $`N`, so the endpoint pushforward multiplies a chain by $`c(C, D)`
({forward}`TauCeti.BottChainData.morseProd`). This is the trivial bundle case of the Bott data of a
Morse function pulled back to a fibre bundle ({name}`TauCeti.BottChainData.morseBundle`), with the
transports $`c C D \cdot id`. All its correspondences join components of the same dimension whose
ranks differ by one, where the chain-degree shift vanishes
({name}`TauCeti.bottDegreeShift_eq_zero_of_eq_add_one`) and the broken face through $`E` has the
sign $`(-1)^{n \lambda_C}` whatever $`E` is
({name}`TauCeti.negOnePow_bottBrokenFaceExponent_of_eq_add_one`), so the face relation reduces to
$`\partial_{\operatorname{Morse}}^2 = 0`. The correspondences are the Morse coefficients with the
sign $`(-1)^{(\lambda_D + 1) n}` ({forward}`TauCeti.BottChainData.correspondence_morseProd`).

The Bott complex of the product is the tensor product of the Morse complex with the chains of $`N`.
The signs $`\varepsilon_C = (-1)^{n \lambda_C (\lambda_C + 1) / 2}`
({name}`TauCeti.morseProdTwistSign`) satisfy
$`\varepsilon_C \varepsilon_D = (-1)^{(\lambda_D + 1) n}` when $`\lambda_C = \lambda_D + 1`, since
consecutive triangular numbers add up to the square $`(\lambda_D + 1)^2`. Reversing the
negative-normal orientations of the components with $`\varepsilon_C = -1`
({name}`TauCeti.BottChainData.reorient`) therefore removes the signs from the correspondences, and
the Bott differential becomes

$`d_{\operatorname{Morse}} \otimes 1 + (-1)^{\lambda} 1 \otimes \partial_N`

({forward}`TauCeti.BottChainData.differential_reorient_morseProd`). Here this differential is
written on $`\iota \to N`, whose component in $`D` is
$`\sum_C c_{CD} x_C + (-1)^{\lambda_D} \partial_N x_D` ({forward}`TauCeti.morseTensorDifferential`),
and it is the tensor product differential under the identification of $`(\iota \to R) \otimes N`
with $`\iota \to N` ({forward}`TauCeti.morseTensorDifferential_comp_tensor`). The Bott chain
complexes before and after the reversal are isomorphic
({name}`TauCeti.BottChainData.chainComplexReorientIso`).

*The ordinary Morse complex.* Taking $`N` to be a point, with chains $`R` in degree $`0`, gives the
Bott data of $`f` itself ({forward}`TauCeti.BottChainData.ofMorse`): its critical components are the
critical points, and its Bott differential is the Morse differential $`x \mapsto x \cdot c`, which
sends $`C` to $`\sum_D c_{CD} D` ({forward}`TauCeti.BottChainData.differential_ofMorse`). With the
chains $`R` in degree $`0` ({name}`TauCeti.trivialGrading`), its piece of total degree $`k` consists
of the chains on the critical points of index $`k`
({forward}`TauCeti.BottChainData.mem_totalDegree_ofMorse_iff`). Together with
{name}`TauCeti.BottChainData.ofBoundary` for a constant function, these are the basic
specializations of the Bott complex.

## Main definitions

* {forward}`TauCeti.BottChainData.morseProd`: the Bott data of a Morse function times a manifold.
* {forward}`TauCeti.morseTensorDifferential`: the differential
  $`d_{\operatorname{Morse}} \otimes 1 + (-1)^{\lambda} 1 \otimes \partial_N` on $`\iota \to N`.
* {forward}`TauCeti.BottChainData.ofMorse`: the Bott data of a Morse function.

## Main results

* {forward}`TauCeti.BottChainData.correspondence_morseProd`,
  {forward}`TauCeti.BottChainData.differential_morseProd_apply`: the correspondences and the Bott
  differential of the product.
* {forward}`TauCeti.BottChainData.differential_reorient_morseProd`: after the change of
  orientations, the Bott differential of the product is
  $`d_{\operatorname{Morse}} \otimes 1 + (-1)^{\lambda} 1 \otimes \partial_N`.
* {forward}`TauCeti.morseTensorDifferential_comp_tensor`: that differential is the tensor product
  differential.
* {forward}`TauCeti.BottChainData.differential_ofMorse`: the Bott differential of a Morse function
  is its Morse differential.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex of geometric chains).
-/

public section

namespace TauCeti

variable {ι : Type*}

/-! ### Morse data times a chain module -/

namespace BottChainData

variable [Fintype ι] {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  (rank : ι → ℕ) (c : ι → ι → R) (hc : ∀ C D, c C D ≠ 0 → rank C = rank D + 1)
  (hcc : ∀ C D, ∑ E, c C E * c E D = 0) (n : ℕ) (boundary : N →ₗ[R] N)
  (hboundary : boundary ∘ₗ boundary = 0)

omit [Fintype ι] in
include hc in
/-- The transports $`c C D \cdot id` of a Morse function times a chain module lower the index by one
where they are nonzero. -/
theorem rank_eq_add_one_of_smul_id_ne_zero (C D : ι)
    (h : c C D • (LinearMap.id : N →ₗ[R] N) ≠ 0) : rank C = rank D + 1 :=
  hc C D fun h' ↦ h (by rw [h', zero_smul])

omit [Fintype ι] in
/-- The transports $`c C D \cdot id` of a Morse function times a chain module keep the degree of a
chain, for any grading {lean}`T` of the chain module. -/
theorem smul_id_mem (T : ℤ → Submodule R N) (C D : ι) (j : ℤ) (x : N) (hx : x ∈ T j) :
    (c C D • (LinearMap.id : N →ₗ[R] N)) x ∈ T j :=
  (T j).smul_mem _ hx

include hcc in
/-- The transports $`c C D \cdot id` of a Morse function times a chain module satisfy the relation
$`\sum_E T E D \circ T C E = 0`, since the trajectory counts {lean}`c` satisfy
$`\partial \circ \partial = 0`. -/
theorem sum_smul_id_comp_smul_id_eq_zero (C D : ι) :
    ∑ E, (c E D • (LinearMap.id : N →ₗ[R] N)) ∘ₗ (c C E • LinearMap.id) = 0 := by
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, smul_smul,
    ← Finset.sum_smul, hcc, zero_smul]

/-- *The Bott data of a Morse function times an auxiliary chain module.* For a Morse function on
$`M` with critical points {lean}`ι` of indices {name}`rank` and trajectory counts $`c(C, D)`, and an
{lean}`n`-dimensional manifold whose chains form the module {lean}`N` with boundary $`\partial_N`,
the function $`f \circ pr_1` on $`M \times N` is Morse–Bott with critical components
$`\{C\} \times N`, all of dimension {lean}`n`. The trajectory space from $`\{C\} \times N` to
$`\{D\} \times N` is the product of the trajectory space from $`C` to $`D` with {lean}`N`, so its
endpoint pushforward multiplies a chain by $`c(C, D)`. This is the pullback to the trivial bundle
({name}`TauCeti.BottChainData.morseBundle`), with transports $`c C D \cdot id`. -/
def morseProd : BottChainData R ι fun _ ↦ N :=
  morseBundle rank n (fun _ ↦ boundary) (fun _ ↦ hboundary) (fun C D ↦ c C D • LinearMap.id)
    (rank_eq_add_one_of_smul_id_ne_zero rank c hc)
    (fun C D ↦ by rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id,
      LinearMap.id_comp])
    (sum_smul_id_comp_smul_id_eq_zero c hcc)

section morseProd

@[simp]
theorem morseProd_rank : (morseProd rank c hc hcc n boundary hboundary).rank = rank :=
  morseBundle_rank ..

@[simp]
theorem morseProd_dim : (morseProd rank c hc hcc n boundary hboundary).dim = fun _ ↦ n :=
  morseBundle_dim ..

@[simp]
theorem morseProd_boundary (C : ι) :
    (morseProd rank c hc hcc n boundary hboundary).boundary C = boundary :=
  congrFun (morseBundle_boundary ..) C

@[simp]
theorem morseProd_pushforward (C D : ι) :
    (morseProd rank c hc hcc n boundary hboundary).pushforward C D = c C D • LinearMap.id :=
  congrFun₂ (morseBundle_pushforward ..) C D

/-- *The signed correspondences of the product* are the Morse coefficients with the sign
$`(-1)^{(\lambda_D + 1) n}`. -/
@[simp]
theorem correspondence_morseProd (C D : ι) :
    (morseProd rank c hc hcc n boundary hboundary).correspondence C D =
      ((rank D + 1 : ℤ) * n).negOnePow • c C D • LinearMap.id :=
  correspondence_morseBundle ..

/-- *The Bott differential of the product*: its component in {lean}`D` is
$`(-1)^{\lambda_D} \partial_N x_D + \sum_C (-1)^{(\lambda_D + 1) n} c_{CD} x_C`. -/
theorem differential_morseProd_apply (x : ι → N) (D : ι) :
    (morseProd rank c hc hcc n boundary hboundary).differential x D =
      (rank D : ℤ).negOnePow • boundary (x D) +
        ((rank D + 1 : ℤ) * n).negOnePow • ∑ C, c C D • x C := by
  rw [morseProd, differential_morseBundle_apply]
  simp

/-- *The pushforwards of the product respect a grading of {lean}`N`*: they shift the chain degree by
$`d_{CD}`, which vanishes wherever the Morse coefficient {lean}`c C D` is nonzero. This is the
grading hypothesis of {name}`TauCeti.BottChainData.chainComplex`. -/
theorem pushforward_morseProd_mem {T : ℤ → Submodule R N} (C D : ι) {j : ℤ} {x : N}
    (hx : x ∈ T j) :
    (morseProd rank c hc hcc n boundary hboundary).pushforward C D x ∈
      T (j + bottDegreeShift (morseProd rank c hc hcc n boundary hboundary).rank C D) :=
  pushforward_morseBundle_mem (S := fun _ ↦ T) (smul_id_mem c T) C D j x hx

end morseProd

end BottChainData

/-! ### The tensor product differential -/

section Tensor

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  (rank : ι → ℕ) (c : ι → ι → R) (n : ℕ) (boundary : N →ₗ[R] N)

variable [Fintype ι]

/-- *The differential $`d_{\operatorname{Morse}} \otimes 1 + (-1)^{\lambda} 1 \otimes \partial_N`*
of the tensor product of the Morse complex, free on the critical points {lean}`ι` with coefficients
{lean}`c` and gradings {lean}`rank`, with a chain module {lean}`N`, written on $`\iota \to N`: its
component in $`D` is $`\sum_C c_{CD} x_C + (-1)^{\lambda_D} \partial_N x_D`. It is the twisted Morse
differential {name}`TauCeti.morseBundleDifferential` of the constant fibre {lean}`N` with transports
$`c C D \cdot id`. -/
def morseTensorDifferential : (ι → N) →ₗ[R] (ι → N) :=
  morseBundleDifferential rank (fun _ ↦ boundary) fun C D ↦ c C D • LinearMap.id

@[simp]
theorem morseTensorDifferential_apply (x : ι → N) (D : ι) :
    morseTensorDifferential rank c boundary x D =
      ∑ C, c C D • x C + (rank D : ℤ).negOnePow • boundary (x D) := by
  simp [morseTensorDifferential]

/-- *The Bott complex of a Morse function times an auxiliary manifold* is the tensor product of the
Morse complex with the chains of the auxiliary manifold: after reversing the orientations of the
negative-normal lines of the components $`C` with $`n \lambda_C (\lambda_C + 1) / 2` odd, the Bott
differential of {name (full := TauCeti.BottChainData.morseProd)}`morseProd` is
$`d_{\operatorname{Morse}} \otimes 1 + (-1)^{\lambda} 1 \otimes \partial_N`. The Bott chain
complexes before and after the reversal are isomorphic by
{name}`TauCeti.BottChainData.chainComplexReorientIso`. -/
theorem BottChainData.differential_reorient_morseProd
    (hc : ∀ C D, c C D ≠ 0 → rank C = rank D + 1) (hcc : ∀ C D, ∑ E, c C E * c E D = 0)
    (hboundary : boundary ∘ₗ boundary = 0) :
    ((morseProd rank c hc hcc n boundary hboundary).reorient
        (morseProdTwistSign rank n)).differential =
      morseTensorDifferential rank c boundary :=
  BottChainData.differential_reorient_morseBundle ..

/-- The differential $`d_{\operatorname{Morse}} \otimes 1 + (-1)^{\lambda} 1 \otimes \partial_N`
squares to zero. -/
theorem morseTensorDifferential_comp_morseTensorDifferential
    (hc : ∀ C D, c C D ≠ 0 → rank C = rank D + 1) (hcc : ∀ C D, ∑ E, c C E * c E D = 0)
    (hboundary : boundary ∘ₗ boundary = 0) :
    morseTensorDifferential rank c boundary ∘ₗ morseTensorDifferential rank c boundary = 0 := by
  rw [← BottChainData.differential_reorient_morseProd rank c 0 boundary hc hcc hboundary]
  exact BottChainData.differential_comp_differential _

/-- *{name}`morseTensorDifferential` is
$`d_{\operatorname{Morse}} \otimes 1 + (-1)^{\lambda} 1 \otimes \partial_N`.* Under the
identification of $`(\iota \to R) \otimes N` with $`\iota \to N`,
$`\varphi \otimes x \mapsto (C \mapsto \varphi C \cdot x)`, it is the tensor product differential of
the Morse differential $`\varphi \mapsto \varphi \cdot c` on $`\iota \to R`, which sends the
generator $`C` to $`\sum_D c_{CD} D`, with $`\partial_N`, with the Koszul sign $`(-1)^{\lambda_C}`
on the generator $`C`. -/
theorem morseTensorDifferential_comp_tensor [DecidableEq ι] :
    morseTensorDifferential rank c boundary ∘ₗ
        (TensorProduct.comm R (ι → R) N ≪≫ₗ TensorProduct.piScalarRight R R N ι).toLinearMap =
      (TensorProduct.comm R (ι → R) N ≪≫ₗ TensorProduct.piScalarRight R R N ι).toLinearMap ∘ₗ
        (TensorProduct.map (Matrix.vecMulLinear (Matrix.of c)) LinearMap.id +
          TensorProduct.map (LinearMap.pi fun C ↦ (rank C : ℤ).negOnePow • LinearMap.proj C)
            boundary) := by
  refine TensorProduct.ext' fun φ x ↦ ?_
  funext D
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    TensorProduct.comm_tmul, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    morseTensorDifferential_apply, Pi.add_apply, LinearMap.id_apply, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, map_smul, smul_assoc]
  congr 1
  simp [Matrix.vecMul_eq_sum, Finset.sum_smul, mul_smul, smul_comm (c _ D)]

end Tensor

/-! ### The ordinary Morse complex -/

namespace BottChainData

variable [Fintype ι] {R : Type*} [CommRing R]
  (rank : ι → ℕ) (c : ι → ι → R) (hc : ∀ C D, c C D ≠ 0 → rank C = rank D + 1)
  (hcc : ∀ C D, ∑ E, c C E * c E D = 0)

/-- *The Bott data of a Morse function*: its critical points are critical components of dimension
$`0` with chains {lean}`R` and no boundary, and the pushforward from $`C` to $`D` multiplies by the
trajectory count $`c(C, D)`. It is the product {name}`morseProd` with a point. -/
def ofMorse : BottChainData R ι fun _ ↦ R :=
  morseProd rank c hc hcc 0 0 (LinearMap.zero_comp 0)

theorem ofMorse_def :
    ofMorse rank c hc hcc = morseProd rank c hc hcc 0 0 (LinearMap.zero_comp 0) :=
  (rfl)

@[simp]
theorem ofMorse_rank : (ofMorse rank c hc hcc).rank = rank :=
  morseProd_rank ..

@[simp]
theorem ofMorse_dim : (ofMorse rank c hc hcc).dim = fun _ ↦ 0 :=
  morseProd_dim ..

@[simp]
theorem ofMorse_boundary (C : ι) : (ofMorse rank c hc hcc).boundary C = 0 :=
  morseProd_boundary ..

@[simp]
theorem ofMorse_pushforward (C D : ι) :
    (ofMorse rank c hc hcc).pushforward C D = c C D • LinearMap.id :=
  morseProd_pushforward ..

@[simp]
theorem correspondence_ofMorse (C D : ι) :
    (ofMorse rank c hc hcc).correspondence C D = c C D • LinearMap.id := by
  simp [ofMorse_def]

/-- *The Bott differential of a Morse function is its Morse differential* $`x \mapsto x \cdot c`,
which sends the critical point $`C` to $`\sum_D c_{CD} D`. -/
theorem differential_ofMorse :
    (ofMorse rank c hc hcc).differential = Matrix.vecMulLinear (Matrix.of c) := by
  ext x : 1
  funext D
  simp [differential_apply, Matrix.vecMul_eq_sum, mul_comm]

/-- The boundaries of the Bott data of a Morse function vanish, so they respect the grading
{name}`TauCeti.trivialGrading` of its chains, as {name}`TauCeti.BottChainData.chainComplex`
requires. -/
theorem ofMorse_boundary_mem_trivialGrading (C : ι) (j : ℤ) (x : R)
    (_ : x ∈ trivialGrading R R j) :
    (ofMorse rank c hc hcc).boundary C x ∈ trivialGrading R R (j - 1) := by
  rw [ofMorse_boundary, LinearMap.zero_apply]
  exact zero_mem _

/-- The pushforwards of the Bott data of a Morse function respect the grading
{name}`TauCeti.trivialGrading` of its chains, as {name}`TauCeti.BottChainData.chainComplex`
requires: this is {name}`TauCeti.BottChainData.pushforward_morseProd_mem` for the point. -/
theorem ofMorse_pushforward_mem_trivialGrading (C D : ι) (j : ℤ) (x : R)
    (hx : x ∈ trivialGrading R R j) :
    (ofMorse rank c hc hcc).pushforward C D x ∈
      trivialGrading R R (j + bottDegreeShift (ofMorse rank c hc hcc).rank C D) := by
  rw [ofMorse_def]
  exact pushforward_morseProd_mem rank c hc hcc 0 0 (LinearMap.zero_comp 0) C D hx

/-- *The total-degree pieces of the Morse complex.* When the chains {lean}`R` on each critical point
sit in degree $`0` ({name}`TauCeti.trivialGrading`), the piece of total degree {lean}`k` of the Bott
complex of a Morse function consists of the chains supported on the critical points of index
{lean}`k`. -/
theorem mem_totalDegree_ofMorse_iff {k : ℤ} {x : ι → R} :
    x ∈ (ofMorse rank c hc hcc).totalDegree (fun _ ↦ trivialGrading R R) k ↔
      ∀ C, (rank C : ℤ) ≠ k → x C = 0 := by
  simp only [mem_totalDegree_iff, ofMorse, morseProd_rank]
  refine forall_congr' fun C ↦ ?_
  by_cases h : k - (rank C : ℤ) = 0
  · simp [h]; omega
  · simp [trivialGrading_eq_bot R R h, Submodule.mem_bot]; omega

end BottChainData

end TauCeti
