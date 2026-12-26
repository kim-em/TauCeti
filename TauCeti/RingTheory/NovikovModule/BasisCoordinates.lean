/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Grading
public import TauCeti.RingTheory.NovikovModule.Topology
public import TauCeti.RingTheory.NovikovSeries.BaseChange
public import TauCeti.RingTheory.NovikovSeries.Map
public import TauCeti.RingTheory.NovikovSeries.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector-valued Novikov series in the coordinates of a basis

Let $`H` be a commutative group with a period homomorphism $`N \colon H \to_{+} \mathbb{R}`, and
let $`V` be a module over a commutative semiring $`R`. A Novikov series with coefficients in $`V`,
an element of {name}`TauCeti.NovikovSeries` for $`V`, $`H` and $`N`, is a function
$`A \mapsto v_A` from $`H` to $`V` with only finitely many nonzero values on
$`\{A \mid N(A) < C\}` for every real $`C`. For the second homology
$`H = H_2(X; \mathbb{Z})` of a closed symplectic manifold with its area homomorphism, and
$`V = H^*(X; \mathbb{Q})`, this is the completed state module $`V \hat{\otimes} \Lambda_{\omega}` of
Gromov–Witten theory, on which the quantum product is defined; its scalar case $`V = R` is the
Novikov ring $`\Lambda_{\omega}` itself.

This file identifies such series with Tau Ceti's completed combinations on generators. A finite
basis $`b` of $`V` indexed by $`\iota` gives the generators $`\langle i, A\rangle` of
{forward_lean}`Σ _ : ι, H`, with the potential $`\langle i, A\rangle \mapsto -N A`
({forward}`TauCeti.NovikovSeries.negPeriod`), and the _basis coordinates_

$`\kappa_b(v)\langle i, A\rangle = b^*_i(v_A)`,

with $`b^*_i` the $`i`-th coordinate function of $`b`. This is an $`R`-linear equivalence onto
{name}`TauCeti.NovikovModule` ({forward}`TauCeti.NovikovSeries.basisCoordinates`). Through it the
general results on completed combinations apply to vector-valued series:

* *Filtration.* $`v` vanishes on $`\{A \mid N(A) < C\}` exactly when $`\kappa_b(v)` lies in the
  potential filtration at level $`-C`
  ({forward}`TauCeti.NovikovSeries.basisCoordinates_mem_potentialFiltration_iff`), so $`\kappa_b`
  carries the period filtration onto the potential filtration
  ({forward}`TauCeti.NovikovSeries.map_periodFiltration_basisCoordinates`).
* *Grading.* If $`V` is graded by submodules $`\mathcal{V} k` spanned by the basis vectors of degree
  $`k`, and $`H` carries a degree $`\delta` (twice the first Chern number in Gromov–Witten theory),
  then $`\kappa_b(v)` is homogeneous of degree $`k` for the degree
  $`\langle i, A\rangle \mapsto \deg i + \delta A` exactly when $`v` lies in
  {name}`TauCeti.NovikovSeries.gradeByCoeff`, that is $`v_A \in \mathcal{V}(k - \delta A)` for every
  $`A` ({forward}`TauCeti.NovikovSeries.basisCoordinates_mem_gradeBy_iff`). For $`V = R` in degree
  $`0` these are the pieces {name}`TauCeti.NovikovSeries.gradeBy` of the Novikov ring
  ({name}`TauCeti.NovikovSeries.gradeByCoeff_ite_eq_gradeBy`).
* *Change of basis.* For a second basis $`c`, the map $`\kappa_c \circ \kappa_b^{-1}` is the
  Novikov-linear map {name}`TauCeti.NovikovModule.novikovMapOfMatrix` of the constant
  change-of-basis matrix $`c^*_j(b_i)` relative to the lifts $`\langle i, 0\rangle` and
  $`\langle j, 0\rangle`
  ({forward}`TauCeti.NovikovSeries.basisCoordinates_basisCoordinates_symm_eq_novikovMapOfMatrix`).
  So it is linear for the Novikov module structures {name}`TauCeti.NovikovModule.module` of both
  sides ({forward}`TauCeti.NovikovSeries.changeOfBasis`), and its matrix in the Novikov bases of the
  lifts is the change-of-basis matrix {name}`Module.Basis.toMatrix` of $`c` and $`b` with constant
  entries ({forward}`TauCeti.NovikovSeries.toMatrix_changeOfBasis`): the Novikov module structure
  transported along $`\kappa_b` does not depend on $`b`.
* *Linearity over the Novikov ring.* The Novikov ring acts on vector-valued series by convolution
  ({name}`TauCeti.NovikovSeries.module`, from
  {module}`TauCeti.RingTheory.NovikovSeries.BaseChange`), and $`\kappa_b` is linear for this action
  and {name}`TauCeti.NovikovModule.module` ({forward}`TauCeti.NovikovSeries.basisCoordinates_smul`).
  It sends the basis of constant series {name}`TauCeti.NovikovSeries.single` of $`0` and $`b(i)` to
  the basis of the lifts $`\langle i, 0\rangle`
  ({forward}`TauCeti.NovikovSeries.basisCoordinates_basis`), the image of the basis $`1 \otimes b i`
  of the base change of $`V` to the Novikov ring under the canonical isomorphism
  {name}`TauCeti.NovikovSeries.ofTensorProductEquiv`.
* *The Cauchy product.* The Cauchy product of series with coefficients in $`V` and $`W`
  ({name}`TauCeti.NovikovSeries.cauchyProduct`, from
  {module}`TauCeti.RingTheory.NovikovSeries.TensorProduct`) takes values in series with coefficients
  in $`V \otimes_{R} W`. In the coordinates of the bases $`b`, $`c` and $`b \otimes c` it is the
  kernel product ({name}`TauCeti.NovikovModule.kernelProduct`) of the kernel
  {forward}`TauCeti.NovikovSeries.cauchyKernel`, which sends a pair of generators
  $`\langle i, A\rangle`, $`\langle j, A'\rangle` to the generator $`\langle(i, j), A + A'\rangle`
  ({forward}`TauCeti.NovikovSeries.basisCoordinates_cauchyProduct`). This kernel has potential bound
  $`0`. For a commutative group $`H`, it is the kernel {name}`TauCeti.NovikovModule.kernelOfMatrix`
  of the constant matrix with entry $`1` at $`((i, j), i, j)` relative to the lifts
  $`\langle i, 0\rangle` ({forward}`TauCeti.NovikovSeries.cauchyKernel_eq_kernelOfMatrix`), so in
  coordinates the Cauchy product is the Novikov-bilinear map
  {name}`TauCeti.NovikovModule.novikovProductOfMatrix` of this matrix
  ({forward}`TauCeti.NovikovSeries.basisCoordinates_cauchyProduct_eq_novikovProductOfMatrix`).

In the lifts $`\langle i, 0\rangle`, the coordinates of $`\kappa_b(v)` are the family of scalar
Novikov series {name}`TauCeti.NovikovSeries.basisCoords` of $`b` and $`v` from
{module}`TauCeti.RingTheory.NovikovSeries.Map`
({forward}`TauCeti.NovikovSeries.coordinates_basisCoordinates`). For $`V = R` with the basis
$`\{1\}`, the coordinate of $`\kappa(v)` at the lift $`\langle i, 0\rangle` is $`v` itself
({forward}`TauCeti.NovikovSeries.coordinates_basisCoordinates_singleton`).

## Main definitions

* {forward}`TauCeti.NovikovSeries.negPeriod` of $`\iota` and $`N`: the potential
  $`\langle i, A\rangle \mapsto -N A` on $`\iota` copies of $`H`.
* {forward}`TauCeti.NovikovSeries.basisCoordinates` of $`b`: the basis coordinates of a
  vector-valued Novikov series.
* {forward}`TauCeti.NovikovSeries.cauchyKernel`: the product kernel of the Cauchy product on basis
  coordinates.
* {forward}`TauCeti.NovikovSeries.changeOfBasis`: $`\kappa_c \circ \kappa_b^{-1}` as a
  Novikov-linear equivalence.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 11.1 (the Novikov ring and quantum cohomology
  with Novikov coefficients).
* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* M. Kontsevich and Yu. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. 164 (1994), 525–562.
-/

public section

noncomputable section

open Function Set

open scoped TensorProduct

namespace TauCeti

namespace NovikovSeries

section Potential

variable {H : Type*} [AddZeroClass H] (ι : Type*) (N : H →+ ℝ)

/-- The potential $`\langle i, A\rangle \mapsto -N A` on {lean}`ι` copies of {lean}`H`. A completed
combination for this potential has only finitely many nonzero coefficients on
$`\{\langle i, A\rangle \mid N(A) < C\}` for every $`C`. -/
def negPeriod (s : Σ _ : ι, H) : ℝ :=
  -N s.2

variable {ι N}

@[simp]
theorem negPeriod_apply (s : Σ _ : ι, H) : negPeriod ι N s = -N s.2 :=
  (rfl)

end Potential

section AddZeroClass

variable {R V W H ι κ : Type*} [AddZeroClass H] {N : H →+ ℝ}

section Coordinates

variable [Semiring R] [AddCommMonoid V] [Module R V]

/-- The basis coordinates of a vector-valued Novikov series are a completed combination. -/
private theorem repr_coeff_mem_novikovModule [Finite ι] (b : Module.Basis ι R V)
    (v : NovikovSeries V H N) :
    (fun s : Σ _ : ι, H => b.repr (v.coeff s.2) s.1) ∈ NovikovModule R (negPeriod ι N) := by
  refine NovikovModule.mem_iff.2 fun C => ?_
  refine (Set.finite_iUnion fun i : ι => (v.finite_lt (-C)).image (Sigma.mk i)).subset ?_
  rintro ⟨i, A⟩ ⟨hs, hC⟩
  refine Set.mem_iUnion.2 ⟨i, A, ⟨fun hv => hs ?_, ?_⟩, rfl⟩
  · simp [hv]
  · simp only [negPeriod_apply] at hC
    linarith

variable [Fintype ι] (b : Module.Basis ι R V)

/-- The vector-valued series with basis coordinates given by a completed combination is a Novikov
series. -/
private theorem sum_smul_mem_finite_lt (a : NovikovModule R (negPeriod ι N)) (C : ℝ) :
    {A : H | ∑ i, a.val ⟨i, A⟩ • b i ≠ 0 ∧ N A < C}.Finite := by
  refine (Set.finite_iUnion fun i : ι =>
    (NovikovModule.finite_gt a (-C)).preimage (sigma_mk_injective (i := i)).injOn).subset ?_
  rintro A ⟨hA, hC⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  refine Set.mem_iUnion.2 ⟨i, fun h => hi (by simp [h]), ?_⟩
  simp only [negPeriod_apply]
  linarith

/-- *The basis coordinates of vector-valued Novikov series.* For a finite basis {lean}`b` of
{lean}`V`, the {lean}`R`-linear equivalence $`\kappa_b` between Novikov series with coefficients in
{lean}`V` and completed combinations of the generators $`\langle i, A\rangle` for the potential
$`-N(A)`, with $`\kappa_b(v)\langle i, A\rangle` equal to the coordinate {lean}`b.repr` of $`v_A` at
$`i`. -/
def basisCoordinates :
    NovikovSeries V H N ≃ₗ[R] NovikovModule R (negPeriod ι N) where
  toFun v := ⟨fun s => b.repr (v.coeff s.2) s.1, repr_coeff_mem_novikovModule b v⟩
  invFun a := ⟨fun A => ∑ i, a.val ⟨i, A⟩ • b i, sum_smul_mem_finite_lt b a⟩
  map_add' v w := by
    ext s
    simp
  map_smul' r v := by
    ext s
    simp
  left_inv v := by
    ext A
    simp [b.sum_repr]
  right_inv a := by
    ext ⟨i, A⟩
    exact congrFun (b.repr_sum_self fun j => a.val ⟨j, A⟩) i

/-- The coefficient of a generator $`\langle i, A\rangle` in the basis coordinates is the $`i`-th
coordinate of the coefficient at $`A`. -/
@[simp]
theorem basisCoordinates_apply_val (v : NovikovSeries V H N) (s : Σ _ : ι, H) :
    (basisCoordinates b v).val s = b.repr (v.coeff s.2) s.1 :=
  (rfl)

/-- A vector-valued series is recovered from its basis coordinates. -/
@[simp]
theorem coeff_basisCoordinates_symm (a : NovikovModule R (negPeriod ι N)) (A : H) :
    ((basisCoordinates b).symm a).coeff A = ∑ i, a.val ⟨i, A⟩ • b i :=
  (rfl)

section Grading

variable {D : Type*} [AddGroup D] (deg : ι → D) (δ : H → D)

/-- *The grading in basis coordinates.* Let {lean}`V` be graded by submodules {lean}`𝒱 k`, each
spanned by the basis vectors of degree {lean}`k`, and give the generator $`\langle i, A\rangle` the
degree $`\deg i + \delta A`. Then the basis coordinates of {lean}`v` are homogeneous of degree
{lean}`k` exactly when {lean}`v` has degree {lean}`k`, that is $`v_A \in \mathcal{V}(k - \delta A)`
for every exponent $`A`. -/
theorem basisCoordinates_mem_gradeBy_iff {𝒱 : D → Submodule R V}
    (h𝒱 : ∀ k, 𝒱 k = Submodule.span R (b '' {i | deg i = k})) {k : D}
    {v : NovikovSeries V H N} :
    basisCoordinates b v ∈
        NovikovModule.gradeBy R (negPeriod ι N) (fun s => deg s.1 + δ s.2) k ↔
      v ∈ gradeByCoeff N 𝒱 δ k := by
  simp only [NovikovModule.mem_gradeBy_iff, basisCoordinates_apply_val, Sigma.forall, h𝒱,
    Module.Basis.mem_span_image, mem_gradeByCoeff]
  refine ⟨fun h A i hi => eq_sub_of_add_eq (h i A (Finsupp.mem_support_iff.1 hi)),
    fun h i A hi => by rw [h A (Finsupp.mem_support_iff.2 hi), sub_add_cancel]⟩

end Grading

end Coordinates

section Filtration

variable [Ring R] [AddCommGroup V] [Module R V] [Fintype ι] (b : Module.Basis ι R V)

/-- *The filtration in basis coordinates.* A vector-valued series vanishes at every exponent of
period $`< C` exactly when its basis coordinates lie in the potential filtration at level $`-C`. -/
theorem basisCoordinates_mem_potentialFiltration_iff {C : ℝ} {v : NovikovSeries V H N} :
    basisCoordinates b v ∈ NovikovModule.potentialFiltration R (negPeriod ι N) (-C) ↔
      v ∈ periodFiltration V N C := by
  simp only [NovikovModule.mem_potentialFiltration, mem_periodFiltration,
    basisCoordinates_apply_val, negPeriod_apply, Sigma.forall, neg_lt_neg_iff]
  refine ⟨fun h A hA => b.repr.injective ?_, fun h i A hA => by simp [h A hA]⟩
  ext i
  simpa using h i A hA

/-- The basis coordinates carry the period filtration of vector-valued series onto the potential
filtration of completed combinations. -/
theorem map_periodFiltration_basisCoordinates (C : ℝ) :
    (periodFiltration V N C).map (basisCoordinates b).toAddMonoidHom =
      NovikovModule.potentialFiltration R (negPeriod ι N) (-C) := by
  ext a
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (basisCoordinates_mem_potentialFiltration_iff b).2 hv
  · intro ha
    refine ⟨(basisCoordinates b).symm a, ?_, by simp⟩
    exact (basisCoordinates_mem_potentialFiltration_iff b).1 (by simpa using ha)

end Filtration

section Kernel

variable [Semiring R]

open scoped Classical in
/-- *The Cauchy kernel* on basis coordinates: the pair of generators $`\langle i, A\rangle` and
$`\langle j, A'\rangle` goes to the generator $`\langle(i, j), A + A'\rangle` with coefficient $`1`.
-/
def cauchyKernel (p₁ : Σ _ : ι, H) (p₂ : Σ _ : κ, H) : (Σ _ : ι × κ, H) → R :=
  Pi.single ⟨(p₁.1, p₂.1), p₁.2 + p₂.2⟩ 1

/-- The Cauchy kernel is $`1` at the generator $`\langle(i, j), A + A'\rangle` and $`0` elsewhere.
-/
theorem cauchyKernel_apply [DecidableEq (Σ _ : ι × κ, H)] (p₁ : Σ _ : ι, H) (p₂ : Σ _ : κ, H)
    (p₀ : Σ _ : ι × κ, H) :
    cauchyKernel (R := R) p₁ p₂ p₀ = if p₀ = ⟨(p₁.1, p₂.1), p₁.2 + p₂.2⟩ then 1 else 0 := by
  simp only [cauchyKernel, Pi.single_apply]
  -- Only the decidability instances differ: `cauchyKernel` uses the classical one.
  convert rfl

/-- The Cauchy kernel is $`1` at the generator $`\langle(i, j), A + A'\rangle`. -/
@[simp]
theorem cauchyKernel_self (p₁ : Σ _ : ι, H) (p₂ : Σ _ : κ, H) :
    cauchyKernel (R := R) p₁ p₂ ⟨(p₁.1, p₂.1), p₁.2 + p₂.2⟩ = 1 := by
  simp [cauchyKernel]

/-- The Cauchy kernel vanishes at every generator other than $`\langle(i, j), A + A'\rangle`. -/
theorem cauchyKernel_of_ne {p₁ : Σ _ : ι, H} {p₂ : Σ _ : κ, H} {p₀ : Σ _ : ι × κ, H}
    (hp : p₀ ≠ ⟨(p₁.1, p₂.1), p₁.2 + p₂.2⟩) : cauchyKernel (R := R) p₁ p₂ p₀ = 0 := by
  classical
  simp [cauchyKernel_apply, hp]

/-- The Cauchy kernel has potential bound $`0`: its output generator has exactly the sum of the
potentials of the input generators. -/
theorem potential_le_of_cauchyKernel_ne_zero (p₁ : Σ _ : ι, H) (p₂ : Σ _ : κ, H)
    (p₀ : Σ _ : ι × κ, H) (hp : cauchyKernel (R := R) p₁ p₂ p₀ ≠ 0) :
    negPeriod (ι × κ) N p₀ ≤ negPeriod ι N p₁ + negPeriod κ N p₂ + 0 := by
  obtain rfl := not_imp_comm.1 cauchyKernel_of_ne hp
  simp only [negPeriod_apply, map_add]
  linarith

/-- Each output of the Cauchy kernel is a single generator, hence a completed combination. -/
theorem cauchyKernel_mem (p₁ : Σ _ : ι, H) (p₂ : Σ _ : κ, H) :
    cauchyKernel (R := R) p₁ p₂ ∈ NovikovModule R (negPeriod (ι × κ) N) := by
  classical
  exact NovikovModule.pi_single_mem _ _

end Kernel

/-- *The Cauchy product in basis coordinates* is the kernel product of the Cauchy kernel: for bases
{lean}`b` of {lean}`V` and {lean}`c` of {lean}`W`, the coordinates of $`v \star w` in the basis
$`b \otimes c` are the kernel product of the coordinates of {lean}`v` in {lean}`b` and of {lean}`w`
in {lean}`c`. -/
theorem basisCoordinates_cauchyProduct [CommSemiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] [Fintype ι] [Fintype κ] (b : Module.Basis ι R V)
    (c : Module.Basis κ R W) (v : NovikovSeries V H N) (w : NovikovSeries W H N) :
    basisCoordinates (b.tensorProduct c) (cauchyProduct R v w) =
      NovikovModule.kernelProduct potential_le_of_cauchyKernel_ne_zero cauchyKernel_mem
        (basisCoordinates b v) (basisCoordinates c w) := by
  classical
  ext ⟨⟨i, j⟩, h⟩
  -- Both sides are sums over the generator pairs `(⟨i, u⟩, ⟨j, u'⟩)` with `(u, u')` a pair of
  -- support exponents adding up to `h`.
  let S := (finite_setOf_add_eq v w h).toFinset.image
    fun p => ((⟨i, p.1⟩ : Σ _ : ι, H), (⟨j, p.2⟩ : Σ _ : κ, H))
  have hS {q} (hq : q ∈ S) : q = (⟨i, q.1.2⟩, ⟨j, q.2.2⟩) ∧ q.1.2 + q.2.2 = h := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨rfl, ((Set.Finite.mem_toFinset _).1 hp).1⟩
  rw [NovikovModule.kernelProduct_apply_val_eq_sum (s := S) (hs := ?_), basisCoordinates_apply_val,
    coeff_cauchyProduct_eq_sum_of_injOn (F := S) (f := fun q => (q.1.2, q.2.2))
      (fun q hq => (hS hq).2) ?_ ?_, map_sum, sum_apply]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hS hq).1]
    simp [cauchyKernel_apply, (hS hq).2, mul_comm]
  · exact fun u u' huu' hu hu' => ⟨(⟨i, u⟩, ⟨j, u'⟩),
      Finset.mem_image.2 ⟨(u, u'), (Set.Finite.mem_toFinset _).2 ⟨huu', hu, hu'⟩, rfl⟩, rfl⟩
  · intro q hq q' hq' hqq'
    rw [(hS hq).1, (hS hq').1]
    exact congrArg (fun p : H × H => ((⟨i, p.1⟩ : Σ _ : ι, H), (⟨j, p.2⟩ : Σ _ : κ, H))) hqq'
  · rintro ⟨⟨i₁, u⟩, ⟨j₁, u'⟩⟩ hv hw hn
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : ((i, j) = (i₁, j₁)) ∧ h = u + u' := by
      simpa using not_imp_comm.1 cauchyKernel_of_ne hn
    exact Finset.mem_image.2 ⟨(u, u'), (Set.Finite.mem_toFinset _).2
      ⟨rfl, fun h0 => hv (by simp [h0]), fun h0 => hw (by simp [h0])⟩, rfl⟩

end AddZeroClass

section AddGroup

variable {R V H ι κ : Type*} [AddGroup H] {N : H →+ ℝ}

/-- Translating a generator by {lean}`h` lowers its potential by the period of {lean}`h`: the
equivariance hypothesis of the coordinates {name}`TauCeti.NovikovModule.coordinates`. -/
theorem negPeriod_vadd (i : ι) (h p : H) :
    negPeriod ι N ⟨i, h +ᵥ p⟩ = negPeriod ι N ⟨i, p⟩ - N h := by
  simp only [negPeriod_apply, vadd_eq_add, map_add]
  ring

section Lifts

variable [Semiring R] [AddCommMonoid V] [Module R V] [Fintype ι] (b : Module.Basis ι R V)

/-- In the lifts $`\langle i, 0\rangle`, the {lean}`i`-th Novikov coordinate of $`\kappa_b(v)` is
the series of the {lean}`i`-th basis coordinates of the coefficients of {lean}`v`. -/
theorem coeff_coordinates_basisCoordinates (v : NovikovSeries V H N) (i : ι) (A : H) :
    (NovikovModule.coordinates negPeriod_vadd (fun _ => 0) (basisCoordinates b v) i).coeff A =
      b.repr (v.coeff A) i := by
  simp

/-- In the lifts $`\langle i, 0\rangle`, the Novikov coordinates of $`\kappa_b(v)` are the family
{lean}`TauCeti.NovikovSeries.basisCoords b v` of scalar Novikov series $`A \mapsto b^*_i(v_A)`. -/
theorem coordinates_basisCoordinates (v : NovikovSeries V H N) :
    NovikovModule.coordinates negPeriod_vadd (fun _ => 0) (basisCoordinates b v) =
      basisCoords b v := by
  ext i A
  simp

/-- *The basis coordinates are linear over the Novikov ring*, for the convolution action
{name}`TauCeti.NovikovSeries.module` on vector-valued series and the Novikov module structure
{name}`TauCeti.NovikovModule.module` on completed combinations. So the Novikov module structure
transported along $`\kappa_b` is the convolution action, for every basis {lean}`b`. -/
theorem basisCoordinates_smul (a : NovikovSeries R H N) (v : NovikovSeries V H N) :
    letI := module R V N
    letI := NovikovModule.module (R := R) (negPeriod_vadd (ι := ι) (N := N))
    basisCoordinates b (a • v) = a • basisCoordinates b v := by
  let := module R V N
  let := NovikovModule.module (R := R) (negPeriod_vadd (ι := ι) (N := N))
  apply (NovikovModule.coordinates negPeriod_vadd (fun _ => 0)).injective
  rw [NovikovModule.coordinates_smul, coordinates_basisCoordinates, coordinates_basisCoordinates,
    basisCoords_smul]

/-- The basis coordinates $`\kappa_b` send the basis of constant series {lean}`single 0 (b i)` over
the Novikov ring to the basis {name}`TauCeti.NovikovModule.basis` of the lifts
$`\langle i, 0\rangle`. -/
theorem basisCoordinates_basis (i : ι) :
    letI := module R V N
    basisCoordinates b (basis (N := N) b i) =
      NovikovModule.basis negPeriod_vadd (fun _ => 0) i := by
  classical
  let := module R V N
  apply (NovikovModule.coordinates negPeriod_vadd (fun _ => 0)).injective
  rw [NovikovModule.coordinates_basis, coordinates_basisCoordinates]
  ext j : 1
  rw [← basis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]

/-- *The scalar case.* For $`V = R` with the basis $`\{1\}`, the coordinate of $`\kappa(v)` at the
lift $`\langle i, 0\rangle` is the series {lean}`v` itself. -/
theorem coordinates_basisCoordinates_singleton {ι : Type*} [Unique ι] (v : NovikovSeries R H N)
    (i : ι) :
    NovikovModule.coordinates negPeriod_vadd (fun _ => 0)
      (basisCoordinates (Module.Basis.singleton ι R) v) i = v := by
  ext A
  simp

end Lifts

end AddGroup

section ChangeOfBasis

open Matrix

variable {R V H ι κ : Type*} [AddCommGroup H] {N : H →+ ℝ} [CommSemiring R] [AddCommMonoid V]
  [Module R V] [Fintype ι] [Fintype κ] (b : Module.Basis ι R V) (c : Module.Basis κ R V)

/-- *Change of basis.* $`\kappa_c \circ \kappa_b^{-1}` is the Novikov-linear map
{name}`TauCeti.NovikovModule.novikovMapOfMatrix` of the constant change-of-basis matrix with entries
{lean}`c.repr` of $`b(i)` at $`j`, relative to the lifts $`\langle i, 0\rangle` and
$`\langle j, 0\rangle`. So the Novikov module structure transported to vector-valued series along
$`\kappa_b` does not depend on the basis {lean}`b`. -/
theorem basisCoordinates_basisCoordinates_symm_eq_novikovMapOfMatrix
    (a : NovikovModule R (negPeriod ι N)) :
    basisCoordinates c ((basisCoordinates b).symm a) =
      NovikovModule.novikovMapOfMatrix negPeriod_vadd negPeriod_vadd (fun _ => 0) (fun _ => 0)
        (Matrix.of fun i j => algebraMap R (NovikovSeries R H N) (c.repr (b i) j)) a := by
  apply (NovikovModule.coordinates (R := R) negPeriod_vadd (fun _ : κ => (0 : H))).injective
  ext1 j
  rw [NovikovModule.coordinates_novikovMapOfMatrix]
  ext A
  simp [coeff_sum, coeff_mul_single]

/-- *Change of basis in coordinates.* In the lifts $`\langle i, 0\rangle` and
$`\langle j, 0\rangle`, the map $`\kappa_c \circ \kappa_b^{-1}` acts on Novikov coordinates by the
change-of-basis matrix {lean}`c.toMatrix b`, with constant entries. -/
theorem coordinates_basisCoordinates_basisCoordinates_symm
    (a : NovikovModule R (negPeriod ι N)) :
    NovikovModule.coordinates negPeriod_vadd (fun _ => 0)
        (basisCoordinates c ((basisCoordinates b).symm a)) =
      (c.toMatrix b).map (algebraMap R (NovikovSeries R H N)) *ᵥ
        NovikovModule.coordinates negPeriod_vadd (fun _ => 0) a := by
  ext j A
  simp [Matrix.mulVec, dotProduct, coeff_sum, algebraMap_apply, Module.Basis.toMatrix_apply,
    mul_comm]

/-- *Change of basis is Novikov-linear.* For two bases {lean}`b` and {lean}`c` of {lean}`V`, the
composite $`\kappa_c \circ \kappa_b^{-1}` of the basis coordinates is a linear equivalence over the
Novikov ring, for the Novikov module structures {name}`TauCeti.NovikovModule.module` of both sides.
-/
def changeOfBasis :
    letI := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := ι))
    letI := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := κ))
    NovikovModule R (negPeriod ι N) ≃ₗ[NovikovSeries R H N] NovikovModule R (negPeriod κ N) :=
  letI := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := ι))
  letI := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := κ))
  { (basisCoordinates b).symm.trans (basisCoordinates c) with
    map_smul' r a := by
      apply (NovikovModule.coordinates negPeriod_vadd (fun _ => 0)).injective
      simp [coordinates_basisCoordinates_basisCoordinates_symm, NovikovModule.coordinates_smul,
        Matrix.mulVec_smul] }

/-- The change of basis is the composite $`\kappa_c \circ \kappa_b^{-1}` of the basis coordinates.
-/
@[simp]
theorem changeOfBasis_apply (a : NovikovModule R (negPeriod ι N)) :
    letI := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := ι))
    letI := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := κ))
    changeOfBasis (N := N) b c a = basisCoordinates c ((basisCoordinates b).symm a) :=
  (rfl)

/-- The matrix of the change of basis $`\kappa_c \circ \kappa_b^{-1}` in the Novikov bases of the
lifts $`\langle i, 0\rangle` and $`\langle j, 0\rangle` is the change-of-basis matrix
{lean}`c.toMatrix b`, with constant entries. -/
theorem toMatrix_changeOfBasis [DecidableEq ι] :
    letI := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := ι))
    letI := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := κ))
    LinearMap.toMatrix (NovikovModule.basis negPeriod_vadd (fun _ => 0))
        (NovikovModule.basis negPeriod_vadd (fun _ => 0)) (changeOfBasis (N := N) b c).toLinearMap =
      (c.toMatrix b).map (algebraMap R (NovikovSeries R H N)) := by
  let := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := ι))
  let := NovikovModule.module (R := R) (negPeriod_vadd (N := N) (ι := κ))
  refine Matrix.ext fun j i => ?_
  simp [LinearMap.toMatrix_apply, NovikovModule.basis_repr_apply,
    coordinates_basisCoordinates_basisCoordinates_symm, NovikovModule.coordinates_basis]

end ChangeOfBasis

section CauchyProduct

variable {R V W H ι κ : Type*} [AddCommGroup H]

/-- With the lifts $`\langle i, 0\rangle`, the Cauchy kernel is the kernel
{name}`TauCeti.NovikovModule.kernelOfMatrix` of the constant matrix with entry $`1` at
$`((i, j), i, j)` and $`0` elsewhere. -/
theorem cauchyKernel_eq_kernelOfMatrix [Semiring R] [DecidableEq ι] [DecidableEq κ]
    (N : H →+ ℝ) :
    cauchyKernel (R := R) (ι := ι) (κ := κ) =
      NovikovModule.kernelOfMatrix (fun _ => (0 : H)) (fun _ => (0 : H)) (fun _ => (0 : H))
        (fun i j k => if k = (i, j) then (1 : NovikovSeries R H N) else 0) := by
  classical
  funext ⟨i, A⟩ ⟨j, A'⟩ ⟨k, C⟩
  rw [cauchyKernel_apply, NovikovModule.kernelOfMatrix_apply]
  by_cases hk : k = (i, j)
  · subst hk
    simp [coeff_one, sub_sub, sub_eq_zero]
  · simp [hk]

/-- *The Cauchy product in basis coordinates* is the Novikov-bilinear product
{name}`TauCeti.NovikovModule.novikovProductOfMatrix` of the constant matrix with entry $`1` at
$`((i, j), i, j)` and $`0` elsewhere, relative to the lifts $`\langle i, 0\rangle`,
$`\langle j, 0\rangle` and $`\langle(i, j), 0\rangle`. -/
theorem basisCoordinates_cauchyProduct_eq_novikovProductOfMatrix [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {N : H →+ ℝ} (b : Module.Basis ι R V)
    (c : Module.Basis κ R W) (v : NovikovSeries V H N) (w : NovikovSeries W H N) :
    basisCoordinates (b.tensorProduct c) (cauchyProduct R v w) =
      NovikovModule.novikovProductOfMatrix negPeriod_vadd negPeriod_vadd negPeriod_vadd
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun i j k => if k = (i, j) then 1 else 0)
        (basisCoordinates b v) (basisCoordinates c w) := by
  ext p₀
  rw [basisCoordinates_cauchyProduct, NovikovModule.kernelProduct_apply_val,
    NovikovModule.novikovProductOfMatrix_apply_val, cauchyKernel_eq_kernelOfMatrix N]

end CauchyProduct

end NovikovSeries

end TauCeti
