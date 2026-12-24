/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.Complex.Realification
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.ConstMulAction

import TauCeti.LinearAlgebra.Complex.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost complex structures as complex module structures

A pointwise almost complex structure $`J` on a real module $`V` (a real-linear endomorphism with
$`J \circ J = -1`, from {name}`TauCeti.AlmostComplexStructure`) is the same data as a complex vector
space structure on $`V` extending the real one: scalar multiplication by $`a + b\cdot i` is
$`a \cdot v + b \cdot J v`, and conversely multiplication by $`i` recovers $`J`. This file makes
that classical correspondence (McDuff--Salamon, _J-holomorphic Curves and Symplectic Topology_,
Section 2.1) precise.

The forward direction
{forward (full := TauCeti.AlmostComplexStructure.complexModule)}`AlmostComplexStructure.complexModule`
turns $`J` into a a complex module structure $`\operatorname{Module}(\mathbb{C}, V)`; it is
deliberately a definition, not an instance, because the complex structure depends on the chosen
$`J` and is not canonical. The backward direction
{forward (full := TauCeti.AlmostComplexStructure.ofComplexModule)}`AlmostComplexStructure.ofComplexModule`
reads an almost complex structure off any complex module structure compatible with the real scalars.
The round-trip lemmas say that
{forward (full := TauCeti.AlmostComplexStructure.ofComplexModule)}`ofComplexModule` applied to
{forward}`TauCeti.AlmostComplexStructure.complexModule` of $`J` returns $`J`, and that the module
structure induced from
{forward (full := TauCeti.AlmostComplexStructure.ofComplexModule)}`ofComplexModule` recovers the
original complex module structure.

## Main declarations

* {forward}`TauCeti.AlmostComplexStructure.complexModule`: the a complex module structure
  $`\operatorname{Module}(\mathbb{C}, V)` with $`(a + b\cdot i) \cdot v = a \cdot v + b \cdot J v`.
* {forward}`TauCeti.AlmostComplexStructure.complexModule_smul_def`: the defining scalar action.
* {forward}`TauCeti.AlmostComplexStructure.complexModule_I_smul`: $`i \cdot v = J v` in the induced
  module.
* {forward}`TauCeti.AlmostComplexStructure.complexModule_ofReal_smul`: the induced action restricts
  to the original real action.
* {forward}`TauCeti.AlmostComplexStructure.complexModule_isScalarTower`: $`\mathbb{R}`,
  $`\mathbb{C}`, $`V` form a scalar tower.
* {forward}`TauCeti.AlmostComplexStructure.complexModule_continuousConstSMul`: for a continuous $`J`
  on a topological module, multiplication by each complex scalar is continuous.
* {forward}`TauCeti.AlmostComplexStructure.ofRestrictScalars`: the canonical almost complex
  structure on a complex module with scalars restricted to the reals, using
  {name}`RestrictScalars.realModule`.
* {forward}`TauCeti.AlmostComplexStructure.ofComplexModule`: the almost complex structure
  $`v \mapsto i \cdot v` on a complex module.
* {forward}`TauCeti.AlmostComplexStructure.ofComplexModule_complexModule`: the round trip recovers
  $`J`.
* {forward}`TauCeti.AlmostComplexStructure.complexModule_ofComplexModule`: the opposite round trip
  recovers the original complex module structure.
* {forward}`TauCeti.AlmostComplexStructure.exists_basis_apply_one_eq`: in finite dimension, $`J` has
  an adapted real basis $`(v_1, J v_1, \ldots, v_n, J v_n)`, the real basis underlying a basis of
  the induced complex vector space.
* {forward}`TauCeti.AlmostComplexStructure.span_image_fst_lt_mem_invtSubmodule`: for an adapted
  basis, the span of the first $`i` adapted pairs is $`J`-invariant.
* {forward}`TauCeti.AlmostComplexStructure.complexRealFrame`: the real frame
  $`(u_0, J u_0, u_1, J u_1, \ldots)` of a family $`u`, the real family underlying $`u` in the
  induced complex vector space.
-/

public section

namespace TauCeti

namespace AlmostComplexStructure

variable {V : Type*}

section ToComplex

variable [AddCommGroup V] [Module ℝ V]

/-- The complex vector space structure on a real module {lean}`V` induced by an almost complex
structure {lean}`J`: the scalar $`a + b\cdot i` acts as $`a \cdot v + b \cdot J v`.

This is a definition rather than an instance because the complex structure is not canonical: it
depends on the chosen {lean}`J`. It uses {name}`Complex.liftAux` to extend the real scalars through
the endomorphism algebra. Restricted to the real scalars it is the original {lean}`Module ℝ V`
({forward}`complexModule_isScalarTower`, {forward}`complexModule_ofReal_smul`). -/
@[implicit_reducible]
def complexModule (J : AlmostComplexStructure V) : Module ℂ V :=
  Module.compHom V (Complex.liftAux J.toLinearMap (by
    simpa only [Module.End.mul_eq_comp, Module.End.one_eq_id] using J.square_neg)).toRingHom

/-- The defining formula for the complex action induced by an almost complex structure. -/
@[simp]
lemma complexModule_smul_def (J : AlmostComplexStructure V) (z : ℂ) (v : V) :
    letI := J.complexModule
    z • v = z.re • v + z.im • J v := by
  let := J.complexModule
  rw [MulAction.compHom_smul_def, Module.End.smul_def]
  exact congrArg (fun f : Module.End ℝ V => f v) (Complex.liftAux_apply J.toLinearMap _ z)

/-- In the induced complex structure, multiplication by $`i` is {lean}`J`. -/
lemma complexModule_I_smul (J : AlmostComplexStructure V) (v : V) :
    letI := J.complexModule
    Complex.I • v = J v := by
  let := J.complexModule
  simp

/-- The induced complex action restricts along $`\mathbb{R} \to \mathbb{C}` to the original real
action. -/
lemma complexModule_ofReal_smul (J : AlmostComplexStructure V) (r : ℝ) (v : V) :
    letI := J.complexModule
    (r : ℂ) • v = r • v := by
  let := J.complexModule
  simp

/-- $`\mathbb{R}`, $`\mathbb{C}`, and {lean}`V` form a scalar tower for the induced complex
structure: the real scalars act the same whether through $`\mathbb{R}` or through $`\mathbb{C}`. -/
lemma complexModule_isScalarTower (J : AlmostComplexStructure V) :
    letI := J.complexModule
    IsScalarTower ℝ ℂ V := by
  let := J.complexModule
  exact IsScalarTower.of_algebraMap_smul fun r v => by
    simpa only [Complex.coe_algebraMap] using J.complexModule_ofReal_smul r v

/-- For a continuous almost complex structure on a topological real module, multiplication by
each complex scalar is continuous in the induced complex module structure: it is
$`v \mapsto re z \cdot v + im z \cdot J v`. -/
lemma complexModule_continuousConstSMul [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousConstSMul ℝ V] (J : AlmostComplexStructure V) (hJ : Continuous J) :
    letI := J.complexModule
    ContinuousConstSMul ℂ V := by
  let := J.complexModule
  exact ⟨fun z ↦ by
    simp_rw [complexModule_smul_def]
    exact (continuous_const_smul _).add ((continuous_const_smul _).comp hJ)⟩

end ToComplex

section OfComplex

variable [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

/-- The almost complex structure $`v \mapsto i \cdot v` on a complex module whose real scalars are
compatible with the ambient real structure. This is the inverse construction to
{name}`complexModule`. -/
def ofComplexModule (V : Type*) [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] :
    AlmostComplexStructure V where
  toLinearMap := (LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ
  square_neg := by
    ext v
    simp [smul_smul, Complex.I_mul_I]

/-- The almost complex structure read from a complex module acts by multiplication by $`i`. -/
@[simp]
lemma ofComplexModule_apply (v : V) : ofComplexModule V v = Complex.I • v :=
  (rfl)

variable (V) in
/-- The underlying real-linear map of {lean}`ofComplexModule V` is multiplication by $`i`. -/
lemma ofComplexModule_toLinearMap :
    (ofComplexModule V).toLinearMap = (LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ :=
  (rfl)

end OfComplex

/-- Reading the almost complex structure back off the induced complex module recovers {lean}`J`. -/
@[simp]
lemma ofComplexModule_complexModule {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : AlmostComplexStructure V) :
    letI := J.complexModule
    letI := J.complexModule_isScalarTower
    ofComplexModule V = J := by
  let := J.complexModule
  let := J.complexModule_isScalarTower
  refine AlmostComplexStructure.ext fun v => ?_
  rw [ofComplexModule_apply, complexModule_I_smul]

/-- The complex module induced by {name}`ofComplexModule` is the original module structure. -/
@[simp]
lemma complexModule_ofComplexModule {V : Type*}
    [AddCommGroup V] [Module ℝ V] [m : Module ℂ V] [IsScalarTower ℝ ℂ V] :
    (ofComplexModule V).complexModule = m := by
  apply Module.ext
  funext z v
  exact ((ofComplexModule V).complexModule_smul_def z v).trans (by
    rw [ofComplexModule_apply, Complex.re_smul_add_im_smul]
    rfl)

section Basis

variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- An almost complex structure {lean}`J` on a finite-dimensional real vector space has an _adapted_
basis $`(v_1, J v_1, \ldots, v_n, J v_n)`, indexed by {forward_lean}`Fin n × Fin 2` with $`v_i` at
$`(i, 0)` and $`J v_i` at $`(i, 1)`: the real basis underlying any basis of the complex vector space
$`(V, J)`. -/
theorem exists_basis_apply_one_eq (J : AlmostComplexStructure V) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n × Fin 2) ℝ V), ∀ i, b (i, 1) = J (b (i, 0)) := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  refine ⟨_, (Module.finBasis ℂ V).complexToReal, fun i ↦ ?_⟩
  simp [J.complexModule_I_smul]

omit [FiniteDimensional ℝ V] in
/-- For a {lean}`J`-adapted basis {lean}`b`, the span of the first {lean}`i` adapted pairs
$`(b(j, 0), J(b(j, 0)))` is {lean}`J`-invariant. -/
theorem span_image_fst_lt_mem_invtSubmodule (J : AlmostComplexStructure V) {n : ℕ}
    {b : Module.Basis (Fin n × Fin 2) ℝ V} (hb : ∀ i, b (i, 1) = J (b (i, 0))) (i : Fin n) :
    Submodule.span ℝ (b '' {r | r.1 < i}) ∈ Module.End.invtSubmodule J.toLinearMap := by
  rw [Module.End.mem_invtSubmodule, Submodule.span_le]
  rintro _ ⟨⟨j, a⟩, hj, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have hbS (a : Fin 2) : b (j, a) ∈ Submodule.span ℝ (b '' {r | r.1 < i}) :=
    Submodule.subset_span ⟨(j, a), hj, rfl⟩
  fin_cases a
  · exact hb j ▸ hbS 1
  · have : J.toLinearMap (b (j, 1)) = -b (j, 0) := by
      rw [hb]
      exact J.apply_apply _
    simpa [this] using hbS 0

end Basis

/-! ### Complex frames -/

section Frame

variable [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V) {r : ℕ}

/-- The *complex frame* $`(u_0, J u_0, u_1, J u_1, \ldots)` of $`2r` vectors attached to a family
{lean}`u` of {lean}`r` vectors, in the order of {name}`TauCeti.complexRealIndexEquiv`
({forward}`TauCeti.AlmostComplexStructure.complexRealFrame_complexRealIndexEquiv`). It is the real
family underlying {lean}`u` in the complex vector space induced by {lean}`J`
({forward}`TauCeti.AlmostComplexStructure.complexRealFrame_eq_complexToRealFamily`), so when
{lean}`u` is a basis of that complex vector space it is an adapted real basis of {lean}`J`. -/
def complexRealFrame (u : Fin r → V) : Fin (2 * r) → V :=
  fun k ↦ (fun p : Fin r × Fin 2 ↦ ![u p.1, J (u p.1)] p.2)
    (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 r) k))

/-- The frame of {lean}`u` is the family $`(i, 0) \mapsto u i`, $`(i, 1) \mapsto J(u(i))` on
{lean}`Fin r × Fin 2`, evaluated at {lean}`finProdFinEquiv.symm` of the index cast to
{lean}`Fin (r * 2)`. -/
theorem complexRealFrame_def (u : Fin r → V) :
    J.complexRealFrame u = fun k ↦ (fun p : Fin r × Fin 2 ↦ ![u p.1, J (u p.1)] p.2)
      (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 r) k)) :=
  (rfl)

/-- The frame of {lean}`u` is the family $`(i, 0) \mapsto u i`, $`(i, 1) \mapsto J(u(i))` on
{lean}`Fin r × Fin 2`, reindexed by {lean}`Fin (2 * r)` through {name}`finProdFinEquiv`. -/
theorem complexRealFrame_eq_comp (u : Fin r → V) :
    J.complexRealFrame u = (fun p : Fin r × Fin 2 ↦ ![u p.1, J (u p.1)] p.2) ∘
      (finCongr (Nat.mul_comm 2 r)).trans finProdFinEquiv.symm := by
  funext k
  simp [complexRealFrame, finCongr_apply]

/-- The even-indexed vectors of the frame of {lean}`u` are the vectors of {lean}`u`. -/
@[simp]
theorem complexRealFrame_apply_two_mul (u : Fin r → V) (i : Fin r) :
    J.complexRealFrame u ⟨2 * i, by omega⟩ = u i := by
  have h : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 r) ⟨2 * i, by omega⟩) = (i, 0) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [mul_comm]
  simp only [complexRealFrame, h, Matrix.cons_val_zero]

/-- The odd-indexed vectors of the frame of {lean}`u` are their images under {lean}`J`. -/
@[simp]
theorem complexRealFrame_apply_two_mul_add_one (u : Fin r → V) (i : Fin r) :
    J.complexRealFrame u ⟨2 * i + 1, by omega⟩ = J (u i) := by
  have h : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 r) ⟨2 * i + 1, by omega⟩) = (i, 1) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [mul_comm, add_comm]
  simp only [complexRealFrame, h, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The frame of {lean}`u` lies in a submodule containing every $`u(i)` and every $`J(u(i))`. -/
theorem complexRealFrame_apply_mem {S : Submodule ℝ V} {u : Fin r → V}
    (h : ∀ i, u i ∈ S ∧ J (u i) ∈ S) (k : Fin (2 * r)) : J.complexRealFrame u k ∈ S := by
  simp only [complexRealFrame_def]
  obtain ⟨i, j⟩ := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 r) k)
  fin_cases j
  exacts [(h i).1, (h i).2]

/-- The entries of the frame of {lean}`u` in the order of {name}`TauCeti.complexRealIndexEquiv`:
position $`2 \cdot i` holds {lean}`u i` and position $`2 \cdot i + 1` holds {lean}`J (u i)`. -/
@[simp]
theorem complexRealFrame_complexRealIndexEquiv (u : Fin r → V) (i : Fin r) (k : Fin 2) :
    J.complexRealFrame u (complexRealIndexEquiv r (i, k)) = ![u i, J (u i)] k := by
  have h : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 r) (complexRealIndexEquiv r (i, k))) =
      (i, k) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [complexRealFrame_def, h]

/-- The frame of {lean}`u` is the real family underlying {lean}`u` in the complex vector space
induced by {lean}`J`. -/
theorem complexRealFrame_eq_complexToRealFamily (u : Fin r → V) :
    letI := J.complexModule
    J.complexRealFrame u = complexToRealFamily u := by
  let := J.complexModule
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv r).surjective j
  rw [complexRealFrame_complexRealIndexEquiv, complexToRealFamily_complexRealIndexEquiv]
  fin_cases k <;> simp [Complex.coe_basisOneI, J.complexModule_I_smul]

/-- The frame of $`x, u_0, \ldots, u_{r-1}` is {lean}`x`, {lean}`J x` followed by the frame of
{lean}`u`. -/
theorem complexRealFrame_cons (x : V) (u : Fin r → V) :
    J.complexRealFrame (Fin.cons x u : Fin (r + 1) → V) =
      (Fin.cons x (Fin.cons (J x) (J.complexRealFrame u)) : Fin (2 * r + 1 + 1) → V) ∘
        Fin.cast (by omega) := by
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv (r + 1)).surjective j
  rw [complexRealFrame_complexRealIndexEquiv, Function.comp_apply]
  induction i using Fin.cases with
  | zero =>
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have h : Fin.cast (by omega) (complexRealIndexEquiv (r + 1) (0, 0)) =
          (0 : Fin (2 * r + 1 + 1)) := Fin.ext (by simp)
      rw [h]
      simp
    · have h : Fin.cast (by omega) (complexRealIndexEquiv (r + 1) (0, 1)) =
          (0 : Fin (2 * r + 1)).succ := Fin.ext (by simp)
      rw [h]
      simp
  | succ i =>
    have h : Fin.cast (by omega) (complexRealIndexEquiv (r + 1) (i.succ, k)) =
        (complexRealIndexEquiv r (i, k)).succ.succ := Fin.ext (by simp; omega)
    simp only [h, Fin.cons_succ, complexRealFrame_complexRealIndexEquiv]

/-- The frame of a family in a {lean}`J`-stable subspace {lean}`L`, for the restriction of {lean}`J`
to {lean}`L`, is the frame of the family in {lean}`V`. -/
@[simp]
theorem coe_complexRealFrame_restrict (L : Submodule ℝ V) (hL : ∀ x ∈ L, J x ∈ L) (u : Fin r → L)
    (j : Fin (2 * r)) :
    ((J.restrict L hL).complexRealFrame u j : V) = J.complexRealFrame (fun i ↦ (u i : V)) j := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv r).surjective j
  rw [complexRealFrame_complexRealIndexEquiv, complexRealFrame_complexRealIndexEquiv]
  fin_cases k <;> simp

end Frame

end AlmostComplexStructure

end TauCeti


namespace TauCeti.AlmostComplexStructure

/-- Multiplication by $`I` is the canonical almost complex structure on a complex module
with scalars restricted to the reals. -/
noncomputable def ofRestrictScalars (M : Type*) [AddCommGroup M] [Module ℂ M] :
    @AlmostComplexStructure (RestrictScalars ℝ ℂ M)
      (instAddCommGroupRestrictScalars ℝ ℂ M) (RestrictScalars.realModule M) := by
  letI := RestrictScalars.realModule M
  letI : @Module ℂ (RestrictScalars ℝ ℂ M) Complex.instSemiring
      (instAddCommGroupRestrictScalars ℝ ℂ M).toAddCommMonoid :=
    RestrictScalars.moduleOrig ℝ ℂ M
  exact ofComplexModule (RestrictScalars ℝ ℂ M)

/-- The scalar-restricted complex structure multiplies the original vector by $`I`. -/
@[simp]
theorem ofRestrictScalars_apply (M : Type*) [AddCommGroup M] [Module ℂ M]
    (x : RestrictScalars ℝ ℂ M) :
    let := RestrictScalars.realModule M
    (ofRestrictScalars M).toLinearMap x = (RestrictScalars.addEquiv ℝ ℂ M).symm
      (Complex.I • RestrictScalars.addEquiv ℝ ℂ M x) := by
  let := RestrictScalars.realModule M
  rfl

end TauCeti.AlmostComplexStructure
