/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.LinearAlgebra.Complex.Finrank
public import TauCeti.LinearAlgebra.Eigenspace.Anticommute
public import TauCeti.LinearAlgebra.TotallyReal.Finrank
import TauCeti.Algebra.Order.Ring.Square
import TauCeti.LinearAlgebra.Determinant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# An almost complex structure forces even real dimension

A pointwise almost complex structure $`J` on a real module $`V` turns $`V` into a complex vector
space ({name}`TauCeti.AlmostComplexStructure.complexModule`), where multiplication by $`i` is $`J`.
Since $`\mathbb{C}` is a degree-two extension of $`\mathbb{R}`, the tower law forces the real
dimension of $`V` to be twice its complex dimension, hence even. This is the classical fact that a
manifold (or vector bundle) admitting an almost complex structure is even-dimensional
(McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*, Section 2.1), recorded here at the
pointwise linear-algebra level.

The tower-law identities are stated without a finite-dimensionality hypothesis:
{name}`Module.finrank_mul_finrank` holds for {name}`Module.finrank` unconditionally (an
infinite-dimensional $`V` has $`\operatorname{finrank}(\mathbb{R}, V) = 0 = 2 \cdot 0`), so the
identities below need no {name}`FiniteDimensional` assumption.

## Main declarations

* {forward}`TauCeti.AlmostComplexStructure.complexFinrank`: the $`\mathbb{C}`-dimension of $`V`
  under the complex module structure induced by $`J`.
* {forward}`TauCeti.AlmostComplexStructure.complexFinrank_def`:
  {forward (full := TauCeti.AlmostComplexStructure.complexFinrank)}`complexFinrank` is
  $`\operatorname{finrank}(\mathbb{C}, V)` under the induced complex structure.
* {forward}`TauCeti.AlmostComplexStructure.finrank_real_eq_two_mul_complexFinrank`: the real
  dimension is twice the complex dimension,
  $`\operatorname{finrank}(\mathbb{R}, V) = 2 \cdot \operatorname{complexFinrank}(J)`.
* {forward}`TauCeti.AlmostComplexStructure.exists_linearEquiv_I_smul`: an almost complex structure
  on a finite-dimensional real module is the transport of multiplication by $`i` from any complex
  vector space of half the dimension.
* {forward}`TauCeti.AlmostComplexStructure.exists_conjugation`: a complex structure on a
  finite-dimensional real space admits a real-linear involution anticommuting with it.
* {forward}`TauCeti.AlmostComplexStructure.even_finrank_real`: the real dimension of a module
  carrying an almost complex structure is even.
* {forward}`TauCeti.AlmostComplexStructure.even_finrank_of_forall_mem`: a $`J`-invariant subspace
  has even real dimension.
* {forward}`TauCeti.AlmostComplexStructure.even_finrank_genEigenspace_zero_of_anticommute`: the
  generalized $`0`-eigenspaces of an endomorphism anticommuting with $`J` have even real dimension.
* {forward}`TauCeti.AlmostComplexStructure.isEmpty_of_odd_finrank`: an odd-dimensional real module
  admits no almost complex structure.
* {forward}`TauCeti.AlmostComplexStructure.span_pair_eq_top_of_finrank_eq_two` and
  {forward}`TauCeti.AlmostComplexStructure.span_pair_eq_top_of_finrank_le_two`: in real dimension
  two, every nonzero vector $`v` and its image $`J v` span the module.
* {forward}`TauCeti.AlmostComplexStructure.bilin_eq_zero_of_finrank_le_two` and
  {forward}`TauCeti.AlmostComplexStructure.bilin_eq_zero_of_finrank_eq_two`: in real dimension at
  most two, a bilinear map vanishing on every $`(v, v)` and $`(v, J v)` is zero.
* {forward}`TauCeti.AlmostComplexStructure.bilin_apply_apply_eq_of_finrank_le_two`: in real
  dimension at most two, $`J` preserves every alternating bilinear map.
* {forward}`TauCeti.AlmostComplexStructure.finrank_eq_complexFinrank_of_isMaximalTotallyReal`: a
  maximal totally real subspace has real dimension equal to the complex dimension of the ambient
  space. This is the statement that the totally real tori $`T_{\alpha}`, $`T_{\beta}` in the
  symmetric product $`\operatorname{Sym}^g(\Sigma)` of a Heegaard surface are $`g`-dimensional.

The conventions follow McDuff--Salamon, _J-holomorphic Curves and Symplectic Topology_,
Section 2.1.
-/

public section

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace AlmostComplexStructure

/-- The complex dimension of {lean}`V` with respect to an almost complex structure {lean}`J`: the
$`\mathbb{C}`-dimension of {lean}`V` under the complex module structure induced by {lean}`J`
({name}`AlmostComplexStructure.complexModule`). -/
@[expose] noncomputable def complexFinrank (J : AlmostComplexStructure V) : ℕ :=
  letI := J.complexModule
  Module.finrank ℂ V

/-- The complex dimension of {lean}`J` is the $`\mathbb{C}`-dimension of {lean}`V` under the induced
complex structure. -/
@[simp]
lemma complexFinrank_def (J : AlmostComplexStructure V) :
    letI := J.complexModule
    J.complexFinrank = Module.finrank ℂ V :=
  rfl

/-- The real dimension of a module carrying an almost complex structure {lean}`J` is twice its
complex dimension:
$`\operatorname{finrank}(\mathbb{R}, V) = 2 \cdot \operatorname{complexFinrank}(J)`. This is the
tower law
$`\operatorname{finrank}(\mathbb{R}, V) = \operatorname{finrank}(\mathbb{R}, \mathbb{C}) \cdot \operatorname{finrank}(\mathbb{C}, V)`
together with $`\operatorname{finrank}(\mathbb{R}, \mathbb{C}) = 2`. -/
theorem finrank_real_eq_two_mul_complexFinrank (J : AlmostComplexStructure V) :
    Module.finrank ℝ V = 2 * J.complexFinrank := by
  let := J.complexModule
  let := J.complexModule_isScalarTower
  rw [J.complexFinrank_def]
  exact finrank_real_eq_two_mul_finrank_complex

/-- If $`\operatorname{finrank}(\mathbb{R}, V) = 2 \cdot \operatorname{finrank}(\mathbb{C}, G)` for
a finite-dimensional complex vector space {lean}`G`, the almost complex structure {lean}`J` is the
transport of multiplication by $`i` on {lean}`G` by a real linear isomorphism: $`(V, J)` and
{lean}`G` are isomorphic complex vector spaces. -/
theorem exists_linearEquiv_I_smul [FiniteDimensional ℝ V] (J : AlmostComplexStructure V)
    {G : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
    [FiniteDimensional ℂ G] (hG : Module.finrank ℝ V = 2 * Module.finrank ℂ G) :
    ∃ φ : G ≃ₗ[ℝ] V, ∀ z, φ (Complex.I • z) = J (φ z) := by
  let := J.complexModule
  have := J.complexModule_isScalarTower
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  have hrank : Module.finrank ℂ G = Module.finrank ℂ V := by
    have := J.finrank_real_eq_two_mul_complexFinrank
    rw [J.complexFinrank_def] at this
    omega
  let ψ : G ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq G V hrank
  exact ⟨ψ.restrictScalars ℝ, fun z ↦ by
    simpa only [LinearEquiv.restrictScalars_apply, map_smul] using J.complexModule_I_smul (ψ z)⟩

/-- *Conjugations exist.* A complex structure {lean}`J` on a finite-dimensional real vector space
admits a _conjugation_: a real-linear involution $`K` that anticommutes with {lean}`J`, such as
coordinatewise complex conjugation under an identification of $`(V, J)` with $`\mathbb{C}^n`. -/
theorem exists_conjugation [FiniteDimensional ℝ V] (J : AlmostComplexStructure V) :
    ∃ K : V ≃ₗ[ℝ] V, (∀ v, K (K v) = v) ∧ ∀ v, K (J v) = -J (K v) := by
  obtain ⟨φ, hφ⟩ := J.exists_linearEquiv_I_smul (G := Fin J.complexFinrank → ℂ) (by
    rw [Module.finrank_fin_fun, J.finrank_real_eq_two_mul_complexFinrank])
  let c : (Fin J.complexFinrank → ℂ) →ₗ[ℝ] (Fin J.complexFinrank → ℂ) :=
    { toFun := fun z i ↦ star (z i)
      map_add' := fun z w ↦ funext fun i ↦ star_add (z i) (w i)
      map_smul' := fun r z ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, star_smul, star_trivial, RingHom.id_apply] }
  have hc : Function.Involutive c := fun z ↦ by
    ext i
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, Complex.star_def, Complex.conj_conj]
  have hcI (z : Fin J.complexFinrank → ℂ) : c (Complex.I • z) = -(Complex.I • c z) := by
    ext i
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Complex.star_def, map_mul, Complex.conj_I]
    ring
  refine ⟨φ.symm.trans ((LinearEquiv.ofInvolutive c hc).trans φ), fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.coe_ofInvolutive, hc (φ.symm v), LinearEquiv.apply_symm_apply]
  obtain ⟨z, rfl⟩ := φ.surjective v
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ← hφ,
    LinearEquiv.coe_ofInvolutive, hcI, map_neg]

/-- The real dimension of a module carrying an almost complex structure is even
({name}`Module.End.even_finrank_of_mul_self_eq_neg_one`, since $`-1` is not a square in
$`\mathbb{R}`). -/
theorem even_finrank_real (J : AlmostComplexStructure V) :
    Even (Module.finrank ℝ V) :=
  Module.End.even_finrank_of_mul_self_eq_neg_one not_isSquare_neg_one
    (by simpa [Module.End.mul_eq_comp, Module.End.one_eq_id] using J.square_neg)

/-- A real subspace invariant under an almost complex structure has even real dimension: {lean}`J`
restricts to an almost complex structure on it. -/
theorem even_finrank_of_forall_mem (J : AlmostComplexStructure V) {p : Submodule ℝ V}
    (hp : ∀ v ∈ p, J v ∈ p) : Even (Module.finrank ℝ p) :=
  even_finrank_real
    { toLinearMap := J.toLinearMap.restrict hp
      square_neg := by ext v; simp }

/-- If an endomorphism {lean}`f` anticommutes with an almost complex structure {lean}`J`, then its
generalized $`0`-eigenspaces, in particular its kernel, are {lean}`J`-invariant and therefore have
even real dimension. -/
theorem even_finrank_genEigenspace_zero_of_anticommute (J : AlmostComplexStructure V)
    {f : Module.End ℝ V} (h : f * J.toLinearMap + J.toLinearMap * f = 0) (k : ℕ∞) :
    Even (Module.finrank ℝ (f.genEigenspace 0 k)) :=
  J.even_finrank_of_forall_mem fun _ hv ↦ by
    simpa using Module.End.mapsTo_genEigenspace_neg_of_anticommute h 0 k hv

/-- A maximal totally real subspace {lean}`L` of an almost complex module has real dimension equal
to the complex dimension of the ambient module: {lean}`L` is "half-dimensional". (An
infinite-dimensional module has both dimensions $`0`, since {lean}`L` and $`J L` span it.)

For a Heegaard diagram of genus $`g`, this is the statement that the totally real tori
$`T_{\alpha}`, $`T_{\beta}` are $`g`-dimensional inside the $`g`-complex-dimensional symmetric
product $`\operatorname{Sym}^g(\Sigma)` (Ozsváth--Szabó,
[arXiv:math/0101206](https://arxiv.org/abs/math/0101206), Section 2). -/
theorem finrank_eq_complexFinrank_of_isMaximalTotallyReal
    {J : AlmostComplexStructure V} {L : Submodule ℝ V}
    (hL : IsMaximalTotallyReal J.toLinearMap L) :
    Module.finrank ℝ L = J.complexFinrank := by
  have h := hL.two_mul_finrank_eq (J.injective.comp L.subtype_injective)
  have h' := J.finrank_real_eq_two_mul_complexFinrank
  omega

/-- An odd-dimensional real module admits no almost complex structure. -/
theorem isEmpty_of_odd_finrank (h : Odd (Module.finrank ℝ V)) :
    IsEmpty (AlmostComplexStructure V) :=
  ⟨fun J => (Nat.not_odd_iff_even.mpr J.even_finrank_real) h⟩

/-- On a two-dimensional real module carrying an almost complex structure {lean}`J`, every nonzero
vector {lean}`v` and its image {lean}`J v` span the module. -/
theorem span_pair_eq_top_of_finrank_eq_two (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 2) {v : V} (hv : v ≠ 0) :
    Submodule.span ℝ {v, J v} = ⊤ := by
  simpa [Matrix.range_cons_cons_empty, Set.pair_comm] using
    (J.linearIndependent_pair hv).span_eq_top_of_card_eq_finrank (by simpa using hV.symm)

/-- A nonzero real covector on a complex line is nonzero on the complex span of every
nonzero vector. -/
theorem sq_apply_add_sq_ne_zero_of_finrank_eq_two (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 2) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {v : V} (hv : v ≠ 0) : ℓ (J v) ^ 2 + ℓ v ^ 2 ≠ 0 := by
  intro h
  obtain ⟨hJv, hv'⟩ := sq_add_sq_eq_zero.1 h
  apply hℓ
  apply LinearMap.ext_on (J.span_pair_eq_top_of_finrank_eq_two hV hv)
  rintro w (rfl | rfl) <;> simp [hv', hJv]

/-- On a finite-dimensional real module of dimension at most two carrying an almost complex
structure {lean}`J`, every nonzero vector {lean}`v` and its image {lean}`J v` span the module. -/
theorem span_pair_eq_top_of_finrank_le_two [FiniteDimensional ℝ V] (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V ≤ 2) {v : V} (hv : v ≠ 0) :
    Submodule.span ℝ {v, J v} = ⊤ :=
  J.span_pair_eq_top_of_finrank_eq_two
    (hV.antisymm (by simpa using (J.linearIndependent_pair hv).fintype_card_le_finrank)) hv

/-- On a finite-dimensional real module of dimension at most two carrying an almost complex
structure {lean}`J`, any bilinear map vanishing on $`(v, v)` and $`(v, J v)` for every $`v` vanishes
identically. -/
theorem bilin_eq_zero_of_finrank_le_two [FiniteDimensional ℝ V] (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V ≤ 2) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hself : ∀ v, B v v = 0) (hJ : ∀ v, B v (J v) = 0) :
    B = 0 := by
  ext v w
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1
      ((J.span_pair_eq_top_of_finrank_le_two hV hv).symm ▸ Submodule.mem_top (x := w))
    simp [hself v, hJ v]

/-- *In real dimension at most two, an almost complex structure preserves every alternating
bilinear map.* If {lean}`B` is alternating, then {lean}`B (J v) (J w) = B v w`: the defect
{lean}`B (J v) (J w) - B v w` vanishes on $`(v, v)` and on {lean}`(v, J v)`, hence identically. -/
theorem bilin_apply_apply_eq_of_finrank_le_two [FiniteDimensional ℝ V]
    (J : AlmostComplexStructure V) (hV : Module.finrank ℝ V ≤ 2) {W : Type*} [AddCommGroup W]
    [Module ℝ W] {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hB : B.IsAlt) (v w : V) : B (J v) (J w) = B v w := by
  have h := J.bilin_eq_zero_of_finrank_le_two hV
    (B := B.compl₁₂ J.toLinearMap J.toLinearMap - B) (fun u ↦ by simp [hB.self_eq_zero])
    (fun u ↦ by simp [← hB.neg u (J u)])
  simpa [sub_eq_zero] using LinearMap.congr_fun₂ h v w

/-- On a two-dimensional real module carrying an almost complex structure {lean}`J`, any bilinear
map vanishing on $`(v, v)` and $`(v, J v)` for every $`v` vanishes identically. -/
theorem bilin_eq_zero_of_finrank_eq_two (J : AlmostComplexStructure V)
    (hV : Module.finrank ℝ V = 2) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hself : ∀ v, B v v = 0) (hJ : ∀ v, B v (J v) = 0) :
    B = 0 :=
  have := Module.finite_of_finrank_eq_succ hV
  J.bilin_eq_zero_of_finrank_le_two hV.le hself hJ

end AlmostComplexStructure

end TauCeti
