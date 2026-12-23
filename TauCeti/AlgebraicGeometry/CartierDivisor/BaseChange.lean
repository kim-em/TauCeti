/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.RingTheory.Localization.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K`-Cartier divisors and $`\mathbb{Q}`-Cartier Weil divisors

Let $`X` be an integral scheme and $`\operatorname{Div}(X)` its group of Cartier divisors. For a
commutative ring $`K`, write
$`\operatorname{Div}(X)_K = K \otimes_{\mathbb{Z}} \operatorname{Div}(X)`; the cases of interest are
$`\operatorname{Div}(X)_{\mathbb{Q}}` and $`\operatorname{Div}(X)_{\mathbb{R}}`, the
$`\mathbb{Q}`-Cartier and $`\mathbb{R}`-Cartier divisors. Two $`K`-Cartier divisors are
_$`K`-linearly equivalent_ when their difference is a $`K`-combination of principal divisors.

When $`X` is moreover Noetherian and normal, the Cartier-to-Weil map is injective
({name (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toWeilDivisorHom_injective)}`Scheme.CartierDivisor.toWeilDivisorHom_injective`),
and so is its extension
$`\operatorname{Div}(X)_{\mathbb{Q}} \longrightarrow \mathbb{Q} \otimes_{\mathbb{Z}} \operatorname{Weil}(X)`,
since $`\mathbb{Q}` is flat over $`\mathbb{Z}`. A Weil divisor $`D` with rational coefficients is
_$`\mathbb{Q}`-Cartier_ when $`r D` is the Weil divisor of a Cartier divisor $`A` for some integer
$`r \ge 1`; these form the range of that extension, a $`\mathbb{Q}`-subspace isomorphic to
$`\operatorname{Div}(X)_{\mathbb{Q}}`.

## Main declarations

* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.principalSubmodule)}`Scheme.CartierDivisor.principalSubmodule`
  of $`K` and $`X`: the $`K`-combinations of principal divisors;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.baseChangeToWeilDivisor)}`Scheme.CartierDivisor.baseChangeToWeilDivisor`
  of $`K` and $`X`: the Cartier-to-Weil map after extending scalars to $`K`, injective for flat $`K`
  ({forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.baseChangeToWeilDivisor_injective)}`Scheme.CartierDivisor.baseChangeToWeilDivisor_injective`);
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.qCartierSubmodule)}`Scheme.CartierDivisor.qCartierSubmodule`
  of $`X`: the $`\mathbb{Q}`-Cartier Weil divisors, characterized by
  {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.mem_qCartierSubmodule_iff)}`Scheme.CartierDivisor.mem_qCartierSubmodule_iff`;
* {forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.qCartierEquiv)}`Scheme.CartierDivisor.qCartierEquiv`
  of $`X`: the isomorphism $`\operatorname{Div}(X)_{\mathbb{Q}} \simeq_{\mathbb{Q}}`
  {forward_lean (ns := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor)}`qCartierSubmodule X`, which
  carries $`\mathbb{Q}`-combinations of principal Weil divisors back into
  $`\operatorname{principalSubmodule}(\mathbb{Q}, X)`
  ({forward (full := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.qCartierEquiv_symm_mem_principalSubmodule)}`Scheme.CartierDivisor.qCartierEquiv_symm_mem_principalSubmodule`).

## References

* R. Lazarsfeld, _Positivity in Algebraic Geometry I_, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 48, Springer, 2004, §1.3.A and §1.3.B: $`\mathbb{Q}`-divisors, $`\mathbb{R}`-divisors
  and $`\mathbb{R}`-linear equivalence.
* [The Stacks Project, Lemma 10.157.6](https://stacks.math.columbia.edu/tag/031T): a Noetherian
  normal domain is the intersection of its localizations at height-one primes, the input to the
  injectivity of the Cartier-to-Weil map.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

universe u

noncomputable section

variable (K : Type*) [CommRing K] {X : Scheme.{u}} [IsIntegral X]

variable (X) in
/-- The {lean}`K`-submodule of $`\operatorname{Div}(X)_K` spanned by the principal Cartier divisors.
Two {lean}`K`-Cartier divisors are *{lean}`K`-linearly equivalent* when their difference lies in it.
-/
def principalSubmodule : Submodule K (K ⊗[ℤ] CartierDivisor X) :=
  (principalSubgroup X).toIntSubmodule.baseChange K

/-- $`a \otimes D` is a {lean}`K`-combination of principal divisors when {lean}`D` is principal. -/
theorem tmul_mem_principalSubmodule (a : K) {D : CartierDivisor X}
    (hD : D ∈ principalSubgroup X) : a ⊗ₜ D ∈ principalSubmodule K X :=
  Submodule.tmul_mem_baseChange_of_mem (p := (principalSubgroup X).toIntSubmodule) a hD

/-- A {lean}`K`-submodule of $`\operatorname{Div}(X)_K` contains every {lean}`K`-combination of
principal divisors exactly when it contains $`1 \otimes D` for every principal Cartier divisor $`D`.
-/
theorem principalSubmodule_le_iff {p : Submodule K (K ⊗[ℤ] CartierDivisor X)} :
    principalSubmodule K X ≤ p ↔ ∀ D ∈ principalSubgroup X, (1 : K) ⊗ₜ D ∈ p :=
  Submodule.baseChange_le_iff_le_comap

section Weil

variable [IsNoetherian X]

variable (X) in
/-- The Cartier-to-Weil map $`\operatorname{Div}(X) \longrightarrow \operatorname{Weil}(X)` after
extending scalars to {lean}`K`. -/
def baseChangeToWeilDivisor : K ⊗[ℤ] CartierDivisor X →ₗ[K] K ⊗[ℤ] SchemeWeilDivisor X :=
  (toWeilDivisorHom (X := X)).toIntLinearMap.baseChange K

/-- The extended Cartier-to-Weil map sends $`a \otimes D` to $`a \otimes D_{\mathrm{Weil}}`. -/
@[simp]
lemma baseChangeToWeilDivisor_tmul (a : K) (D : CartierDivisor X) :
    baseChangeToWeilDivisor K X (a ⊗ₜ D) = a ⊗ₜ D.toWeilDivisor := by
  rw [baseChangeToWeilDivisor, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    toWeilDivisorHom_apply]

/-- If $`r D` is the Weil divisor of a Cartier divisor {lean}`A` with $`r \ne 0`, then {lean}`D` is
the image of $`r^{-1} \otimes A` under the extended Cartier-to-Weil map. -/
theorem baseChangeToWeilDivisor_inv_tmul {K : Type*} [Field K] {D : K ⊗[ℤ] SchemeWeilDivisor X}
    {r : K} (hr : r ≠ 0) {A : CartierDivisor X} (h : r • D = 1 ⊗ₜ A.toWeilDivisor) :
    baseChangeToWeilDivisor K X (r⁻¹ ⊗ₜ A) = D := by
  rw [baseChangeToWeilDivisor_tmul, ← mul_one r⁻¹, ← smul_eq_mul, ← smul_tmul', ← h,
    inv_smul_smul₀ hr]

variable (X) in
/-- The $`\mathbb{Q}`-subspace of *$`\mathbb{Q}`-Cartier Weil divisors*: the Weil divisors with
rational coefficients some positive multiple of which is the Weil divisor of a Cartier divisor
({forward}`Scheme.CartierDivisor.mem_qCartierSubmodule_iff`). -/
def qCartierSubmodule : Submodule ℚ (ℚ ⊗[ℤ] SchemeWeilDivisor X) :=
  LinearMap.range (baseChangeToWeilDivisor ℚ X)

/-- *$`\mathbb{Q}`-Cartier Weil divisors.* A Weil divisor {lean}`D` with rational coefficients is
$`\mathbb{Q}`-Cartier exactly when $`r D` is the Weil divisor of a Cartier divisor $`A` for some
integer $`r \ge 1`. -/
theorem mem_qCartierSubmodule_iff {D : ℚ ⊗[ℤ] SchemeWeilDivisor X} :
    D ∈ qCartierSubmodule X ↔
      ∃ r : ℕ, 0 < r ∧ ∃ A : CartierDivisor X, (r : ℚ) • D = 1 ⊗ₜ A.toWeilDivisor := by
  rw [qCartierSubmodule, LinearMap.mem_range]
  refine ⟨?_, fun ⟨r, hr, A, h⟩ ↦
    ⟨_, baseChangeToWeilDivisor_inv_tmul (Nat.cast_ne_zero.mpr hr.ne') h⟩⟩
  rintro ⟨E, rfl⟩
  obtain ⟨n, A, hn, rfl⟩ := TensorProduct.exists_eq_inv_natCast_tmul E
  refine ⟨n, Nat.pos_of_ne_zero hn, A, ?_⟩
  rw [baseChangeToWeilDivisor_tmul, smul_tmul', smul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]

variable (X) in
/-- Every {lean}`K`-combination of principal Weil divisors is the image of a {lean}`K`-combination
of principal Cartier divisors under the extended Cartier-to-Weil map. -/
theorem baseChange_principalSubgroup_le_map_principalSubmodule :
    (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup.toIntSubmodule.baseChange K ≤
      (principalSubmodule K X).map (baseChangeToWeilDivisor K X) := by
  refine Submodule.baseChange_le_iff_le_comap.mpr fun w hw ↦ ?_
  obtain ⟨g, rfl⟩ := (WeilDivisor.OrderSystem.mem_principalSubgroup _).mp hw
  refine ⟨1 ⊗ₜ principalCartierDivisor X g.toMul,
    tmul_mem_principalSubmodule K 1 (mem_principalSubgroup.mpr ⟨_, rfl⟩), ?_⟩
  rw [baseChangeToWeilDivisor_tmul, toWeilDivisor_principalCartierDivisor, mk_apply]

variable [IsNormalScheme X]

/-- On a Noetherian normal integral scheme, the Cartier-to-Weil map stays injective after extending
scalars to a flat $`\mathbb{Z}`-algebra {lean}`K`, such as $`\mathbb{Q}` or $`\mathbb{R}`. -/
theorem baseChangeToWeilDivisor_injective [Module.Flat ℤ K] :
    Function.Injective (baseChangeToWeilDivisor K X) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ toWeilDivisorHom_injective

variable (X) in
/-- On a Noetherian normal integral scheme, $`\operatorname{Div}(X)_{\mathbb{Q}}` is isomorphic to
the $`\mathbb{Q}`-Cartier Weil divisors through the Cartier-to-Weil map. -/
def qCartierEquiv : (ℚ ⊗[ℤ] CartierDivisor X) ≃ₗ[ℚ] qCartierSubmodule X :=
  LinearEquiv.ofInjective _ (baseChangeToWeilDivisor_injective ℚ)

/-- The isomorphism $`\operatorname{Div}(X)_{\mathbb{Q}} \simeq_{\mathbb{Q}}`
{forward_lean (ns := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor)}`qCartierSubmodule X` is the
extended Cartier-to-Weil map. -/
@[simp]
lemma coe_qCartierEquiv_apply (E : ℚ ⊗[ℤ] CartierDivisor X) :
    (qCartierEquiv X E : ℚ ⊗[ℤ] SchemeWeilDivisor X) = baseChangeToWeilDivisor ℚ X E :=
  LinearEquiv.ofInjective_apply _ E

/-- A $`\mathbb{Q}`-Cartier Weil divisor that is a $`\mathbb{Q}`-combination of principal Weil
divisors comes from a $`\mathbb{Q}`-combination of principal Cartier divisors. -/
theorem qCartierEquiv_symm_mem_principalSubmodule {D : qCartierSubmodule X}
    (h : (D : ℚ ⊗[ℤ] SchemeWeilDivisor X) ∈
      (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup.toIntSubmodule.baseChange ℚ) :
    (qCartierEquiv X).symm D ∈ principalSubmodule ℚ X := by
  obtain ⟨E, hE, hED⟩ := baseChange_principalSubgroup_le_map_principalSubmodule ℚ X h
  rwa [(qCartierEquiv X).symm_apply_eq.mpr
    (Subtype.ext ((coe_qCartierEquiv_apply E).trans hED)).symm]

end Weil

end

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
