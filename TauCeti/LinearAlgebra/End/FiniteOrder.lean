/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.Analysis.RCLike.Sum
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import TauCeti.LinearAlgebra.Trace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphisms of finite order

An endomorphism $`f` with $`f^n = 1` is annihilated by $`X^n - 1`. Two consequences are recorded
here: every eigenvalue of $`f` is an $`n`-th root of unity when the module is torsion-free over an
integral domain, and so is every root of its characteristic polynomial when the module is moreover
finite and free; and if $`n` is invertible in the coefficient field then $`f` is semisimple, because
$`X^n - 1` is then squarefree.

If $`f^a = f^b` with $`a \ne b`, then $`f` is integral over any ring $`R` below $`k`, and so is its
trace. Finite order is the case $`b = 0`: the trace of an endomorphism of finite order is an
algebraic integer over *any* field.

Over an algebraically closed field semisimplicity is diagonalizability, so the eigenspaces of such
an $`f` decompose the space. Every power of $`f` acts on the $`\mu`-eigenspace as the scalar
$`\mu^m`, which turns the trace of $`f^m` into the sum $`\sum_{\mu} \dim(V_\mu) \cdot \mu^m` over
the eigenvalues.

Over an algebraically closed field in which the order $`n` is invertible, the eigenvalues of $`f`
determine its order: $`X^n - 1` is separable, so the eigenspaces span the space, in any dimension,
and $`f^m = 1` as soon as every eigenvalue is an $`m`-th root of unity. In particular every
prime power dividing the order of $`f` divides the order of some eigenvalue.

Without semisimplicity the trace of $`f^m` is still the sum of $`\mu^m` over the roots $`\mu` of the
characteristic polynomial of $`f`, counted with multiplicity
({name}`Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits`). That sum is what makes the trace
transform predictably under a ring endomorphism $`\sigma` of the coefficient field: the
multiplicities are natural numbers and so are fixed by $`\sigma`, so if $`\sigma` raises every
$`n`-th root of unity to the $`j`-th power then $`\sigma(tr f) = tr(f^j)`, whether or not $`n` is
invertible in the field. Over $`\mathbb{C}` complex conjugation is such a $`\sigma`, with
$`j = n - 1`, since it sends a root of unity $`\mu` to $`\mu^{-1} = \mu^{n - 1}`; that instance is
the source of $`\operatorname{conj}(\chi(g)) = \chi(g^{-1})` for characters of complex
representations.

The results are stated in the {name}`Module.End` namespace, so they are available through dot
notation on endomorphisms.

## Main results

* {forward}`Module.End.exists_int_eq_mul_of_hasEigenvalue_of_pow_eq_one`: an eigenvalue
  $`\exp(2 \pi i r)` of an endomorphism satisfying $`M^n = 1` gives an integer $`n \cdot r`,
  including $`n = 0`, without a finite-dimensionality or semisimplicity hypothesis.
* {forward}`Module.End.pow_eq_one_of_hasEigenvalue`: for a torsion-free module over an integral
  domain, the eigenvalues of an endomorphism of finite order $`n` are $`n`-th roots of unity.
* {forward}`Module.End.pow_eq_one_of_isRoot_charpoly`: for a finite free module over an integral
  domain, the roots of the characteristic polynomial of an endomorphism of finite order $`n` are
  $`n`-th roots of unity.
* {forward}`Module.End.isSemisimple_of_pow_eq_one`: an endomorphism of finite order $`n`, with $`n`
  invertible in the field, is semisimple.
* {forward}`Module.End.pow_eq_one_of_forall_hasEigenvalue`: over an algebraically closed field, an
  endomorphism of invertible finite order whose eigenvalues are all $`m`-th roots of unity satisfies
  $`f^m = 1`.
* {forward}`Module.End.exists_hasEigenvalue_pow_dvd_orderOf`: over an algebraically closed field,
  every prime power dividing the invertible order of an endomorphism divides the order of one of its
  eigenvalues.
* {forward}`Module.End.isIntegral_trace_of_pow_eq_one`: over any field, the trace of an endomorphism
  of finite order is integral over $`\mathbb{Z}`.
* {forward}`Module.End.isIntegral_trace_of_pow_eq_pow`: an endomorphism with two equal distinct
  powers has trace integral over every ring below the field.
* {forward}`Module.End.trace_pow_eq_sum_eigenvalue_pow`: over an algebraically closed field, the
  trace of $`f^m` is the sum of the $`m`-th powers of the eigenvalues of $`f`, weighted by the
  dimensions of the eigenspaces.
* {forward}`Module.End.map_trace_eq_trace_pow`: over an algebraically closed field, a ring
  endomorphism raising every $`n`-th root of unity to the $`j`-th power sends the trace of an
  endomorphism of finite order $`n` to the trace of its $`j`-th power, with no condition on the
  characteristic.
* {forward}`Module.End.conj_trace_eq_trace_pow_sub_one`: over $`\mathbb{C}`, the conjugate of the
  trace of an endomorphism of finite order $`n` is the trace of its inverse $`f^{n - 1}`.
* {forward}`Module.End.exists_eq_smul_of_norm_trace_eq_finrank`: over $`\mathbb{C}`, an endomorphism
  of finite order whose trace has absolute value the dimension *is a scalar*, the scalar being a
  root of unity. The trace is the sum of $`\operatorname{finrank}(\mathbb{C}, V)` many roots of
  unity, so that absolute value is the largest it can take, and it is attained only when the
  eigenvalues all coincide.
* {forward}`Module.End.trace_eq_finrank_iff`: over $`\mathbb{C}`, an endomorphism of finite order
  has trace equal to the dimension *exactly when it is the identity*. The trace is the sum of
  $`\operatorname{finrank}(\mathbb{C}, V)` many roots of unity, each of real part at most $`1`, so
  the value $`\operatorname{finrank}(\mathbb{C}, V)` is attained only when every eigenvalue is $`1`,
  and such a diagonalizable endomorphism is the identity. The statement holds over any field of
  characteristic zero; $`\mathbb{C}` is where this proof and its consumers live, the descent along
  an embedding of the cyclotomic field generated by the eigenvalues not being carried out here.
-/

public section

open Module Polynomial

universe u w

namespace Module.End

section CommRing

variable {R : Type u} {M : Type w} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every power of {lean}`f` maps each eigenspace of {lean}`f` to itself. -/
theorem mapsTo_pow_eigenspace (f : End R M) (μ : R) (m : ℕ) :
    Set.MapsTo (f ^ m) (f.eigenspace μ) (f.eigenspace μ) :=
  mapsTo_genEigenspace_of_comm (Commute.self_pow f m) μ 1

variable [IsDomain R]

/-- Every eigenvalue of an endomorphism {lean}`f` with $`f^n = 1` is an {lean}`n`-th root of unity.
-/
theorem pow_eq_one_of_hasEigenvalue [IsTorsionFree R M] {f : End R M} {n : ℕ} (hf : f ^ n = 1)
    {μ : R} (hμ : f.HasEigenvalue μ) : μ ^ n = 1 := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have h := hx.pow_apply n
  rw [hf, one_apply_eq_self] at h
  exact smul_left_injective R hx.2 (h.symm.trans (one_smul R x).symm)

/-- Every root of the characteristic polynomial of an endomorphism {lean}`f` with $`f^n = 1` is an
{lean}`n`-th root of unity. -/
theorem pow_eq_one_of_isRoot_charpoly [Module.Free R M] [Module.Finite R M] {f : End R M} {n : ℕ}
    (hf : f ^ n = 1) {μ : R} (hμ : f.charpoly.IsRoot μ) : μ ^ n = 1 :=
  pow_eq_one_of_hasEigenvalue hf ((f.hasEigenvalue_iff_isRoot_charpoly μ).2 hμ)

/-- Every characteristic root of a finite-order endomorphism is a root of unity. -/
theorem isOfFinOrder_of_isRoot_charpoly [Module.Free R M] [Module.Finite R M] {f : End R M}
    (hf : IsOfFinOrder f) {μ : R} (hμ : f.charpoly.IsRoot μ) : IsOfFinOrder μ := by
  obtain ⟨n, hn, h⟩ := hf.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, pow_eq_one_of_isRoot_charpoly h hμ⟩

end CommRing

variable {k : Type u} {V : Type w} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
/-- *An endomorphism with two equal distinct powers has integral trace*: if $`f^a = f^b` with
$`a \ne b`, then the trace of {lean}`f` is integral over every ring {lean}`R` below {lean}`k`. If
{lean}`V` is not finite-dimensional, {name}`LinearMap.trace` is $`0` by convention, so the statement
holds trivially. -/
theorem isIntegral_trace_of_pow_eq_pow {R : Type*} [CommRing R] [Algebra R k] {f : End k V}
    {a b : ℕ} (hab : a ≠ b) (h : f ^ a = f ^ b) : IsIntegral R (LinearMap.trace k V f) := by
  by_cases hfin : Module.Finite k V
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin, LinearMap.zero_apply]
    exact isIntegral_zero
  wlog hlt : a < b generalizing a b
  · exact this hab.symm h.symm (hab.lt_or_gt.resolve_left hlt)
  -- The matrix of `f` is killed by the monic polynomial `X ^ b - X ^ a` over `R`.
  have : Nontrivial R := (algebraMap R k).domain_nontrivial
  let bs := Module.Free.chooseBasis k V
  have hM : IsIntegral R (LinearMap.toMatrixAlgEquiv bs f) := by
    refine ⟨X ^ b - X ^ a, monic_X_pow_sub (by rw [degree_X_pow]; exact_mod_cast hlt), ?_⟩
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, ← map_pow, h]
  rw [LinearMap.trace_eq_matrix_trace k bs]
  exact Matrix.isIntegral_trace hM

omit [FiniteDimensional k V] in
/-- *The trace of an endomorphism of finite order is an algebraic integer*, over an arbitrary
field: if $`f^n = 1` with $`n \ne 0`, then the trace of {lean}`f` is integral over $`\mathbb{Z}`. -/
theorem isIntegral_trace_of_pow_eq_one {f : End k V} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) :
    IsIntegral ℤ (LinearMap.trace k V f) :=
  isIntegral_trace_of_pow_eq_pow hn (by rwa [pow_zero])

omit [FiniteDimensional k V] in
/-- An endomorphism {lean}`f` with $`f^n = 1` for some {lean}`n` invertible in {lean}`k` is
semisimple, because it is annihilated by the squarefree polynomial $`X^n - 1`. -/
theorem isSemisimple_of_pow_eq_one {f : End k V} {n : ℕ} (hn : (n : k) ≠ 0) (hf : f ^ n = 1) :
    f.IsSemisimple := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ n - 1) ?_ ?_
  · simpa using (Polynomial.separable_X_pow_sub_C (1 : k) hn one_ne_zero).squarefree
  · simp [hf]

section Eigenspace

variable {f : End k V} {n : ℕ}

omit [FiniteDimensional k V] in
/-- The trace of $`f^m` on the {lean}`μ`-eigenspace of {lean}`f` is
{lean}`finrank k (f.eigenspace μ) * μ ^ m`, because $`f^m` acts there as the scalar $`\mu^m`. If the
eigenspace is not finite-dimensional, both {name}`LinearMap.trace` and {name}`finrank` are $`0` by
convention, so both sides vanish. -/
theorem trace_pow_restrict_eigenspace (f : End k V) (μ : k) (m : ℕ) :
    LinearMap.trace k _ ((f ^ m).restrict (mapsTo_pow_eigenspace f μ m)) =
      (finrank k (f.eigenspace μ) : k) * μ ^ m := by
  by_cases hfin : Module.Finite k (f.eigenspace μ)
  swap
  · simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin, Module.finrank_of_not_finite hfin]
  have hrestrict : (f ^ m).restrict (mapsTo_pow_eigenspace f μ m) = μ ^ m • LinearMap.id := by
    ext x
    refine (LinearMap.coe_restrict_apply _ x).trans ?_
    simpa using End.aeval_apply_of_mem_apply_eq_smul (p := X ^ m)
        (End.mem_eigenspace_iff.1 x.property)
  rw [hrestrict, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

variable [IsAlgClosed k]

/-- *The eigenspaces of an endomorphism of finite order decompose the space*, {lean}`n` being
invertible in the algebraically closed field {lean}`k`: such an {lean}`f` is semisimple, hence
diagonalizable. -/
theorem isInternal_eigenspace_of_pow_eq_one [DecidableEq k] (hn : (n : k) ≠ 0) (hf : f ^ n = 1) :
    DirectSum.IsInternal f.eigenspace :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep
    (isSemisimple_of_pow_eq_one hn hf).iSup_eigenspace_eq_top

/-- *The trace of a power of an endomorphism of finite order is the weighted sum of the powers of
its eigenvalues*: $`\operatorname{tr}(f^m) = \sum_{\mu} \dim(V_\mu) \cdot \mu^m`, the sum being over
the eigenvalues of {lean}`f`. The hypothesis $`(n : k) \ne 0` makes {lean}`f` diagonalizable, so
that the eigenspaces already exhaust the space. -/
theorem trace_pow_eq_sum_eigenvalue_pow (hn : (n : k) ≠ 0) (hf : f ^ n = 1) (m : ℕ) :
    LinearMap.trace k V (f ^ m) =
      ∑ μ ∈ (End.finite_hasEigenvalue f).toFinset, (finrank k (f.eigenspace μ) : k) * μ ^ m := by
  classical
  rw [LinearMap.trace_eq_sum_trace_restrict' (isInternal_eigenspace_of_pow_eq_one hn hf)
    (End.finite_hasEigenvalue f) (mapsTo_pow_eigenspace f · m)]
  exact Finset.sum_congr rfl fun μ _ => trace_pow_restrict_eigenspace f μ m

omit [FiniteDimensional k V] in
/-- *A ring endomorphism raising the roots of unity to the {lean}`j`-th power raises an endomorphism
of finite order to the {lean}`j`-th power, as far as the trace can see*: if $`f^n = 1` and
$`\sigma \mu = \mu^j` for every {lean}`n`-th root of unity $`\mu`, then $`\sigma(tr f) = tr(f^j)`.
For finite-dimensional {lean}`V`, both sides are the sum of $`\mu^j` over the roots $`\mu` of the
characteristic polynomial of {lean}`f`, counted with multiplicity, and those roots are {lean}`n`-th
roots of unity. If {lean}`V` is not finite-dimensional, {name}`LinearMap.trace` is $`0` by
convention, so both sides are $`0`. -/
theorem map_trace_eq_trace_pow {j : ℕ} (hf : f ^ n = 1) (σ : k →+* k)
    (hσ : ∀ μ : k, μ ^ n = 1 → σ μ = μ ^ j) :
    σ (LinearMap.trace k V f) = LinearMap.trace k V (f ^ j) := by
  by_cases hfin : Module.Finite k V
  swap
  · simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hfin]
  classical
  let b := Module.Free.chooseBasis k V
  have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits (LinearMap.toMatrix b b f).charpoly) (X ^ j)
  rw [aeval_X_pow, LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace,
    LinearMap.charpoly_toMatrix] at h
  rw [h, Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun μ hμ ↦ ?_)
  simp [hσ μ (pow_eq_one_of_isRoot_charpoly hf (isRoot_of_mem_roots hμ))]

end Eigenspace

section Order

variable [IsAlgClosed k]

omit [FiniteDimensional k V] in
/-- *The order is read off from the eigenvalues.* If $`f^n = 1` with {lean}`n` invertible in an
algebraically closed field {lean}`k`, and every eigenvalue of {lean}`f` is an {lean}`m`-th root of
unity, then $`f^m = 1`. The space may be infinite-dimensional. -/
theorem pow_eq_one_of_forall_hasEigenvalue {f : End k V} {n m : ℕ} (hn : (n : k) ≠ 0)
    (hf : f ^ n = 1) (h : ∀ μ, f.HasEigenvalue μ → μ ^ m = 1) : f ^ m = 1 := by
  -- `X ^ n - 1` is separable and splits, so the eigenspaces span.
  have htop : ⨆ μ : k, f.eigenspace μ = ⊤ :=
    iSup_eigenspace_eq_top_of_aeval_eq_zero (IsAlgClosed.splits _)
      (X_pow_sub_one_separable_iff.2 hn) (by simp [hf])
  have hm : aeval f (X ^ m - 1 : k[X]) = 0 :=
    (aeval_eq_zero_iff_of_iSup_eigenspace_eq_top htop).2 fun μ hμ ↦ by
      simp [IsRoot.def, h μ hμ]
  rwa [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hm

omit [FiniteDimensional k V] in
/-- If an endomorphism {lean}`f` has finite order invertible in an algebraically closed field
{lean}`k` and $`p^j` divides that order, for a prime {lean}`p` and $`j > 0`, then the order of some
eigenvalue of {lean}`f` is divisible by $`p^j`. The space may be infinite-dimensional. -/
theorem exists_hasEigenvalue_pow_dvd_orderOf {f : End k V} (hn : (orderOf f : k) ≠ 0) {p j : ℕ}
    (hp : p.Prime) (hj : 0 < j) (hpj : p ^ j ∣ orderOf f) :
    ∃ μ, f.HasEigenvalue μ ∧ p ^ j ∣ orderOf μ := by
  by_contra! H
  have hn0 : orderOf f ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  have hpn : p ∣ orderOf f := (dvd_pow_self p hj.ne').trans hpj
  -- Every eigenvalue is an `orderOf f / p`-th root of unity, so `f ^ (orderOf f / p) = 1`.
  have h := pow_eq_one_of_forall_hasEigenvalue (m := orderOf f / p) hn (pow_orderOf_eq_one f)
    fun μ hμ ↦ by
      have hd := orderOf_dvd_of_pow_eq_one (pow_eq_one_of_hasEigenvalue (pow_orderOf_eq_one f) hμ)
      exact orderOf_dvd_iff_pow_eq_one.1 ((hp.dvd_div_prime_iff_not_ordProj_dvd hn0 hpn hd).2
        fun hfull ↦ H μ hμ (((hp.pow_dvd_iff_dvd_ordProj hn0).1 hpj).trans hfull))
  exact (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt).not_ge (Nat.le_of_dvd
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos) (orderOf_dvd_of_pow_eq_one h))

end Order

section Complex

variable {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- *Complex conjugation of the trace inverts the endomorphism.* If $`f^n = 1` with $`n \ne 0`, then
the conjugate of the trace of {lean}`f` is the trace of its inverse $`f^{n - 1}`. For
finite-dimensional {lean}`V`, the eigenvalues of {lean}`f` are {lean}`n`-th roots of unity, and
conjugation inverts those. If {lean}`V` is not finite-dimensional, {name}`LinearMap.trace` is $`0`
by convention, so both sides are $`0`. -/
theorem conj_trace_eq_trace_pow_sub_one {f : End ℂ V} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) :
    (starRingEnd ℂ) (LinearMap.trace ℂ V f) = LinearMap.trace ℂ V (f ^ (n - 1)) :=
  map_trace_eq_trace_pow hf (starRingEnd ℂ) fun μ hμ => by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hμ hn)]
    exact inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), hμ])

/-- *An endomorphism of finite order whose trace has the largest possible absolute value is a
scalar.* The eigenvalues of {lean}`f` are {lean}`n`-th roots of unity and the trace is their sum,
weighted by the dimensions of the eigenspaces, which add up to {lean}`finrank ℂ V`. A sum of
{lean}`finrank ℂ V` many unit vectors of $`\mathbb{C}` has absolute value {lean}`finrank ℂ V` only
when they all point the same way, so every eigenvalue equals the common phase $`\mu`; {lean}`f` is
diagonalizable, so it is $`\mu` times the identity.

The bound itself, $`\|\operatorname{tr}(f)\| \le \operatorname{finrank}(\mathbb{C}, V)`, is the
triangle inequality; {forward}`Module.End.eq_one_of_trace_eq_finrank` is the case $`\mu = 1`, where
the trace attains the bound at the positive real value {lean}`finrank ℂ V`. -/
theorem exists_eq_smul_of_norm_trace_eq_finrank {f : End ℂ V} {n : ℕ}
    (hn : n ≠ 0) (hf : f ^ n = 1)
    (h : ‖LinearMap.trace ℂ V f‖ = (finrank ℂ V : ℝ)) : ∃ μ : ℂ, μ ^ n = 1 ∧ f = μ • 1 := by
  classical
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rcases Nat.eq_zero_or_pos (finrank ℂ V) with hV | hV
  · have : Subsingleton V := Module.finrank_zero_iff.1 hV
    exact ⟨1, one_pow n, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  set E := (End.finite_hasEigenvalue f).toFinset
  have hdim : ∑ μ ∈ E, (finrank ℂ (f.eigenspace μ) : ℂ) = (finrank ℂ V : ℂ) := by
    simpa using (trace_pow_eq_sum_eigenvalue_pow hn' hf 0).symm
  have htrace : ∑ μ ∈ E, (finrank ℂ (f.eigenspace μ) : ℂ) * μ = LinearMap.trace ℂ V f := by
    simpa using (trace_pow_eq_sum_eigenvalue_pow hn' hf 1).symm
  have hNne : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hV.ne'
  -- the common phase of the eigenvalues
  set μ₀ : ℂ := LinearMap.trace ℂ V f / (finrank ℂ V : ℂ) with hμ₀def
  have htμ₀ : LinearMap.trace ℂ V f = μ₀ * (finrank ℂ V : ℂ) := by
    rw [hμ₀def, div_mul_cancel₀ _ hNne]
  have hnormμ₀ : ‖μ₀‖ = 1 := by
    rw [hμ₀def, norm_div, h, Complex.norm_natCast]
    exact div_self (Nat.cast_ne_zero.2 hV.ne')
  have hall : ∀ μ ∈ E, μ = μ₀ :=
    Complex.eq_of_sum_mul_eq_of_norm_eq_one (z := id)
      (d := fun μ => (finrank ℂ (f.eigenspace μ) : ℝ)) hnormμ₀
      (fun μ hμ => by
        have := hasEigenvalue_iff.1 ((End.finite_hasEigenvalue f).mem_toFinset.1 hμ)
        exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (by simpa [Submodule.finrank_eq_zero] using this)))
      (fun μ hμ => Complex.norm_eq_one_of_pow_eq_one
        (pow_eq_one_of_hasEigenvalue hf ((End.finite_hasEigenvalue f).mem_toFinset.1 hμ)) hn)
      (by simpa only [Complex.ofReal_natCast, id, hdim] using htrace.trans htμ₀)
  have hEne : E.Nonempty := by
    rcases Finset.eq_empty_or_nonempty E with hEmp | hne
    · rw [hEmp, Finset.sum_empty] at hdim
      exact absurd hdim.symm hNne
    · exact hne
  obtain ⟨ν, hν⟩ := hEne
  have hμ₀E : μ₀ ∈ E := by rw [← hall ν hν]; exact hν
  refine ⟨μ₀,
    pow_eq_one_of_hasEigenvalue hf ((End.finite_hasEigenvalue f).mem_toFinset.1 hμ₀E), ?_⟩
  -- `f - μ₀` is semisimple with every eigenvalue `0`, hence zero
  have hss : (f - μ₀ • (1 : End ℂ V)).IsSemisimple := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (End.isSemisimple_sub_algebraMap_iff (μ := μ₀)).2 (isSemisimple_of_pow_eq_one hn' hf)
  refine sub_eq_zero.1 (hss.eq_zero_iff_forall_eigenvalue.2 fun μ hμ => ?_)
  -- `End.hasEigenvalue_sub_iff` shifts the eigenvalues of `f - c • LinearMap.id` by `c`, so the
  -- subtracted scalar has to be written as that scalar action before it applies
  have hid : (f - μ₀ • (1 : End ℂ V)) = f - μ₀ • LinearMap.id := by rw [End.one_eq_id]
  rw [hid, End.hasEigenvalue_sub_iff] at hμ
  have := hall (μ + μ₀) ((End.finite_hasEigenvalue f).mem_toFinset.2 hμ)
  linear_combination this

/-- *An endomorphism of finite order with trace the dimension is the identity.* The trace attains
the largest absolute value it can, so {lean}`f` is a scalar
({name}`Module.End.exists_eq_smul_of_norm_trace_eq_finrank`), and the scalar is $`1` because the
trace of $`\mu \cdot 1` is $`\mu` times the dimension.

The restriction to $`\mathbb{C}` is one of proof and of API, not of substance. The statement is true
over any field of characteristic zero, the eigenvalues generating a cyclotomic subfield of the
algebraic closure that embeds into $`\mathbb{C}`; what the argument uses is the comparison
$`\operatorname{Re} \mu \le \|\mu\|`, which such an embedding is exactly what it takes to have. That
descent is not carried out here, and $`\mathbb{C}` is where the consumers of this file work. -/
theorem eq_one_of_trace_eq_finrank {f : End ℂ V} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1)
    (h : LinearMap.trace ℂ V f = (finrank ℂ V : ℂ)) : f = 1 := by
  obtain ⟨μ, -, rfl⟩ :=
    Module.End.exists_eq_smul_of_norm_trace_eq_finrank hn hf (by rw [h, Complex.norm_natCast])
  rcases eq_or_ne (finrank ℂ V) 0 with hV | hV
  · have : Subsingleton V := Module.finrank_zero_iff.1 hV
    exact Subsingleton.elim _ _
  · rw [map_smul, LinearMap.trace_one, smul_eq_mul] at h
    rw [(mul_eq_right₀ (Nat.cast_ne_zero.2 hV)).1 h, one_smul]

/-- *An endomorphism of finite order has trace the dimension exactly when it is the identity.*
The forward direction is {name}`Module.End.eq_one_of_trace_eq_finrank`; the converse is
{name}`LinearMap.trace_one`. -/
theorem trace_eq_finrank_iff {f : End ℂ V} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1) :
    LinearMap.trace ℂ V f = (finrank ℂ V : ℂ) ↔ f = 1 :=
  ⟨eq_one_of_trace_eq_finrank hn hf, fun h => by rw [h, LinearMap.trace_one]⟩

end Complex

end Module.End

namespace Module.End

public section

/-- If $`\exp(2 \pi i r)` is an eigenvalue of {lean}`M` and $`M^n = 1`, then $`n \cdot r` is an
integer. The exponent may be zero, and no finite-dimensionality or semisimplicity is needed. -/
theorem exists_int_eq_mul_of_hasEigenvalue_of_pow_eq_one {V : Type*} [AddCommGroup V]
    [Module ℂ V] (M : Module.End ℂ V) (n : ℕ) (r : ℝ)
    (hμ : M.HasEigenvalue (Complex.exp (2 * Real.pi * Complex.I * r)))
    (hMt : M ^ n = 1) : ∃ z : ℤ, (n : ℝ) * r = z :=
  Complex.exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one n r
    (Module.End.pow_eq_one_of_hasEigenvalue hMt hμ)

end

end Module.End
