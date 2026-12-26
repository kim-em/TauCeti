/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.Topology.ContinuousMap.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial functions in several variables with values in a module

For a topological commutative semiring $`R`, a set of variables $`\iota` and a topological
$`R`-module $`E`, the $`E`-valued polynomial functions on $`R^{\iota}` form the submodule
$`\operatorname{mvPolynomialFunctions}(R, \iota, E)` of $`C(\iota \to R, E)`, spanned by the
monomials $`z \mapsto z^n \cdot a`, where $`z^n = \prod_i z_i^{n_i}` for an exponent $`n`, a
finitely supported function $`\iota \to \mathbb{N}` and $`a \in E`. It is the several-variable
counterpart of {name}`TauCeti.ContinuousMap.polynomialFunctions`.

The submodule is stable under the scalars acting on $`E` compatibly with $`R`, and under
multiplication by a polynomial function of one coordinate: if $`g : C(R, A)` is a polynomial
function with values in an $`R`-algebra $`A` acting on $`E`, and $`f` is a polynomial function on
$`R^{\iota}`, then so is $`z \mapsto g(z_i) \cdot f(z)`. In particular a product of polynomial
functions of the separate coordinates, $`z \mapsto \left(\prod_i g_i(z_i)\right) \cdot a`, is a
polynomial function on $`R^{\iota}`. This is how polynomial approximations in one variable combine
into polynomial approximations in several.

## Main definitions

* $`\operatorname{mvPolynomialFunctions}(R, \iota, E)`: the submodule of $`E`-valued polynomial
  functions on $`R^{\iota}`.

## Main results

* {forward}`TauCeti.ContinuousMap.monomial_smul_const_mem_mvPolynomialFunctions`: the monomials.
* {forward}`TauCeti.ContinuousMap.mvPolynomialFunctions.induction_on`: induction over the monomials.
* {forward}`TauCeti.ContinuousMap.mvPolynomialFunctions_le_iff`: a submodule contains the polynomial
  functions exactly when it contains the monomials.
* {forward}`TauCeti.ContinuousMap.mem_mvPolynomialFunctions_iff_exists_mvPolynomial`: for an
  $`R`-algebra $`A`, the $`A`-valued polynomial functions are the functions of the polynomials in
  $`\operatorname{MvPolynomial}(\iota, A)`.
* {forward}`TauCeti.ContinuousMap.smul_mem_mvPolynomialFunctions`: stability under commuting
  scalars.
* {forward}`TauCeti.ContinuousMap.comp_eval_smul_mem_mvPolynomialFunctions`: stability under
  multiplication by a polynomial function of one coordinate.
* {forward}`TauCeti.ContinuousMap.prod_comp_eval_smul_const_mem_mvPolynomialFunctions`: products of
  polynomial functions of the separate coordinates.
-/

public section

namespace TauCeti.ContinuousMap

variable (R ι E : Type*) [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]
  [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] [Module R E] [ContinuousSMul R E]

/-- The {lean}`E`-valued polynomial functions on $`R^{\iota}`: the {lean}`R`-span of the monomials
$`z \mapsto z^n \cdot a` in $`C(\iota \to R, E)`, where $`z^n = \prod_i z_i^{n_i}` for an exponent
$`n`, a finitely supported function $`\iota \to \mathbb{N}`. -/
noncomputable def mvPolynomialFunctions : Submodule R C(ι → R, E) :=
  Submodule.span R <| Set.range fun na : (ι →₀ ℕ) × E ↦
    (na.1.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
      ContinuousMap.const (ι → R) na.2

variable {R ι E}

/-- The monomial $`z \mapsto z^n \cdot a` is a polynomial function. -/
theorem monomial_smul_const_mem_mvPolynomialFunctions (n : ι →₀ ℕ) (a : E) :
    (n.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
      ContinuousMap.const (ι → R) a ∈ mvPolynomialFunctions R ι E :=
  Submodule.subset_span ⟨(n, a), rfl⟩

/-- A constant function is a polynomial function. -/
theorem const_mem_mvPolynomialFunctions (a : E) :
    ContinuousMap.const (ι → R) a ∈ mvPolynomialFunctions R ι E := by
  simpa using monomial_smul_const_mem_mvPolynomialFunctions (R := R) 0 a

/-- Induction principle for polynomial functions: a property of the members of
{lean}`mvPolynomialFunctions R ι E` holds for all of them if it holds for the monomials
$`z \mapsto z^n \cdot a` and is preserved by $`0`, addition and scalar multiplication by {lean}`R`.
-/
@[elab_as_elim]
theorem mvPolynomialFunctions.induction_on
    {motive : (f : C(ι → R, E)) → f ∈ mvPolynomialFunctions R ι E → Prop} {f : C(ι → R, E)}
    (hf : f ∈ mvPolynomialFunctions R ι E)
    (monomial : ∀ (n : ι →₀ ℕ) (a : E),
      motive ((n.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
        ContinuousMap.const (ι → R) a) (monomial_smul_const_mem_mvPolynomialFunctions n a))
    (zero : motive 0 (zero_mem _))
    (add : ∀ f g hf hg, motive f hf → motive g hg → motive (f + g) (add_mem hf hg))
    (smul : ∀ (c : R) f hf, motive f hf → motive (c • f) (Submodule.smul_mem _ c hf)) :
    motive f hf := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨n, a⟩, rfl⟩ := hf
    exact monomial n a
  | zero => exact zero
  | add f g _ _ hf hg => exact add _ _ _ _ hf hg
  | smul c f _ hf => exact smul c _ _ hf

/-- The polynomial functions lie in a submodule exactly when all the monomials
$`z \mapsto z^n \cdot a` do. -/
theorem mvPolynomialFunctions_le_iff {N : Submodule R C(ι → R, E)} :
    mvPolynomialFunctions R ι E ≤ N ↔
      ∀ (n : ι →₀ ℕ) (a : E),
        (n.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
          ContinuousMap.const (ι → R) a ∈ N := by
  rw [mvPolynomialFunctions, Submodule.span_le, Set.range_subset_iff]
  exact ⟨fun h n a ↦ h (n, a), fun h na ↦ h na.1 na.2⟩

/-- The polynomial functions on $`R^{\iota}` are stable under scalars acting continuously on
{lean}`E` and commuting with {lean}`R`. -/
theorem smul_mem_mvPolynomialFunctions {S : Type*} [DistribSMul S E] [ContinuousConstSMul S E]
    [SMulCommClass R S E] (s : S) {f : C(ι → R, E)} (hf : f ∈ mvPolynomialFunctions R ι E) :
    s • f ∈ mvPolynomialFunctions R ι E := by
  induction hf using mvPolynomialFunctions.induction_on with
  | monomial n a =>
    convert monomial_smul_const_mem_mvPolynomialFunctions n (s • a) using 1
    exact ContinuousMap.ext fun z ↦ by simpa using (smul_comm _ s a).symm
  | zero =>
    convert zero_mem (mvPolynomialFunctions R ι E) using 1
    exact ContinuousMap.ext fun z ↦ by simp
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    exact ContinuousMap.ext fun z ↦ by simp
  | smul r f _ hf =>
    convert Submodule.smul_mem _ r hf using 1
    exact ContinuousMap.ext fun z ↦ by simpa using (smul_comm r s (f z)).symm

/-- The polynomial functions on $`R^{\iota}` are stable under multiplication by a power $`z_i^k` of
a coordinate. -/
theorem eval_pow_smul_mem_mvPolynomialFunctions (i : ι) (k : ℕ) {f : C(ι → R, E)}
    (hf : f ∈ mvPolynomialFunctions R ι E) :
    (ContinuousMap.eval i : C(ι → R, R)) ^ k • f ∈ mvPolynomialFunctions R ι E := by
  induction hf using mvPolynomialFunctions.induction_on with
  | monomial n a =>
    convert monomial_smul_const_mem_mvPolynomialFunctions (Finsupp.single i k + n) a using 1
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (by simp), mul_smul]
  | zero => simp
  | add f g _ _ hf hg => simpa [smul_add] using add_mem hf hg
  | smul r f _ hf =>
    convert Submodule.smul_mem _ r hf using 1
    exact ContinuousMap.ext fun z ↦ by simpa using smul_comm _ r (f z)

section Algebra

variable {A : Type*} [Semiring A] [TopologicalSpace A] [ContinuousAdd A] [Algebra R A]
  [ContinuousSMul R A] [Module A E] [ContinuousSMul A E] [IsScalarTower R A E]

/-- The polynomial functions on $`R^{\iota}` are stable under multiplication by a polynomial
function {lean}`g` of the coordinate $`z_i`, with values in an {lean}`R`-algebra {lean}`A` acting on
{lean}`E`: then $`z \mapsto g(z_i) \cdot f(z)` is a polynomial function whenever {lean}`f` is. -/
theorem comp_eval_smul_mem_mvPolynomialFunctions {g : C(R, A)}
    (hg : g ∈ polynomialFunctions R A) (i : ι) {f : C(ι → R, E)}
    (hf : f ∈ mvPolynomialFunctions R ι E) :
    g.comp (ContinuousMap.eval i : C(ι → R, R)) • f ∈ mvPolynomialFunctions R ι E := by
  induction hg using polynomialFunctions.induction_on with
  | monomial k a =>
    convert eval_pow_smul_mem_mvPolynomialFunctions i k (smul_mem_mvPolynomialFunctions a hf)
      using 1
    exact ContinuousMap.ext fun z ↦ by simp [smul_assoc]
  | zero =>
    convert zero_mem (mvPolynomialFunctions R ι E) using 1
    exact ContinuousMap.ext fun z ↦ by simp
  | add g₁ g₂ _ _ h₁ h₂ =>
    convert add_mem h₁ h₂ using 1
    exact ContinuousMap.ext fun z ↦ by simp [add_smul]
  | smul r g _ hg =>
    convert Submodule.smul_mem _ r hg using 1
    exact ContinuousMap.ext fun z ↦ by simp [smul_assoc]

end Algebra

section MvPolynomial

variable {A : Type*} [CommSemiring A] [TopologicalSpace A] [ContinuousAdd A] [Algebra R A]
  [ContinuousSMul R A]

omit [ContinuousAdd A] in
/-- The monomial $`z \mapsto z^n \cdot a` is the function of the polynomial
$`\operatorname{monomial}(n, a)`. -/
private theorem monomial_smul_const_apply_eq_eval (n : ι →₀ ℕ) (a : A) (z : ι → R) :
    ((n.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
      ContinuousMap.const (ι → R) a) z =
      MvPolynomial.eval (algebraMap R A ∘ z) (MvPolynomial.monomial n a) := by
  simp [MvPolynomial.eval_monomial, Finsupp.prod, Algebra.smul_def, map_prod, mul_comm,
    FunLike.coe_prod, Finset.prod_apply]

/-- For a topological {lean}`R`-algebra {lean}`A`, a continuous function $`R^{\iota} \to A` given by
a polynomial $`P` in {lean}`MvPolynomial ι A`, as $`z \mapsto P(z)`, is a polynomial function. -/
theorem mem_mvPolynomialFunctions_of_eq_eval (P : MvPolynomial ι A) {f : C(ι → R, A)}
    (hf : ∀ z, f z = MvPolynomial.eval (algebraMap R A ∘ z) P) :
    f ∈ mvPolynomialFunctions R ι A := by
  have : f = ∑ n ∈ P.support, (n.prod fun i k ↦ (ContinuousMap.eval i : C(ι → R, R)) ^ k) •
      ContinuousMap.const (ι → R) (P.coeff n) := by
    refine ContinuousMap.ext fun z ↦ ?_
    simp only [hf, FunLike.coe_sum, Finset.sum_apply, monomial_smul_const_apply_eq_eval]
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [this]
  exact Submodule.sum_mem _ fun n _ ↦ monomial_smul_const_mem_mvPolynomialFunctions n _

/-- For a topological {lean}`R`-algebra {lean}`A`, the {lean}`A`-valued polynomial functions on
$`R^{\iota}` are exactly the functions $`z \mapsto P(z)` of the polynomials $`P` in
{lean}`MvPolynomial ι A`.
-/
theorem mem_mvPolynomialFunctions_iff_exists_mvPolynomial {f : C(ι → R, A)} :
    f ∈ mvPolynomialFunctions R ι A ↔
      ∃ P : MvPolynomial ι A, ∀ z, f z = MvPolynomial.eval (algebraMap R A ∘ z) P := by
  refine ⟨fun hf ↦ ?_, fun ⟨P, hP⟩ ↦ mem_mvPolynomialFunctions_of_eq_eval P hP⟩
  induction hf using mvPolynomialFunctions.induction_on with
  | monomial n a => exact ⟨MvPolynomial.monomial n a, monomial_smul_const_apply_eq_eval n a⟩
  | zero => exact ⟨0, fun z ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P + Q, fun z ↦ by simp [hP, hQ]⟩
  | smul c f _ hf =>
    obtain ⟨P, hP⟩ := hf
    exact ⟨c • P, fun z ↦ by simp [hP, Algebra.smul_def]⟩

/-- The {lean}`R`-valued polynomial functions on $`R^{\iota}` are exactly the functions of the
polynomials in {lean}`MvPolynomial ι R`. -/
theorem mem_mvPolynomialFunctions_self_iff {f : C(ι → R, R)} :
    f ∈ mvPolynomialFunctions R ι R ↔ ∃ P : MvPolynomial ι R, ∀ z, f z = MvPolynomial.eval z P := by
  simp [mem_mvPolynomialFunctions_iff_exists_mvPolynomial]

/-- The function $`z \mapsto P(z)` of a polynomial $`P` in {lean}`MvPolynomial ι R` is a polynomial
function.
-/
theorem mvPolynomial_eval_mem_mvPolynomialFunctions (P : MvPolynomial ι R) :
    (⟨fun z ↦ MvPolynomial.eval z P, MvPolynomial.continuous_eval P⟩ : C(ι → R, R)) ∈
      mvPolynomialFunctions R ι R :=
  mem_mvPolynomialFunctions_self_iff.2 ⟨P, fun _ ↦ rfl⟩

end MvPolynomial

variable {A : Type*} [CommSemiring A] [TopologicalSpace A] [IsTopologicalSemiring A]
  [Algebra R A] [ContinuousSMul R A] [Module A E] [ContinuousSMul A E] [IsScalarTower R A E]

/-- A product of polynomial functions of the separate coordinates is a polynomial function: if each
$`g(i)` in {lean}`C(R, A)` is a polynomial function, then so is
$`z \mapsto \left(\prod_i g_i(z_i)\right) \cdot a` on $`R^{\iota}`. -/
theorem prod_comp_eval_smul_const_mem_mvPolynomialFunctions [Fintype ι] {g : ι → C(R, A)}
    (hg : ∀ i, g i ∈ polynomialFunctions R A) (a : E) :
    (∏ i, (g i).comp (ContinuousMap.eval i : C(ι → R, R))) • ContinuousMap.const (ι → R) a ∈
      mvPolynomialFunctions R ι E := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using const_mem_mvPolynomialFunctions a
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, mul_smul]
    exact comp_eval_smul_mem_mvPolynomialFunctions (hg j) j ih

end TauCeti.ContinuousMap
