/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Vandermonde
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces along the generalized eigenspaces of an endomorphism

Let $`f` and $`X` be commuting endomorphisms of a finite-dimensional vector space $`V`. Then $`X`
preserves every generalized eigenspace $`V_{\mu}` of $`f`, and $`f` acts on $`V_{\mu}` as $`\mu`
plus a nilpotent endomorphism commuting with $`X`, so the trace of $`f^l \cdot X` on $`V_{\mu}` is
$`\mu^l` times the trace of $`X` there. Over an algebraically closed field the $`V_{\mu}` decompose
$`V`, and summing over them gives

$`\operatorname{tr}(f^l \cdot X) = \sum_{\mu} \mu^l \cdot \operatorname{tr}(X|_{V_\mu})`,

the sum running over any finite set of scalars containing the eigenvalues of $`f`. For $`X = 1` the
trace of $`X|V_{\mu}` is the dimension of $`V_{\mu}` cast into the field.

Together with the independence of the sequences $`l \mapsto \mu^l` for distinct $`\mu`
({name}`Finset.apply_eq_of_forall_sum_pow_succ_mul_eq`), in characteristic zero these formulas read
off the dimensions of the generalized eigenspaces of nonzero eigenvalue from the traces of the
positive powers of $`f`.

## Main results

* {forward}`Module.End.trace_restrict_mul_maxGenEigenspace`: on the generalized $`\mu`-eigenspace of
  $`f`, $`tr (f \cdot Y) = \mu \cdot tr Y` for $`Y` commuting with $`f`.
* {forward}`Module.End.trace_restrict_pow_mul_maxGenEigenspace`: on the generalized
  $`\mu`-eigenspace of $`f`, $`tr (f^l \cdot X) = \mu^l \cdot tr X` for $`X` commuting with $`f`.
* {forward}`Module.End.trace_pow_mul_eq_sum`:
  $`\operatorname{tr}(f^l \cdot X) = \sum_{\mu \in s} \mu^l \cdot \operatorname{tr}(X|_{V_\mu})`
  over an algebraically closed field.
* {forward}`Module.End.trace_pow_eq_sum_finrank`:
  $`\operatorname{tr}(f^l) = \sum_{\mu \in s} \mu^l \cdot \dim V_\mu`.
* {forward}`Module.End.trace_restrict_maxGenEigenspace_eq_of_trace_pow_succ_mul_eq`: the traces of
  $`f^l \cdot X` for $`l \ge 1` determine the trace of $`X` on each generalized eigenspace of $`f`
  of nonzero eigenvalue; {forward}`Module.End.finrank_maxGenEigenspace_eq_of_trace_pow_succ_eq` is
  the case $`X = 1`, for the dimensions in characteristic zero.
* {forward}`Module.End.trace_eq_finrank_eigenspace_one_sub_finrank_eigenspace_neg_one`: the trace of
  an involution is $`\dim V_+ - \dim V_-`, the difference of the dimensions of its
  $`\pm1`-eigenspaces;
  {forward}`Module.End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one`
  is the same count on an invariant finite-dimensional subspace. This is the supertrace of the
  identity of a $`\mathbb{Z}/2`-graded space, its super dimension.
* {forward}`Module.End.trace_eq_zero_of_involutive_of_finrank_eq_two`: an involution of a plane that
  is not a scalar has trace $`0`, in every characteristic.
* {forward}`Module.End.finrank_eigenspace_restrict`: the eigenspaces of the restriction of $`f` to
  an invariant subspace $`p` have the dimensions of those of $`f` intersected with $`p`.
* {forward}`Module.End.finrank_inf_eigenspace_one_add_finrank_inf_eigenspace_neg_one`: an invariant
  finite-dimensional subspace has dimension $`\dim (p \cap V_+) + \dim (p \cap V_-)`.
-/

public section

open Module LinearMap

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On the generalized {lean}`μ`-eigenspace of {lean}`f`, an endomorphism {lean}`Y` commuting with
{lean}`f` satisfies $`tr (f \cdot Y) = \mu \cdot tr Y`: there {lean}`f` is {lean}`μ` plus a
nilpotent endomorphism commuting with {lean}`Y`. -/
theorem trace_restrict_mul_maxGenEigenspace {f Y : End K V} (h : Commute f Y) (μ : K) :
    trace K (f.maxGenEigenspace μ)
        ((f * Y).restrict (f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).mul_right h) μ)) =
      μ * trace K (f.maxGenEigenspace μ) (Y.restrict (f.mapsTo_maxGenEigenspace_of_comm h μ)) := by
  have hf := f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
  have hY := f.mapsTo_maxGenEigenspace_of_comm h μ
  have hfY : (f * Y).restrict (f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).mul_right h) μ) =
      Y.restrict hY ∘ₗ f.restrict hf :=
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h.eq x)
  rw [hfY, trace_comp_eq_mul_of_commute_of_isNilpotent μ (restrict_commute h.symm hY hf)
      (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)]

/-- On the generalized {lean}`μ`-eigenspace of {lean}`f`, an endomorphism {lean}`X` commuting with
{lean}`f` satisfies $`tr (f^l \cdot X) = \mu^l \cdot tr X`. -/
theorem trace_restrict_pow_mul_maxGenEigenspace {f X : End K V} (h : Commute f X) (μ : K)
    (l : ℕ) :
    trace K (f.maxGenEigenspace μ)
        ((f ^ l * X).restrict
          (f.mapsTo_maxGenEigenspace_of_comm (((Commute.refl f).pow_right l).mul_right h) μ)) =
      μ ^ l *
        trace K (f.maxGenEigenspace μ) (X.restrict (f.mapsTo_maxGenEigenspace_of_comm h μ)) := by
  induction l with
  | zero =>
    simp only [pow_zero, one_mul]
  | succ l ih =>
    have hl : Commute f (f ^ l * X) := ((Commute.refl f).pow_right l).mul_right h
    simp only [pow_succ', mul_assoc]
    rw [trace_restrict_mul_maxGenEigenspace hl μ, ih, ← mul_assoc]

variable [IsAlgClosed K]

/-- *The trace of $`f^l \cdot X` along the generalized eigenspaces of {lean}`f`.* For {lean}`X`
commuting with {lean}`f`, over an algebraically closed field,
$`\operatorname{tr}(f^l \cdot X) = \sum_{\mu \in s} \mu^l \cdot \operatorname{tr}(X|_{V_\mu})`,
where $`V_{\mu}` is the generalized $`\mu`-eigenspace of {lean}`f` and {lean}`s` is any finite set
of scalars containing the eigenvalues of {lean}`f`. -/
theorem trace_pow_mul_eq_sum {f X : End K V} (h : Commute f X) (s : Finset K)
    (hs : ∀ μ, f.HasEigenvalue μ → μ ∈ s) (l : ℕ) :
    trace K V (f ^ l * X) = ∑ μ ∈ s, μ ^ l *
      trace K (f.maxGenEigenspace μ) (X.restrict (f.mapsTo_maxGenEigenspace_of_comm h μ)) := by
  classical
  have hl : Commute f (f ^ l * X) := ((Commute.refl f).pow_right l).mul_right h
  have hfin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  rw [trace_eq_sum_trace_restrict' (isInternal_maxGenEigenspace f) hfin
    (f.mapsTo_maxGenEigenspace_of_comm hl)]
  refine Finset.sum_subset (fun μ hμ ↦ hs μ ?_) (fun μ _ hμ ↦ ?_) |>.trans
    (Finset.sum_congr rfl fun μ _ ↦ trace_restrict_pow_mul_maxGenEigenspace h μ l)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hμ
    exact (hasUnifEigenvalue_iff_hasUnifEigenvalue_one (k := ⊤) WithTop.top_pos).mp hμ
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hμ
    have : Subsingleton (f.maxGenEigenspace μ) := by
      rw [hμ]
      infer_instance
    exact LinearMap.trace_eq_zero_of_subsingleton _

/-- *The trace of $`f^l` from the dimensions of the generalized eigenspaces.* Over an algebraically
closed field, $`\operatorname{tr}(f^l) = \sum_{\mu \in s} \mu^l \cdot \dim V_\mu` for any finite set
{lean}`s` containing the eigenvalues of {lean}`f`. -/
theorem trace_pow_eq_sum_finrank (f : End K V) (s : Finset K)
    (hs : ∀ μ, f.HasEigenvalue μ → μ ∈ s) (l : ℕ) :
    trace K V (f ^ l) = ∑ μ ∈ s, μ ^ l * (finrank K (f.maxGenEigenspace μ) : K) := by
  rw [← mul_one (f ^ l), trace_pow_mul_eq_sum (Commute.one_right f) s hs l]
  -- Restricting the identity is definitionally `1`; normalize it so `trace_one` matches.
  change (∑ μ ∈ s, μ ^ l * trace K (f.maxGenEigenspace μ) 1) = _
  simp only [trace_one]

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

/-- *Traces on the generalized eigenspaces from the traces of $`f^l \cdot X`.* Let {lean}`X` commute
with {lean}`f` on {lean}`V` and {lean}`X'` with {lean}`f'` on {lean}`V'`, over an algebraically
closed field. If $`tr (f^l \cdot X) = tr (f'^l \cdot X')` for every $`l \ge 1`, then for every
$`\mu \ne 0` the traces of {lean}`X` on the generalized {lean}`μ`-eigenspace of {lean}`f` and of
{lean}`X'` on that of {lean}`f'` agree. -/
theorem trace_restrict_maxGenEigenspace_eq_of_trace_pow_succ_mul_eq {f X : End K V}
    {f' X' : End K V'} (h : Commute f X) (h' : Commute f' X')
    (htr : ∀ l : ℕ, trace K V (f ^ (l + 1) * X) = trace K V' (f' ^ (l + 1) * X')) {μ : K}
    (hμ : μ ≠ 0) :
    trace K (f.maxGenEigenspace μ) (X.restrict (f.mapsTo_maxGenEigenspace_of_comm h μ)) =
      trace K (f'.maxGenEigenspace μ) (X'.restrict (f'.mapsTo_maxGenEigenspace_of_comm h' μ)) := by
  classical
  let s := insert μ (f.finite_hasEigenvalue.toFinset ∪ f'.finite_hasEigenvalue.toFinset)
  have hs : ∀ ν, f.HasEigenvalue ν → ν ∈ s := fun ν hν ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (f.finite_hasEigenvalue.mem_toFinset.mpr hν))
  have hs' : ∀ ν, f'.HasEigenvalue ν → ν ∈ s := fun ν hν ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (f'.finite_hasEigenvalue.mem_toFinset.mpr hν))
  refine s.apply_eq_of_forall_sum_pow_succ_mul_eq
    (f := fun ν ↦
      trace K (f.maxGenEigenspace ν) (X.restrict (f.mapsTo_maxGenEigenspace_of_comm h ν)))
    (g := fun ν ↦
      trace K (f'.maxGenEigenspace ν) (X'.restrict (f'.mapsTo_maxGenEigenspace_of_comm h' ν)))
    (fun l ↦ ?_) (Finset.mem_insert_self μ _) hμ
  rw [← trace_pow_mul_eq_sum h s hs, ← trace_pow_mul_eq_sum h' s hs', htr]

/-- *Dimensions of the generalized eigenspaces from the traces of the positive powers.* Over an
algebraically closed field of characteristic zero, if $`tr (f^l) = tr (f'^l)` for every $`l \ge 1`,
then the generalized {lean}`μ`-eigenspaces of {lean}`f` and of {lean}`f'` have the same dimension
for every $`\mu \ne 0`. -/
theorem finrank_maxGenEigenspace_eq_of_trace_pow_succ_eq [CharZero K] {f : End K V}
    {f' : End K V'} (htr : ∀ l : ℕ, trace K V (f ^ (l + 1)) = trace K V' (f' ^ (l + 1)))
    {μ : K} (hμ : μ ≠ 0) :
    finrank K (f.maxGenEigenspace μ) = finrank K (f'.maxGenEigenspace μ) := by
  have h := trace_restrict_maxGenEigenspace_eq_of_trace_pow_succ_mul_eq (Commute.one_right f)
    (Commute.one_right f') (fun l ↦ by rw [mul_one, mul_one, htr]) hμ
  -- Both identity restrictions are definitionally `1`, the input expected by `trace_one`.
  change trace K (f.maxGenEigenspace μ) 1 = trace K (f'.maxGenEigenspace μ) 1 at h
  rw [trace_one, trace_one] at h
  exact_mod_cast h

end Module.End

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### The trace of an involution -/

/-- *The trace of an involution.* Over a field in which $`2 \ne 0`, the trace of an involutive
endomorphism {lean}`f` of a finite-dimensional space is $`\dim V_+ - \dim V_-`, the difference of
the dimensions of its $`1`- and $`-1`-eigenspaces: these are complementary
({name}`TauCeti.isCompl_eigenspace_one_neg_one`), and {lean}`f` acts on them by $`1` and $`-1`. -/
theorem trace_eq_finrank_eigenspace_one_sub_finrank_eigenspace_neg_one (h2 : (2 : K) ≠ 0)
    {f : End K V} (hf : Function.Involutive f) [FiniteDimensional K V] :
    trace K V f = finrank K (f.eigenspace 1) - finrank K (f.eigenspace (-1)) := by
  set e := Submodule.prodEquivOfIsCompl _ _ (TauCeti.isCompl_eigenspace_one_neg_one h2.isUnit hf)
  -- In the splitting `V = V₊ × V₋`, `f` is the block sum of `1` and `-1`.
  have hfe : f ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ prodMap (LinearMap.id : f.eigenspace 1 →ₗ[K] f.eigenspace 1)
        (-LinearMap.id : f.eigenspace (-1) →ₗ[K] f.eigenspace (-1)) := by
    refine LinearMap.prod_ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun y ↦ ?_)
    · simp [e, mem_eigenspace_iff.1 x.property]
    · simp [e, mem_eigenspace_iff.1 y.property]
  have hconj : f = e.conj (prodMap LinearMap.id (-LinearMap.id)) := by
    rw [LinearEquiv.conj_apply, ← hfe]
    ext v
    simp
  rw [congrArg (trace K V) hconj, trace_conj', trace_prodMap', trace_id, map_neg, trace_id,
    sub_eq_add_neg]

/-- The eigenspaces of the restriction of {lean}`f` to an invariant subspace {lean}`p` have the
dimensions of those of {lean}`f` intersected with {lean}`p`. -/
theorem finrank_eigenspace_restrict {f : End K V} {p : Submodule K V}
    (hfp : ∀ x ∈ p, f x ∈ p) (μ : K) :
    finrank K (eigenspace (f.restrict hfp) μ) = finrank K ↥(p ⊓ f.eigenspace μ) := by
  rw [Submodule.inf_genEigenspace f p hfp]
  exact (Submodule.equivMapOfInjective _ p.injective_subtype _).finrank_eq

/-- *The trace of an involution on an invariant subspace.* If an involution {lean}`f` maps a
finite-dimensional subspace {lean}`p` into itself, then over a field in which $`2 \ne 0` the trace
of the restriction of {lean}`f` to {lean}`p` is $`\dim (p \cap V_+) - \dim (p \cap V_-)`, for the
$`\pm1`-eigenspaces $`V_+` and $`V_-` of {lean}`f`. -/
theorem trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one
    (h2 : (2 : K) ≠ 0) {f : End K V} (hf : Function.Involutive f) {p : Submodule K V}
    [FiniteDimensional K p] (hfp : ∀ x ∈ p, f x ∈ p) :
    trace K p (f.restrict hfp) =
      finrank K ↥(p ⊓ f.eigenspace 1) - finrank K ↥(p ⊓ f.eigenspace (-1)) := by
  rw [trace_eq_finrank_eigenspace_one_sub_finrank_eigenspace_neg_one h2
      (fun x ↦ Subtype.ext (hf x)), finrank_eigenspace_restrict, finrank_eigenspace_restrict]

/-- *An invariant subspace splits under an involution.* If an involution {lean}`f` maps a
finite-dimensional subspace {lean}`p` into itself, then over a field in which $`2 \ne 0`,
$`\dim p = \dim (p \cap V_+) + \dim (p \cap V_-)` for the $`\pm1`-eigenspaces $`V_+` and $`V_-` of
{lean}`f`. -/
theorem finrank_inf_eigenspace_one_add_finrank_inf_eigenspace_neg_one (h2 : (2 : K) ≠ 0)
    {f : End K V} (hf : Function.Involutive f) {p : Submodule K V} [FiniteDimensional K p]
    (hfp : ∀ x ∈ p, f x ∈ p) :
    finrank K ↥(p ⊓ f.eigenspace 1) + finrank K ↥(p ⊓ f.eigenspace (-1)) = finrank K p := by
  rw [← finrank_eigenspace_restrict hfp, ← finrank_eigenspace_restrict hfp]
  exact Submodule.finrank_add_eq_of_isCompl
    (TauCeti.isCompl_eigenspace_one_neg_one h2.isUnit fun x ↦ Subtype.ext (hf x))

/-- *A two-dimensional involution that is not a scalar has trace $`0`.* Its $`1`-eigenspace is a
line ({name}`Module.End.finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two`), and
$`2 \dim \ker(1 - f) = \dim V + \operatorname{tr} f` for an involution {lean}`f`
({name}`TauCeti.LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one`). This holds in every
characteristic. -/
theorem trace_eq_zero_of_involutive_of_finrank_eq_two {f : End K V} (hf : Function.Involutive f)
    (hV : finrank K V = 2) (hc : ∀ c : K, f ≠ c • 1) : trace K V f = 0 := by
  have := Module.finite_of_finrank_eq_succ hV
  have htr := TauCeti.LinearMap.two_mul_finrank_ker_one_sub_of_sq_eq_one (σ := f) <|
    LinearMap.ext fun v ↦ by rw [sq, mul_apply_eq_comp, hf, one_apply_eq_self]
  rw [ker_one_sub_eq_eigenspace_one,
    finrank_eigenspace_eq_one_of_involutive_of_finrank_eq_two hf hV hc (one_mul 1), hV] at htr
  push_cast at htr
  linear_combination -htr

end Module.End
