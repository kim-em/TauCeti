/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.RegularCrossings
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Homotopy
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral flow of a path of shifts counts the eigenvalues it crosses

Let $`\iota : D \to L H` be a compact operator from a real Banach space into a real Hilbert space
and $`B : D \to L H` an operator symmetric through $`\iota`,
$`\langle B x, \iota y \rangle = \langle \iota x, B y \rangle`, with some invertible shift
$`B - c_0 \iota`, such as the asymptotic operator $`J_0 \partial_t + S` of the Floer equation with
$`D = H^1` and $`H = L^2`. The _eigenvalues_ of the pencil are the real $`c` at which
$`B x = c \iota x` for some $`x \ne 0`; the kernel of $`B - c \iota` is the eigenspace, and its
dimension the multiplicity of $`c`. These are finite
({name}`ContinuousLinearMap.finiteDimensional_ker_smul_sub`), and only finitely many eigenvalues lie
in a bounded set ({name}`ContinuousLinearMap.finite_inter_setOf_not_isInvertible_smul_sub`).

This file computes the spectral flow {name}`TauCeti.domainSpectralFlow` of the paths of shifts
$`s \mapsto B - \lambda(s) \iota`. These are the paths along which the asymptotic operator of an end
of a Floer cylinder moves when the end is given an exponential weight: conjugating the trajectory
operator by $`\exp w` replaces its asymptotic operator $`B` by $`B - w' \iota`.

* *The linear path.* The path $`t \mapsto B - t \iota` has derivative $`-\iota`, so its crossing
  form at a crossing $`t` is $`x \mapsto -\|\iota x\|^2` on the eigenspace of $`t`. An invertible
  shift makes $`\iota` injective on every eigenspace, so every crossing is regular and negative
  definite ({forward}`ContinuousLinearMap.nondegenerate_domainCrossingForm_neg`,
  {forward}`ContinuousLinearMap.sigNeg_domainCrossingForm_neg`). By the regular-crossing formula,
  for $`a \le b` both not eigenvalues, the spectral flow from $`a` to $`b` is minus the number of
  eigenvalues in $`(a, b)`, counted with multiplicity
  ({forward}`TauCeti.domainSpectralFlow_sub_smul_eq_neg_finsum`): each eigenvalue $`c` of the pencil
  gives the eigenvalue $`c - t` of $`B - t \iota`, which crosses $`0` downwards at $`t = c`.
* *Paths of shifts.* For a continuous $`\lambda` on $`[a, b]` with $`\lambda(a)` and $`\lambda(b)`
  not eigenvalues, the path $`s \mapsto B - \lambda(s) \iota` is a reparametrization of the linear
  path, and its spectral flow is the number of eigenvalues in $`(\lambda(b), \lambda(a))` minus the
  number in $`(\lambda(a), \lambda(b))`
  ({forward}`TauCeti.domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum`): it only depends on the
  endpoints $`\lambda(a)` and $`\lambda(b)`.
* *Shifts along a path.* For a path $`A` with $`A \mu - c \iota` invertible for every
  $`\mu \in [p, q]` and some $`c \ge 0`, the spectral flow around the rectangle
  $`(\varepsilon, \mu) \mapsto A \mu - \varepsilon \iota`, $`\varepsilon \in [0, c]`, vanishes and
  its side at $`\varepsilon = c` has none. So the spectral flow of $`A` from $`p` to $`q` is the
  spectral flow of the shifts of $`A(p)` from $`0` to $`c` minus that of the shifts of $`A(q)`
  ({forward}`TauCeti.domainSpectralFlow_eq_sub_of_forall_isInvertible_sub_smul`).

## Main results

* {forward}`ContinuousLinearMap.sigNeg_domainCrossingForm_neg`: the negative index of the crossing
  form of a shift path at a crossing is the multiplicity of the eigenvalue.
* {forward}`TauCeti.domainSpectralFlow_sub_smul_eq_neg_finsum`: the spectral flow of
  $`t \mapsto B - t \iota` is minus the number of eigenvalues crossed.
* {forward}`TauCeti.domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum`: the spectral flow of a
  path of shifts $`s \mapsto B - \lambda(s) \iota` is the signed number of eigenvalues crossed by
  $`\lambda`.
* {forward}`TauCeti.domainSpectralFlow_eq_sub_of_forall_isInvertible_sub_smul`: over an interval
  along which one shift $`A \mu - c \iota` stays invertible, the spectral flow of $`A` is a
  difference of spectral flows of shifts at the ends.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1--33, Theorem 4.21 (the regular-crossing formula) and Section 4.
-/

public section

open Function Module Set
open scoped InnerProductSpace

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

namespace ContinuousLinearMap

variable {ι A : D →L[ℝ] H}

/-- If {lean}`ι` is injective on the kernel of {lean}`A`, the crossing form
$`x \mapsto -\|\iota x\|^2` with derivative $`-\iota` is negative at every nonzero vector. -/
private theorem domainCrossingForm_neg_lt_zero
    (hA : Injective ((ι : D →ₗ[ℝ] H) ∘ₗ A.ker.subtype)) {x : A.ker} (hx : x ≠ 0) :
    ι.domainCrossingForm A (-ι) x < 0 := by
  have h : ι x ≠ 0 := fun h ↦ hx (hA (by simpa using h))
  simpa [real_inner_self_eq_norm_sq] using pow_pos (norm_pos_iff.2 h) 2

/-- If {lean}`ι` is injective on the kernel of {lean}`A`, the crossing form with derivative
$`-\iota` is nondegenerate. -/
theorem nondegenerate_domainCrossingForm_neg (hA : Injective ((ι : D →ₗ[ℝ] H) ∘ₗ A.ker.subtype)) :
    (ι.domainCrossingForm A (-ι)).Nondegenerate :=
  QuadraticMap.Anisotropic.nondegenerate fun x hx ↦ by
    by_contra hne
    exact (domainCrossingForm_neg_lt_zero hA hne).ne hx

/-- The crossing form with derivative $`-\iota`, which is $`x \mapsto -\|\iota x\|^2`, takes no
positive values, so its positive index of inertia vanishes. -/
@[simp]
theorem sigPos_domainCrossingForm_neg : sigPos (ι.domainCrossingForm A (-ι)) = 0 := by
  by_cases hfin : FiniteDimensional ℝ A.ker
  · exact (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).1 fun x ↦ by simp
  · exact QuadraticForm.sigPos_eq_zero_of_not_finite _ hfin

/-- If {lean}`ι` is injective on the kernel of {lean}`A`, the crossing form with derivative
$`-\iota` is negative definite, so its negative index of inertia is the dimension of the kernel. -/
theorem sigNeg_domainCrossingForm_neg (hA : Injective ((ι : D →ₗ[ℝ] H) ∘ₗ A.ker.subtype)) :
    sigNeg (ι.domainCrossingForm A (-ι)) = finrank ℝ A.ker := by
  by_cases hfin : FiniteDimensional ℝ A.ker
  swap
  · rw [QuadraticForm.sigNeg_eq_zero_of_not_finite _ hfin, finrank_of_not_finite hfin]
  rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _ isCompl_top_bot
    (fun x hx ↦ ?_) (fun x hx ↦ by simp [(Submodule.mem_bot ℝ).1 hx]), finrank_top]
  simp only [QuadraticMap.restrict_apply, neg_apply, neg_pos]
  exact domainCrossingForm_neg_lt_zero hA fun h ↦ hx (Subtype.ext h)

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap

variable {ι B : D →L[ℝ] H} {c₀ : ℝ}

/-- An invertible shift $`B - c_0 \iota` makes {lean}`ι` injective on the kernel of every
$`B - c \iota`. -/
private theorem injective_comp_subtype_ker_sub_smul (h₀ : (B - c₀ • ι).IsInvertible) (c : ℝ) :
    Injective ((ι : D →ₗ[ℝ] H) ∘ₗ (B - c • ι).ker.subtype) :=
  injective_comp_subtype_ker_of_injective_smul_sub (c := c₀ - c) fun x y hxy ↦
    h₀.injective (by simpa [sub_smul, sub_sub_sub_cancel_right] using congrArg Neg.neg hxy)

/-- A shift $`B - t \iota` of an operator {lean}`B` symmetric through {lean}`ι` is symmetric through
{lean}`ι`. -/
theorem inner_sub_smul_apply_comm (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (t : ℝ)
    (x y : D) : ⟪(B - t • ι) x, ι y⟫_ℝ = ⟪ι x, (B - t • ι) y⟫_ℝ := by
  simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hSymm]

/-- An invertible shift $`B - c_0 \iota` provides an invertible shift
$`c \cdot \iota - (B - t \iota)` of every $`B - t \iota`. -/
theorem exists_isInvertible_smul_sub_sub_smul (h₀ : (B - c₀ • ι).IsInvertible) (t : ℝ) :
    ∃ c : ℝ, (c • ι - (B - t • ι)).IsInvertible :=
  ⟨c₀ - t, by simpa [sub_smul, sub_sub_sub_cancel_right] using isInvertible_sub_comm.1 h₀⟩

variable [CompleteSpace D] [CompleteSpace H]

/-- *The spectral flow of the linear path of shifts.* Let {lean}`ι` be compact and {lean}`B`
symmetric through {lean}`ι`. For $`a \le b` such that $`B - a \iota` and $`B - b \iota` are
invertible, the spectral flow of $`t \mapsto B - t \iota` from {lean}`a` to {lean}`b` is minus the
number of eigenvalues of the pencil $`B x = c \iota x` in $`(a, b)`, counted with multiplicity. -/
theorem domainSpectralFlow_sub_smul_eq_neg_finsum (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {a b : ℝ} (hab : a ≤ b)
    (ha : (B - a • ι).IsInvertible) (hb : (B - b • ι).IsInvertible) :
    domainSpectralFlow ι (fun t ↦ B - t • ι) a b =
      -∑ᶠ c ∈ Ioo a b, (finrank ℝ (B - c • ι).ker : ℤ) := by
  have hderiv (t : ℝ) : HasDerivAt (fun t ↦ B - t • ι) (-ι) t := by
    simpa using ((hasDerivAt_id t).smul_const ι).const_sub B
  rw [domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm
    (A := fun t ↦ B - t • ι) hι hab (by fun_prop)
    (fun t _ ↦ inner_sub_smul_apply_comm hSymm t)
    (fun t _ ↦ exists_isInvertible_smul_sub_sub_smul ha t) (LinearMap.ker_eq_bot.2 ha.injective)
    (LinearMap.ker_eq_bot.2 hb.injective) (fun t _ _ ↦ hderiv t)
    (fun t _ _ ↦ nondegenerate_domainCrossingForm_neg (injective_comp_subtype_ker_sub_smul ha t))]
  -- Each crossing contributes minus its multiplicity.
  rw [finsum_mem_congr rfl fun t _ ↦ by rw [sigPos_domainCrossingForm_neg,
    sigNeg_domainCrossingForm_neg (injective_comp_subtype_ker_sub_smul ha t), Nat.cast_zero,
    zero_sub]]
  simp only [finsum_neg_distrib]

/-- *The spectral flow of a path of shifts.* Let {lean}`ι` be compact and {lean}`B` symmetric
through {lean}`ι`, and let $`\lambda` be continuous on $`[a, b]`, with $`B - \lambda(a) \iota` and
$`B - \lambda(b) \iota` invertible. The spectral flow of $`s \mapsto B - \lambda(s) \iota` from
{lean}`a` to {lean}`b` is the number of eigenvalues of the pencil $`B x = c \iota x` in
$`(\lambda(b), \lambda(a))` minus the number in $`(\lambda(a), \lambda(b))`, counted with
multiplicity. At most one of the two intervals is nonempty. -/
theorem domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {lam : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hlam : ContinuousOn lam (Icc a b)) (ha : (B - lam a • ι).IsInvertible)
    (hb : (B - lam b • ι).IsInvertible) :
    domainSpectralFlow ι (fun s ↦ B - lam s • ι) a b =
      ∑ᶠ c ∈ Ioo (lam b) (lam a), (finrank ℝ (B - c • ι).ker : ℤ) -
        ∑ᶠ c ∈ Ioo (lam a) (lam b), (finrank ℝ (B - c • ι).ker : ℤ) := by
  -- `λ` maps `[a, b]` onto an interval `[p, q]`, along which the linear path is reparametrized.
  set p := sInf (lam '' Icc a b)
  set q := sSup (lam '' Icc a b)
  have hmaps : MapsTo lam (Icc a b) (Icc p q) := hlam.image_Icc hab ▸ mapsTo_image lam (Icc a b)
  have hA : ContinuousOn (fun t : ℝ ↦ B - t • ι) (Icc p q) := by fun_prop
  have hsymm (t : ℝ) (_ : t ∈ Icc p q) := inner_sub_smul_apply_comm hSymm t
  have h₀ (t : ℝ) (_ : t ∈ Icc p q) := exists_isInvertible_smul_sub_sub_smul ha t
  rw [← comp_def (fun t ↦ B - t • ι) lam]
  rcases le_total (lam a) (lam b) with h | h
  · rw [domainSpectralFlow_comp_of_mapsTo hι hab hlam hmaps h hA hsymm h₀,
      domainSpectralFlow_sub_smul_eq_neg_finsum hι hSymm h ha hb, Ioo_eq_empty_of_le h,
      finsum_mem_empty, zero_sub]
  · rw [domainSpectralFlow_comp_of_mapsTo_of_ge hι hab hlam hmaps h hA hsymm h₀,
      domainSpectralFlow_sub_smul_eq_neg_finsum hι hSymm h hb ha, Ioo_eq_empty_of_le h,
      finsum_mem_empty, sub_zero, neg_neg]

/-- *The spectral flow over an interval of invertible shifts.* Let {lean}`ι` be compact and
{lean}`A` a path of operators continuous on $`[p, q]`, each symmetric through {lean}`ι`. If
$`A \mu - c \iota` is invertible for every $`\mu \in [p, q]`, with $`c \ge 0`, the spectral flow of
{lean}`A` from {lean}`p` to {lean}`q` is the spectral flow of the shifts
$`\varepsilon \mapsto A p - \varepsilon \iota` from $`0` to {lean}`c` minus that of
$`\varepsilon \mapsto A q - \varepsilon \iota`: the spectral flow around the rectangle
$`(\varepsilon, \mu) \mapsto A \mu - \varepsilon \iota` vanishes, and its side at $`\varepsilon = c`
has none. -/
theorem domainSpectralFlow_eq_sub_of_forall_isInvertible_sub_smul (hι : IsCompactOperator ι)
    {A : ℝ → D →L[ℝ] H} {p q c : ℝ} (hpq : p ≤ q) (hc : 0 ≤ c) (hA : ContinuousOn A (Icc p q))
    (hSymm : ∀ μ ∈ Icc p q, ∀ x y, ⟪A μ x, ι y⟫_ℝ = ⟪ι x, A μ y⟫_ℝ)
    (hinv : ∀ μ ∈ Icc p q, (A μ - c • ι).IsInvertible) :
    domainSpectralFlow ι A p q =
      domainSpectralFlow ι (fun ε ↦ A p - ε • ι) 0 c -
        domainSpectralFlow ι (fun ε ↦ A q - ε • ι) 0 c := by
  have hrect := domainSpectralFlow_add_domainSpectralFlow_eq_add hι
    (G := fun ε μ ↦ A μ - ε • ι) hpq hc
    ((hA.comp continuousOn_snd fun _ (hz : _ ∈ Icc 0 c ×ˢ Icc p q) ↦ hz.2).sub
      (continuousOn_fst.smul continuousOn_const))
    (fun ε _ μ hμ ↦ inner_sub_smul_apply_comm (hSymm μ hμ) ε)
    (fun ε _ μ hμ ↦ exists_isInvertible_smul_sub_sub_smul (hinv μ hμ) ε)
  have h0 : domainSpectralFlow ι (fun μ ↦ A μ - (0 : ℝ) • ι) p q = domainSpectralFlow ι A p q :=
    domainSpectralFlow_congr fun μ _ ↦ by simp
  beta_reduce at hrect
  rw [h0, domainSpectralFlow_eq_zero_of_forall_isInvertible (A := fun μ ↦ A μ - c • ι) hι hpq
    (hA.sub continuousOn_const)
    (fun μ hμ ↦ inner_sub_smul_apply_comm (hSymm μ hμ) c) hinv, add_zero] at hrect
  omega

end TauCeti
