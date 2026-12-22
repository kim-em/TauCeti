/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.Star
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
public import TauCeti.RingTheory.Ideal.Quotient.Star
public import TauCeti.RingTheory.TraceFunctional.Star
import Mathlib.Algebra.Star.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Hermitian Markov trace forms

At a self-adjoint loop parameter, every Markov trace preserves the analytic adjoint. Thus its
sesquilinear trace form $`H(x, y) = \operatorname{tr}(\operatorname{star}(x) \cdot y)` is Hermitian,
and strand inclusion scales this form by the loop parameter. The identity
{name}`LinearMap.traceSesqForm_mul_left` makes left multiplication by a generator self-adjoint for
this pairing ({forward}`LinearMap.traceSesqForm_e_mul_left`). These facts hold over any commutative
star semiring, without positivity or invertibility assumptions on the parameter.

Together with {name}`LinearMap.star_mem_traceRadical_iff` and {name}`LinearMap.ker_traceSesqForm`,
the adjoint identity shows that the trace radical is star-stable
({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.instIsStarTraceRadical)}`IsMarkovTrace.instIsStarTraceRadical`)
and is precisely the kernel of the Hermitian form, so for self-adjoint $`\delta`,
{name (full := TauCeti.TemperleyLieb.IsMarkovTrace.quotientStrandIncl)}`IsMarkovTrace.quotientStrandIncl`
preserves the adjoint
({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.quotientStrandIncl_star)}`IsMarkovTrace.quotientStrandIncl_star`)
and bundles as the $`\star`-algebra homomorphism
{forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.quotientStrandStarAlgHom)}`IsMarkovTrace.quotientStrandStarAlgHom`
at every level $`n \ge 0`, without positivity or invertibility assumptions on $`\delta`. Likewise,
the first-strand shift preserves adjoints
({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.quotientShift_star)}`IsMarkovTrace.quotientShift_star`)
and defines a unital star homomorphism
{forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.quotientShiftStarAlgHom)}`IsMarkovTrace.quotientShiftStarAlgHom`.
Positivity and the identification of that kernel with the zero-length vectors are separate
questions.

## References

* D. Penneys, _Unitary Quantum Symmetries Lite_, Chapter 4, Sections 4.3–4.5.
* V. F. R. Jones, _Index for subfactors_, Invent. Math. 72 (1983), 1–25.
-/

public section

namespace TauCeti.TemperleyLieb

section Semiring

variable {R : Type*} [CommSemiring R] [StarRing R] {δ : R} [hδ : Fact (IsSelfAdjoint δ)]
  {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}

namespace IsMarkovTrace

/-- At a self-adjoint loop parameter, every Markov trace preserves the analytic adjoint.
In particular, over $`\mathbb{C}` with real loop parameter, the adjoint conjugates the trace. -/
@[simp]
theorem map_star (htr : IsMarkovTrace R δ tr) (n : ℕ) (x : TemperleyLieb R δ n) :
    tr n (star x) = star (tr n x) := by
  -- Conjugating both the input and output gives another Markov family, so Markov uniqueness
  -- yields the adjoint identity.
  let tr' (n : ℕ) := (star (WithConv.toConv (tr n))).ofConv
  have happly (n : ℕ) (x : TemperleyLieb R δ n) : tr' n x = star (tr n (star x)) := by
    simp [tr']
  have htr' : IsMarkovTrace R δ tr' := by
    constructor
    · intro n
      simp [happly, htr.map_one, hδ.out.star_eq]
    · intro n x y
      simp only [happly, star_mul, htr.map_mul_comm n (star y)]
    · intro n x
      simp only [happly, ← strandIncl_star, htr.map_strandIncl, star_mul, hδ.out.star_eq,
        mul_comm]
    · intro n x
      simp only [happly, star_mul, star_e, ← strandIncl_star,
        htr.map_mul_comm (n + 2) (e δ (Fin.last n)), htr.map_strandIncl_mul_e_last]
  have heq := LinearMap.congr_fun (congrFun (htr.unique htr') n) (star x)
  simpa only [happly, star_star] using heq

/-- The sesquilinear form of a Markov trace is Hermitian. -/
theorem traceSesqForm_isSymm (htr : IsMarkovTrace R δ tr) (n : ℕ) :
    (tr n).traceSesqForm.IsSymm :=
  (tr n).traceSesqForm_isSymm (htr.map_star n)

/-- Adding a strand scales the Hermitian trace form by the loop parameter. -/
theorem traceSesqForm_strandIncl (htr : IsMarkovTrace R δ tr) {n : ℕ}
    (x y : TemperleyLieb R δ (n + 1)) :
    (tr (n + 2)).traceSesqForm (strandIncl x) (strandIncl y) =
      δ * (tr (n + 1)).traceSesqForm x y := by
  simp only [LinearMap.traceSesqForm_apply, ← strandIncl_star, ← map_mul,
    htr.map_strandIncl]

end IsMarkovTrace

/-- Left multiplication by a Temperley–Lieb generator is self-adjoint for the trace
pairing {lean}`τ.traceSesqForm` when the loop parameter {lean}`δ` is self-adjoint. No Markov trace
axioms are required. -/
theorem _root_.LinearMap.traceSesqForm_e_mul_left {n : ℕ} (τ : TemperleyLieb R δ n →ₗ[R] R)
    (i : Fin (n - 1)) (x y : TemperleyLieb R δ n) :
    τ.traceSesqForm (e δ i * x) y = τ.traceSesqForm x (e δ i * y) := by
  simpa only [star_e] using τ.traceSesqForm_mul_left (e δ i) x y

end Semiring

variable {R : Type*} [CommRing R] [StarRing R] {δ : R} [Fact (IsSelfAdjoint δ)]

/-- At a self-adjoint loop parameter, the trace radical of a Markov trace is star-stable. -/
theorem IsMarkovTrace.isStar_traceRadical {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (n : ℕ) : (htr.traceRadical n).IsStar :=
  ⟨fun ha ↦ ((tr n).star_mem_traceRadical_iff (htr.map_mul_comm n) (htr.map_star n)).mpr ha⟩

namespace IsMarkovTrace

variable {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (htr : IsMarkovTrace R δ tr)

instance instIsStarTraceRadical (n : ℕ) : (htr.traceRadical n).IsStar :=
  htr.isStar_traceRadical n

/-- The quotient strand map preserves the analytic adjoint. -/
@[simp]
theorem quotientStrandIncl_star (n : ℕ) (x : htr.Quotient n) :
    htr.quotientStrandIncl n (star x) = star (htr.quotientStrandIncl n x) := by
  rw [quotientStrandIncl_def]
  exact Ideal.quotientMapₐ_star _ _ _ _ (strandInclAll_star n) x

/-- $`\operatorname{quotientStrandIncl}(n)` bundled as a unital $`\star`-algebra homomorphism
{lean}`htr.Quotient n →⋆ₐ[R] htr.Quotient (n + 1)` ($`n \ge 0`), injective at every successor level
$`n + 1` and at level $`0` whenever $`(\delta \cdot \cdot)` is injective. -/
def quotientStrandStarAlgHom (n : ℕ) :
    htr.Quotient n →⋆ₐ[R] htr.Quotient (n + 1) :=
  { htr.quotientStrandIncl n with map_star' := htr.quotientStrandIncl_star n }

/-- Forgetting the star structure on {name}`quotientStrandStarAlgHom` recovers
{name}`quotientStrandIncl`. -/
@[simp]
theorem quotientStrandStarAlgHom_toAlgHom (n : ℕ) :
    (htr.quotientStrandStarAlgHom n).toAlgHom = htr.quotientStrandIncl n := (rfl)

/-- Evaluating {name}`quotientStrandStarAlgHom` agrees with {name}`quotientStrandIncl`. -/
@[simp]
theorem quotientStrandStarAlgHom_apply (n : ℕ) (x : htr.Quotient n) :
    htr.quotientStrandStarAlgHom n x = htr.quotientStrandIncl n x := (rfl)

/-- The quotient shift preserves adjoints at self-adjoint loop parameters. -/
@[simp]
theorem quotientShift_star (n : ℕ) (x : htr.Quotient n) :
    htr.quotientShift n (star x) = star (htr.quotientShift n x) := by
  rw [quotientShift_def]
  exact Ideal.quotientMapₐ_star _ _ _ _ (strandShift_star n) x

/-- The first-strand shift bundled as a unital star homomorphism. -/
def quotientShiftStarAlgHom (n : ℕ) : htr.Quotient n →⋆ₐ[R] htr.Quotient (n + 1) :=
  { htr.quotientShift n with map_star' := htr.quotientShift_star n }

/-- Forgetting the adjoint recovers the algebraic shift. -/
@[simp]
theorem quotientShiftStarAlgHom_toAlgHom (n : ℕ) :
    (htr.quotientShiftStarAlgHom n).toAlgHom = htr.quotientShift n := (rfl)

/-- The bundled star map acts by the algebraic shift. -/
@[simp]
theorem quotientShiftStarAlgHom_apply (n : ℕ) (x : htr.Quotient n) :
    htr.quotientShiftStarAlgHom n x = htr.quotientShift n x := (rfl)

end IsMarkovTrace

/-- The spin-model Markov trace preserves the analytic adjoint, even when its unit parameter
is not self-adjoint: only the loop parameter must be self-adjoint. -/
@[simp]
theorem markovTrace_star (q : Rˣ) (h : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) {n : ℕ}
    (x : TemperleyLieb R δ n) : markovTrace q h (star x) = star (markovTrace q h x) :=
  (isMarkovTrace_markovTrace q h).map_star n x

/-- At a self-adjoint loop parameter, the trace radical of the spin-model Markov trace is
star-stable. -/
instance instIsStarTraceRadicalMarkovTrace (q : Rˣ) (h : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))
    (n : ℕ) :
    ((markovTrace (n := n) q h).traceRadical (markovTrace_mul_comm q h)).IsStar :=
  (isMarkovTrace_markovTrace q h).isStar_traceRadical n

end TauCeti.TemperleyLieb
