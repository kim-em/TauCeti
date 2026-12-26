/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.TorusLift
import scripts.DocRoles

set_option doc.verso true

/-!
# Shintani lifting of eigenvalue sums

For a finite-field extension $`k \subseteq k'`, a field $`K \supseteq k`, and a function
$`\eta : K \to \mathbb{C}`, this file specializes the general rank-induction lifting theorems in
{module}`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift` to Green's
cuspidal function $`C_{\eta} = \operatorname{greenCuspidal}(K, \eta)` and the eigenvalue sum
$`\beta_{\eta} = \operatorname{eigenvalueSum}(K, \eta)`:

* {forward}`TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius`: an $`R`-lift
  of $`C_{\eta} \cdot \mu` yields an $`R`-lift of $`\beta_{\eta}`.
* {forward (full := TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_pointwiseMul_moebius)}`exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_pointwiseMul_moebius`:
  if for every positive rank $`m + 1` some $`R`-linear combination of characters of
  $`\operatorname{GL}_{m+1}(k') \rtimes \operatorname{Gal}(k'/k)` descends to $`C_{\eta} \cdot \mu`,
  then $`\beta_{\eta}` lifts over $`R` (handling rank $`0` automatically).
* {forward}`TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum`: for $`K \supseteq k'` algebraically
  closed and a multiplicative character $`\theta` of $`K`, the eigenvalue sum $`\beta_{\theta}`
  lifts over every $`R`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from the source's Brauer-lift lifting lemma in
  [src/Lib/LocalGL/Shintani/CosetDescent.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Shintani/CosetDescent.lean)
  of grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207), Apache 2.0, Copyright 2026 Anthropic PBC).
  {forward (full := TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum)}`exists_liftsTo_eigenvalueSum`
  ports the same lemma from leanprover-community/riemann-hypothesis at
  [bc0e48a9c6][riemannhypothesis-bc0e48a]
  (https://github.com/leanprover-community/riemann-hypothesis, the same path, Apache 2.0).

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace TauCeti.HallAlgebra

variable {R k k' K : Type*} [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k']
  [CommRing R] [Algebra R ℂ] [Field K] [Algebra k K]

/-- If $`C_{\eta} \cdot \mu` lifts over {lean}`R`, then the eigenvalue sum
$`\beta_{\eta} = \operatorname{eigenvalueSum}(K, \eta)` lifts over {lean}`R`.
-/
theorem exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius (η : K → ℂ) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k) I) :
    ∃ B : HallAlgebra k', LiftsTo R (eigenvalueSum K η : HallAlgebra k) B :=
  hI.exists_of_pointwiseMul_moebius (greenCuspidal_mul_constOne (k := k) K η) (fun _ ↦ rfl)
    (greenCuspidal_eq_mul_constOne (k := k) K η fun _ ↦ rfl)

/-- If for every positive rank $`m + 1` some {lean}`R`-linear combination of characters of
$`\operatorname{GL}_{m+1}(k') \rtimes \operatorname{Gal}(k'/k)` descends to $`C_{\eta} \cdot \mu`,
then the eigenvalue sum $`\beta_{\eta} = \operatorname{eigenvalueSum}(K, \eta)` lifts over
{lean}`R`. -/
theorem exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_pointwiseMul_moebius (η : K → ℂ)
    (h : ∀ m : ℕ, ∃ Φ ∈ Submodule.span R
        (Set.range (FDRep.character (G := GalSemidirect k k' (Fin (m + 1))))),
      DescendsTo (k := k) (k' := k') Φ
        (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k)) :
    ∃ B : HallAlgebra k', LiftsTo R (eigenvalueSum K η : HallAlgebra k) B := by
  obtain ⟨I, hI⟩ : ∃ I : HallAlgebra k',
      LiftsTo R (fun c ↦ greenCuspidal K η c * moebius c : HallAlgebra k) I := by
    refine LiftsTo.exists_of_descendsTo ?_
    rintro (_ | m)
    · refine ⟨0, zero_mem _, descendsTo_iff_forall.mpr fun _ _ _ _ _ _ ↦ ?_⟩
      simp [toClassFunction_apply, greenCuspidal_eq_zero_of_dim_eq_zero K η]
    · exact h m
  exact exists_liftsTo_eigenvalueSum_of_pointwiseMul_moebius (k := k) (k' := k') (R := R) η hI

open scoped TensorProduct in
/-- For an algebraically closed field $`K \supseteq k'` and a multiplicative character {lean}`θ` of
{lean}`K`, the eigenvalue sum $`\beta_{\theta} = \operatorname{eigenvalueSum}(K, \theta)` lifts over
every {lean}`R`: some $`B` in {lean}`HallAlgebra k'` satisfies
$`\operatorname{LiftsTo}(R, \beta_{\theta}, B)`. -/
theorem exists_liftsTo_eigenvalueSum [Algebra k' K] [IsScalarTower k k' K] [IsAlgClosed K]
    (θ : MulChar K ℂ) :
    ∃ B : HallAlgebra k', LiftsTo R (eigenvalueSum K θ : HallAlgebra k) B := by
  classical
  have : Fintype k' := .ofFinite k'
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  refine exists_liftsTo_eigenvalueSum_of_descendsTo_greenCuspidal_pointwiseMul_moebius θ fun m ↦ ?_
  let L := FiniteField.Extension k (ringChar k) (m + 1)
  have : Finite (k' ⊗[k] L) := Module.finite_of_finite k'
  have : Fintype (k' ⊗[k] L)ˣ := .ofFinite _
  obtain ⟨Φ, hΦ, hΦ_desc, -⟩ := exists_torus_induced_descendsTo (ι := Fin (m + 1))
    (by rw [FiniteField.finrank_extension, Fintype.card_fin]) θ
    (Algebra.TensorProduct.lift (Algebra.ofId k' K) (IsAlgClosed.lift : L →ₐ[k] K)
      fun _ _ ↦ .all _ _)
  exact ⟨Φ, Submodule.subset_span hΦ, hΦ_desc⟩

end TauCeti.HallAlgebra
