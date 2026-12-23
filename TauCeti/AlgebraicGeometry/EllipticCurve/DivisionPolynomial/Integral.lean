/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# An integral-root criterion for the division polynomials $`\Phi_n` and $`\Psi\mathrm{Sq}_n`

This file is pure polynomial algebra about Mathlib's division polynomials. Its content is that
$`\Phi_n - C(c) \cdot \Psi\mathrm{Sq}_n` is *monic*, for every $`n` and $`c` — $`\Phi_n` is monic of
degree $`n^2` while $`\Psi\mathrm{Sq}_n` has degree at most $`n^2 - 1` — together with the
integral-root consequence: a solution of $`c \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)` is a root of
that monic polynomial, so it is integral over $`R`, and lies in $`R` when $`R` is integrally closed
in the ambient algebra.

No point of a curve occurs here. The $`x`-coordinates of $`P` and $`n \cdot P` satisfy exactly the
identity $`x' \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)`; combining the two is the descent step of
Nagell–Lutz,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent")}`WeierstrassCurve.isInteger_of_zsmul_isInteger`
in {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent`.

## Main results

* {forward}`WeierstrassCurve.monic_Φ_sub_C_mul_ΨSq`: $`\Phi_n - C(c) \cdot \Psi\mathrm{Sq}_n` is
  monic, unconditionally.
* {forward}`WeierstrassCurve.aeval_Φ_sub_C_mul_ΨSq_eq_zero_iff`: $`x` is a root of that polynomial
  exactly when it satisfies the coordinate identity $`c \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)`.
* {forward}`WeierstrassCurve.isInteger_of_mul_eval_ΨSq_eq_eval_Φ`: in any $`R`-algebra in which $`R`
  is integrally closed, if $`x' \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)` with $`x'` coming from $`R`,
  then so does $`x`.

The last needs only {name}`IsIntegrallyClosedIn` for $`R` in $`A` — no fraction field, no domain, no
unique factorization: it is an integral-root statement, not a rational-root one. Nor is any
condition on $`n` or on the characteristic required: monicity holds for every $`n : \mathbb{Z}`,
including when the characteristic divides $`n` and when $`n = 0`, because Mathlib's degree bound
{name (full := WeierstrassCurve.natDegree_ΨSq_le)}`natDegree_ΨSq_le` is itself unconditional.

## Provenance

Ported from the AINTLIB NagellLutz project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), at
[dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb]:
[LutzNagell/LutzNagellTheorem/PIDIntegralMultiple.lean][PIDIntegralMultiple], declarations the
source's monicity lemma for $`\Phi_n` minus a scalar multiple of $`\Psi\mathrm{Sq}_n` and the
integral-root half of [x\_isInteger\_of\_nsmul\_x\_isInteger][PIDIntegralMultiple-73].

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[PIDIntegralMultiple]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDIntegralMultiple.lean
[PIDIntegralMultiple-73]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDIntegralMultiple.lean#L73
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- $`\Phi_n - C(c) \cdot \Psi\mathrm{Sq}_n` is monic, for every $`n : \mathbb{Z}` and every
$`c : R`. -/
theorem monic_Φ_sub_C_mul_ΨSq (n : ℤ) (c : R) : (W.Φ n - C c * W.ΨSq n).Monic := by
  nontriviality R
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Φ_zero]
  refine Monic.sub_of_left (W.leadingCoeff_Φ n) (degree_lt_degree ?_)
  rw [natDegree_Φ]
  exact (natDegree_C_mul_le _ _).trans_lt (W.natDegree_ΨSq_lt hn)

section Root

variable {A : Type*} [CommRing A] [Algebra R A]

/-- {lean}`x` is a root of $`\Phi_n - C(c) \cdot \Psi\mathrm{Sq}_n` exactly when it satisfies the
coordinate identity $`c \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)` over {lean}`W.baseChange A`. -/
theorem aeval_Φ_sub_C_mul_ΨSq_eq_zero_iff {n : ℤ} {x : A} {c : R} :
    aeval x (W.Φ n - C c * W.ΨSq n) = 0 ↔
      algebraMap R A c * ((W.baseChange A).ΨSq n).eval x = ((W.baseChange A).Φ n).eval x := by
  rw [map_sub, sub_eq_zero, eq_comm]
  simp [baseChange, eval_map_algebraMap]

/-- *An integral-root criterion for $`\Phi_n` and $`\Psi\mathrm{Sq}_n`.*

If $`x' \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)` and {lean}`x'` comes from {lean}`R`, then so does
{lean}`x`: it is a root of the monic $`\Phi_n - C(c) \cdot \Psi\mathrm{Sq}_n`, and {lean}`R` is
integrally closed in {lean}`A`. -/
theorem isInteger_of_mul_eval_ΨSq_eq_eval_Φ [IsIntegrallyClosedIn R A] (n : ℤ)
    {x x' : A} (hx' : IsLocalization.IsInteger R x')
    (hid : x' * ((W.baseChange A).ΨSq n).eval x = ((W.baseChange A).Φ n).eval x) :
    IsLocalization.IsInteger R x := by
  obtain ⟨c, rfl⟩ := RingHom.mem_rangeS.mp hx'
  exact RingHom.mem_rangeS.mpr <| IsIntegrallyClosedIn.isIntegral_iff.mp
    ⟨_, W.monic_Φ_sub_C_mul_ΨSq n c, W.aeval_Φ_sub_C_mul_ΨSq_eq_zero_iff.mpr hid⟩

end Root

end WeierstrassCurve
