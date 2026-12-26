/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.DividedPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Divided powers on the final strands of a cyclotomic quotient

Fix a colour $`c` and strand counts $`n` and $`m`. In the cyclotomic quotient $`R^{\Lambda}_{n+m}`,
place the quiver Hecke algebra $`R_m` on the last $`m` strands. The images of $`e(c^m)` and of the
divided-power idempotent $`e(c^m)` are the idempotents $`e(n, c^m) = \iota(1 \otimes e(c^m))` and
$`e(n, c^m) = \iota(1 \otimes e(c^m))`, the sums of $`e(i c^m)` and of $`e(i) \otimes e(c^m)` over
all colour sequences $`i` of the first $`n` strands.

Cutting a module $`M` over $`R^{\Lambda}_{n+m}` by $`e(n, c^m)` keeps the part of $`M` on which the
last $`m` strands carry colour $`c`, the module underlying $`m` successive restrictions along $`c`;
cutting by $`e(n, c^m)` gives the module underlying divided-power restriction. The decomposition of
$`e(c^m)` into $`m!` orthogonal idempotents equivalent to $`e(c^m)` transports to
$`R^{\Lambda}_{n+m}`, so:

* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_linearEquiv_pi_smul_top_finalBlockMap_dividedPowerIdempotent)}`exists_linearEquiv_pi_smul_top_finalBlockMap_dividedPowerIdempotent`:
  $`e(n, c^m)M \cong (e(n, c^m)M)^{m!}`, compatibly with the action of $`R^{\Lambda}_n` on the first
  $`n` strands;
* {forward (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_linearEquiv_pi_span_finalBlockMap_dividedPowerIdempotent)}`exists_linearEquiv_pi_span_finalBlockMap_dividedPowerIdempotent`:
  $`R^{\Lambda}_{n+m} e(n, c^m) \cong (R^{\Lambda}_{n+m} e(n, c^m))^{m!}` as left
  $`R^{\Lambda}_{n+m}`-modules, compatibly with right multiplication by $`R^{\Lambda}_n`. These are
  the bimodules defining $`m`-fold induction along $`c` and divided-power induction.

These are the module-level content of the ungraded decompositions $`E_i^m \cong (E_i^m)^{\oplus m!}`
and $`F_i^m \cong (F_i^m)^{\oplus m!}` of the divided-power functors between cyclotomic quotients;
the functors themselves, their grading shifts and the passage to fixed content are not constructed
here. The statements hold over every commutative ring, for all parameters and every weight
$`\Lambda`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the divided-power functors.
* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  §2.2, for the divided-power idempotents.
-/

public section

noncomputable section

open scoped Pointwise TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n m : ℕ) (c : I)

/-- *$`e(n, c^m)M \cong (e(n, c^m)M)^{m!}`.* For every module $`M` over the cyclotomic quotient
$`R^{\Lambda}_{n+m}`, the piece of $`M` cut out by $`e(n, c^m)`, the image of $`e(c^m)` on the last
{lean}`m` strands, is isomorphic as a {lean}`k`-module to $`m!` copies of the piece cut out by
$`e(n, c^m)`, the image of the divided-power idempotent, indexed by the Artin exponents. The
isomorphism commutes with the action of $`R^{\Lambda}_n` on the first {lean}`n` strands. The same
splitting elements give the displayed forward and inverse formulas for every module, so the
equivalences commute with module maps. -/
theorem exists_linearEquiv_pi_smul_top_finalBlockMap_dividedPowerIdempotent :
    ∃ g t : ArtinExponent m → QuiverHeckeAlgebra P m,
      ∀ (M : Type*) [AddCommMonoid M]
        [Module (CyclotomicQuiverHeckeAlgebra P (n + m) Λ) M] [Module k M]
        [IsScalarTower k (CyclotomicQuiverHeckeAlgebra P (n + m) Λ) M],
      ∃ Φ : ↥(finalBlockMap P Λ n m (e fun _ => c) • (⊤ : Submodule k M)) ≃ₗ[k]
        (ArtinExponent m → ↥(finalBlockMap P Λ n m
          (QuiverHeckeAlgebra.dividedPowerIdempotent P m c) • (⊤ : Submodule k M))),
      (∀ (x : ↥(finalBlockMap P Λ n m (e fun _ => c) • (⊤ : Submodule k M)))
        (a : ArtinExponent m), (Φ x a : M) = finalBlockMap P Λ n m (t a) • (x : M)) ∧
      (∀ x, (Φ.symm x : M) = ∑ a, finalBlockMap P Λ n m (g a) • (x a : M)) ∧
      ∀ (z : CyclotomicQuiverHeckeAlgebra P n Λ)
        (x : ↥(finalBlockMap P Λ n m (e fun _ => c) • (⊤ : Submodule k M)))
        (hx : initialBlockMap P Λ n (n + m) (by omega) z • (x : M) ∈
          finalBlockMap P Λ n m (e fun _ => c) • (⊤ : Submodule k M))
        (a : ArtinExponent m),
        (Φ ⟨initialBlockMap P Λ n (n + m) (by omega) z • (x : M), hx⟩ a : M) =
          initialBlockMap P Λ n (n + m) (by omega) z • (Φ x a : M) := by
  obtain ⟨g, t, h⟩ := exists_linearEquiv_pi_smul_top_map_dividedPowerIdempotent P m c
    (finalBlockMap P Λ n m)
  refine ⟨g, t, ?_⟩
  intro M _ _ _ _
  obtain ⟨Φ, hforward, hinverse, hΦ⟩ := h k M
  exact ⟨Φ, hforward, hinverse,
    fun z => hΦ _ (commute_initialBlockMap_finalBlockMap P Λ n m z)⟩

/-- *$`R^{\Lambda}_{n+m} e(n, c^m) \cong (R^{\Lambda}_{n+m} e(n, c^m))^{m!}`.* In the cyclotomic
quotient $`R^{\Lambda}_{n+m}`, the left ideal generated by $`e(n, c^m)`, the image of $`e(c^m)` on
the last {lean}`m` strands, is a direct sum of $`m!` copies of the left ideal generated by
$`e(n, c^m)`, the image of the divided-power idempotent, indexed by the Artin exponents. The
isomorphism of left $`R^{\Lambda}_{n+m}`-modules commutes with right multiplication by
$`R^{\Lambda}_n` on the first {lean}`n` strands. -/
theorem exists_linearEquiv_pi_span_finalBlockMap_dividedPowerIdempotent :
    ∃ Φ : Ideal.span {(finalBlockMap P Λ n m (e fun _ => c))} ≃ₗ[
        CyclotomicQuiverHeckeAlgebra P (n + m) Λ] (ArtinExponent m →
          Ideal.span {(finalBlockMap P Λ n m (QuiverHeckeAlgebra.dividedPowerIdempotent P m c))}),
      ∀ (z : CyclotomicQuiverHeckeAlgebra P n Λ)
        (x : Ideal.span {(finalBlockMap P Λ n m (e fun _ => c))})
        (hx : x.val * initialBlockMap P Λ n (n + m) (by omega) z ∈
          Ideal.span {(finalBlockMap P Λ n m (e fun _ => c))})
        (a : ArtinExponent m),
        (Φ ⟨x.val * initialBlockMap P Λ n (n + m) (by omega) z, hx⟩ a).val =
          (Φ x a).val * initialBlockMap P Λ n (n + m) (by omega) z := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_pi_span_map_dividedPowerIdempotent P m c
    (finalBlockMap P Λ n m)
  exact ⟨Φ, fun z => hΦ _ (commute_initialBlockMap_finalBlockMap P Λ n m z)⟩

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
