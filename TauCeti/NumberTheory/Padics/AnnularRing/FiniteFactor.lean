/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import TauCeti.Algebra.MonoidAlgebra.LocalRing
public import TauCeti.NumberTheory.Padics.AnnularRing.Local
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
public import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentEval
import TauCeti.Algebra.MonoidAlgebra.Exactness
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite factor of the annular coefficient ring

Put $`q = p` for odd $`p` and $`q = 4` for $`p = 2`, and
$`\Delta = (\mathbb{Z}/q\mathbb{Z})^\times`, the finite factor of
$`\mathbb{Z}_p^x \simeq \Delta \times \mathbb{Z}_p`
({name}`TauCeti.padicIntUnitsEquivZModUnitsProd`). This file adjoins $`\Delta` to the annular
coefficient ring $`H = \mathbb{Z}_p[\![T, p/T]\!]` ({name}`TauCeti.AnnularRing` applied to $`p`) as
the group ring $`H[\Delta]`, Mathlib's
$`\operatorname{MonoidAlgebra}(\operatorname{AnnularRing}(p), \Delta)`. Base change along
$`\mathbb{Z}_p \to H` identifies it with $`H \otimes_{\mathbb{Z}_p} \mathbb{Z}_p[\Delta]`, the
coefficient ring $`\mathbb{Z}_p[\![T, p/T]\!] \otimes \mathbb{Z}_p[\Delta]` of Liu–Wan–Xiao, by
Mathlib's {name}`MonoidAlgebra.scalarTensorEquiv`.

The ideal $`(p, T) = (T)` of $`H` ({name}`TauCeti.AnnularRing.span_p_T_eq_span_T`) generates the
same ideal of $`H[\Delta]` ({forward}`TauCeti.AnnularRing.span_p_T_eq_span_T_monoidAlgebra`). Beyond
this the two cases of $`p` behave differently:

* At $`p = 2`, $`\Delta = (\mathbb{Z}/4\mathbb{Z})^\times = \{\pm 1\}` is a $`2`-group and $`2` is
  not a unit of the local ring $`H`, so $`H[\Delta]` is local
  ({forward}`TauCeti.AnnularRing.instIsLocalRingMonoidAlgebraTwo`). Its maximal ideal is
  $`(T, U, \delta - 1)` with $`\delta = -1`
  ({forward}`TauCeti.AnnularRing.maximalIdeal_monoidAlgebra_two_eq_span`): besides the maximal ideal
  $`(T, U)` of $`H` it contains $`\delta - 1`. In particular $`0` and $`1` are the only idempotents
  ({forward}`TauCeti.AnnularRing.isIdempotentElem_monoidAlgebra_two_iff`): the splitting idempotents
  $`(1 \pm \delta) / 2` need $`2` inverted, and $`H[\Delta]` is not $`H \times H`.
* At odd $`p`, the order $`p - 1` of $`\Delta` is a unit of $`\mathbb{Z}_p`, and $`\mathbb{Z}_p`
  contains the values of the $`p - 1` characters $`\chi` (monoid homomorphisms from $`\Delta` to
  $`\mathbb{Z}_p^\times`). Their idempotents $`(p - 1)^{-1} \sum_{\delta} \chi(\delta)^{-1} \delta`
  are integral and split $`H[\Delta]` as the product of $`p - 1` copies of $`H`
  ({forward}`TauCeti.AnnularRing.nonempty_algEquiv_pi_monoidAlgebra_of_ne_two`); the canonical
  splitting is evaluation at the characters, {name}`TauCeti.MonoidAlgebra.charEvalPiAlgEquiv`. So
  $`H[\Delta]` is not local
  ({forward}`TauCeti.AnnularRing.not_isLocalRing_monoidAlgebra_of_ne_two`).

## References

* R. Liu, D. Wan and L. Xiao, _The eigencurve over the boundary of weight space_, Duke Math. J.
  166 (2017), Lemma 3.15.
-/

public section

open IsLocalRing _root_.MonoidAlgebra
open scoped TensorProduct

namespace TauCeti.AnnularRing

/-- The group ring `H[Δ]` of the finite factor is the base change `H ⊗_{ℤ_p} ℤ_p[Δ]` of the group
ring `ℤ_p[Δ]`. -/
noncomputable example (p : ℕ) [Fact p.Prime] :
    AnnularRing p ⊗[ℤ_[p]] _root_.MonoidAlgebra ℤ_[p] (ZMod (p ^ padicUnitsDepth p))ˣ ≃ₐ[
      AnnularRing p] _root_.MonoidAlgebra (AnnularRing p) (ZMod (p ^ padicUnitsDepth p))ˣ :=
  _root_.MonoidAlgebra.scalarTensorEquiv ℤ_[p] (AnnularRing p)

variable {p : ℕ} [Fact p.Prime]

/-- The ideal $`(p, T) = (T)` of the annular coefficient ring generates the same ideal of every
group ring $`H[G]`. -/
theorem span_p_T_eq_span_T_monoidAlgebra (G : Type*) [Monoid G] :
    Ideal.span {(p : _root_.MonoidAlgebra (AnnularRing p) G),
        algebraMap (AnnularRing p) (_root_.MonoidAlgebra (AnnularRing p) G) T} =
      Ideal.span {algebraMap (AnnularRing p) (_root_.MonoidAlgebra (AnnularRing p) G) T} := by
  have h := congrArg
    (Ideal.map (algebraMap (AnnularRing p) (_root_.MonoidAlgebra (AnnularRing p) G)))
    (span_p_T_eq_span_T (p := p))
  simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast] using h

/-! ### The finite factor at $`p = 2` -/

/-- At $`p = 2`, the group ring $`H[\Delta]` of the finite factor
$`\Delta = (\mathbb{Z}/4\mathbb{Z})^x` over the annular coefficient ring is local: $`\Delta` is a
$`2`-group and $`2` is not a unit of the local ring $`H`. -/
instance instIsLocalRingMonoidAlgebraTwo :
    IsLocalRing (_root_.MonoidAlgebra (AnnularRing 2) (ZMod (2 ^ padicUnitsDepth 2))ˣ) :=
  TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup not_isUnit_p
    (IsPGroup.of_card (n := 1) natCard_zmodUnits_two)

/-- *The maximal ideal of $`H[\Delta]` at $`p = 2`.* For
$`\Delta = (\mathbb{Z}/4\mathbb{Z})^\times = \{\pm 1\}` with generator $`\delta = -1`, the maximal
ideal of the local ring $`H[\Delta]` is $`(T, U, \delta - 1)`: the elements whose augmentation lies
in the maximal ideal $`(T, U)` of $`H`. -/
theorem maximalIdeal_monoidAlgebra_two_eq_span :
    maximalIdeal (_root_.MonoidAlgebra (AnnularRing 2) (ZMod (2 ^ padicUnitsDepth 2))ˣ) =
      Ideal.span
        {algebraMap (AnnularRing 2) (_root_.MonoidAlgebra (AnnularRing 2) _) T,
          algebraMap (AnnularRing 2) (_root_.MonoidAlgebra (AnnularRing 2) _) U,
          single (-1) 1 - 1} := by
  have hg : Subgroup.zpowers (-1 : (ZMod (2 ^ padicUnitsDepth 2))ˣ) = ⊤ :=
    eq_top_iff.2 fun δ _ ↦ by
      rcases δ.eq_one_or_eq_neg_one_of_zmodUnits_two with rfl | rfl
      exacts [one_mem _, Subgroup.mem_zpowers _]
  rw [TauCeti.MonoidAlgebra.maximalIdeal_eq_map_sup_ker_augmentation, maximalIdeal_eq_span_T_U,
    TauCeti.MonoidAlgebra.ker_augmentation_eq_span_single_sub_one _ hg, Ideal.map_span,
    ← Ideal.span_union, Set.image_insert_eq, Set.image_singleton, Set.insert_union,
    Set.singleton_union]

/-- At $`p = 2`, the only idempotents of the group ring $`H[\Delta]` of
$`\Delta = (\mathbb{Z}/4\mathbb{Z})^x` are $`0` and $`1`: the idempotents $`(1 \pm \delta) / 2` that
split $`H[\Delta]` after inverting $`2` are not integral. -/
theorem isIdempotentElem_monoidAlgebra_two_iff
    {e : _root_.MonoidAlgebra (AnnularRing 2) (ZMod (2 ^ padicUnitsDepth 2))ˣ} :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 :=
  ⟨IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing, by
    rintro (rfl | rfl)
    exacts [.zero, .one]⟩

/-! ### The finite factor at odd $`p` -/

/-- *The splitting of $`H[\Delta]` at odd {lean}`p`.* At odd {lean}`p`, the character idempotents
$`(p - 1)^{-1} \sum_{\delta} \chi(\delta)^{-1} \delta` of the characters $`\chi` (monoid
homomorphisms from $`\Delta` to $`\mathbb{Z}_p^\times`) are integral, and split the group ring
$`H[\Delta]` as a product of $`p - 1` copies of $`H`. The canonical splitting is evaluation at the
characters, {name}`TauCeti.MonoidAlgebra.charEvalPiAlgEquiv`. -/
theorem nonempty_algEquiv_pi_monoidAlgebra_of_ne_two (hp : p ≠ 2) :
    Nonempty (_root_.MonoidAlgebra (AnnularRing p) (ZMod (p ^ padicUnitsDepth p))ˣ ≃ₐ[AnnularRing p]
      (Fin (p - 1) → AnnularRing p)) := by
  have hcard : Nat.card ((ZMod (p ^ padicUnitsDepth p))ˣ →* ℤ_[p]ˣ) = p - 1 := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, natCard_zmodUnits_of_ne_two hp]
  exact ⟨(TauCeti.MonoidAlgebra.charEvalPiAlgEquiv ℤ_[p]
    (isUnit_natCard_zmodUnits_of_ne_two hp)).trans
      (AlgEquiv.piCongrLeft (AnnularRing p) (fun _ ↦ AnnularRing p)
        (Finite.equivFinOfCardEq hcard))⟩

/-- At odd {lean}`p`, the group ring $`H[\Delta]` of the finite factor is not local: $`\Delta` has
order $`p - 1`, so it is not a {lean}`p`-group. -/
theorem not_isLocalRing_monoidAlgebra_of_ne_two (hp : p ≠ 2) :
    ¬IsLocalRing (_root_.MonoidAlgebra (AnnularRing p) (ZMod (p ^ padicUnitsDepth p))ˣ) := by
  rw [TauCeti.MonoidAlgebra.isLocalRing_iff_isPGroup not_isUnit_p, IsPGroup.iff_card,
    natCard_zmodUnits_of_ne_two hp]
  rintro ⟨n, hn⟩
  have h2 := (Fact.out : p.Prime).two_le
  cases n with
  | zero => rw [pow_zero] at hn; omega
  | succ n =>
    have : p ≤ p ^ (n + 1) := Nat.le_self_pow (by omega) p
    omega

end TauCeti.AnnularRing
