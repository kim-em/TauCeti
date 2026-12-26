/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.FieldTheory.IsAlgClosed.Cardinal
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Absolutely integrally closed valuation rings

Absolutely integrally closed valuation domains are the test objects for descent in the v- and
arc-topologies. This file shows that there are enough of them, and that they can be chosen small:

* every local domain, in particular every valuation domain, has an injective local homomorphism
  $`V \to W` to an absolutely integrally closed valuation domain $`W` in the same universe;
* every subset $`s` of an absolutely integrally closed valuation domain $`V` lies in an absolutely
  integrally closed valuation subring $`V_0 \subseteq V` of cardinality at most
  $`\max(\#s, \aleph_0)` whose inclusion into $`V` is a local homomorphism; so every ring
  homomorphism $`A \to V` factors through such a $`V_0` with $`\#V_0 \le \max(\#A, \aleph_0)`.

The second result bounds the size of the test valuation rings, which keeps quantification over
them within a fixed universe.

The subring $`V_0` is the trace $`V \cap L` of $`V` on an algebraically closed subfield $`L` of the
fraction field of $`V`. For any subfield $`L` of a field containing $`V`, this trace is a valuation
ring whose inclusion into $`V` is local ({name}`Subfield.valuationRing_comap` and
{name}`Subfield.isLocalHom_subtype_comap`, in
{module}`TauCeti.RingTheory.Valuation.ValuationRing.Basic`). It is absolutely integrally closed when
$`L` is algebraically closed and contained in the fraction field
({name}`Subfield.isAbsolutelyIntegrallyClosed_comap`, in
{module}`TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed`); this only uses that $`V`
is integrally closed.

## Main results

* {forward}`ValuationSubring.isAbsolutelyIntegrallyClosed`: a valuation subring of an algebraically
  closed field is absolutely integrally closed.
* {forward}`TauCeti.exists_injective_isLocalHom_isAbsolutelyIntegrallyClosed`: every local domain
  has an injective local homomorphism to an absolutely integrally closed valuation domain.
* {forward}`TauCeti.exists_subset_valuationRing_subring_cardinalMk_le`: a small absolutely
  integrally closed valuation subring containing a given subset.
* {forward}`RingHom.exists_range_le_valuationRing_subring_lift_cardinalMk_le`: the factorization of
  a ring homomorphism through a small absolutely integrally closed valuation subring.

## References

* B. Bhatt, A. Mathew, _The arc-topology_, Forum Math. Pi 9 (2021), Lemmas 3.28 and 3.29.
-/

public section

open Cardinal Polynomial

universe u v

namespace ValuationSubring

/-- A valuation subring of an algebraically closed field is absolutely integrally closed: it is
integrally closed, and its fraction field is the ambient field. -/
instance isAbsolutelyIntegrallyClosed {K : Type*} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) : TauCeti.IsAbsolutelyIntegrallyClosed A :=
  .of_isIntegrallyClosed_of_isAlgClosed K

end ValuationSubring

namespace TauCeti

/-- Every local domain {lean}`V`, in particular every valuation domain, has an injective local
homomorphism $`V \to W` to an absolutely integrally closed valuation domain $`W` in the same
universe. One can take for $`W` a valuation subring of an algebraic closure of the fraction field of
{lean}`V` dominating {lean}`V`. -/
theorem exists_injective_isLocalHom_isAbsolutelyIntegrallyClosed (V : Type u) [CommRing V]
    [IsDomain V] [IsLocalRing V] :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : IsAbsolutelyIntegrallyClosed W) (e : V →+* W), Function.Injective e ∧ IsLocalHom e := by
  let f := algebraMap V (AlgebraicClosure (FractionRing V))
  have hf : Function.Injective f :=
    (algebraMap (FractionRing V) _).injective.comp (IsFractionRing.injective V _)
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance,
    f.codRestrict W.toSubring hW, fun x y h ↦ hf congr(($h).val), hloc⟩

/-- Every subset {lean}`s` of an absolutely integrally closed valuation domain {lean}`V` lies in an
absolutely integrally closed valuation subring $`V_0` of {lean}`V` with
{forward_lean}`#V₀ ≤ max #s ℵ₀`, whose inclusion into {lean}`V` is a local homomorphism. The subring
is the trace of {lean}`V` on an algebraically closed subfield of the fraction field of {lean}`V`
containing {lean}`s`. -/
theorem exists_subset_valuationRing_subring_cardinalMk_le (V : Type*) [CommRing V] [IsDomain V]
    [ValuationRing V] [IsAbsolutelyIntegrallyClosed V] (s : Set V) :
    ∃ V₀ : Subring V, s ⊆ V₀ ∧ ValuationRing V₀ ∧ IsAbsolutelyIntegrallyClosed V₀ ∧
      IsLocalHom V₀.subtype ∧ #V₀ ≤ max #s ℵ₀ := by
  let K := FractionRing V
  have := IsAbsolutelyIntegrallyClosed.isAlgClosed (A := V) K
  obtain ⟨L, hsL, hL, hcard⟩ := exists_isAlgClosed_subfield_cardinalMk_le K (algebraMap V K '' s)
  refine ⟨L.toSubring.comap (algebraMap V K), fun x hx ↦
    Subring.mem_comap.mpr ((L.mem_toSubring _).mpr (hsL ⟨x, hx, rfl⟩)), inferInstance,
    inferInstance, inferInstance, ?_⟩
  -- `V ∩ L` is the preimage of `L` under the injective map `V → K`, so it is no larger than `L`,
  -- whose cardinality is bounded by that of `s`.
  calc #(L.toSubring.comap (algebraMap V K)) ≤ #L := by
        rw [← SetLike.coe_sort_coe, Subring.coe_comap, Subfield.coe_toSubring]
        exact mk_preimage_of_injective _ _ (IsFractionRing.injective V K)
    _ ≤ max #(algebraMap V K '' s) ℵ₀ := hcard
    _ ≤ max #s ℵ₀ := max_le_max_right ℵ₀ mk_image_le

end TauCeti

namespace RingHom

open TauCeti

/-- Every ring homomorphism {lean}`f : A →+* V` to an absolutely integrally closed valuation domain
factors through an absolutely integrally closed valuation subring $`V_0` of {lean}`V` with
{forward_lean}`#V₀ ≤ max #A ℵ₀`, whose inclusion into {lean}`V` is a local homomorphism. -/
theorem exists_range_le_valuationRing_subring_lift_cardinalMk_le {A : Type u} {V : Type v}
    [CommRing A] [CommRing V] [IsDomain V] [ValuationRing V] [IsAbsolutelyIntegrallyClosed V]
    (f : A →+* V) :
    ∃ V₀ : Subring V, f.range ≤ V₀ ∧ ValuationRing V₀ ∧ IsAbsolutelyIntegrallyClosed V₀ ∧
      IsLocalHom V₀.subtype ∧ lift.{u} #V₀ ≤ max (lift.{v} #A) ℵ₀ := by
  obtain ⟨V₀, hs, h₁, h₂, h₃, hcard⟩ :=
    exists_subset_valuationRing_subring_cardinalMk_le V (Set.range f)
  refine ⟨V₀, fun x hx ↦ hs (f.mem_range.mp hx), h₁, h₂, h₃, ?_⟩
  calc lift.{u} #V₀ ≤ lift.{u} (max #(Set.range f) ℵ₀) := lift_le.mpr hcard
    _ ≤ max (lift.{v} #A) ℵ₀ := by
        rw [lift_max, lift_aleph0]
        exact max_le_max_right ℵ₀ mk_range_le_lift

end RingHom
