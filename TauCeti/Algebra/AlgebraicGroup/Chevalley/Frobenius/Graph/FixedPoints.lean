/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.GraphAutomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed points of graph–Frobenius maps on the simply connected Chevalley group

Let $`\sigma` be a symmetry of the Dynkin diagram of a valid type $`t`, with pinned graph
automorphism $`\gamma_{\sigma}` of the simply connected Chevalley group $`G_{\mathrm{sc}}(t)`, and
let $`A` be a commutative ring of exponential characteristic $`p`. This file studies the fixed
points of the *graph–Frobenius map* $`\gamma_{\sigma} \circ \operatorname{Frob}_q`, for $`q = p^k`.
When $`p` is prime, $`k \ne 0` and $`A` is an algebraic closure of {forward_lean}`ZMod p`, it is the
Steinberg endomorphism whose fixed points are the twisted groups $`{}^2A_n(q)`, $`{}^2D_n(q)`,
$`{}^3D_4(q)` and $`{}^2E_6(q)`; for $`\sigma = 1` it is the Frobenius itself. In characteristic
zero or for $`k = 0` the Frobenius is the identity and the map is $`\gamma_{\sigma}`.

The two factors commute, so if $`\sigma^r = 1` the $`r`-th power of the graph–Frobenius map is the
$`q^r`-Frobenius ({name}`TauCeti.DynkinType.chevalleyGraphAut_comp_frobenius_pow`). Its fixed points
are therefore fixed by the $`q^r`-Frobenius, and so are points over the subring of $`A` fixed by
$`x \mapsto x^{q^r}`. Consequently the fixed points do not change when $`A` is replaced by a smaller
ring containing that subring: if a ring homomorphism $`f` from $`B` to $`A` is injective and its
range contains the elements fixed by $`x \mapsto x^{q^r}`, then $`f` induces an isomorphism from the
fixed points of the graph–Frobenius map of $`G_{\mathrm{sc}}(t)(B)` onto those of
$`G_{\mathrm{sc}}(t)(A)`.

These statements hold for all $`p`, $`k` and $`r`, and assert no finiteness. The fixed points form a
finite group when the subring of $`A` fixed by $`x \mapsto x^{q^r}` is finite for some $`r` with
$`\sigma^r = 1`; this holds when $`A` is a domain, $`p` is prime and $`k \ne 0`, with $`r` the order
of $`\sigma`. When $`p` is prime, $`k \ne 0`, $`r \ne 0` and $`A` is an algebraic closure of
{forward_lean}`ZMod p`, taking $`B` the field with $`q^r` elements presents the twisted group as a
subgroup of the finite group $`G_{\mathrm{sc}}(t)(\mathbb{F}_{q^r})`, in the way
$`\operatorname{SU}_n(q)` sits in $`\operatorname{SL}_n(\mathbb{F}_{q^2})`.

## Main definitions

* {forward}`TauCeti.DynkinType.graphFrobeniusFixedMulEquiv`: the isomorphism from the fixed points
  of the graph–Frobenius map over $`B` onto its fixed points over $`A`.

## Main results

* {forward}`TauCeti.DynkinType.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius`:
  if $`\sigma^r = 1`, the fixed points of $`\gamma_{\sigma} \circ \operatorname{Frob}_{p^k}` are
  fixed by $`\operatorname{Frob}_{p^{k \cdot r}}`.
* {forward}`TauCeti.DynkinType.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_range_map`: every
  fixed point is the image of a point over the smaller ring.
* {forward}`TauCeti.DynkinType.map_fixedSubgroup_chevalleyGraphAut_comp_frobenius`: the descent to a
  smaller ring, as an equality of subgroups.
* {forward}`TauCeti.DynkinType.finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius`: the fixed
  points form a finite group when the subring fixed by $`x \mapsto x^{p^{k \cdot r}}` is finite.
* {forward}`TauCeti.DynkinType.finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius_of_isDomain`:
  over a domain of prime characteristic $`p` and for $`k \ne 0`, the fixed points form a finite
  group.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 11.
* R. W. Carter, _Finite Groups of Lie Type: Conjugacy Classes and Complex Characters_,
  §§1.17–1.19.
-/

public section

namespace TauCeti.DynkinType

universe v w

noncomputable section

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
variable (hσ : σ ∈ t.diagramSymmetry) (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-- If $`\sigma^r = 1`, every fixed point of the graph–Frobenius map
$`\gamma_{\sigma} \circ \operatorname{Frob}_{p^k}` is fixed by the Frobenius
$`\operatorname{Frob}_{p^{k \cdot r}}`. -/
theorem fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius {r : ℕ}
    (hr : σ ^ r = 1) :
    fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k A)) ≤
      fixedSubgroup ((t.scChevalleyDatum ht).frobenius p (k * r) A) := by
  -- Read the composite as an element of the monoid of endomorphisms under composition.
  have h := fixedSubgroup_le_fixedSubgroup_pow
    (show _root_.Monoid.End ((t.scChevalleyDatum ht).points A) from
      (t.chevalleyGraphAut ht hσ A : _ →* _).comp ((t.scChevalleyDatum ht).frobenius p k A)) r
  rwa [t.chevalleyGraphAut_comp_frobenius_pow ht hσ p k A hr] at h

/-- *The fixed points of a graph–Frobenius map form a finite group when the relevant Frobenius-fixed
subring is finite.* If $`\sigma^r = 1` and the subring of {name}`A` fixed by
$`x \mapsto x^{p^{k \cdot r}}` is finite, the fixed points of
$`\gamma_{\sigma} \circ \operatorname{Frob}_{p^k}` form a finite group. The value ring need not be a
domain. -/
theorem finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius {r : ℕ} (hr : σ ^ r = 1)
    [Finite ↥(frobeniusFixedSubring A p (k * r))] :
    Finite ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k A))) :=
  have := (t.scChevalleyDatum ht).finite_fixedSubgroup_frobenius p (k * r) A
  Finite.of_injective _ (Subgroup.inclusion_injective
    (t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius ht hσ p k A hr))

/-- *The fixed points of a graph–Frobenius map over a domain form a finite group*, in prime
characteristic {lean}`p`, stated as $`p \ne 1` for the exponential characteristic, and for a
nontrivial power $`p^k` of the Frobenius. For an algebraic closure of {lean}`ZMod p` these are the
fixed points of the Steinberg endomorphism of an ordinary or graph-twisted group of Lie type. In
characteristic zero or for $`k = 0` the map is the graph automorphism itself, whose fixed points
need not form a finite group. -/
theorem finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius_of_isDomain [IsDomain A]
    (hp : p ≠ 1) (hk : k ≠ 0) :
    Finite ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k A))) :=
  have := finite_frobeniusFixedSubring_of_ne_one A p hp (k * orderOf σ)
    (mul_ne_zero hk (orderOf_pos σ).ne')
  t.finite_fixedSubgroup_chevalleyGraphAut_comp_frobenius ht hσ p k A (pow_orderOf_eq_one σ)

/-! ## Descent to a smaller ring -/

variable {p k A} {B : Type w} [CommRing B] {f : B →+* A}

/-- *Every fixed point of a graph–Frobenius map comes from the smaller ring.* Let $`\sigma^r = 1`
and let {lean}`f : B →+* A` be injective with range containing every element of {name}`A` fixed by
$`x \mapsto x^{p^{k \cdot r}}`. Then every fixed point of
$`\gamma_{\sigma} \circ \operatorname{Frob}_{p^k}` on $`G_{\mathrm{sc}}(t)(A)` is the image of a
point of $`G_{\mathrm{sc}}(t)(B)`. -/
theorem fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_range_map
    (hinj : Function.Injective f) {r : ℕ} (hr : σ ^ r = 1)
    (hf : frobeniusFixedSubring A p (k * r) ≤ f.range) :
    fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k A)) ≤
      (((t.scChevalleyDatum ht).pointsPresentation B).map
        ((t.scChevalleyDatum ht).pointsPresentation A) f).range :=
  (t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_fixedSubgroup_frobenius ht hσ p k A
      hr).trans
    ((t.scChevalleyDatum ht).fixedSubgroup_frobenius_le_range_map hinj hf)

variable [ExpChar B p]

/-- *Descent of the fixed points of a graph–Frobenius map.* Let $`\sigma^r = 1` and let
{lean}`f : B →+* A` be injective with range containing every element of {name}`A` fixed by
$`x \mapsto x^{p^{k \cdot r}}`. Then {lean}`f` maps the fixed points of
$`\gamma_{\sigma} \circ \operatorname{Frob}_{p^k}` on $`G_{\mathrm{sc}}(t)(B)` onto its fixed points
on $`G_{\mathrm{sc}}(t)(A)`. -/
theorem map_fixedSubgroup_chevalleyGraphAut_comp_frobenius (hinj : Function.Injective f)
    {r : ℕ} (hr : σ ^ r = 1) (hf : frobeniusFixedSubring A p (k * r) ≤ f.range) :
    (fixedSubgroup ((t.chevalleyGraphAut ht hσ B : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k B))).map
      (((t.scChevalleyDatum ht).pointsPresentation B).map
        ((t.scChevalleyDatum ht).pointsPresentation A) f) =
    fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k A)) :=
  MonoidHom.map_fixedSubgroup_eq_of_injective _
    (t.map_comp_chevalleyGraphAut_comp_frobenius ht hσ f)
    (((t.scChevalleyDatum ht).pointsPresentation B).map_injective _ hinj)
    (t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_range_map ht hσ hinj hr hf)

/-- *The fixed points of a graph–Frobenius map descend to a smaller ring.* Let $`\sigma^r = 1` and
let {lean}`f : B →+* A` be an injective ring homomorphism whose range contains every element of
{name}`A` fixed by $`x \mapsto x^{p^{k \cdot r}}`. Then {lean}`f` induces an isomorphism from the
fixed points of $`\gamma_{\sigma} \circ \operatorname{Frob}_{p^k}` on $`G_{\mathrm{sc}}(t)(B)` onto
its fixed points on $`G_{\mathrm{sc}}(t)(A)`. Here {name}`A` and {name}`B` are any commutative rings
of exponential characteristic {lean}`p`; no condition is imposed on {lean}`k` or {lean}`r`.

The finite-field case is the specialization to {lean}`p` prime, $`k \ne 0`, $`r \ne 0`, {name}`A` an
algebraic closure of {lean}`ZMod p` and {name}`B` a field with $`p^{k \cdot r}` elements: then the
fixed points over the algebraic closure are the fixed points on the finite group
$`G_{\mathrm{sc}}(t)(B)`. -/
def graphFrobeniusFixedMulEquiv (hinj : Function.Injective f) {r : ℕ} (hr : σ ^ r = 1)
    (hf : frobeniusFixedSubring A p (k * r) ≤ f.range) :
    ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ B : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k B))) ≃*
      ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k A))) :=
  MonoidHom.fixedSubgroupCongrOfInjective _
    (t.map_comp_chevalleyGraphAut_comp_frobenius ht hσ f)
    (((t.scChevalleyDatum ht).pointsPresentation B).map_injective _ hinj)
    (t.fixedSubgroup_chevalleyGraphAut_comp_frobenius_le_range_map ht hσ hinj hr hf)

/-- The descent isomorphism is the map of points induced by {lean}`f`. -/
@[simp]
theorem coe_graphFrobeniusFixedMulEquiv_apply (hinj : Function.Injective f) {r : ℕ}
    (hr : σ ^ r = 1) (hf : frobeniusFixedSubring A p (k * r) ≤ f.range)
    (x : ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ B : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k B)))) :
    (t.graphFrobeniusFixedMulEquiv ht hσ hinj hr hf x : (t.scChevalleyDatum ht).points A) =
      ((t.scChevalleyDatum ht).pointsPresentation B).map
        ((t.scChevalleyDatum ht).pointsPresentation A) f x := by
  rw [graphFrobeniusFixedMulEquiv, MonoidHom.coe_fixedSubgroupCongrOfInjective_apply]

/-- The inverse of the descent isomorphism reads a fixed point over {name}`A` as a point over
{name}`B`: mapping it back along {lean}`f` returns the point one started from. -/
@[simp]
theorem map_graphFrobeniusFixedMulEquiv_symm_apply (hinj : Function.Injective f) {r : ℕ}
    (hr : σ ^ r = 1) (hf : frobeniusFixedSubring A p (k * r) ≤ f.range)
    (y : ↥(fixedSubgroup ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
      ((t.scChevalleyDatum ht).frobenius p k A)))) :
    ((t.scChevalleyDatum ht).pointsPresentation B).map
        ((t.scChevalleyDatum ht).pointsPresentation A) f
        ((t.graphFrobeniusFixedMulEquiv ht hσ hinj hr hf).symm y :
          (t.scChevalleyDatum ht).points B) =
      (y : (t.scChevalleyDatum ht).points A) := by
  rw [graphFrobeniusFixedMulEquiv, MonoidHom.map_fixedSubgroupCongrOfInjective_symm_apply]

end

end TauCeti.DynkinType
