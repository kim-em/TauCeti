/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Subgroup
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GeometricFiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of exact order $`N` where $`N` is invertible

Let $`E` be an elliptic curve over a scheme $`S` and $`P` an $`S`-point of $`E` of exact order $`N`
in the sense of Drinfeld
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder)}`EllipticCurveGeom.IsOfExactOrder`):
the divisor $`D = [P] + [2P] + \cdots + [NP]` is a subgroup scheme of $`E`. This file shows that if
$`N` is invertible in every residue field of $`S`, then $`P` also has exact order $`N` in the naive
sense: none of $`P, 2P, \ldots, (N - 1)P` meets the zero section, so $`P` has order exactly $`N` in
every geometric fibre. This is one half of the comparison between Drinfeld and naive
$`[\Gamma_1(N)]`-structures where $`N` is invertible. It fails in characteristic $`p` dividing $`N`,
where the zero section can have exact order $`p` in the sense of Drinfeld.

The subgroup scheme $`D` lies in $`E[N]`
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.ker_torsionι_le)}`EllipticCurveGeom.IsOfExactOrder.ker_torsionι_le`),
which is étale over $`S` where $`N` is invertible. Being flat and finitely presented, the closed
subscheme $`D` is then itself étale over $`S`
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.etale_multiplesDivisor)}`EllipticCurveGeom.IsOfExactOrder.etale_multiplesDivisor`).
Over a separably closed field, $`D` therefore has exactly $`N` points, its rank. But every point of
$`D` is one of $`P, 2P, \ldots, NP`, since the support of $`D` is the union of their images; so
these $`N` points are pairwise distinct, and $`P` has order $`N`. The general case reduces to this
one by base change to the algebraic closures of the residue fields of $`S`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.etale_multiplesDivisor`:
  where $`N` is invertible, the divisor of a point of exact order $`N` is finite étale over the
  base.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.pow_left_apply_ne_zero`: on a
  fibre where $`N` is invertible, none of $`P, 2P, \ldots, (N - 1)P` meets the zero section.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.orderOf_eq`: over a field in
  which $`N` is invertible, a point of exact order $`N` has order $`N`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsOfExactOrder.isFiberwiseInjective`: where
  $`N` is invertible, the homomorphism $`\mathbb{Z}/N\mathbb{Z} \to_{*} E(S)` of a point of exact
  order $`N` is injective on every fibre, that is, a naive $`[\Gamma_1(N)]`-structure.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §1.4 (points of exact order
  $`N`) and §3.7 (comparison with naive level structures where $`N` is invertible).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

section Base

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
  {N : ℕ}

/-- *The subgroup divisor of a point of exact order {lean}`N` is étale where {lean}`N` is
invertible.* If {lean}`P` has exact order {lean}`N` and {lean}`N` is invertible in every residue
field of {lean}`S`, then the divisor $`[P] + \cdots + [NP]` is étale over {lean}`S`. It is also
finite over {lean}`S`, so it is finite étale. -/
theorem IsOfExactOrder.etale_multiplesDivisor (h : E.IsOfExactOrder P N)
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0) :
    Etale ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) := by
  exact E.etale_subscheme_of_ker_torsionι_le (E.multiplesDivisor P N)
    (fun s ↦ by exact_mod_cast hN s) h.ker_torsionι_le

end Base

section Field

variable {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}
  {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} {N : ℕ}

/-- Over a field, every point of {lean}`E` on the divisor $`[P] + \cdots + [NP]` is one of
$`P, 2P, \ldots, NP`.
-/
private theorem exists_eq_pow_of_mem_support (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)
    (p : Spec (.of K)) (hx : x.left p ∈ ((E.multiplesDivisor P N).support : Set E.carrier)) :
    ∃ a < N, x = P ^ (a + 1) := by
  rw [coe_support_multiplesDivisor] at hx
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨a, ha, q, hq⟩ := hx
  rw [Subsingleton.elim (α := Spec (.of K)) q p] at hq
  refine ⟨a, ha, Over.OverMorphism.ext ?_⟩
  simpa using (comp_eq_comp_iff_of_section (f := E.structureMap) (s₁ := x.left)
    (s₂ := (P ^ (a + 1)).left) (by simp) (by simp) (𝟙 _) p).mpr (by simpa using hq.symm)

/-- Over a separably closed field in which {lean}`N` is invertible, a point of exact order {lean}`N`
has order {lean}`N`: its divisor $`[P] + \cdots + [NP]` is étale of rank {lean}`N`, so it has
{lean}`N` points, all among $`P, \ldots, NP`. -/
private theorem IsOfExactOrder.pow_ne_one_of_isSepClosed [IsSepClosed K] (h : E.IsOfExactOrder P N)
    (hN : ∀ s : Spec (.of K), (N : (Spec (.of K)).residueField s) ≠ 0) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) : P ^ k ≠ 1 := by
  intro hPk
  classical
  let I := E.multiplesDivisor P N
  let f := I.subschemeι ≫ E.structureMap
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  have : Etale f := h.etale_multiplesDivisor hN
  have hcard := f.natCard_eq_finrank_of_etale p
  simp only [f, I, finrank_multiplesDivisor] at hcard
  -- the points of `V(I)` with values in `K` inject into the set of the points `P, …, NP`
  let g (y : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f) :
      𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap :=
    y ≫ Over.homMk I.subschemeι
  have hmem (y) : g y ∈ (Finset.range N).image (fun a ↦ P ^ (a + 1)) := by
    obtain ⟨a, ha, hy⟩ := exists_eq_pow_of_mem_support (g y) p (by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y.left p, by simp [g, I]⟩)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, hy.symm⟩
  have : Mono (Over.homMk I.subschemeι : Over.mk f ⟶ Over.mk E.structureMap) :=
    Over.mono_of_mono_left _
  have hle : N ≤ ((Finset.range N).image (fun a ↦ P ^ (a + 1))).card := by
    rw [← Nat.card_eq_finsetCard]
    exact hcard.symm.le.trans <| Nat.card_le_card_of_injective (fun y ↦ ⟨g y, hmem y⟩)
      fun y y' hyy' ↦ (cancel_mono _).mp (congrArg Subtype.val hyy')
  -- but `kP = 0 = NP` with `k ≠ N`, so that set has fewer than `N` elements
  have hne : ((Finset.range N).image (fun a ↦ P ^ (a + 1))).card ≠ (Finset.range N).card := by
    rw [Ne, Finset.card_image_iff]
    intro hinj
    have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : k - 1 < N)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega : N - 1 < N)))
      (by simp only [Nat.sub_add_cancel hk, Nat.sub_add_cancel (hk.trans hkN), hPk,
        h.pow_eq_one])
    omega
  have := Finset.card_image_le (s := Finset.range N) (f := fun a ↦ P ^ (a + 1))
  rw [Finset.card_range] at this hne
  omega

end Field

section Base

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
  {N : ℕ}

/-- *A point of exact order {lean}`N` has exact order {lean}`N` on every fibre where {lean}`N` is
invertible.* If {lean}`P` has exact order {lean}`N` in the sense of Drinfeld and {lean}`N` is
invertible in the residue field at {lean}`s`, then none of $`P, 2P, \ldots, (N - 1)P` meets the zero
section at {lean}`s`. -/
theorem IsOfExactOrder.pow_left_apply_ne_zero (h : E.IsOfExactOrder P N) {s : S}
    (hN : (N : S.residueField s) ≠ 0) {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    (P ^ k).left s ≠ E.zero s := by
  refine left_apply_ne_zero_of_forall_isAlgClosed (P ^ k) hN fun K _ _ t hNK ↦ ?_
  simpa only [map_pow] using
    (h.pointsPullback (E.isPullback_baseChange t) (by simp)).pow_ne_one_of_isSepClosed
      (fun p ↦ (Spec.natCast_residueField_ne_zero_iff p).mpr hNK) hk hkN

/-- *A point of exact order {lean}`N` gives a naive $`[\Gamma_1(N)]`-structure where {lean}`N` is
invertible.* If {lean}`N` is invertible in every residue field of {lean}`S` and a monoid
homomorphism $`\varphi` from $`\mathbb{Z}/N\mathbb{Z}` to $`E(S)` sends $`1` to a point of exact
order {lean}`N`, then {lean}`φ` is injective on every fibre of {lean}`E` over {lean}`S`. -/
theorem IsOfExactOrder.isFiberwiseInjective [NeZero N]
    {φ : Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (h : E.IsOfExactOrder (φ (.ofAdd 1)) N) (hN : ∀ s : S, (N : S.residueField s) ≠ 0) :
    E.IsFiberwiseInjective φ :=
  isFiberwiseInjective_zmod_iff.mpr fun _ hk hkN s ↦ h.pow_left_apply_ne_zero (hN s) hk hkN

end Base

section Field

variable {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}
  {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} {N : ℕ}

/-- *Over a field in which {lean}`N` is invertible, a point of exact order {lean}`N` has order
{lean}`N`.* -/
theorem IsOfExactOrder.orderOf_eq (h : E.IsOfExactOrder P N) (hN : (N : K) ≠ 0) :
    orderOf P = N := by
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  refine (orderOf_eq_iff (Nat.pos_of_ne_zero fun h0 ↦ hN (by simp [h0]))).mpr
    ⟨h.pow_eq_one, fun k hkN hk hPk ↦
      h.pow_left_apply_ne_zero ((Spec.natCast_residueField_ne_zero_iff p).mpr hN) hk hkN ?_⟩
  rw [← E.eq_one_iff_left_apply_eq_zero _ p]
  exact hPk

end Field

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
