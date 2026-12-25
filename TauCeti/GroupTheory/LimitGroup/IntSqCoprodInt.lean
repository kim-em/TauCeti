/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coprod.Finiteness
public import TauCeti.GroupTheory.GroupAlgGeom.AlgebraicSet
public import TauCeti.GroupTheory.LimitGroup.CentralizerExtension.Discrimination
public import TauCeti.GroupTheory.LimitGroup.MarkedGroup
import TauCeti.GroupTheory.Coprod.Centralizer
import TauCeti.GroupTheory.Coprod.Conj
import TauCeti.GroupTheory.LimitGroup.Characterization
import scripts.DocRoles

set_option doc.verso true

/-!
# The free product $`\mathbb{Z}^2 * \mathbb{Z}`

The free product $`\mathbb{Z}^2 * \mathbb{Z} = \langle a, b, t | [a, b] = 1\rangle` of the free
abelian group $`\mathbb{Z}^2` on $`a = (1, 0)` and $`b = (0, 1)` with the infinite cyclic group on
$`t` is the extension $`F(a, t) *_{\langle a\rangle} (\langle a\rangle \times \langle b\rangle)` of
the centralizer $`\langle a\rangle` of the basis element $`a` of the free group $`F(a, t)`. By
Baumslag's theorem it is therefore fully residually free, and, being finitely generated, a limit
group. Unlike in a free group, not every centralizer of a nontrivial element is cyclic: the
centralizer of every nontrivial element of the factor $`\mathbb{Z}^2`, for instance of $`(1, 0)`, is
that factor $`\mathbb{Z}^2`. Equivalently, the equation $`[x, (1, 0)] = 1` over
$`\mathbb{Z}^2 * \mathbb{Z}` has exactly the solutions $`x \in \mathbb{Z}^2`. Distinct elements of
$`\mathbb{Z}^2`, such as $`(1, 0)` and $`(0, 1)`, are not conjugate in $`\mathbb{Z}^2 * \mathbb{Z}`.

## Main definitions

* {forward}`TauCeti.LimitGroup.IntSqCoprodInt`: the free product $`\mathbb{Z}^2 * \mathbb{Z}`.
* {forward}`TauCeti.LimitGroup.IntSqCoprodInt.equivCentralizerExt`: $`\mathbb{Z}^2 * \mathbb{Z}` is
  isomorphic to the extension of the centralizer of the basis element $`a` of $`F(a, t)` by
  $`\mathbb{Z}`.

## Main results

* {forward}`TauCeti.LimitGroup.IntSqCoprodInt.isFullyResiduallyFree`: $`\mathbb{Z}^2 * \mathbb{Z}`
  is fully residually free.
* {forward}`TauCeti.LimitGroup.IntSqCoprodInt.isLimitGroup`: $`\mathbb{Z}^2 * \mathbb{Z}` is a limit
  group.
* {forward}`TauCeti.LimitGroup.IntSqCoprodInt.centralizer_inl_eq_range_inl`: the centralizer of a
  nontrivial element of the factor $`\mathbb{Z}^2` is that factor.
* {forward}`TauCeti.LimitGroup.IntSqCoprodInt.not_isCyclic_centralizer_inl`: the centralizer of an
  element of the factor $`\mathbb{Z}^2` is not cyclic.
* {forward}`TauCeti.LimitGroup.IntSqCoprodInt.not_isConj_inl_of_ne`: distinct elements of the factor
  $`\mathbb{Z}^2`, such as $`(1, 0)` and $`(0, 1)`, are not conjugate.
* {forward}`TauCeti.LimitGroup.IntSqCoprodInt.V_singleton_commutatorElement_inl`: over
  $`\mathbb{Z}^2 * \mathbb{Z}`, the solutions of the equation $`[x, v] = 1` for a nontrivial
  $`v \in \mathbb{Z}^2` are exactly the points whose $`x`-coordinate lies in $`\mathbb{Z}^2`.

## Implementation notes

The centralizer is the case of the factor $`\mathbb{Z}^2` of the description of the centralizers of
factor elements in a free product ({name}`Monoid.Coprod.centralizer_inl_eq_map`): the centralizer of
$`v \ne 1` is the centralizer of $`v` in $`\mathbb{Z}^2`, which is abelian.

## References

* C. Champetier, V. Guirardel, _Limit groups as limits of free groups_, Israel J. Math. 146
  (2005), Proposition 3.1, and §3.2, Definition 3.2 and Proposition 3.4 (extensions of
  centralizers of free groups).
* B. Baumslag, _Residually free groups_, Proc. London Math. Soc. (3) 17 (1967), 402–418.
-/

public section

open Monoid.Coprod Subgroup
open scoped commutatorElement

namespace TauCeti.LimitGroup

/-- The free product $`\mathbb{Z}^2 * \mathbb{Z}` of the free abelian group of rank two with the
infinite cyclic group. -/
abbrev IntSqCoprodInt : Type :=
  Multiplicative (ℤ × ℤ) ∗ Multiplicative ℤ

namespace IntSqCoprodInt

/-- The basis element $`a` of $`F(a, t)` commutes with the new letter of $`F(a, t)(a, \mathbb{Z})`.
-/
private theorem commute_of_t :
    Commute (CentralizerExt.of (FreeGroup.of 0) : CentralizerExt (FreeGroup.of (0 : Fin 2)) 1)
      (CentralizerExt.t 0) :=
  CentralizerExt.commute_of_t (mem_centralizer_singleton_iff.2 rfl) 0

/-- The map from $`\mathbb{Z}^2 * \mathbb{Z}` to $`F(a, t)(a, \mathbb{Z})` (a monoid homomorphism),
$`(m, n) \mapsto a^m \cdot s^n`, $`t \mapsto t`, where $`s` is the new letter. -/
private noncomputable def toCentralizerExt :
    IntSqCoprodInt →* CentralizerExt (FreeGroup.of (0 : Fin 2)) 1 :=
  lift (((zpowersHom _ (CentralizerExt.of (FreeGroup.of 0))).noncommCoprod
      (zpowersHom _ (CentralizerExt.t 0)) fun m n => by
        simpa only [zpowersHom_apply] using commute_of_t.zpow_zpow m.toAdd n.toAdd).comp
      (MulEquiv.prodMultiplicative ℤ ℤ).toMonoidHom)
    (zpowersHom _ (CentralizerExt.of (FreeGroup.of 1)))

private theorem toCentralizerExt_inl (v : Multiplicative (ℤ × ℤ)) : toCentralizerExt (inl v) =
    CentralizerExt.of (FreeGroup.of 0) ^ v.toAdd.1 * CentralizerExt.t 0 ^ v.toAdd.2 := by
  simp [toCentralizerExt]

private theorem toCentralizerExt_inr (n : Multiplicative ℤ) :
    toCentralizerExt (inr n) = CentralizerExt.of (FreeGroup.of 1) ^ n.toAdd := by
  simp [toCentralizerExt]

/-- The map from $`F(a, t)(a, \mathbb{Z})` to $`\mathbb{Z}^2 * \mathbb{Z}` (a monoid homomorphism),
$`a \mapsto (1, 0)`, $`t \mapsto t`, $`s \mapsto (0, 1)`. It is well defined because the centralizer
of $`a` in $`F(a, t)` is generated by $`a`. -/
private def ofCentralizerExt : CentralizerExt (FreeGroup.of (0 : Fin 2)) 1 →* IntSqCoprodInt :=
  CentralizerExt.lift (FreeGroup.lift ![inl (.ofAdd (1, 0)), inr (.ofAdd 1)])
    (fun _ => inl (.ofAdd (0, 1))) (fun _ _ => Commute.refl _) fun c hc _ => by
      obtain ⟨k, rfl⟩ := (FreeGroup.centralizer_of _).le hc
      simpa using ((Commute.all _ _).map inl).zpow_left k

private theorem ofCentralizerExt_of (w : FreeGroup (Fin 2)) :
    ofCentralizerExt (CentralizerExt.of w) =
      FreeGroup.lift ![inl (.ofAdd (1, 0)), inr (.ofAdd 1)] w :=
  CentralizerExt.lift_of _ _ _ _ w

private theorem ofCentralizerExt_t (i : Fin 1) :
    ofCentralizerExt (CentralizerExt.t i) = inl (.ofAdd (0, 1)) :=
  CentralizerExt.lift_t _ _ _ _ i

private theorem ofCentralizerExt_comp_toCentralizerExt :
    ofCentralizerExt.comp toCentralizerExt = .id _ := by
  refine hom_ext (MonoidHom.ext fun v => ?_) (MonoidHom.ext_mint ?_)
  · simp only [MonoidHom.coe_comp, Function.comp_apply, toCentralizerExt_inl, map_mul, map_zpow,
      ofCentralizerExt_of, ofCentralizerExt_t, FreeGroup.lift_apply_of, Matrix.cons_val_zero]
    simp [← map_zpow, ← map_mul, ← ofAdd_zsmul, ← ofAdd_add]
  · simp [toCentralizerExt_inr, ofCentralizerExt_of]

private theorem toCentralizerExt_comp_ofCentralizerExt :
    toCentralizerExt.comp ofCentralizerExt = .id _ := by
  refine CentralizerExt.hom_ext (FreeGroup.ext_hom _ _ fun i => ?_) fun i => ?_
  · fin_cases i <;> simp [ofCentralizerExt_of, toCentralizerExt_inl, toCentralizerExt_inr]
  · simp [ofCentralizerExt_t, toCentralizerExt_inl, Subsingleton.elim i 0]

/-- $`\mathbb{Z}^2 * \mathbb{Z}` is the extension
$`F(a, t) *_{\langle a\rangle} (\langle a\rangle \times \langle s\rangle)` of the centralizer of the
basis element $`a` of the free group $`F(a, t)` by $`\mathbb{Z} = \langle s\rangle`: the isomorphism
sends $`(1, 0)` to $`a`, $`(0, 1)` to the new letter $`s` $`=`
{lean}`(CentralizerExt.t 0 : CentralizerExt (FreeGroup.of (0 : Fin 2)) 1)`, and the generator $`t`
of the factor $`\mathbb{Z}` to the basis element $`t` of $`F(a, t)`. -/
noncomputable def equivCentralizerExt :
    IntSqCoprodInt ≃* CentralizerExt (FreeGroup.of (0 : Fin 2)) 1 :=
  toCentralizerExt.toMulEquiv ofCentralizerExt ofCentralizerExt_comp_toCentralizerExt
    toCentralizerExt_comp_ofCentralizerExt

@[simp]
theorem equivCentralizerExt_inl (v : Multiplicative (ℤ × ℤ)) : equivCentralizerExt (inl v) =
    CentralizerExt.of (FreeGroup.of 0) ^ v.toAdd.1 * CentralizerExt.t 0 ^ v.toAdd.2 :=
  toCentralizerExt_inl v

@[simp]
theorem equivCentralizerExt_inr (n : Multiplicative ℤ) :
    equivCentralizerExt (inr n) = CentralizerExt.of (FreeGroup.of 1) ^ n.toAdd :=
  toCentralizerExt_inr n

@[simp]
theorem equivCentralizerExt_symm_of (w : FreeGroup (Fin 2)) :
    equivCentralizerExt.symm (CentralizerExt.of w) =
      FreeGroup.lift ![inl (.ofAdd (1, 0)), inr (.ofAdd 1)] w :=
  ofCentralizerExt_of w

@[simp]
theorem equivCentralizerExt_symm_t (i : Fin 1) :
    equivCentralizerExt.symm (CentralizerExt.t i) = inl (.ofAdd (0, 1)) :=
  ofCentralizerExt_t i

/-- $`\mathbb{Z}^2 * \mathbb{Z}` is fully residually free. -/
theorem isFullyResiduallyFree : IsFullyResiduallyFree IntSqCoprodInt :=
  (isFullyResiduallyFree_centralizerExt isFullyResiduallyFree_of_isFreeGroup
    (FreeGroup.of_ne_one 0)).of_injective (f := equivCentralizerExt.toMonoidHom)
    equivCentralizerExt.injective

/-- $`\mathbb{Z}^2 * \mathbb{Z}` is a limit group: it is finitely generated and fully residually
free. -/
theorem isLimitGroup : IsLimitGroup IntSqCoprodInt :=
  isFullyResiduallyFree.isLimitGroup

/-- The factor $`\mathbb{Z}^2` is abelian, so it centralizes each of its elements. -/
private theorem range_inl_le_centralizer (v : Multiplicative (ℤ × ℤ)) :
    (inl : Multiplicative (ℤ × ℤ) →* IntSqCoprodInt).range ≤ centralizer {inl v} := by
  rintro _ ⟨w, rfl⟩
  exact mem_centralizer_singleton_iff.2 ((Commute.all w v).map inl).eq

/-- The centralizer in $`\mathbb{Z}^2 * \mathbb{Z}` of a nontrivial element of the factor
$`\mathbb{Z}^2`, for instance of $`(1, 0)`, is the factor $`\mathbb{Z}^2`. -/
theorem centralizer_inl_eq_range_inl {v : Multiplicative (ℤ × ℤ)} (hv : v ≠ 1) :
    centralizer {(inl v : IntSqCoprodInt)} =
      (inl : Multiplicative (ℤ × ℤ) →* IntSqCoprodInt).range := by
  rw [Monoid.Coprod.centralizer_inl_eq_map hv, MonoidHom.range_eq_map]
  -- The factor `ℤ²` is abelian, so it centralizes `v`.
  exact congrArg _ (eq_top_iff.2 fun w _ => mem_centralizer_singleton_iff.2 (Commute.all w v))

/-- The centralizer in $`\mathbb{Z}^2 * \mathbb{Z}` of an element of the factor $`\mathbb{Z}^2` is
not cyclic, although $`\mathbb{Z}^2 * \mathbb{Z}` is fully residually free. -/
theorem not_isCyclic_centralizer_inl (v : Multiplicative (ℤ × ℤ)) :
    ¬IsCyclic (centralizer {(inl v : IntSqCoprodInt)}) := fun _ =>
  -- The centralizer contains the factor `ℤ²`, which is not cyclic.
  have := Subgroup.isCyclic_of_le (range_inl_le_centralizer v)
  not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ <| isCyclic_multiplicative_iff.1 <|
    (MonoidHom.ofInjective inl_injective).isCyclic.2 this

/-- Distinct elements of the factor $`\mathbb{Z}^2`, such as $`(1, 0)` and $`(0, 1)`, are not
conjugate in $`\mathbb{Z}^2 * \mathbb{Z}`. -/
theorem not_isConj_inl_of_ne {u v : Multiplicative (ℤ × ℤ)} (h : u ≠ v) :
    ¬IsConj (inl u : IntSqCoprodInt) (inl v) := by
  simpa

/-- Over $`\mathbb{Z}^2 * \mathbb{Z}`, the solutions of the commutator equation $`[x, v] = 1`, for a
nontrivial {lean}`v` in the factor $`\mathbb{Z}^2` such as $`(1, 0)`, are exactly the points whose
{lean}`x`-coordinate lies in $`\mathbb{Z}^2`. -/
theorem V_singleton_commutatorElement_inl {X : Type*} (x : X) {v : Multiplicative (ℤ × ℤ)}
    (hv : v ≠ 1) :
    GroupAlgGeom.V (.id IntSqCoprodInt)
        {⁅(inr (FreeGroup.of x) : GroupAlgGeom.GX IntSqCoprodInt X), inl (inl v)⁆} =
      {u | u x ∈ (inl : Multiplicative (ℤ × ℤ) →* IntSqCoprodInt).range} := by
  rw [GroupAlgGeom.V_singleton_commutatorElement, MonoidHom.id_apply,
    centralizer_inl_eq_range_inl hv]

end IntSqCoprodInt

end TauCeti.LimitGroup
